#!/usr/bin/env python3
"""
Radio Cherry nightly station check.

Runs in GitHub Actions in the public submat/RadioCherry repository. It:
  1. reads candidate stations from Radio Browser (already-broken ones excluded),
     keeping only formats Android plays (MP3, AAC, Ogg/Opus, FLAC, HLS);
  2. de-duplicates streams and keeps the best-ranked stations per language;
  3. connects to every stream and confirms it really sends audio
     (follows redirects and M3U/PLS playlists, checks HLS manifests, reads audio bytes,
     handles old Shoutcast "ICY 200 OK" servers);
  4. checks the app's built-in stations the same way;
  5. writes out/stations.json.gz (what the app downloads), out/report.md and
     out/dead_stations.csv (logs kept in the repository, never shown in the app).

A station that fails is retried once before it is dropped. Standard library only.
"""
from __future__ import annotations

import argparse
import concurrent.futures as futures
import csv
import gzip
import http.client
import json
import os
import random
import re
import socket
import ssl
import sys
import time
import urllib.parse
import urllib.request
from collections import defaultdict
from datetime import datetime, timezone

UA = "RadioCherry-StationCheck/1.0 (+https://github.com/submat/RadioCherry)"
MIRRORS = [
    "https://de1.api.radio-browser.info",
    "https://nl1.api.radio-browser.info",
    "https://at1.api.radio-browser.info",
    "https://de2.api.radio-browser.info",
]
GOOD_CODECS = ("MP3", "AAC", "AAC+", "OGG", "OPUS", "FLAC", "MPEG")
PLAYLIST_EXT = (".m3u", ".pls")
CTX = ssl.create_default_context()


def log(*args):
    print(*args, file=sys.stderr, flush=True)


# --------------------------------------------------------------------------- directory
def api_get(path: str):
    last = None
    mirrors = MIRRORS[:]
    random.shuffle(mirrors)
    for base in mirrors:
        try:
            req = urllib.request.Request(base + path, headers={"User-Agent": UA, "Accept": "application/json"})
            with urllib.request.urlopen(req, timeout=60, context=CTX) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except Exception as exc:  # try the next mirror
            last = exc
    raise RuntimeError(f"All Radio Browser mirrors failed: {last}")


def fetch_candidates(scan: int) -> list[dict]:
    rows: list[dict] = []
    offset, page = 0, 10000
    while offset < scan:
        batch = api_get(
            f"/json/stations/search?hidebroken=true&order=votes&reverse=true&offset={offset}&limit={min(page, scan - offset)}"
        )
        if not batch:
            break
        rows.extend(batch)
        offset += len(batch)
        log(f"directory: {offset} records")
        if len(batch) < page:
            break
    return rows


def playable_format(row: dict) -> bool:
    codec = (row.get("codec") or "").upper()
    if row.get("hls") in (1, "1", True):
        return True
    return any(c in codec for c in GOOD_CODECS) or codec in ("", "UNKNOWN")


def select(rows: list[dict], per_language: int, total: int, min_bitrate: int) -> list[dict]:
    seen: set[str] = set()
    groups: dict[str, list[dict]] = defaultdict(list)
    for row in rows:
        if str(row.get("lastcheckok", 1)) != "1":
            continue
        url = (row.get("url_resolved") or row.get("url") or "").strip()
        if not url.lower().startswith(("http://", "https://")):
            continue
        if not playable_format(row):
            continue
        bitrate = int(row.get("bitrate") or 0)
        if 0 < bitrate < min_bitrate:
            continue
        key = urllib.parse.urlsplit(url)
        norm = (key.netloc.lower(), key.path.rstrip("/"), key.query)
        if norm in seen:
            continue
        seen.add(norm)
        lang = (row.get("language") or "unspecified").split(",")[0].strip().lower() or "unspecified"
        groups[lang].append(row)
    picked: list[dict] = []
    for lang, items in groups.items():
        items.sort(key=lambda r: (int(r.get("votes") or 0) + int(r.get("clickcount") or 0)), reverse=True)
        picked.extend(items[:per_language])
    picked.sort(key=lambda r: (int(r.get("votes") or 0) + int(r.get("clickcount") or 0)), reverse=True)
    return picked[:total]


# --------------------------------------------------------------------------- probing
class _NoRedirect(urllib.request.HTTPRedirectHandler):
    pass


def _icy_probe(url: str, timeout: float) -> tuple[bool, str]:
    """Raw-socket probe for old Shoutcast servers that answer 'ICY 200 OK'."""
    parts = urllib.parse.urlsplit(url)
    port = parts.port or (443 if parts.scheme == "https" else 80)
    raw = socket.create_connection((parts.hostname, port), timeout=timeout)
    try:
        sock = CTX.wrap_socket(raw, server_hostname=parts.hostname) if parts.scheme == "https" else raw
        path = parts.path or "/"
        if parts.query:
            path += "?" + parts.query
        sock.sendall(f"GET {path} HTTP/1.0\r\nHost: {parts.hostname}\r\nUser-Agent: {UA}\r\nIcy-MetaData: 0\r\n\r\n".encode())
        data = b""
        deadline = time.time() + timeout
        while len(data) < 12000 and time.time() < deadline:
            chunk = sock.recv(4096)
            if not chunk:
                break
            data += chunk
        head = data[:16].upper()
        if not (head.startswith(b"ICY 200") or head.startswith(b"HTTP/1.0 200") or head.startswith(b"HTTP/1.1 200")):
            return False, "bad status"
        body = data.split(b"\r\n\r\n", 1)[1] if b"\r\n\r\n" in data else b""
        return (len(body) >= 4096, "icy" if len(body) >= 4096 else "too little audio")
    finally:
        raw.close()


def _parse_playlist(text: str, base: str) -> list[str]:
    """Entries of an M3U or PLS playlist, resolved against the playlist URL."""
    urls = []
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith("#") or line.startswith("["):
            continue
        if re.match(r"^file\d*\s*=", line, re.I):
            urls.append(urllib.parse.urljoin(base, line.split("=", 1)[1].strip()))
        elif not re.match(r"^[a-z]+\d*\s*=", line, re.I):
            urls.append(urllib.parse.urljoin(base, line))
    return [u for u in urls if u.lower().startswith(("http://", "https://"))]


def probe(url: str, timeout: float = 10.0, depth: int = 0) -> tuple[bool, str]:
    """True when the URL delivers playable audio (or a valid HLS manifest)."""
    if depth > 3:
        return False, "playlist too deep"
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "*/*", "Icy-MetaData": "0"})
    try:
        with urllib.request.urlopen(req, timeout=timeout, context=CTX) as resp:
            status = getattr(resp, "status", 200)
            if status != 200:
                return False, f"HTTP {status}"
            final = resp.geturl()
            ctype = (resp.headers.get("Content-Type") or "").lower()
            head = resp.read(2048)
            text = head.decode("utf-8", "ignore").lstrip("\ufeff \r\n\t")
            low_url = final.lower().split("?", 1)[0]
            if text.startswith("#EXTM3U") and ("#EXT-X-" in text or "mpegurl" in ctype or low_url.endswith(".m3u8")):
                return True, "hls"
            if low_url.endswith(PLAYLIST_EXT) or "mpegurl" in ctype or "scpls" in ctype or text.lower().startswith("[playlist]"):
                for inner in _parse_playlist(text + resp.read(16000).decode("utf-8", "ignore"), final)[:3]:
                    ok, why = probe(inner, timeout, depth + 1)
                    if ok:
                        return True, "playlist→" + why
                return False, "playlist with no working entry"
            if ctype.startswith("text/html") or ctype.startswith("application/json"):
                return False, f"not audio ({ctype})"
            body = head + resp.read(10000)
            if len(body) < 4096:
                return False, "too little audio"
            return True, ctype.split(";")[0] or "audio"
    except http.client.BadStatusLine as exc:
        if "ICY" in str(getattr(exc, "line", "")).upper() or "ICY" in str(exc).upper():
            try:
                return _icy_probe(url, timeout)
            except Exception as icy_exc:
                return False, f"icy error {type(icy_exc).__name__}"
        return False, "bad status line"
    except urllib.error.HTTPError as exc:
        return False, f"HTTP {exc.code}"
    except Exception as exc:
        return False, type(exc).__name__


def probe_twice(url: str, fallback: str | None = None) -> tuple[bool, str]:
    ok, why = probe(url)
    if ok:
        return ok, why
    time.sleep(1.5)
    ok, why2 = probe(url)
    if ok:
        return ok, why2
    if fallback:
        ok, why3 = probe(fallback)
        if ok:
            return ok, "fallback " + why3
    return False, why2 or why


# --------------------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default="out")
    ap.add_argument("--builtin", default=os.path.join(os.path.dirname(__file__), "builtin_stations.json"))
    ap.add_argument("--scan", type=int, default=60000)
    ap.add_argument("--per-language", type=int, default=250)
    ap.add_argument("--total", type=int, default=20000)
    ap.add_argument("--min-bitrate", type=int, default=48)
    ap.add_argument("--workers", type=int, default=96)
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    started = time.time()

    candidates = select(fetch_candidates(args.scan), args.per_language, args.total, args.min_bitrate)
    log(f"candidates after filtering: {len(candidates)}")
    builtin = json.load(open(args.builtin, encoding="utf-8")) if os.path.exists(args.builtin) else []

    results: dict[str, tuple[bool, str]] = {}
    with futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
        jobs = {pool.submit(probe_twice, (r.get("url_resolved") or r.get("url")).strip()): ("rb", r) for r in candidates}
        for b in builtin:
            jobs[pool.submit(probe_twice, b["url"], b.get("fallback"))] = ("builtin", b)
        done = 0
        for job in futures.as_completed(jobs):
            kind, item = jobs[job]
            key = item.get("stationuuid") if kind == "rb" else "builtin:" + item["id"]
            try:
                results[key] = job.result()
            except Exception as exc:
                results[key] = (False, type(exc).__name__)
            done += 1
            if done % 1000 == 0:
                log(f"checked {done}/{len(jobs)}")

    playing = [r for r in candidates if results.get(r.get("stationuuid"), (False, ""))[0]]
    dead_rb = [r for r in candidates if not results.get(r.get("stationuuid"), (False, ""))[0]]
    dead_builtin = [b for b in builtin if not results.get("builtin:" + b["id"], (False, ""))[0]]

    keep = ("stationuuid", "name", "url", "url_resolved", "language", "languagecodes", "tags", "codec",
            "bitrate", "hls", "country", "countrycode", "votes", "lastchecktime_iso8601")
    now = datetime.now(timezone.utc).isoformat(timespec="seconds")
    payload = {
        "generatedAt": now,
        "stations": [dict({k: r.get(k) for k in keep}, lastcheckok=1) for r in playing],
        "deadBuiltIn": [b["id"] for b in dead_builtin],
    }
    with gzip.open(os.path.join(args.out, "stations.json.gz"), "wt", encoding="utf-8") as fh:
        json.dump(payload, fh, ensure_ascii=False, separators=(",", ":"))

    with open(os.path.join(args.out, "dead_stations.csv"), "w", newline="", encoding="utf-8") as fh:
        w = csv.writer(fh)
        w.writerow(["source", "id", "name", "url", "reason"])
        for r in dead_rb:
            w.writerow(["directory", r.get("stationuuid"), r.get("name"), r.get("url_resolved") or r.get("url"),
                        results.get(r.get("stationuuid"), (False, ""))[1]])
        for b in dead_builtin:
            w.writerow(["built-in", b["id"], b["name"], b["url"], results.get("builtin:" + b["id"], (False, ""))[1]])

    minutes = (time.time() - started) / 60
    report = (
        f"# Radio Cherry station check\n\n"
        f"- Run: {now} ({minutes:.0f} min)\n"
        f"- Directory stations tested: {len(candidates)}\n"
        f"- Playing (published to the app): {len(playing)}\n"
        f"- Dead directory stations removed: {len(dead_rb)}\n"
        f"- Built-in stations tested: {len(builtin)}, dead and hidden in the app: {len(dead_builtin)}\n\n"
        f"Details: dead_stations.csv\n"
    )
    open(os.path.join(args.out, "report.md"), "w", encoding="utf-8").write(report)
    print(report)
    return 0 if playing else 1


if __name__ == "__main__":
    sys.exit(main())
