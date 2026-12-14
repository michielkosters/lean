#!/usr/bin/env python3
"""Download pinned openai/math ComparatorChallenges files and verify SHA-256 hashes.

Uses only Python 3 standard library modules (zero external dependencies).
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import sys
import urllib.error
import urllib.request


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest().lower()


def main() -> int:
    bridge_dir = pathlib.Path(__file__).resolve().parent
    manifest_path = bridge_dir / "oai_manifest.json"
    out_dir = bridge_dir / "ComparatorChallenges"
    out_dir.mkdir(parents=True, exist_ok=True)

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    files = manifest["files"]

    print(
        f"Fetching {len(files)} ComparatorChallenges files from "
        f"{manifest['repository']}@{manifest['commit']}..."
    )

    failures = 0
    for entry in files:
        name = entry["name"]
        url = entry["url"]
        expected = entry["sha256"].lower()
        dest = out_dir / name

        if dest.exists():
            existing_hash = sha256_bytes(dest.read_bytes())
            if existing_hash == expected:
                print(f"  [OK] {name} (cached, sha256 verified)")
                continue

        try:
            with urllib.request.urlopen(url, timeout=30) as resp:
                data = resp.read()
        except urllib.error.URLError as exc:
            print(f"  [ERR] {name}: download failed: {exc}", file=sys.stderr)
            failures += 1
            continue

        actual = sha256_bytes(data)
        if actual != expected:
            print(
                f"  [ERR] {name}: SHA-256 mismatch!\n"
                f"        expected: {expected}\n"
                f"        actual:   {actual}",
                file=sys.stderr,
            )
            failures += 1
            continue

        dest.write_bytes(data)
        print(f"  [OK] {name} ({len(data)} bytes, sha256 verified)")

    if failures:
        print(f"\nCompleted with {failures} error(s).", file=sys.stderr)
        return 1

    print(f"\nAll {len(files)} files verified against oai_manifest.json.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
