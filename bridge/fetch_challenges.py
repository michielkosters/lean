#!/usr/bin/env python3
"""Download pinned upstream Lean challenge/statement files and verify SHA-256 hashes.

Covers:
  - oai_manifest.json    -> ComparatorChallenges/
  - alpoge_manifest.json -> AlpogeStatements/

Uses only Python 3 standard library modules (zero external dependencies).
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import sys
import urllib.error
import urllib.request


MANIFESTS: tuple[tuple[str, str], ...] = (
    ("oai_manifest.json", "ComparatorChallenges"),
    ("alpoge_manifest.json", "AlpogeStatements"),
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest().lower()


def fetch_manifest(bridge_dir: pathlib.Path, manifest_name: str, target_subdir: str) -> int:
    manifest_path = bridge_dir / manifest_name
    out_dir = bridge_dir / target_subdir
    out_dir.mkdir(parents=True, exist_ok=True)

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    files = manifest["files"]

    print(
        f"Fetching {len(files)} {target_subdir} files from "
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

    if failures == 0:
        print(f"Verified all {len(files)} files against {manifest_name}.\n")
    return failures


def main() -> int:
    bridge_dir = pathlib.Path(__file__).resolve().parent
    total_failures = 0
    for manifest_name, target_subdir in MANIFESTS:
        total_failures += fetch_manifest(bridge_dir, manifest_name, target_subdir)

    if total_failures:
        print(f"Completed with {total_failures} error(s).", file=sys.stderr)
        return 1

    print("All upstream manifests verified.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
