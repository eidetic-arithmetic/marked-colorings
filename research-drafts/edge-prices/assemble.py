#!/usr/bin/env python3
"""Assemble the six-subject verification package from the pinned Paper I base."""
import argparse
import hashlib
import shutil
from pathlib import Path

HERE = Path(__file__).resolve().parent

def read_manifest(name):
    return [(sha, Path(path)) for sha, path in
            (line.split("\t", 1) for line in
             (HERE / name).read_text(encoding="utf-8").splitlines())]

def check(source, expected):
    data = source.read_bytes()
    actual = hashlib.sha1(b"blob " + str(len(data)).encode()
                          + b"\0" + data).hexdigest()
    if actual != expected:
        raise SystemExit(f"Git blob mismatch: {source}")

def copy(source, dest):
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(source, dest)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--base", type=Path, default=HERE.parent / "paper-one-revision")
    args = parser.parse_args()
    dest = args.destination.resolve()
    base = args.base.resolve()
    if dest.exists():
        raise SystemExit("Destination must not exist; choose a fresh directory.")
    base_items = read_manifest("BASE-FORMAL-BLOBS.tsv")
    new_items = read_manifest("SOURCE-BLOBS.tsv")
    for sha, path in base_items:
        check(base / "formal" / path, sha)
    for sha, path in new_items:
        check(HERE / path, sha)
    dest.mkdir(parents=True)
    for sha, path in base_items:
        copy(base / "formal" / path, dest / "formal" / path)
    for sha, path in new_items:
        copy(HERE / path, dest / path)
    copy(HERE / "SUBJECT-AXIOMS.txt", dest / "SUBJECT-AXIOMS.txt")
    print(f"Verified and assembled {len(base_items)} base files and {len(new_items)} supplement files.")
    print(f"Next: cd {dest} && bash scripts/check_edge_prices.sh")

if __name__ == "__main__":
    main()
