#!/usr/bin/env python3
"""Enforce Developer Certificate of Origin sign-off on pull-request commits."""
from __future__ import annotations

import re
import subprocess
import sys


def main() -> int:
    if len(sys.argv) != 3:
        print("usage: check_dco.py BASE_SHA HEAD_SHA", file=sys.stderr)
        return 2
    base, head = sys.argv[1], sys.argv[2]
    proc = subprocess.run(
        ["git", "log", "--merges", "--invert-grep", "--format=%H%x00%B%x00", f"{base}..{head}"],
        text=True,
        capture_output=True,
    )
    if proc.returncode != 0:
        print(proc.stderr, file=sys.stderr)
        return 1
    parts = proc.stdout.split("\x00")
    failures: list[str] = []
    count = 0
    for i in range(0, len(parts) - 1, 2):
        sha = parts[i].strip()
        message = parts[i + 1]
        if not sha:
            continue
        count += 1
        if not re.search(r"(?mi)^Signed-off-by:\s+.+\s+<[^>]+>\s*$", message):
            failures.append(sha)
    if count == 0:
        print("DCO: no non-merge commits to check")
        return 0
    if failures:
        print("DCO check failed: missing Signed-off-by in commits:")
        for sha in failures:
            print(f"  - {sha}")
        print("Amend commits with `git commit --amend -s` or rebase with sign-off.")
        return 1
    print(f"DCO check passed for {count} commit(s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
