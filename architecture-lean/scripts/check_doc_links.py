#!/usr/bin/env python3
"""Check relative Markdown links across the repository."""
from __future__ import annotations

import os
import re
import sys

PROJECT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO_ROOT = os.path.dirname(PROJECT_ROOT)
LINK = re.compile(r"\[([^\]]+)\]\(([^)]+)\)")


def markdown_files() -> list[str]:
    files = [
        os.path.join(REPO_ROOT, "README.md"),
        os.path.join(REPO_ROOT, "SKILL.md"),
        os.path.join(REPO_ROOT, "CONTRIBUTING.md"),
        os.path.join(PROJECT_ROOT, "README.md"),
    ]
    docs = os.path.join(PROJECT_ROOT, "docs")
    if os.path.isdir(docs):
        files += [
            os.path.join(docs, name)
            for name in sorted(os.listdir(docs))
            if name.endswith(".md")
        ]
    return [path for path in files if os.path.exists(path)]


def main() -> int:
    files = markdown_files()
    checked = 0
    missing: list[tuple[str, str]] = []
    for path in files:
        with open(path, encoding="utf-8") as handle:
            text = handle.read()
        for match in LINK.finditer(text):
            target = match.group(2).strip()
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            rel = target.split("#", 1)[0]
            if not rel:
                continue
            checked += 1
            resolved = os.path.normpath(os.path.join(os.path.dirname(path), rel))
            if not os.path.exists(resolved):
                missing.append((os.path.relpath(path, REPO_ROOT), target))
    print(
        f"markdown files: {len(files)}, relative links checked: {checked}, "
        f"missing: {len(missing)}"
    )
    for source, target in missing:
        print(f"  MISSING {source} -> {target}")
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main())
