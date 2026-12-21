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
    """All published Markdown files; skip .git, build output, and ignored local docs."""
    excluded = {".git", ".lake", "node_modules", "software-architecture-field-guide"}
    files: list[str] = []
    for root, dirs, names in os.walk(REPO_ROOT):
        dirs[:] = [d for d in sorted(dirs) if d not in excluded]
        for name in sorted(names):
            if name.endswith(".md"):
                files.append(os.path.join(root, name))
    return files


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
