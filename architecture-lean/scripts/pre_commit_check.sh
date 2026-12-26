#!/usr/bin/env bash
set -euo pipefail

# Pre-commit hook: validate each passed JSON file at the current trusted time.
# Uses a released/downloaded `architecture-check` on PATH when available, else
# a local built binary for contributors working inside this repository.
if command -v architecture-check >/dev/null 2>&1; then
  CLI="$(command -v architecture-check)"
elif [ -x "architecture-lean/.lake/build/bin/architecture-check" ]; then
  CLI="$(pwd)/architecture-lean/.lake/build/bin/architecture-check"
elif [ -x "architecture-lean/.lake/build/bin/architecture-check.exe" ]; then
  CLI="$(pwd)/architecture-lean/.lake/build/bin/architecture-check.exe"
elif [ -x ".lake/build/bin/architecture-check" ]; then
  CLI="$(pwd)/.lake/build/bin/architecture-check"
elif [ -x ".lake/build/bin/architecture-check.exe" ]; then
  CLI="$(pwd)/.lake/build/bin/architecture-check.exe"
else
  echo "architecture-check binary not found on PATH or in .lake/build/bin; install a release first." >&2
  exit 2
fi

AS_OF="$(date +%s)"
status=0
for file in "$@"; do
  [ -f "$file" ] || continue
  # Trade studies contain both "options" and "architecture"; architecture
  # models contain "components". Other JSON files are skipped.
  if grep -q '"options"' "$file" 2>/dev/null && grep -q '"architecture"' "$file" 2>/dev/null; then
    if ! "$CLI" validate-trade "$file" --as-of "$AS_OF" --format pretty; then
      status=1
    fi
  elif grep -q '"components"' "$file" 2>/dev/null; then
    if ! "$CLI" validate-architecture "$file" --as-of "$AS_OF" --format pretty; then
      status=1
    fi
  fi
done
exit "$status"
