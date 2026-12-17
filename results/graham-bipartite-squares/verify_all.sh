#!/bin/sh
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
base="$(cd "$here/../.." && pwd)"
skip=0
fault=0
for option in "$@"; do
  case "$option" in
    --skip-pdf) skip=1 ;;
    --with-fault-test) fault=1 ;;
    *) echo "Unknown option: $option" >&2; exit 2 ;;
  esac
done
cd "$here"
if command -v shasum >/dev/null 2>&1; then
  shasum -a 256 -c SHA256SUMS
else
  sha256sum -c SHA256SUMS
fi
set -- --paper A
if [ "$fault" -eq 1 ]; then set -- "$@" --with-fault-test; fi
python3 "$base/verify.py" "$@"
if [ "$skip" -eq 0 ]; then python3 "$base/build_papers.py" --paper A; fi
