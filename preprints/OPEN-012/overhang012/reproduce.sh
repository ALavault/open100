#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -IB check.py
python3 -B tail.py
log=$(mktemp)
trap 'rm -f "$log"' EXIT
gp -f -q -s 256M verify.gp >"$log" 2>&1 || { cat "$log"; exit 1; }
cat "$log"
diff -u expected.txt "$log"
