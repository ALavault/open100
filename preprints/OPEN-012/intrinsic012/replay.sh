#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
for name in small large; do
 gp -q -s 512M "$name.gp" </dev/null > "$work/$name.log" 2>"$work/$name.err"
 if [ -s "$work/$name.err" ]; then cat "$work/$name.err"; exit 1; fi
 diff -u "$name.log" "$work/$name.log"
 tail -1 "$work/$name.log"
done
python3 -I audit.py
python3 -I endpoint.py | tail -1
python3 -I test.py | tail -1
