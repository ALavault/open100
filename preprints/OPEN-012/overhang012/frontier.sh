#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-8}
python3 -IB thresholds.py
gp -f -q -s 256M boundary.gp > "$tmp/boundary" 2>&1
cat "$tmp/boundary"
diff -u <(printf '%s\n' 'PASS direct Turan a=5 d=1 p=268' 'PASS direct Turan a=4 d=4 p=964' 'PASS direct Turan a=3 d=14 p=805') "$tmp/boundary"
python3 -B tail47.py
gp -f -q -s 256M finite47.gp > "$tmp/finite" 2>&1
cat "$tmp/finite"
diff -u <(echo 'PASS a=4 d=3 r=120 direct=195 symbol=200') "$tmp/finite"
g++ -std=c++17 -O3 -fopenmp suggest.cpp -o "$tmp/suggest"
g++ -std=c++17 -O3 -fopenmp brackets.cpp -lgmpxx -lgmp -o "$tmp/check"
"$tmp/suggest" | "$tmp/check"
