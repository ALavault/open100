#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-6}
work=$(mktemp -d)
echo "New outputs in $work"
for t in scan3 scan4 all all24 samples testall; do
    g++ -O3 -std=c++17 -fopenmp "$t.cpp" -lgmpxx -lgmp -o "$work/$t"
done
cp verify_counts.py count4.py words3.py "$work/"
"$work/testall" | diff - cross.log
"$work/samples" >"$work/cases3.txt"
diff cases3.txt "$work/cases3.txt"
python3 -I "$work/words3.py" | diff - words3.log
gp -q isolated.gp </dev/null | diff - isolated.log
if [[ ${1:-} == quick ]]; then
    "$work/all" 1 11 >"$work/quick.log"
    diff <(head -11 exactall.log | cut -d' ' -f1-5) <(cut -d' ' -f1-5 "$work/quick.log")
    python3 -I verify_counts.py
    python3 -I count4.py
    echo "Quick checks passed"
    exit 0
fi
"$work/all" 1 23 >"$work/exactall.log"
"$work/all24" 24 24 >"$work/exact24.log"
"$work/scan3" 3 90 1 >"$work/exact3.log"
"$work/scan4" 4 40 0 >"$work/exact4.log"
"$work/scan4" 41 88 1 >"$work/target4.log"
for f in exactall.log exact24.log; do
    diff <(cut -d' ' -f1-5 "$f") <(cut -d' ' -f1-5 "$work/$f")
done
for f in exact3.log exact4.log target4.log; do diff "$f" "$work/$f"; done
cd "$work"
python3 -I verify_counts.py
python3 -I count4.py
echo "Full checks passed"
