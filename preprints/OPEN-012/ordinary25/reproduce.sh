#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
echo "Temporary outputs $work"
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-8}
for spec in ordinary:1:23 ordinary24:24:24 ordinary25:25:25; do
    IFS=: read -r name low high <<<"$spec"
    if [[ ${1:-} == full ]]; then
        g++ -O3 -std=c++17 -fopenmp "$name.cpp" -lgmpxx -lgmp -o "$work/$name"
        "$work/$name" "$low" "$high" >"$work/$name.log"
        diff <(grep '^EX' "$work/$name.log" | LC_ALL=C sort) <(grep '^EX' "$name.log" | LC_ALL=C sort)
        diff <(grep -v '^EX' "$work/$name.log" | cut -d' ' -f1-5) <(grep -v '^EX' "$name.log" | cut -d' ' -f1-5)
    fi
    python3 -I check_words.py "$name.log" >"$work/words-$name.txt"
    tail -1 "$work/words-$name.txt"
done
python3 -I check.py ordinary.log ordinary24.log ordinary25.log | diff - complete.log
python3 -I check_cap.py | diff - cap.log
python3 -I cap_min.py | diff - min.log
gp -q -s 256000000 families.gp </dev/null | diff - families.log
echo 'Checks passed'
