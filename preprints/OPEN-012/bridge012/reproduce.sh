#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
cp check.py word.py compare.py "$work/"
python3 -I "$work/check.py"
diff "$work/check.txt" check.txt
python3 -I "$work/compare.py"
for s in gaps arms; do
    gp -q "$s.gp" </dev/null > "$work/$s.log"
    diff "$work/$s.log" "$s.log"
done
python3 -I - <<'PY'
from pathlib import Path
for name,scale in [('arms',4),('gaps',2)]:
    assert Path(name+'.log').read_text().splitlines()==[str([r,scale*r]) for r in range(1,15)]
print('630 certificates passed')
PY
