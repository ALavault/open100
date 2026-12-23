#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B general.py
output=$(gp -f -q -s 64M general.gp 2>&1)
echo "$output"
test "$output" = "PASS 404 finite cases"
"${PYTHON_SYMPY:-/usr/bin/python3}" -B general_check.py
