#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
py=${PYTHON_SYMPY:-/usr/bin/python3}
"$py" -IB identity3.py
python3 -IB jacobi3.py
python3 -B cross3.py
output=$(gp -f -q -s 64M small3.gp 2>&1)
echo "$output"
test "$output" = "PASS 644 small polynomials"
