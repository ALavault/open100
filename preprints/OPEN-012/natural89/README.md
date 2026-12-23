# Natural descents on two rows

Start with spectrum.pdf. This is a working proof for review, not a publication or a Lean development. The example (51,44)/(6) and the two-row coefficient formula are in Per Alexandersson, arXiv:2612.34774v1. The certificate concerns the size spectrum and two infinite extensions.

## Reproduce the main checks

From this directory, with standard Python 3.10 or later, assertions enabled, no third-party packages required, run

    python3 -I verify_finite.py
    python3 -I verify_infinite.py

The first command verifies 31,395 cases by counting row words directly and evaluating signs at rational witnesses from points.txt. For the unique exception it also checks the Laguerre inequality violation at -36 and the order polynomial via a two by two determinant. The second command uses rational polynomial interpolation and checks the two uniform Laguerre bounds. Integer arithmetic and rational comparisons alone determine acceptance.

## Additional checks

    python3 -I word_dp.py
    gp -q -s 256000000 scan_exact.gp </dev/null
    gp -q direct.gp </dev/null

The first command counts the 89-cell example directly. The second uses PARI/GP Sturm counts from the binomial formula. Output has a single exception [89,44,45,6,42] and ends with 90 31395. The third directly expands the infinite certificates with a common weaker margin. Expect [1,104,1,1] and [2,104,1,1].

The supplied points.txt contains one line per shape, with p, q, a then a JSON array of integer numerators with denominator 10^12. To generate replacement candidates, run gp -q -s 256000000 witnesses.gp </dev/null >candidate.txt. This optional step uses approximate root finding and is outside the trusted check. verify_finite.py validates the actual points and needs no PARI installation.

The Lean module for ordinary descents is separate. Its conclusion does not assert real-rootedness.
