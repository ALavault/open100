Working supplement to OPEN-012. Read limit.pdf. Independent review pending. Neither proof is Lean-certified.
Run python3 check.py for direct tableau checks (standard library).
Run gp -q gap.gp to expand and check the two low-index inequalities. Constant terms are 60 and 10368.
Run gp -q -s 512000000 exact.gp to regenerate exact.txt. Columns are equal row length, overlap, natural flag, degree after stripping initial zeros, nonreal count. This uses PARI/GP Sturm and exact polynomial gcd.
Run python3 density.py with SciPy to obtain illustrative quadratures for equal rows. Columns are overlap fraction, ordinary limiting fraction, natural limiting fraction. These approximations play no role in the proofs.
