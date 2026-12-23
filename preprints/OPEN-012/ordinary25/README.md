# Ordinary descents beyond two rows

Read further.pdf for the proof, definitions, counts and limitations. The computations use ordinary descents exclusively. This is a working supplement to OPEN-012. No claims of independent review or Lean formalization of the extensions.

Run bash reproduce.sh to verify the recorded exception lists, disconnected reductions, shape counts, cap identities on samples and discriminant certificates. Use bash reproduce.sh full to regenerate the complete connected sweep. Full mode takes several minutes. Requirements are Bash, Python 3 (standard library), PARI/GP, and in full mode Linux with g++ supporting 128-bit unsigned integers, OpenMP and GMP C++ libraries. Keep assertions enabled.

The connected log rows give size, raw count, symmetry orbits, unresolved after Graeffe, maximum successful transform count and seconds. EX lines give size, height, width, valuation, orbit size, outer and inner parts alternating, then reduced coefficients in ascending order. Output order within each size depends on OpenMP. All 251 unresolved cases are actual exceptions by Sturm and direct tableau word checks.

Files ordinary.cpp, ordinary24.cpp and ordinary25.cpp are specialized for sizes through 23, 24 and 25 respectively. They share shapes.h adapted from OPEN-012, graeffe.h and base.h. Do not increase limits without checking array sizes and arithmetic bounds. sturm.py uses the integer routines from OPEN-012. check.py handles the disconnected computation by classifying all possible remainder polynomials, with both orientations of the exceptional component. Only the existence and size of disconnected failures are asserted.

The last column of families.log counts failures tested up to M inclusive, with the discriminant checking the rest. The 0 in the upper-end column means an infinite interval. min.log gives the first failures restricted to diagrams D_r with width at least r+2, for r from 3 to 9, with tuples (p,q,b). Those numbers are not minima over all diagrams of those heights.
