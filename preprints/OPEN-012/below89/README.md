# Natural descent checks, December 2026

See below89.pdf for statements, method and scope. natural89.zip contains the separate two-row proof and its own instructions. This directory does not require the Lean project.

On Linux with Bash, g++ (C++17 with OpenMP and unsigned 128-bit integers), GMP with C++ support, PARI/GP and Python 3, run

    bash reproduce.sh quick
    OMP_NUM_THREADS=8 bash reproduce.sh

Run with assertions enabled. The quick mode checks the recorded counts, cross-checks and small sizes. Full mode recomputes all the sweeps in a fresh temporary directory. The programs use fixed bounds on arrays and arithmetic chosen for the parameters in this script. Do not raise the limits without reviewing them.

- all.cpp uses unsigned 64-bit modular arithmetic, all24.cpp unsigned 128-bit. The log columns are size, raw count, orbit count, unresolved count, maximum number of transforms and wall seconds. shapes.h uses the geometry routines of OPEN-012 sweep_connected_19.c. Natural descents require a different determinant.
- scan3.cpp prints size and total followed by bins for failure codes -2, -1 then iterations 0 through 7. The benchmark stride must be 1. The known failure at (51,44)/(6) is a negative control.
- scan4.cpp mode 0 checks all four-row shapes, mode 1 only the specified long adjacent pairs. Logs give size, total and unresolved. No EX line is expected.
- verify_counts.py and count4.py check the numbers of diagrams. samples.cpp, words3.py and testall.cpp provide cross-checks. The GMP comparison for larger sizes in testall.cpp is against a distinct determinant implementation with the same underlying formula.
- isolated.gp checks the case with one additional isolated cell by Sturm counts.
