# `open100` — Experimental Formal-to-Prose (`lean2tex`) Mathematical Preprints

This repository is the minimal public archive accompanying a six-preprint experimental batch on **robust formal-to-prose mathematical alignment (`lean2tex`)**, produced by Antoine Lavault (Université Savoie Mont Blanc, LISTIC; ORCID [`0009-0001-9266-786X`](https://orcid.org/0009-0001-9266-786X)).

> **Transparency & review notice.**
> These preprints were developed under the direction of the human author using AI-assisted proof exploration, exact computation, and Lean 4 formalization (`v4.36.0` + Mathlib `v4.36.0`, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only). **No human subject-matter specialist has refereed the prose proofs.** Each manuscript separates kernel-verified Lean 4 declarations from deterministic Python/C verifiers and prose arguments in an explicit verification map.
>
> **Repository scope & distribution layout (23 December 2026).** Unreviewed exploratory working notes previously committed during development have been moved to a private repository so that unfinished notes are not cited as published results. This public repository retains only the six archived preprints, their combined Lean 4 modules (`lean/Open100/`), kernel-extracted manifests (`lean/manifests/`), and deterministic verification scripts (`preprints/OPEN-XXX/`).
>
> Standalone per-paper Zenodo archives (`OPEN-XXX_source.zip` with scripts under `problems/OPEN-XXX/`, self-contained per-paper `OPEN-XXX_lean_manifests.zip`, and standalone Palomar packages `OPEN-059_palomar.zip`, `OPEN-064_palomar.zip`, `OPEN-076_palomar.zip`) are distributed on Zenodo under the concept DOIs below; the three standalone Palomar packages are also published in dedicated repositories (`palomar-open059-greedy-torus`, `palomar-open064-variance-counterexample`, `palomar-open076-optimal-projections`).

---

## Archived Preprints (Version 2)

| ID | Title | Zenodo Concept DOI | Lean 4 Modules (0 `sorry`, std axioms) | Deterministic Verifiers | Key Prior-Art & Related-Work Credits |
|---|---|---|---|---|---|
| **`OPEN-012`** | *Counterexamples to Real-Rootedness of Descent Polynomials of Skew Shapes* | [`hexagon:2612.05299`](https://hexagonmath.org/2612.05299v1) / v1 [`10.5281/zenodo.25475138`](https://doi.org/10.5281/zenodo.25475138) | `Open012`, `Open012Ext`, `Open012ULC`, `Open012Natural` (`JacobiFinal`, `GraeffeKurtz`), `Open012Extensions` (`CornerA1`, `DrULC`, `RibbonWSULC`, `Bridge3Row`) | `verify.py`, `verify_ext.py`, `sweep_connected_19.c`, `ordinary25/`, `overhang012/`, `natural89/`, `below89/`, `limit012/`, `closure012/`, `transfer012/`, `intrinsic012/` | **V. Podoliako** ([`10.5281/zenodo.25422333`](https://doi.org/10.5281/zenodo.25422333), 19 Dec 2026) has priority on the minimal 17-cell ordinary counterexample `(15,8)/(6)` (rotated `(15,9)/(7)`), $n \le 17$ connected minimality, and **Brändén's (2004)** $P_{m,n}$ ribbon link; **P. Alexandersson** ([arXiv:2612.34774v1](https://arxiv.org/abs/2612.34774v1), 21 Dec 2026) on the 89-cell natural counterexample `(51,44)/(6)`; **Chen–Yang–Zhang** (2018) on $a=1$ natural; **Alexandersson–Jal** (2024) + **Chan–Pak** (2024) on 2-row natural ULC; **Brändén–Ferroni–Jochemko** (2026) on ambient ULC closure. |
| **`OPEN-059`** | *Exact Quadratic Logarithmic Growth of Steinerberger's Greedy Torus Exponential Sum* | [`10.5281/zenodo.25440144`](https://doi.org/10.5281/zenodo.25440144) | `Open059` (end-to-end) | — (main results in Lean 4) | **Pausinger** (2021) for van der Corput structure; **K. B. Denktaş** ([arXiv:2612.03754](https://arxiv.org/abs/2612.03754), concept DOI [`10.5281/zenodo.24678609`](https://doi.org/10.5281/zenodo.24678609), v2 [`24749508`](https://doi.org/10.5281/zenodo.24749508), 2 Dec 2026) for $O(\log n)$ energy and bounded potential for $B_2$. |
| **`OPEN-064`** | *The Ball Fails to Minimize the Variance of Euclidean Distances in Dimensions Five and Higher* | [`10.5281/zenodo.25440140`](https://doi.org/10.5281/zenodo.25440140) | `Open064`, `Open064Bridge` (5D Lebesgue integral) | `verify.py` (needs SciPy) | **ChatGPT & R. Liu** ([`10.5281/zenodo.25130955`](https://doi.org/10.5281/zenodo.25130955), deposited 12 Dec 2026, pub. date 13 Dec 2026) have priority on the $d = 4 \leftrightarrow 5$ phase transition and global spherical-shell classification for all $d \ge 1$. Our work adds Lean 4 formalization (incl. 5D Lebesgue witness), $d=1$ quantile stability identity, $\ell \ge 2$ shape Hessian, and $d \to \infty$ asymptotics ($L^* = 3\tanh(L^*/2)$). |
| **`OPEN-065`** | *Exact Constants in Dimensions 2 to 9, Gaussian Comparison, and Second-Order Asymptotics for Bad Science Matrices* | [`10.5281/zenodo.25475140`](https://doi.org/10.5281/zenodo.25475140) | `Open065`, `Open065Dim8`, `Open065Ext` | `certificate.py`, `verify_dim8.py`, `verify_dim9.py` | **D. Huang** ([`10.5281/zenodo.24620950`](https://doi.org/10.5281/zenodo.24620950), 28 Nov 2026) has priority on $M_8 = 2$ (with `badscience8.lean`); **A. K. Malek** ([`hexagon:2612.02339v1`](https://hexagonmath.org/2612.02339v1), Dec 2026) on $4 \le n \le 8$; **Albors et al.** (2026), **Sinha** (2025), and **Omega Institute** ($n=5$). New here: $M_9 = (14+\sqrt{5})/8$, $M_{144} > D_{144}$, unconditional second-order bounds. |
| **`OPEN-075`** | *Exact Classification, Unitarily Invariant Norms, Multi-Matrix Breakdown, and Extremal Ratios for Matrix Product Rearrangements* | [`10.5281/zenodo.25475144`](https://doi.org/10.5281/zenodo.25475144) | `Open075`, `Open075Ext` | `verify.py`, `verify_ext.py` | 2-matrix admissibility reformulates **Drury** (2009); exterior-compound UIN passage uses standard multilinear theory; extensions cover $O(\log L/\sqrt{L})$ valid fraction, $1/\infty$ dichotomy at $n=3$, $m=3$ counterexamples, and exact $2 \times 2$ extremal ratios. |
| **`OPEN-076`** | *Tight Projection Complexity for Approximate Solutions of Linear Systems* | [`10.5281/zenodo.25440142`](https://doi.org/10.5281/zenodo.25440142) | `Open076` (existential & Frobenius bounds) | — (projection-count bounds in Lean 4) | **Steinerberger** (2023); **Dereziński & Dong** ([arXiv:2606.29593](https://arxiv.org/abs/2606.29593), June 2026) and **Schliserman & Koren** ([arXiv:2610.25469](https://arxiv.org/abs/2610.25469), Oct 2026) for optimal-order last-iterate randomized Kaczmarz without $\log(1/\varepsilon)$. New here: deterministic greedy bound (constant $1$), matching adversarial lower bound, Lean 4 formalization. |

---

## Reproducing the Checks

### Prerequisites
- **Python 3** (standard library only for `OPEN-012`, `OPEN-065`, `OPEN-075`; **SciPy** required for `OPEN-064/verify.py`).
- **GCC (or Clang) with OpenMP + GMP (`libgmp-dev`)** for `OPEN-012/sweep_connected_19.c`.
- **Lean 4 (`v4.36.0`) + Lake** (`elan`) for the Lean 4 formalizations.

### Deterministic Python & C/GMP Verifiers (from this repository root)
> When running from an extracted Zenodo `OPEN-XXX_source.zip`, replace `preprints/OPEN-XXX/` by `problems/OPEN-XXX/`.

```bash
# OPEN-012 (Python stdlib only, zero floats; C/GMP exhaustive connected sweep 1 <= n <= 19)
python3 -I preprints/OPEN-012/verify.py
python3 -I preprints/OPEN-012/verify_ext.py
gcc -O3 -Wall -Wextra -fopenmp preprints/OPEN-012/sweep_connected_19.c -lgmp -o /tmp/sweep_19
/tmp/sweep_19 19 --check

# OPEN-064 (requires SciPy)
python3 -I preprints/OPEN-064/verify.py

# OPEN-065 (Python stdlib only; verify_dim9.py is strictly zero-float)
python3 -I preprints/OPEN-065/certificate.py
python3 -I preprints/OPEN-065/verify_dim8.py
python3 -I preprints/OPEN-065/verify_dim9.py

# OPEN-075 (Python stdlib only; verify_ext.py is strictly zero-float)
python3 -I preprints/OPEN-075/verify.py
python3 -I preprints/OPEN-075/verify_ext.py
```

### Lean 4 Formalizations (`v4.36.0`)
```bash
# Full 11-module repository build (or inside any extracted Zenodo OPEN-XXX_lean_manifests.zip):
cd lean
lake exe cache get
lake build
```
Each `lean/manifests/*_manifest.json` records the exact kernel-extracted declaration list, axiom audit (`propext`, `Classical.choice`, `Quot.sound`), `any_sorry: false`, and `source_sha256` matching the corresponding file in `lean/Open100/`.
All six standalone Zenodo `*_lean_manifests.zip` archives have been tested by clean extraction and `lake build` (zero errors, zero `sorry`), and all three standalone Palomar packages (`OPEN-059`, `OPEN-064`, `OPEN-076`) pass `lake comparator --paranoid` inside its `bwrap` sandbox across all six independent kernels (`Lean` default, `leanchecker-paranoid`, `nanoda_bin` 0.4.17, `lean4lean`, `con-leche`, `con-ron`).
