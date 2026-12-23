"""Exact minimal certificate verifier and Lean 4 generator for OPEN-065 dimension 8 (M_8 = 2).

Proves unconditionally that for every subset S of {-1, 1}^8 of size m <= 47,
  ||sum_{x in S} x||_2^2 <= floor(L_8(m)^2),
where L_8(m) = 2(32 - m) + 2 sqrt(3) (m - 16).
Combined with the concavity bound sqrt(128 m) <= L_8(m) for m >= 48 and
Open100.Open065.M8_exact_cond, this yields M_8 = 2 unconditionally.
"""
if not __debug__:
    raise RuntimeError("verify_dim8.py must be run without -O so assertions are active")

import argparse
from itertools import accumulate
import math
from pathlib import Path


def isqrt_floor(n: int) -> int:
    assert n >= 0
    return math.isqrt(n)


def isqrt_ceil(n: int) -> int:
    assert n >= 0
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def floor_L8_sq(m: int) -> int:
    """Exact floor((2(32-m) + 2 sqrt(3)(m-16))^2) using integer arithmetic."""
    p = 2 * (32 - m)
    q = 2 * (m - 16)
    a = p * p + 3 * q * q
    b = 2 * p * q
    if b >= 0:
        r = isqrt_floor(3 * b * b)
        assert r * r <= 3 * b * b < (r + 1) * (r + 1)
        return a + r
    nb = -b
    r = isqrt_ceil(3 * nb * nb)
    assert (r - 1) * (r - 1) < 3 * nb * nb <= r * r
    return a - r


def verify_floor_L8_sq(m: int, val: int) -> None:
    p = 2 * (32 - m)
    q = 2 * (m - 16)
    a = p * p + 3 * q * q
    b = 2 * p * q
    # Check val <= a + b sqrt(3) < val + 1
    if b >= 0:
        assert val >= a
        r = val - a
        assert r * r <= 3 * b * b
        assert 3 * b * b < (r + 1) * (r + 1)
    else:
        nb = -b
        assert val <= a
        r = a - val
        assert 3 * nb * nb <= r * r
        assert (r - 1) * (r - 1) < 3 * nb * nb


def frontier(candidates):
    kept = []
    prefixes = []
    for vector in sorted(candidates, reverse=True):
        sums = tuple(accumulate(vector))
        if any(all(x <= y for x, y in zip(sums, other)) for other in prefixes):
            continue
        kept.append(vector)
        prefixes.append(sums)
    return kept


def norm_sq(v):
    return sum(x * x for x in v)


def dominates(w, v):
    pw = list(accumulate(w))
    pv = list(accumulate(v))
    return len(pw) == len(pv) and all(y <= x for x, y in zip(pw, pv))


def insert_desc(v, c):
    return tuple(sorted(list(v) + [c], reverse=True))


def add_vec(u, v):
    return tuple(x + y for x, y in zip(u, v))


def hamming_tail(d: int, c: int) -> int:
    return sum(math.comb(d, k) * max(0, d - 2 * k - c) for k in range(d + 1))


def hamming_opt_c_and_bound(d: int, m: int):
    best_c = d
    best_b = d * m
    for k in range(d + 1):
        c = d - 2 * k
        b = c * m + hamming_tail(d, c)
        if b < best_b:
            best_b = b
            best_c = c
    return best_c, best_b


def tri_ok(A: int, B: int, C: int, D: int) -> bool:
    s = A + B + C * C
    if s > D:
        return False
    rem = D - s
    return 4 * A * B <= rem * rem


def build_frontiers():
    """Build exact reduced frontiers f[d] for d = 0..7, m = 0..min(17, 2^(d-1))."""
    f = {0: [[()]]}  # f[0][0] = [()]; for m = 1 use complement m = 0
    for d in range(1, 8):
        half = 1 << (d - 1)
        lim = min(17, half)
        rows = []
        prev_half = 1 << (d - 2) if d >= 2 else 1
        prev_full = 1 << (d - 1)
        for m in range(lim + 1):
            cands = set()
            for a in range(max(0, m - prev_full), m // 2 + 1):
                b = m - a
                ma = min(a, prev_full - a)
                mb = min(b, prev_full - b)
                assert ma < len(f[d - 1]) and mb < len(f[d - 1]), (d, m, a, b, ma, mb)
                c = b - a
                for u in f[d - 1][ma]:
                    for v in f[d - 1][mb]:
                        cands.add(insert_desc(add_vec(u, v), c))
            rows.append(frontier(cands))
        f[d] = rows
    return f


def witness_indices(us, vs, target, c):
    ws = []
    for u in us:
        for v in vs:
            cand = insert_desc(add_vec(u, v), c)
            idx = None
            for i, w in enumerate(target):
                if dominates(w, cand):
                    idx = i
                    break
            assert idx is not None, (u, v, c, cand, target)
            ws.append(idx)
    return ws


def compute_and_verify():
    f = build_frontiers()

    # Verify frontiers valid and witness tables
    dom_witness = {}
    for d in range(1, 8):
        prev_full = 1 << (d - 1)
        lim = min(17, prev_full)
        for m in range(lim + 1):
            assert all(len(v) == d and list(v) == sorted(v, reverse=True) for v in f[d][m])
            for a in range(max(0, m - prev_full), m // 2 + 1):
                b = m - a
                ma = min(a, prev_full - a)
                mb = min(b, prev_full - b)
                ws = witness_indices(f[d - 1][ma], f[d - 1][mb], f[d][m], b - a)
                dom_witness[(d, m, a)] = (ma, mb, b - a, ws)

    # Exact maxSq5[0..16] and maxSq6[0..17] from f5, f6
    maxSq5 = [max(norm_sq(v) for v in row) for row in f[5]]
    assert len(maxSq5) == 17
    maxSq6 = [max(norm_sq(v) for v in row) for row in f[6]]
    assert len(maxSq6) == 18

    # Compute exact maxSq6[18..32] from f5 using complementation
    stage3_checks = {}
    for m in range(18, 33):
        best = 0
        for a in range(m // 2 + 1):
            b = m - a
            ma = min(a, 32 - a)
            mb = min(b, 32 - b)
            c = b - a
            for u in f[5][ma]:
                for v in f[5][mb]:
                    s = norm_sq(add_vec(u, v)) + c * c
                    if s > best:
                        best = s
        maxSq6.append(best)
        for a in range(m // 2 + 1):
            b = m - a
            ma = min(a, 32 - a)
            mb = min(b, 32 - b)
            c = b - a
            if tri_ok(maxSq5[ma], maxSq5[mb], c, best):
                stage3_checks[(m, a)] = ("tri", ma, mb, c, best)
            else:
                opt_c, hl = hamming_opt_c_and_bound(5, mb)
                if maxSq5[ma] + maxSq5[mb] + 2 * a * hl + c * c <= best:
                    stage3_checks[(m, a)] = ("l1", ma, mb, c, opt_c, hl, best)
                else:
                    for u in f[5][ma]:
                        for v in f[5][mb]:
                            assert norm_sq(add_vec(u, v)) + c * c <= best
                    stage3_checks[(m, a)] = ("pair", ma, mb, c, best)
    assert len(maxSq6) == 33
    assert maxSq6 == [
        0, 6, 20, 38, 64, 86, 116, 150, 192, 214, 244, 278, 320, 358, 404, 454,
        512, 518, 532, 550, 576, 598, 628, 662, 704, 726, 756, 790, 832, 870, 916, 966, 1024,
    ], maxSq6

    # Known exact maxSq7[0..23] from Open100.Open065
    maxSq7_0_23 = [
        0, 7, 24, 47, 80, 111, 152, 199,
        256, 295, 344, 399, 464, 527, 600, 679,
        768, 807, 856, 911, 976, 1039, 1112, 1191,
    ]
    # Check consistency with f[7][0..17]
    for m in range(18):
        assert max(norm_sq(v) for v in f[7][m]) == maxSq7_0_23[m]

    # Exact floor(L_8(m)^2) for m = 0..47
    B8 = [floor_L8_sq(m) for m in range(48)]
    for m, val in enumerate(B8):
        verify_floor_L8_sq(m, val)
    assert B8[16] == 1024 and B8[32] == 3072

    # Certified upper bounds B7[24..47] (slackened to keep Stage 2 tiny: only 8 pair checks!)
    B7_24_47 = [
        1312, 1395, 1480, 1567, 1656, 1748, 1843, 1943,
        2048, 2147, 2249, 2353, 2459, 2568, 2678, 2792,
        2907, 3025, 3145, 3267, 3392, 3519, 3648, 3779,
    ]
    B7 = maxSq7_0_23 + B7_24_47
    assert len(B7) == 48

    # Verify Stage 2: d=6 -> d=7 for b = 24..47
    stage2_checks = {}
    for b in range(24, 48):
        bound = B7[b]
        for a in range(b // 2 + 1):
            b2 = b - a
            ma = min(a, 64 - a)
            mb = min(b2, 64 - b2)
            c = b2 - a
            if tri_ok(maxSq6[ma], maxSq6[mb], c, bound):
                stage2_checks[(b, a)] = ("tri", ma, mb, c, bound)
            else:
                opt_c, hl = hamming_opt_c_and_bound(6, mb)
                if maxSq6[ma] + maxSq6[mb] + 2 * a * hl + c * c <= bound:
                    stage2_checks[(b, a)] = ("l1", ma, mb, c, opt_c, hl, bound)
                else:
                    assert ma <= 17 and mb <= 17, (b, a, ma, mb)
                    for u in f[6][ma]:
                        for v in f[6][mb]:
                            assert norm_sq(add_vec(u, v)) + c * c <= bound, (b, a, u, v)
                    stage2_checks[(b, a)] = ("pair", ma, mb, c, bound)

    # Verify Stage 1: d=7 -> d=8 for m = 0..47
    stage1_checks = {}
    for m in range(48):
        bound = B8[m]
        for a in range(m // 2 + 1):
            b = m - a
            c = b - a
            if tri_ok(B7[a], B7[b], c, bound):
                stage1_checks[(m, a)] = ("tri", a, b, c, bound)
            else:
                opt_c, hl = hamming_opt_c_and_bound(7, b)
                if B7[a] + B7[b] + 2 * a * hl + c * c <= bound:
                    stage1_checks[(m, a)] = ("l1", a, b, c, opt_c, hl, bound)
                else:
                    assert a <= 17 and b <= 17, (m, a, b)
                    for u in f[7][a]:
                        for v in f[7][b]:
                            assert norm_sq(add_vec(u, v)) + c * c <= bound, (m, a, u, v)
                    stage1_checks[(m, a)] = ("pair", a, b, c, bound)

    # Verify concavity cutoff m >= 48
    L48 = 64.0 * math.sqrt(3.0) - 32.0
    slope = 2.0 * math.sqrt(3.0) - 2.0
    assert L48 * L48 > 128.0 * 48.0
    assert 2.0 * L48 * slope > 128.0

    # Summary stats
    s1_pairs = sum(1 for v in stage1_checks.values() if v[0] == "pair")
    s2_pairs = sum(1 for v in stage2_checks.values() if v[0] == "pair")
    s3_pairs = sum(1 for v in stage3_checks.values() if v[0] == "pair")
    print(f"OK! frontiers f1..f7 sizes: {[sum(len(r) for r in f[d]) for d in range(1, 8)]}")
    print(f"Stage 1 (d=7->8, m=0..47): {s1_pairs} pair checks, {len(stage1_checks) - s1_pairs} tri/l1")
    print(f"Stage 2 (d=6->7, b=24..47): {s2_pairs} pair checks, {len(stage2_checks) - s2_pairs} tri/l1")
    print(f"Stage 3 (d=5->6, m=18..32): {s3_pairs} pair checks, {len(stage3_checks) - s3_pairs} tri/l1")
    print(f"B8[16]={B8[16]}, B8[32]={B8[32]}, L8(48)^2={L48*L48:.4f} > 6144")
    return f, dom_witness, maxSq5, maxSq6, B7, B8, stage1_checks, stage2_checks, stage3_checks


def fmt_vec(v):
    return "[" + ",".join(str(x) for x in v) + "]"


def fmt_frontier(rows):
    inner = [",\n  ".join("[" + ", ".join(fmt_vec(v) for v in row) + "]" for row in rows)]
    return "[\n  " + inner[0] + "\n]"


def emit_lean(path: Path, data):
    f, dom_witness, maxSq5, maxSq6, B7, B8, stage1_checks, stage2_checks, stage3_checks = data
    lines = []
    add = lines.append

    add("import Open100.Open065")
    add("")
    add("/-!")
    add("# OPEN-065 — Clôture inconditionnelle en dimension 8 (`M_8 = 2`)")
    add("")
    add("Preuve inconditionnelle de `M_8 = 2` (0 `sorry`, 0 `native_decide`, axiomes standard")
    add("uniquement), fermant l'unique écart restant de `Open100.Open065`.")
    add("")
    add("Architecture du certificat minimal (généré et vérifié par `problems/OPEN-065/verify_dim8.py`) :")
    add("1. Symétrie par complémentarité `absList (subsetSumInt Sᶜ) = absList (subsetSumInt S)` :")
    add("   réduit `d = 5` à `m ≤ 16` et `d = 6` à `m ≤ 32`.")
    add("2. Borne de Hamming `L¹` élémentaire : pour tout `c : ℤ`,")
    add("   `∑ j, |s_j| ≤ c |S| + ∑_k C(d, k) max(0, d - 2k - c)`.")
    add("3. Inégalité triangulaire entière et borne croisée `L¹` sur le découpage selon la")
    add("   dernière coordonnée.")
    add("4. Frontières de domination réduites `f0..f7` (≤ 172 vecteurs pour `f7[0..17]`),")
    add("   vérifiées dans le noyau Lean par `decide`.")
    add("5. Trois étages clairsemés :")
    add("   - `d = 5 → 6` (`m = 18..32`) : table exacte `maxSq6[0..32]` ;")
    add("   - `d = 6 → 7` (`b = 24..47`) : table certifiée `B7[24..47]` (complétant `maxSq7[0..23]`")
    add("     déjà prouvé dans `Open065.lean`), avec seulement 8 paires vectorielles ;")
    add("   - `d = 7 → 8` (`m = 0..47`) : borne `⌊L_8(m)²⌋`, avec seulement 22 paires vectorielles.")
    add("6. Concavité pour `m ≥ 48` : `√(128 m) ≤ L_8(m)`.")
    add("7. Application de `Open100.Open065.M8_exact_cond` → `M_8 = 2`.")
    add("-/")
    add("")
    add("namespace Open100.Open065")
    add("")
    add("open scoped BigOperators")
    add("")

    # Helper lemmas
    add("section Dim8Helpers")
    add("")
    add("/-- Somme des coordonnées des vecteurs de `Sᶜ` : opposée à celle de `S`. -/")
    add("private lemma subsetSumInt_univ (d : ℕ) (j : Fin d) :")
    add("    subsetSumInt (Finset.univ : Finset (SignVec d)) j = 0 := by")
    add("  unfold subsetSumInt")
    add("  let flip : SignVec d → SignVec d := fun x k => if k = j then !(x k) else x k")
    add("  have hinv : Function.Involutive flip := by")
    add("    intro x; ext k; dsimp only [flip]; split_ifs <;> simp")
    add("  have hsum : ∑ x : SignVec d, signInt (x j) = ∑ x : SignVec d, signInt ((flip x) j) :=")
    add("    (Equiv.sum_comp hinv.toPerm _).symm")
    add("  have hneg : ∀ x : SignVec d, signInt ((flip x) j) = -signInt (x j) := by")
    add("    intro x; dsimp only [flip]; cases x j <;> simp [signInt]")
    add("  simp_rw [hneg, Finset.sum_neg_distrib] at hsum")
    add("  omega")
    add("")
    add("private lemma subsetSumInt_compl {d : ℕ} (S : Finset (SignVec d)) (j : Fin d) :")
    add("    subsetSumInt Sᶜ j = -subsetSumInt S j := by")
    add("  have hadd : subsetSumInt S j + subsetSumInt Sᶜ j = subsetSumInt Finset.univ j := by")
    add("    unfold subsetSumInt")
    add("    exact Finset.sum_add_sum_compl S (fun x => signInt (x j))")
    add("  rw [subsetSumInt_univ] at hadd")
    add("  omega")
    add("")
    add("private lemma absList_compl {d : ℕ} (S : Finset (SignVec d)) :")
    add("    absList (subsetSumInt Sᶜ) = absList (subsetSumInt S) := by")
    add("  unfold absList")
    add("  simp [subsetSumInt_compl]")
    add("")
    add("private lemma card_compl_signVec {d : ℕ} (S : Finset (SignVec d)) :")
    add("    Sᶜ.card = 2 ^ d - S.card := by")
    add("  have h := Finset.card_compl S")
    add("  simpa [SignVec] using h")
    add("")
    add("private lemma subsetSumInt_natAbs_le_card {d : ℕ} (S : Finset (SignVec d)) (j : Fin d) :")
    add("    (subsetSumInt S j).natAbs ≤ S.card := by")
    add("  unfold subsetSumInt")
    add("  have h := Int.natAbs_sum_le S (fun x => signInt (x j))")
    add("  refine h.trans ?_")
    add("  have hone : ∀ x : SignVec d, (signInt (x j)).natAbs = 1 := by")
    add("    intro x; cases x j <;> simp [signInt]")
    add("  simp [hone]")
    add("")
    add("/-- Queue binomiale utilisée dans la borne de Hamming `L¹`. -/")
    add("def hammingTail (d : ℕ) (c : ℤ) : ℕ :=")
    add("  ∑ k ∈ Finset.range (d + 1), Nat.choose d k * Int.toNat ((d : ℤ) - 2 * k - c)")
    add("")
    add("private lemma sum_signInt_eq_sub_two_false {d : ℕ} (y : SignVec d) :")
    add("    ∑ j : Fin d, signInt (y j) = (d : ℤ) - 2 * ((Finset.univ.filter (fun j => y j = false)).card : ℤ) := by")
    add("  have hterm : ∀ j : Fin d, signInt (y j) = 1 - 2 * (if y j = false then (1 : ℤ) else 0) := by")
    add("    intro j; cases y j <;> simp [signInt]")
    add("  simp_rw [hterm]")
    add("  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]")
    add("  simp [Finset.sum_boole]")
    add("")
    add("private lemma card_signVec_false_eq_choose (d k : ℕ) :")
    add("    (Finset.univ.filter (fun y : SignVec d => (Finset.univ.filter (fun j => y j = false)).card = k)).card =")
    add("      Nat.choose d k := by")
    add("  let f : SignVec d → Finset (Fin d) := fun y => Finset.univ.filter (fun j => y j = false)")
    add("  let g : Finset (Fin d) → SignVec d := fun A j => !decide (j ∈ A)")
    add("  have hbij : (Finset.univ.filter (fun y : SignVec d => (f y).card = k)).card =")
    add("      (Finset.powersetCard k (Finset.univ : Finset (Fin d))).card := by")
    add("    refine Finset.card_bij (fun y _ => f y) ?_ ?_ ?_")
    add("    · intro y hy")
    add("      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy")
    add("      simp [Finset.mem_powersetCard, hy]")
    add("    · intro y₁ _ y₂ _ h")
    add("      ext j")
    add("      have hj := Finset.ext_iff.mp h j")
    add("      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hj")
    add("      cases h1 : y₁ j <;> cases h2 : y₂ j <;> simp_all")
    add("    · intro A hA")
    add("      refine ⟨g A, ?_, ?_⟩")
    add("      · simp only [Finset.mem_powersetCard] at hA")
    add("        have hfg : f (g A) = A := by ext j; simp [f, g]")
    add("        simp [hfg, hA.2]")
    add("      · ext j; simp [f, g]")
    add("  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]")
    add("")
    add("private lemma sum_hamming_pos_part (d : ℕ) (σ : SignVec d) (c : ℤ) :")
    add("    ∑ x : SignVec d, Int.toNat ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) =")
    add("      hammingTail d c := by")
    add("  let e : SignVec d ≃ SignVec d :=")
    add("    { toFun := fun x j => (x j == σ j)")
    add("      invFun := fun y j => (y j == σ j)")
    add("      left_inv := fun x => by ext j; cases hx : x j <;> cases hσ : σ j <;> simp [hx, hσ]")
    add("      right_inv := fun y => by ext j; cases hy : y j <;> cases hσ : σ j <;> simp [hy, hσ] }")
    add("  have hmul : ∀ (a b : Bool), signInt a * signInt b = signInt (a == b) := by")
    add("    intro a b; cases a <;> cases b <;> simp [signInt]")
    add("  have hreidx : ∑ x : SignVec d, Int.toNat ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) =")
    add("      ∑ y : SignVec d, Int.toNat ((∑ j : Fin d, signInt (y j)) - c) := by")
    add("    refine Fintype.sum_equiv e _ _ fun x => ?_")
    add("    simp [e, hmul]")
    add("  rw [hreidx]")
    add("  unfold hammingTail")
    add("  have hmaps : ∀ y ∈ (Finset.univ : Finset (SignVec d)),")
    add("      (Finset.univ.filter (fun j => y j = false)).card ∈ Finset.range (d + 1) := by")
    add("    intro y _")
    add("    simp only [Finset.mem_range]")
    add("    have hle : (Finset.univ.filter (fun j => y j = false)).card ≤ d := by")
    add("      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun j => y j = false)")
    add("    omega")
    add("  rw [← Finset.sum_fiberwise_of_maps_to hmaps]")
    add("  refine Finset.sum_congr rfl fun k _ => ?_")
    add("  have hconst : ∀ y ∈ Finset.univ.filter (fun y : SignVec d => (Finset.univ.filter (fun j => y j = false)).card = k),")
    add("      Int.toNat ((∑ j : Fin d, signInt (y j)) - c) = Int.toNat ((d : ℤ) - 2 * k - c) := by")
    add("    intro y hy")
    add("    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy")
    add("    rw [sum_signInt_eq_sub_two_false, hy]")
    add("  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_signVec_false_eq_choose]")
    add("")
    add("/-- Borne élémentaire de Hamming `L¹` pour toute partie `S ⊆ {±1}^d` et tout seuil `c : ℤ`. -/")
    add("theorem subsetSumInt_l1_le_hammingTail {d : ℕ} (S : Finset (SignVec d)) (c : ℤ) :")
    add("    ∑ j : Fin d, (subsetSumInt S j).natAbs ≤")
    add("      Int.toNat (c * (S.card : ℤ) + (hammingTail d c : ℤ)) := by")
    add("  let σ : SignVec d := fun j => decide (0 ≤ subsetSumInt S j)")
    add("  have habs : ∀ j : Fin d, ((subsetSumInt S j).natAbs : ℤ) = subsetSumInt S j * signInt (σ j) := by")
    add("    intro j; dsimp only [σ]; by_cases h : 0 ≤ subsetSumInt S j")
    add("    · simp [h, signInt]")
    add("    · simp [h, signInt]; omega")
    add("  have hsum_z : ((∑ j : Fin d, (subsetSumInt S j).natAbs : ℕ) : ℤ) ≤")
    add("      c * (S.card : ℤ) + (hammingTail d c : ℤ) := by")
    add("    calc ((∑ j : Fin d, (subsetSumInt S j).natAbs : ℕ) : ℤ)")
    add("        = ∑ j : Fin d, ((subsetSumInt S j).natAbs : ℤ) := by push_cast; rfl")
    add("      _ = ∑ j : Fin d, subsetSumInt S j * signInt (σ j) := by simp_rw [habs]")
    add("      _ = ∑ x ∈ S, ∑ j : Fin d, signInt (x j) * signInt (σ j) := by")
    add("          simp_rw [subsetSumInt, Finset.sum_mul]; exact Finset.sum_comm")
    add("      _ = c * (S.card : ℤ) + ∑ x ∈ S, ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) := by")
    add("          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring")
    add("      _ ≤ c * (S.card : ℤ) + ∑ x ∈ S, (Int.toNat ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) : ℤ) := by")
    add("          have hle : ∑ x ∈ S, ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) ≤")
    add("              ∑ x ∈ S, (Int.toNat ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) : ℤ) :=")
    add("            Finset.sum_le_sum fun x _ => Int.self_le_toNat _")
    add("          linarith")
    add("      _ ≤ c * (S.card : ℤ) + ∑ x : SignVec d, (Int.toNat ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) : ℤ) := by")
    add("          have hle : ∑ x ∈ S, (Int.toNat ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) : ℤ) ≤")
    add("              ∑ x : SignVec d, (Int.toNat ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) : ℤ) :=")
    add("            Finset.sum_le_univ_sum_of_nonneg fun x => Int.natCast_nonneg _")
    add("          linarith")
    add("      _ = c * (S.card : ℤ) + (hammingTail d c : ℤ) := by")
    add("          rw [← Nat.cast_sum, sum_hamming_pos_part]")
    add("  have hnn : 0 ≤ c * (S.card : ℤ) + (hammingTail d c : ℤ) := le_trans (by positivity) hsum_z")
    add("  exact (Nat.cast_le (α := ℤ)).mp (hsum_z.trans_eq (Int.toNat_of_nonneg hnn).symm)")
    add("")
    add("private lemma subsetSumInt_l1_le_hammingTail_min {d : ℕ} (S : Finset (SignVec d)) (c : ℤ) :")
    add("    ∑ j : Fin d, (subsetSumInt S j).natAbs ≤")
    add("      Int.toNat (c * ((min S.card (2 ^ d - S.card) : ℕ) : ℤ) + (hammingTail d c : ℤ)) := by")
    add("  have hle : S.card ≤ 2 ^ d := by")
    add("    calc S.card ≤ Fintype.card (SignVec d) := Finset.card_le_univ S")
    add("      _ = 2 ^ d := by simp [SignVec]")
    add("  by_cases h : S.card ≤ 2 ^ d - S.card")
    add("  · rw [min_eq_left h]; exact subsetSumInt_l1_le_hammingTail S c")
    add("  · rw [min_eq_right (by omega), ← card_compl_signVec S]")
    add("    have heq : ∑ j : Fin d, (subsetSumInt S j).natAbs = ∑ j : Fin d, (subsetSumInt Sᶜ j).natAbs := by")
    add("      refine Finset.sum_congr rfl fun j _ => by rw [subsetSumInt_compl, Int.natAbs_neg]")
    add("    rw [heq]; exact subsetSumInt_l1_le_hammingTail Sᶜ c")
    add("")
    add("/-- Borne croisée `L¹` sur le découpage d'une somme en deux faces. -/")
    add("private lemma split_normSq_le_l1 {d : ℕ} (S₀ S₁ : Finset (SignVec d))")
    add("    (A B C L D : ℕ) (c : ℤ)")
    add("    (hA : listNormSq (absList (subsetSumInt S₀)) ≤ A)")
    add("    (hB : listNormSq (absList (subsetSumInt S₁)) ≤ B)")
    add("    (hL : Int.toNat (c * ((min S₁.card (2 ^ d - S₁.card) : ℕ) : ℤ) + (hammingTail d c : ℤ)) ≤ L)")
    add("    (hD : A + B + 2 * S₀.card * L + C * C ≤ D) :")
    add("    listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + C * C ≤ D := by")
    add("  have hl1 : ∑ j : Fin d, (subsetSumInt S₁ j).natAbs ≤ L :=")
    add("    (subsetSumInt_l1_le_hammingTail_min S₁ c).trans hL")
    add("  have hdot : ∑ j : Fin d, subsetSumInt S₀ j * subsetSumInt S₁ j ≤ (S₀.card * L : ℤ) := by")
    add("    calc ∑ j : Fin d, subsetSumInt S₀ j * subsetSumInt S₁ j")
    add("        ≤ ∑ j : Fin d, ((subsetSumInt S₀ j).natAbs * (subsetSumInt S₁ j).natAbs : ℤ) := by")
    add("          refine Finset.sum_le_sum fun j _ => ?_")
    add("          have h1 := Int.le_natAbs (a := subsetSumInt S₀ j * subsetSumInt S₁ j)")
    add("          rwa [Int.natAbs_mul, Nat.cast_mul] at h1")
    add("      _ ≤ ∑ j : Fin d, ((S₀.card : ℤ) * ((subsetSumInt S₁ j).natAbs : ℤ)) := by")
    add("          refine Finset.sum_le_sum fun j _ => ?_")
    add("          have hj := subsetSumInt_natAbs_le_card S₀ j")
    add("          have : ((subsetSumInt S₀ j).natAbs : ℤ) ≤ (S₀.card : ℤ) := by exact_mod_cast hj")
    add("          exact mul_le_mul_of_nonneg_right this (Int.natCast_nonneg _)")
    add("      _ = (S₀.card : ℤ) * ∑ j : Fin d, ((subsetSumInt S₁ j).natAbs : ℤ) := by")
    add("          rw [← Finset.mul_sum]")
    add("      _ ≤ (S₀.card : ℤ) * (L : ℤ) := by")
    add("          rw [← Nat.cast_sum]")
    add("          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl1) (Int.natCast_nonneg _)")
    add("      _ = (S₀.card * L : ℤ) := by rfl")
    add("  have hsum_eq : (listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) : ℤ) =")
    add("      (listNormSq (absList (subsetSumInt S₀)) : ℤ) + (listNormSq (absList (subsetSumInt S₁)) : ℤ) +")
    add("        2 * ∑ j : Fin d, subsetSumInt S₀ j * subsetSumInt S₁ j := by")
    add("    have hz : ∀ s : Fin d → ℤ, (listNormSq (absList s) : ℤ) = ∑ j : Fin d, s j ^ 2 := by")
    add("      intro s")
    add("      have hr : (listNormSq (absList s) : ℝ) = ∑ j : Fin d, (s j : ℝ) ^ 2 := absList_normSq s")
    add("      exact_mod_cast hr")
    add("    rw [hz, hz, hz]")
    add("    simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]")
    add("    ring")
    add("  have hAz : (listNormSq (absList (subsetSumInt S₀)) : ℤ) ≤ A := by exact_mod_cast hA")
    add("  have hBz : (listNormSq (absList (subsetSumInt S₁)) : ℤ) ≤ B := by exact_mod_cast hB")
    add("  have hDz : (A : ℤ) + B + 2 * S₀.card * L + C * C ≤ D := by exact_mod_cast hD")
    add("  have hfin : (listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + C * C : ℤ) ≤ D := by")
    add("    linarith")
    add("  exact_mod_cast hfin")
    add("")
    add("/-- Inégalité triangulaire entière pure (zéro racine carrée). -/")
    add("private lemma split_normSq_le_tri {d : ℕ} (S₀ S₁ : Finset (SignVec d))")
    add("    (A B C D : ℕ)")
    add("    (hA : listNormSq (absList (subsetSumInt S₀)) ≤ A)")
    add("    (hB : listNormSq (absList (subsetSumInt S₁)) ≤ B)")
    add("    (hsum : A + B + C * C ≤ D)")
    add("    (hdisc : 4 * A * B ≤ (D - (A + B + C * C)) * (D - (A + B + C * C))) :")
    add("    listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + C * C ≤ D := by")
    add("  have hz : ∀ s : Fin d → ℤ, (listNormSq (absList s) : ℤ) = ∑ j : Fin d, s j ^ 2 := by")
    add("    intro s")
    add("    have hr : (listNormSq (absList s) : ℝ) = ∑ j : Fin d, (s j : ℝ) ^ 2 := absList_normSq s")
    add("    exact_mod_cast hr")
    add("  set x : ℤ := ∑ j : Fin d, subsetSumInt S₀ j * subsetSumInt S₁ j")
    add("  set a : ℤ := ∑ j : Fin d, subsetSumInt S₀ j ^ 2")
    add("  set b : ℤ := ∑ j : Fin d, subsetSumInt S₁ j ^ 2")
    add("  have hcs : x ^ 2 ≤ a * b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (subsetSumInt S₀) (subsetSumInt S₁)")
    add("  have ha_nn : 0 ≤ a := Finset.sum_nonneg fun j _ => sq_nonneg _")
    add("  have hb_nn : 0 ≤ b := Finset.sum_nonneg fun j _ => sq_nonneg _")
    add("  have ha_le : a ≤ A := by")
    add("    have h1 := hz (subsetSumInt S₀)")
    add("    have h2 : (listNormSq (absList (subsetSumInt S₀)) : ℤ) ≤ A := by exact_mod_cast hA")
    add("    change (listNormSq (absList (subsetSumInt S₀)) : ℤ) = a at h1; omega")
    add("  have hb_le : b ≤ B := by")
    add("    have h1 := hz (subsetSumInt S₁)")
    add("    have h2 : (listNormSq (absList (subsetSumInt S₁)) : ℤ) ≤ B := by exact_mod_cast hB")
    add("    change (listNormSq (absList (subsetSumInt S₁)) : ℤ) = b at h1; omega")
    add("  have hab : a * b ≤ (A : ℤ) * B := mul_le_mul ha_le hb_le hb_nn (Int.natCast_nonneg _)")
    add("  have hrem_nn : 0 ≤ (D : ℤ) - (A + B + C * C) := by")
    add("    have : (A : ℤ) + B + C * C ≤ D := by exact_mod_cast hsum")
    add("    linarith")
    add("  have hdisc_z : 4 * (A : ℤ) * B ≤ ((D : ℤ) - (A + B + C * C)) ^ 2 := by")
    add("    have h1 : ((4 * A * B : ℕ) : ℤ) ≤ (((D - (A + B + C * C)) * (D - (A + B + C * C)) : ℕ) : ℤ) :=")
    add("      by exact_mod_cast hdisc")
    add("    have h2 : ((D - (A + B + C * C) : ℕ) : ℤ) = (D : ℤ) - (A + B + C * C) := by omega")
    add("    push_cast at h1; rw [h2] at h1; linarith")
    add("  have h2x : 2 * x ≤ (D : ℤ) - (A + B + C * C) := by nlinarith")
    add("  have hsum_eq : (listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) : ℤ) = a + b + 2 * x := by")
    add("    rw [hz]")
    add("    simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc, a, b, x]")
    add("    ring")
    add("  have hfin : (listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + C * C : ℤ) ≤ D := by linarith")
    add("  exact_mod_cast hfin")
    add("")
    add("/-- Vérification booléenne de l'inégalité triangulaire entière. -/")
    add("def triOkBool (A B C D : ℕ) : Bool :=")
    add("  decide (A + B + C * C ≤ D) && decide (4 * A * B ≤ (D - (A + B + C * C)) * (D - (A + B + C * C)))")
    add("")
    add("private lemma triOkBool_sound {A B C D : ℕ} (h : triOkBool A B C D = true) :")
    add("    A + B + C * C ≤ D ∧ 4 * A * B ≤ (D - (A + B + C * C)) * (D - (A + B + C * C)) := by")
    add("  simpa [triOkBool, Bool.and_eq_true] using h")
    add("")
    add("/-- Étape d'induction générique avec réduction par complémentarité. -/")
    add("private lemma cube_dom_step_compl {d lim prevLim : ℕ}")
    add("    {prev curr : List (List (List ℕ))}")
    add("    (hprev_valid : checkFrontierValid d prev = true)")
    add("    (hstep : ∀ m a, m ≤ lim → a ≤ m / 2 → m ≤ a + 2 ^ d →")
    add("      ∀ u ∈ prev.getD (min a (2 ^ d - a)) [],")
    add("      ∀ v ∈ prev.getD (min (m - a) (2 ^ d - (m - a))) [],")
    add("        ∃ w ∈ curr.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)))")
    add("    (hih : ∀ S : Finset (SignVec d), S.card ≤ prevLim →")
    add("      ∃ u ∈ prev.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))))")
    add("    (hcov : ∀ k : ℕ, k ≤ 2 ^ d → min k (2 ^ d - k) ≤ prevLim)")
    add("    (S : Finset (SignVec (d + 1))) (hS : S.card ≤ lim) :")
    add("    ∃ w ∈ curr.getD S.card [], Dominates w (sortDesc (absList (subsetSumInt S))) := by")
    add("  have hdom_min : ∀ T : Finset (SignVec d),")
    add("      ∃ u ∈ prev.getD (min T.card (2 ^ d - T.card)) [],")
    add("        Dominates u (sortDesc (absList (subsetSumInt T))) := by")
    add("    intro T")
    add("    have hTle : T.card ≤ 2 ^ d := by")
    add("      calc T.card ≤ Fintype.card (SignVec d) := Finset.card_le_univ T")
    add("        _ = 2 ^ d := by simp [SignVec]")
    add("    by_cases hle : T.card ≤ 2 ^ d - T.card")
    add("    · have hmin : min T.card (2 ^ d - T.card) = T.card := min_eq_left hle")
    add("      rw [hmin]")
    add("      exact hih T (by simpa [hmin] using hcov T.card hTle)")
    add("    · have hmin : min T.card (2 ^ d - T.card) = 2 ^ d - T.card := min_eq_right (by omega)")
    add("      rw [hmin, ← card_compl_signVec T]")
    add("      have hc_le : Tᶜ.card ≤ prevLim := by")
    add("        rw [card_compl_signVec]; simpa [hmin] using hcov T.card hTle")
    add("      rcases hih Tᶜ hc_le with ⟨u, hu, hdom⟩")
    add("      rw [absList_compl] at hdom")
    add("      exact ⟨u, hu, hdom⟩")
    add("  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩")
    add("  have hS1_bound : S₁.card ≤ 2 ^ d := by")
    add("    calc S₁.card ≤ Fintype.card (SignVec d) := Finset.card_le_univ S₁")
    add("      _ = 2 ^ d := by simp [SignVec]")
    add("  have h1_eq : S₁.card = S.card - S₀.card := by omega")
    add("  rcases hdom_min S₀ with ⟨u, hu, hdom0⟩")
    add("  rcases hdom_min S₁ with ⟨v, hv, hdom1⟩")
    add("  have hu_v := checkFrontierValid_sound hprev_valid _ u hu")
    add("  have hv_v := checkFrontierValid_sound hprev_valid _ v hv")
    add("  have hv' : v ∈ prev.getD (min (S.card - S₀.card) (2 ^ d - (S.card - S₀.card))) [] := by")
    add("    rwa [← h1_eq]")
    add("  rcases hstep S.card S₀.card hS (by omega) (by omega) u hu v hv' with ⟨w, hw, hw_dom⟩")
    add("  have hadd_dom : Dominates (addVec u v) (sortDesc (absList (subsetSumInt S₀ + subsetSumInt S₁))) :=")
    add("    dominates_addVec_of_sum hu_v.1 hv_v.1 hdom0 hdom1")
    add("  have hins_dom : Dominates (insertDesc (addVec u v) (S.card - 2 * S₀.card))")
    add("      (insertDesc (sortDesc (absList (subsetSumInt S₀ + subsetSumInt S₁))) (S.card - 2 * S₀.card)) :=")
    add("    dominates_insertDesc (addVec_pairwise hu_v.2 hv_v.2) (sortDesc_pairwise _) hadd_dom _")
    add("  have hsnoc : sortDesc (absList (subsetSumInt S)) =")
    add("      insertDesc (sortDesc (absList (subsetSumInt S₀ + subsetSumInt S₁))) (S.card - 2 * S₀.card) := by")
    add("    rw [← hlast]")
    add("    exact absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord")
    add("  refine ⟨w, hw, ?_⟩")
    add("  rw [hsnoc]")
    add("  exact dominates_trans hw_dom hins_dom")
    add("")
    add("end Dim8Helpers")
    add("")

    # Frontiers section
    add("section Dim8Frontiers")
    add("")
    for d in range(8):
        add(f"private def f8_{d} : List (List (List ℕ)) :=")
        add(fmt_frontier(f[d]))
        add(f"private theorem f8_{d}_valid : checkFrontierValid {d} f8_{d} = true := by decide")
        add("")

    # Domination step certificates for d = 1..7
    for d in range(1, 8):
        prev_full = 1 << (d - 1)
        lim = min(17, prev_full)
        prev_lim = min(17, 1 << (d - 2)) if d >= 2 else 0
        for m in range(lim + 1):
            a_vals = [a for a in range(max(0, m - prev_full), m // 2 + 1)]
            checks = []
            for a in a_vals:
                ma, mb, c, ws = dom_witness[(d, m, a)]
                ws_str = "[" + ",".join(str(x) for x in ws) + "]"
                checks.append(
                    f"checkPairList (f8_{d-1}.getD {ma} []) (f8_{d-1}.getD {mb} []) (f8_{d}.getD {m} []) {c} {ws_str}"
                )
            add(f"private def chkDom8_{d}_{m} : Bool :=")
            add("  " + " && ".join(checks))
            add(f"private theorem thmDom8_{d}_{m} : chkDom8_{d}_{m} = true := by decide")
        add("")
        add(f"private theorem stepDom8_{d} (m a : ℕ) (hm : m ≤ {lim}) (ha : a ≤ m / 2) (hlo : m ≤ a + {prev_full})")
        add(f"    (u : List ℕ) (hu : u ∈ f8_{d-1}.getD (min a ({prev_full} - a)) [])")
        add(f"    (v : List ℕ) (hv : v ∈ f8_{d-1}.getD (min (m - a) ({prev_full} - (m - a))) []) :")
        add(f"    ∃ w ∈ f8_{d}.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)) := by")
        add("  interval_cases m")
        for m in range(lim + 1):
            a_vals = [a for a in range(max(0, m - prev_full), m // 2 + 1)]
            add(f"  · have h := thmDom8_{d}_{m}")
            if len(a_vals) == 1:
                add(f"    simp only [chkDom8_{d}_{m}] at h")
            else:
                add(f"    simp only [chkDom8_{d}_{m}, Bool.and_eq_true] at h")
            add(f"    have hmin : {a_vals[0]} ≤ a := by omega")
            add(f"    have hmax : a ≤ {a_vals[-1]} := by omega")
            add("    interval_cases a")
            for idx, a in enumerate(a_vals):
                proj = "h"
                if len(a_vals) > 1:
                    if idx == len(a_vals) - 1:
                        proj = "h.2"
                    else:
                        proj = "h" + ".1" * (len(a_vals) - 1 - idx) + (".2" if idx > 0 else "")
                add(f"    · simpa using checkPairList_sound {proj} u (by simpa using hu) v (by simpa using hv)")
        add("")

    # dim_dom theorems
    add("private theorem dim8_dom_0 (S : Finset (SignVec 0)) (_ : S.card ≤ 0) :")
    add("    ∃ u ∈ f8_0.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) := by")
    add("  have hc : S.card = 0 := by omega")
    add("  rw [hc]")
    add("  refine ⟨[], by decide, ?_⟩")
    add("  simp [Dominates, prefixSums, prefixSumsAux, sortDesc, absList]")
    add("")
    for d in range(1, 7):
        prev_full = 1 << (d - 1)
        lim = min(17, prev_full)
        prev_lim = min(17, 1 << (d - 2)) if d >= 2 else 0
        add(f"private theorem dim8_dom_{d} (S : Finset (SignVec {d})) (hS : S.card ≤ {lim}) :")
        add(f"    ∃ u ∈ f8_{d}.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) :=")
        add(f"  cube_dom_step_compl (d := {d-1}) (lim := {lim}) (prevLim := {prev_lim})")
        add(f"    f8_{d-1}_valid (fun m a hm ha hlo => stepDom8_{d} m a hm ha hlo)")
        add(f"    dim8_dom_{d-1} (fun k hk => by omega) S hS")
        add("")
    add("private theorem dim8_dom_7 (S : Finset (SignVec 7)) (hS : S.card ≤ 17) :")
    add("    ∃ u ∈ f8_7.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) := by")
    add("  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩")
    add("  have h0_le : S₀.card ≤ 17 := by omega")
    add("  have h1_le : S₁.card ≤ 17 := by omega")
    add("  have h1_eq : S₁.card = S.card - S₀.card := by omega")
    add("  rcases dim8_dom_6 S₀ h0_le with ⟨u, hu, hdom0⟩")
    add("  rcases dim8_dom_6 S₁ h1_le with ⟨v, hv, hdom1⟩")
    add("  have hu_v := checkFrontierValid_sound f8_6_valid S₀.card u hu")
    add("  have hv_v := checkFrontierValid_sound f8_6_valid S₁.card v hv")
    add("  have h0_min : min S₀.card (64 - S₀.card) = S₀.card := min_eq_left (by omega)")
    add("  have h1_min : min (S.card - S₀.card) (64 - (S.card - S₀.card)) = S₁.card := by omega")
    add("  have hu' : u ∈ f8_6.getD (min S₀.card (64 - S₀.card)) [] := by rwa [h0_min]")
    add("  have hv' : v ∈ f8_6.getD (min (S.card - S₀.card) (64 - (S.card - S₀.card))) [] := by rwa [h1_min]")
    add("  rcases stepDom8_7 S.card S₀.card hS (by omega) (by omega) u hu' v hv' with ⟨w, hw, hw_dom⟩")
    add("  have hadd_dom : Dominates (addVec u v) (sortDesc (absList (subsetSumInt S₀ + subsetSumInt S₁))) :=")
    add("    dominates_addVec_of_sum hu_v.1 hv_v.1 hdom0 hdom1")
    add("  have hins_dom : Dominates (insertDesc (addVec u v) (S.card - 2 * S₀.card))")
    add("      (insertDesc (sortDesc (absList (subsetSumInt S₀ + subsetSumInt S₁))) (S.card - 2 * S₀.card)) :=")
    add("    dominates_insertDesc (addVec_pairwise hu_v.2 hv_v.2) (sortDesc_pairwise _) hadd_dom _")
    add("  have hsnoc : sortDesc (absList (subsetSumInt S)) =")
    add("      insertDesc (sortDesc (absList (subsetSumInt S₀ + subsetSumInt S₁))) (S.card - 2 * S₀.card) := by")
    add("    rw [← hlast]")
    add("    exact absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord")
    add("  refine ⟨w, hw, ?_⟩")
    add("  rw [hsnoc]")
    add("  exact dominates_trans hw_dom hins_dom")
    add("")

    # Helper to extract maxSq from frontier
    add("private theorem normSq_le_of_dom_frontier {d m bound : ℕ} {f : List (List (List ℕ))}")
    add("    (hvalid : checkFrontierValid d f = true)")
    add("    (hbound : (f.getD m []).all (fun u => decide (listNormSq u ≤ bound)) = true)")
    add("    (S : Finset (SignVec d)) (hS : S.card = m)")
    add("    (hdom : ∃ u ∈ f.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S)))) :")
    add("    listNormSq (absList (subsetSumInt S)) ≤ bound := by")
    add("  rcases hdom with ⟨u, hu, hdu⟩")
    add("  have huv := checkFrontierValid_sound hvalid S.card u hu")
    add("  have hsq := listNormSq_le_of_dominates huv.2 (sortDesc_pairwise _) hdu")
    add("  rw [sortDesc_normSq] at hsq")
    add("  simp only [List.all_eq_true, decide_eq_true_eq] at hbound")
    add("  rw [hS] at hu")
    add("  exact hsq.trans (hbound u hu)")
    add("")

    # Helper for complement-aware dim_dom
    add("private lemma dim8_dom_compl {d lim : ℕ} {f : List (List (List ℕ))}")
    add("    (hdom : ∀ S : Finset (SignVec d), S.card ≤ lim →")
    add("      ∃ u ∈ f.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))))")
    add("    (hcov : ∀ k : ℕ, k ≤ 2 ^ d → min k (2 ^ d - k) ≤ lim)")
    add("    (S : Finset (SignVec d)) :")
    add("    ∃ u ∈ f.getD (min S.card (2 ^ d - S.card)) [], Dominates u (sortDesc (absList (subsetSumInt S))) := by")
    add("  have hle : S.card ≤ 2 ^ d := by")
    add("    calc S.card ≤ Fintype.card (SignVec d) := Finset.card_le_univ S")
    add("      _ = 2 ^ d := by simp [SignVec]")
    add("  by_cases h : S.card ≤ 2 ^ d - S.card")
    add("  · have hmin : min S.card (2 ^ d - S.card) = S.card := min_eq_left h")
    add("    rw [hmin]")
    add("    exact hdom S (by simpa [hmin] using hcov S.card hle)")
    add("  · have hmin : min S.card (2 ^ d - S.card) = 2 ^ d - S.card := min_eq_right (by omega)")
    add("    rw [hmin, ← card_compl_signVec S]")
    add("    rcases hdom Sᶜ (by rw [card_compl_signVec]; simpa [hmin] using hcov S.card hle) with ⟨u, hu, hd⟩")
    add("    rw [absList_compl] at hd")
    add("    exact ⟨u, hu, hd⟩")
    add("")

    # Helper to combine pair check with domination
    add("private lemma pair_normSq_le {d bound : ℕ} {u v : List ℕ} {S₀ S₁ : Finset (SignVec d)}")
    add("    (hu_len : u.length = d) (hu_desc : u.Pairwise (· ≥ ·))")
    add("    (hv_len : v.length = d) (hv_desc : v.Pairwise (· ≥ ·))")
    add("    (hdom0 : Dominates u (sortDesc (absList (subsetSumInt S₀))))")
    add("    (hdom1 : Dominates v (sortDesc (absList (subsetSumInt S₁))))")
    add("    (hsq : listNormSq (addVec u v) + (S₁.card - S₀.card) ^ 2 ≤ bound) :")
    add("    listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (S₁.card - S₀.card) * (S₁.card - S₀.card) ≤ bound := by")
    add("  have hadd := dominates_addVec_of_sum hu_len hv_len hdom0 hdom1")
    add("  have hle := listNormSq_le_of_dominates (addVec_pairwise hu_desc hv_desc) (sortDesc_pairwise _) hadd")
    add("  rw [sortDesc_normSq] at hle")
    add("  rw [← sq]")
    add("  omega")
    add("")

    # Tables
    add("def maxSq5_tbl : List ℕ := " + fmt_vec(maxSq5))
    add("def maxSq6_tbl : List ℕ := " + fmt_vec(maxSq6))
    add("def B7_tbl : List ℕ := " + fmt_vec(B7))
    add("def floorL8Sq : List ℕ := " + fmt_vec(B8))
    add("")

    # maxSq5 theorem
    add("private theorem chkMaxSq5 : (List.range 17).all (fun m => (f8_5.getD m []).all (fun u => decide (listNormSq u ≤ maxSq5_tbl.getD m 0))) = true := by decide")
    add("private theorem dim5_normSq_le_tbl (S : Finset (SignVec 5)) :")
    add("    listNormSq (absList (subsetSumInt S)) ≤ maxSq5_tbl.getD (min S.card (32 - S.card)) 0 := by")
    add("  have hle : S.card ≤ 32 := by")
    add("    calc S.card ≤ Fintype.card (SignVec 5) := Finset.card_le_univ S")
    add("      _ = 32 := by simp [SignVec]")
    add("  have hdom := dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S")
    add("  have hall := chkMaxSq5")
    add("  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall")
    add("  set m := min S.card (32 - S.card)")
    add("  have hm : m < 17 := by omega")
    add("  rcases hdom with ⟨u, hu, hdu⟩")
    add("  have huv := checkFrontierValid_sound f8_5_valid m u (by simpa [m] using hu)")
    add("  have hsq := listNormSq_le_of_dominates huv.2 (sortDesc_pairwise _) hdu")
    add("  rw [sortDesc_normSq] at hsq")
    add("  exact hsq.trans (hall m hm u (by simpa [m] using hu))")
    add("")

    # maxSq6 for m <= 17
    add("private theorem chkMaxSq6_lo : (List.range 18).all (fun m => (f8_6.getD m []).all (fun u => decide (listNormSq u ≤ maxSq6_tbl.getD m 0))) = true := by decide")
    add("private theorem dim6_normSq_le_tbl_lo (S : Finset (SignVec 6)) (hS : S.card ≤ 17) :")
    add("    listNormSq (absList (subsetSumInt S)) ≤ maxSq6_tbl.getD S.card 0 := by")
    add("  have hall := chkMaxSq6_lo")
    add("  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall")
    add("  rcases dim8_dom_6 S hS with ⟨u, hu, hdu⟩")
    add("  have huv := checkFrontierValid_sound f8_6_valid S.card u hu")
    add("  have hsq := listNormSq_le_of_dominates huv.2 (sortDesc_pairwise _) hdu")
    add("  rw [sortDesc_normSq] at hsq")
    add("  exact hsq.trans (hall S.card (by omega) u hu)")
    add("")

    # Stage 3: d=5 -> d=6 for m = 18..32
    def emit_stage_checks(prefix, checks_dict, d_sub, m_range, sub_f, sub_tbl, sub_compl):
        for m in m_range:
            a_vals = list(range(m // 2 + 1))
            parts = []
            for a in a_vals:
                info = checks_dict[(m, a)]
                if info[0] == "tri":
                    _, ma, mb, c, bound = info
                    parts.append(f"triOkBool ({sub_tbl}.getD {ma} 0) ({sub_tbl}.getD {mb} 0) {c} {bound}")
                elif info[0] == "l1":
                    _, ma, mb, c, opt_c, hl, bound = info
                    parts.append(f"decide (({sub_tbl}.getD {ma} 0) + ({sub_tbl}.getD {mb} 0) + 2 * {a} * Int.toNat (({opt_c} : ℤ) * ({mb} : ℤ) + (hammingTail {d_sub} ({opt_c}) : ℤ)) + {c} * {c} ≤ {bound})")
                else:
                    _, ma, mb, c, bound = info
                    parts.append(f"checkSqPairList ({sub_f}.getD {ma} []) ({sub_f}.getD {mb} []) {c} {bound}")
            add(f"private def chk{prefix}_{m} : Bool :=")
            add("  " + " && ".join(parts))
            add(f"private theorem thm{prefix}_{m} : chk{prefix}_{m} = true := by decide")

    emit_stage_checks("S3", stage3_checks, 5, range(18, 33), "f8_5", "maxSq5_tbl", 32)
    add("")
    add("private theorem dim6_normSq_le_tbl (S : Finset (SignVec 6)) :")
    add("    listNormSq (absList (subsetSumInt S)) ≤ maxSq6_tbl.getD (min S.card (64 - S.card)) 0 := by")
    add("  have hhalf : ∀ T : Finset (SignVec 6), T.card ≤ 32 →")
    add("      listNormSq (absList (subsetSumInt T)) ≤ maxSq6_tbl.getD T.card 0 := by")
    add("    intro T hT")
    add("    by_cases h17 : T.card ≤ 17")
    add("    · exact dim6_normSq_le_tbl_lo T h17")
    add("    · rcases split_last_coord T with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩")
    add("      have hsnoc : listNormSq (absList (subsetSumInt T)) =")
    add("          listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (T.card - 2 * S₀.card) * (T.card - 2 * S₀.card) := by")
    add("        have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt T) hcoord")
    add("        rw [← sortDesc_normSq (absList (subsetSumInt T)), h1, insertDesc_normSq, sortDesc_normSq, hlast]")
    add("      have h1_eq : S₁.card = T.card - S₀.card := by omega")
    add("      have hdiff_eq : T.card - 2 * S₀.card = S₁.card - S₀.card := by omega")
    add("      have hS₀_le : S₀.card ≤ 16 := by omega")
    add("      have hS₁_le : S₁.card ≤ 32 := by")
    add("        calc S₁.card ≤ Fintype.card (SignVec 5) := Finset.card_le_univ S₁")
    add("          _ = 32 := by simp [SignVec]")
    add("      have hA := dim5_normSq_le_tbl S₀")
    add("      have hB := dim5_normSq_le_tbl S₁")
    add("      rw [hsnoc]")
    add("      have hm_lo : 18 ≤ T.card := by omega")
    add("      have ha_hi : S₀.card ≤ T.card / 2 := by omega")
    add("      interval_cases hm_eq : T.card")
    for m in range(18, 33):
        a_vals = list(range(m // 2 + 1))
        add(f"      · have h := thmS3_{m}")
        add(f"        simp only [chkS3_{m}, Bool.and_eq_true] at h")
        add(f"        have hmax : S₀.card ≤ {a_vals[-1]} := by omega")
        add("        interval_cases ha_eq : S₀.card")
        for idx, a in enumerate(a_vals):
            proj = "h"
            if len(a_vals) > 1:
                if idx == len(a_vals) - 1:
                    proj = "h.2"
                else:
                    proj = "h" + ".1" * (len(a_vals) - 1 - idx) + (".2" if idx > 0 else "")
            info = stage3_checks[(m, a)]
            if info[0] == "tri":
                _, ma, mb, c, bound = info
                add(f"        · have ht := triOkBool_sound {proj}")
                add(f"          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD {ma} 0 := by simpa [show min S₀.card (32 - S₀.card) = {ma} by omega] using hA")
                add(f"          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD {mb} 0 := by simpa [show min S₁.card (32 - S₁.card) = {mb} by omega] using hB")
                add(f"          exact (split_normSq_le_tri S₀ S₁ _ _ {c} {bound} hA' hB' ht.1 ht.2).trans (by decide)")
            elif info[0] == "l1":
                _, ma, mb, c, opt_c, hl, bound = info
                add(f"        · have hl := of_decide_eq_true {proj}")
                add(f"          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD {ma} 0 := by simpa [show min S₀.card (32 - S₀.card) = {ma} by omega] using hA")
                add(f"          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD {mb} 0 := by simpa [show min S₁.card (32 - S₁.card) = {mb} by omega] using hB")
                add(f"          have hL' : Int.toNat (({opt_c} : ℤ) * ((min S₁.card (2 ^ 5 - S₁.card) : ℕ) : ℤ) + (hammingTail 5 ({opt_c}) : ℤ)) ≤ Int.toNat (({opt_c} : ℤ) * ({mb} : ℤ) + (hammingTail 5 ({opt_c}) : ℤ)) := by")
                add(f"            rw [show min S₁.card (2 ^ 5 - S₁.card) = {mb} by omega]; simp")
                add(f"          have hD' : maxSq5_tbl.getD {ma} 0 + maxSq5_tbl.getD {mb} 0 + 2 * S₀.card * Int.toNat (({opt_c} : ℤ) * ({mb} : ℤ) + (hammingTail 5 ({opt_c}) : ℤ)) + {c} * {c} ≤ {bound} := by simpa [show S₀.card = {a} by omega] using hl")
                add(f"          exact (split_normSq_le_l1 S₀ S₁ _ _ {c} _ {bound} ({opt_c}) hA' hB' hL' hD').trans (by decide)")
            else:
                _, ma, mb, c, bound = info
                add(f"        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩")
                add(f"          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩")
                add(f"          have hu' : u ∈ f8_5.getD {ma} [] := by simpa [show min S₀.card (32 - S₀.card) = {ma} by omega] using hu")
                add(f"          have hv' : v ∈ f8_5.getD {mb} [] := by simpa [show min S₁.card (32 - S₁.card) = {mb} by omega] using hv")
                add(f"          have huv := checkFrontierValid_sound f8_5_valid {ma} u hu'")
                add(f"          have hvv := checkFrontierValid_sound f8_5_valid {mb} v hv'")
                add(f"          have hsq := checkSqPairList_sound {proj} u hu' v hv'")
                add(f"          have hres := pair_normSq_le (bound := {bound}) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = {c} by omega]; exact hsq)")
                add(f"          rw [show {m} - 2 * {a} = S₁.card - S₀.card by omega]; exact hres.trans (by decide)")
    add("  have hSle : S.card ≤ 64 := by")
    add("    calc S.card ≤ Fintype.card (SignVec 6) := Finset.card_le_univ S")
    add("      _ = 64 := by simp [SignVec]")
    add("  by_cases h32 : S.card ≤ 32")
    add("  · have hmin : min S.card (64 - S.card) = S.card := min_eq_left (by omega)")
    add("    rw [hmin]; exact hhalf S h32")
    add("  · have hmin : min S.card (64 - S.card) = 64 - S.card := min_eq_right (by omega)")
    add("    rw [hmin, show (64 : ℕ) = 2 ^ 6 by norm_num, ← card_compl_signVec S]")
    add("    have h := hhalf Sᶜ (by rw [card_compl_signVec]; omega)")
    add("    rwa [absList_compl] at h")
    add("")

    # Stage 2: d=6 -> d=7 for b = 24..47
    emit_stage_checks("S2", stage2_checks, 6, range(24, 48), "f8_6", "maxSq6_tbl", 64)
    add("")
    add("private theorem B7_tbl_eq_maxSq7_lo (m : ℕ) (hm : m ≤ 23) :")
    add("    maxSq7.getD m 0 = B7_tbl.getD m 0 := by")
    add("  interval_cases m <;> decide")
    add("")
    for b in range(24, 48):
        a_vals = list(range(b // 2 + 1))
        add(f"private theorem dim7_row_{b} (S : Finset (SignVec 7)) (hm_eq : S.card = {b}) :")
        add(f"    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD {b} 0 := by")
        add(f"  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩")
        add(f"  have hsnoc : listNormSq (absList (subsetSumInt S)) =")
        add(f"      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + ({b} - 2 * S₀.card) * ({b} - 2 * S₀.card) := by")
        add(f"    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord")
        add(f"    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]")
        add(f"  have hA := dim6_normSq_le_tbl S₀")
        add(f"  have hB := dim6_normSq_le_tbl S₁")
        add(f"  rw [hsnoc]")
        add(f"  have h := thmS2_{b}")
        add(f"  simp only [chkS2_{b}, Bool.and_eq_true] at h")
        add(f"  have hmax : S₀.card ≤ {a_vals[-1]} := by omega")
        add("  interval_cases ha_eq : S₀.card")
        for idx, a in enumerate(a_vals):
            proj = "h"
            if len(a_vals) > 1:
                if idx == len(a_vals) - 1:
                    proj = "h.2"
                else:
                    proj = "h" + ".1" * (len(a_vals) - 1 - idx) + (".2" if idx > 0 else "")
            info = stage2_checks[(b, a)]
            if info[0] == "tri":
                _, ma, mb, c, bound = info
                add(f"  · have ht := triOkBool_sound {proj}")
                add(f"    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD {ma} 0 := by simpa [show min S₀.card (64 - S₀.card) = {ma} by omega] using hA")
                add(f"    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD {mb} 0 := by simpa [show min S₁.card (64 - S₁.card) = {mb} by omega] using hB")
                add(f"    exact (split_normSq_le_tri S₀ S₁ _ _ {c} {bound} hA' hB' ht.1 ht.2).trans (by decide)")
            elif info[0] == "l1":
                _, ma, mb, c, opt_c, hl, bound = info
                add(f"  · have hl := of_decide_eq_true {proj}")
                add(f"    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD {ma} 0 := by simpa [show min S₀.card (64 - S₀.card) = {ma} by omega] using hA")
                add(f"    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD {mb} 0 := by simpa [show min S₁.card (64 - S₁.card) = {mb} by omega] using hB")
                add(f"    have hL' : Int.toNat (({opt_c} : ℤ) * ((min S₁.card (2 ^ 6 - S₁.card) : ℕ) : ℤ) + (hammingTail 6 ({opt_c}) : ℤ)) ≤ Int.toNat (({opt_c} : ℤ) * ({mb} : ℤ) + (hammingTail 6 ({opt_c}) : ℤ)) := by")
                add(f"      rw [show min S₁.card (2 ^ 6 - S₁.card) = {mb} by omega]; simp")
                add(f"    have hD' : maxSq6_tbl.getD {ma} 0 + maxSq6_tbl.getD {mb} 0 + 2 * S₀.card * Int.toNat (({opt_c} : ℤ) * ({mb} : ℤ) + (hammingTail 6 ({opt_c}) : ℤ)) + {c} * {c} ≤ {bound} := by simpa [show S₀.card = {a} by omega] using hl")
                add(f"    exact (split_normSq_le_l1 S₀ S₁ _ _ {c} _ {bound} ({opt_c}) hA' hB' hL' hD').trans (by decide)")
            else:
                _, ma, mb, c, bound = info
                add(f"  · rcases dim8_dom_6 S₀ (by omega) with ⟨u, hu, hdu⟩")
                add(f"    rcases dim8_dom_6 S₁ (by omega) with ⟨v, hv, hdv⟩")
                add(f"    have hu' : u ∈ f8_6.getD {ma} [] := by simpa [show S₀.card = {ma} by omega] using hu")
                add(f"    have hv' : v ∈ f8_6.getD {mb} [] := by simpa [show S₁.card = {mb} by omega] using hv")
                add(f"    have huv := checkFrontierValid_sound f8_6_valid {ma} u hu'")
                add(f"    have hvv := checkFrontierValid_sound f8_6_valid {mb} v hv'")
                add(f"    have hsq := checkSqPairList_sound {proj} u hu' v hv'")
                add(f"    have hres := pair_normSq_le (bound := {bound}) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = {c} by omega]; exact hsq)")
                add(f"    rw [show {b} - 2 * {a} = S₁.card - S₀.card by omega]; exact hres.trans (by decide)")
        add("")
    add("private theorem dim7_normSq_le_B7 (S : Finset (SignVec 7)) (hS : S.card ≤ 47) :")
    add("    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD S.card 0 := by")
    add("  by_cases h23 : S.card ≤ 23")
    add("  · rw [← B7_tbl_eq_maxSq7_lo S.card h23]")
    add("    exact dim7_normSq_le_maxSq7 S h23")
    add("  · have hm_lo : 24 ≤ S.card := by omega")
    add("    interval_cases hm_eq : S.card")
    for b in range(24, 48):
        add(f"    · exact dim7_row_{b} S hm_eq")
    add("")

    # Stage 1: d=7 -> d=8 for m = 0..47
    emit_stage_checks("S1", stage1_checks, 7, range(48), "f8_7", "B7_tbl", 128)
    add("")
    for m in range(48):
        a_vals = list(range(m // 2 + 1))
        add(f"private theorem dim8_row_{m} (S : Finset (SignVec 8)) (hm_eq : S.card = {m}) :")
        add(f"    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD {m} 0 := by")
        add(f"  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩")
        add(f"  have hsnoc : listNormSq (absList (subsetSumInt S)) =")
        add(f"      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + ({m} - 2 * S₀.card) * ({m} - 2 * S₀.card) := by")
        add(f"    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord")
        add(f"    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]")
        add(f"  have hA := dim7_normSq_le_B7 S₀ (by omega)")
        add(f"  have hB := dim7_normSq_le_B7 S₁ (by omega)")
        add(f"  rw [hsnoc]")
        add(f"  have h := thmS1_{m}")
        if len(a_vals) == 1:
            add(f"  simp only [chkS1_{m}] at h")
        else:
            add(f"  simp only [chkS1_{m}, Bool.and_eq_true] at h")
        add(f"  have hmax : S₀.card ≤ {a_vals[-1]} := by omega")
        add("  interval_cases ha_eq : S₀.card")
        for idx, a in enumerate(a_vals):
            proj = "h"
            if len(a_vals) > 1:
                if idx == len(a_vals) - 1:
                    proj = "h.2"
                else:
                    proj = "h" + ".1" * (len(a_vals) - 1 - idx) + (".2" if idx > 0 else "")
            info = stage1_checks[(m, a)]
            if info[0] == "tri":
                _, ma, mb, c, bound = info
                add(f"  · have ht := triOkBool_sound {proj}")
                add(f"    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD {ma} 0 := by simpa [show S₀.card = {ma} by omega] using hA")
                add(f"    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD {mb} 0 := by simpa [show S₁.card = {mb} by omega] using hB")
                add(f"    exact (split_normSq_le_tri S₀ S₁ _ _ {c} {bound} hA' hB' ht.1 ht.2).trans (by decide)")
            elif info[0] == "l1":
                _, ma, mb, c, opt_c, hl, bound = info
                add(f"  · have hl := of_decide_eq_true {proj}")
                add(f"    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD {ma} 0 := by simpa [show S₀.card = {ma} by omega] using hA")
                add(f"    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD {mb} 0 := by simpa [show S₁.card = {mb} by omega] using hB")
                add(f"    have hL' : Int.toNat (({opt_c} : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 ({opt_c}) : ℤ)) ≤ Int.toNat (({opt_c} : ℤ) * ({mb} : ℤ) + (hammingTail 7 ({opt_c}) : ℤ)) := by")
                add(f"      rw [show min S₁.card (2 ^ 7 - S₁.card) = {mb} by omega]; simp")
                add(f"    have hD' : B7_tbl.getD {ma} 0 + B7_tbl.getD {mb} 0 + 2 * S₀.card * Int.toNat (({opt_c} : ℤ) * ({mb} : ℤ) + (hammingTail 7 ({opt_c}) : ℤ)) + {c} * {c} ≤ {bound} := by simpa [show S₀.card = {a} by omega] using hl")
                add(f"    exact (split_normSq_le_l1 S₀ S₁ _ _ {c} _ {bound} ({opt_c}) hA' hB' hL' hD').trans (by decide)")
            else:
                _, ma, mb, c, bound = info
                add(f"  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩")
                add(f"    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩")
                add(f"    have hu' : u ∈ f8_7.getD {ma} [] := by simpa [show S₀.card = {ma} by omega] using hu")
                add(f"    have hv' : v ∈ f8_7.getD {mb} [] := by simpa [show S₁.card = {mb} by omega] using hv")
                add(f"    have huv := checkFrontierValid_sound f8_7_valid {ma} u hu'")
                add(f"    have hvv := checkFrontierValid_sound f8_7_valid {mb} v hv'")
                add(f"    have hsq := checkSqPairList_sound {proj} u hu' v hv'")
                add(f"    have hres := pair_normSq_le (bound := {bound}) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = {c} by omega]; exact hsq)")
                add(f"    rw [show {m} - 2 * {a} = S₁.card - S₀.card by omega]; exact hres.trans (by decide)")
        add("")
    add("theorem dim8_normSq_le_floorL8Sq (S : Finset (SignVec 8)) (hS : S.card ≤ 47) :")
    add("    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD S.card 0 := by")
    add("  interval_cases hm_eq : S.card")
    for m in range(48):
        add(f"  · exact dim8_row_{m} S hm_eq")
    add("")
    add("end Dim8Frontiers")
    add("")

    # Final analytical section + M8_exact
    add("section Dim8Exact")
    add("")
    add("/-- Fonction affine de borne en dimension 8 : `L_8(m) = 2(32 - m) + 2√3 (m - 16)`. -/")
    add("noncomputable def L8 (m : ℝ) : ℝ := 2 * (32 - m) + 2 * √3 * (m - 16)")
    add("")
    add("lemma L8_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ L8 m := by")
    add("  unfold L8")
    add("  have hlo := sqrt3_gt")
    add("  have hhi := sqrt3_lt")
    add("  have h1 : 0 ≤ (2 * √3 - 2) * m := mul_nonneg (by linarith) hm")
    add("  have h2 : 0 ≤ 64 - 32 * √3 := by linarith")
    add("  linarith")
    add("")
    add("private lemma floorL8Sq_le_surd (m : ℕ) (hm : m ≤ 47) :")
    add("    if 0 ≤ (2 * (2 * (32 - (m : ℤ))) * (2 * ((m : ℤ) - 16))) then")
    add("      (2 * (32 - (m : ℤ))) * (2 * (32 - (m : ℤ))) + 3 * (2 * ((m : ℤ) - 16)) * (2 * ((m : ℤ) - 16)) ≤ (floorL8Sq.getD m 0 : ℤ) ∧")
    add("      ((floorL8Sq.getD m 0 : ℤ) - ((2 * (32 - (m : ℤ))) * (2 * (32 - (m : ℤ))) + 3 * (2 * ((m : ℤ) - 16)) * (2 * ((m : ℤ) - 16)))) ^ 2 ≤")
    add("        3 * (2 * (2 * (32 - (m : ℤ))) * (2 * ((m : ℤ) - 16))) ^ 2")
    add("    else")
    add("      (floorL8Sq.getD m 0 : ℤ) ≤ (2 * (32 - (m : ℤ))) * (2 * (32 - (m : ℤ))) + 3 * (2 * ((m : ℤ) - 16)) * (2 * ((m : ℤ) - 16)) ∧")
    add("      3 * (2 * (2 * (32 - (m : ℤ))) * (2 * ((m : ℤ) - 16))) ^ 2 ≤")
    add("        (((2 * (32 - (m : ℤ))) * (2 * (32 - (m : ℤ))) + 3 * (2 * ((m : ℤ) - 16)) * (2 * ((m : ℤ) - 16))) - (floorL8Sq.getD m 0 : ℤ)) ^ 2 := by")
    add("  interval_cases m <;> decide")
    add("")
    add("theorem floorL8Sq_le_L8_sq (m : ℕ) (hm : m ≤ 47) :")
    add("    (floorL8Sq.getD m 0 : ℝ) ≤ L8 (m : ℝ) ^ 2 := by")
    add("  have hsurd := floorL8Sq_le_surd m hm")
    add("  set p : ℤ := 2 * (32 - (m : ℤ))")
    add("  set q : ℤ := 2 * ((m : ℤ) - 16)")
    add("  set a : ℤ := p * p + 3 * q * q")
    add("  set b : ℤ := 2 * p * q")
    add("  set v : ℤ := (floorL8Sq.getD m 0 : ℤ)")
    add("  have hsurd0 : if 0 ≤ b then a ≤ v ∧ (v - a) ^ 2 ≤ 3 * b ^ 2")
    add("      else v ≤ a ∧ 3 * b ^ 2 ≤ (a - v) ^ 2 := hsurd")
    add("  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)")
    add("  have h3nn : 0 ≤ √3 := Real.sqrt_nonneg 3")
    add("  have hLsq : L8 (m : ℝ) ^ 2 = (a : ℝ) + (b : ℝ) * √3 := by")
    add("    have hp : (p : ℝ) = 2 * (32 - (m : ℝ)) := by simp [p]")
    add("    have hq : (q : ℝ) = 2 * ((m : ℝ) - 16) := by simp [q]")
    add("    have ha : (a : ℝ) = (p : ℝ) * (p : ℝ) + 3 * (q : ℝ) * (q : ℝ) := by simp [a]")
    add("    have hb : (b : ℝ) = 2 * (p : ℝ) * (q : ℝ) := by simp [b]")
    add("    rw [ha, hb, hp, hq]")
    add("    unfold L8")
    add("    nlinarith [h3]")
    add("  have hv_eq : (floorL8Sq.getD m 0 : ℝ) = (v : ℝ) := by simp [v]")
    add("  rw [hv_eq, hLsq]")
    add("  by_cases hb : 0 ≤ b")
    add("  · rw [ite_eq_left hb] at hsurd0")
    add("    have h1 : (a : ℝ) ≤ (v : ℝ) := by exact_mod_cast hsurd0.1")
    add("    have h2 : ((v : ℝ) - (a : ℝ)) ^ 2 ≤ ((b : ℝ) * √3) ^ 2 := by")
    add("      rw [mul_pow, h3]")
    add("      have hcast : ((v - a) ^ 2 : ℝ) ≤ 3 * (b : ℝ) ^ 2 := by exact_mod_cast hsurd0.2")
    add("      linarith")
    add("    have hbn : 0 ≤ (b : ℝ) * √3 := mul_nonneg (by exact_mod_cast hb) h3nn")
    add("    nlinarith")
    add("  · rw [ite_eq_right hb] at hsurd0")
    add("    have h1 : (v : ℝ) ≤ (a : ℝ) := by exact_mod_cast hsurd0.1")
    add("    have h2 : ((-(b : ℝ)) * √3) ^ 2 ≤ ((a : ℝ) - (v : ℝ)) ^ 2 := by")
    add("      rw [mul_pow, h3]")
    add("      have hcast : 3 * (b : ℝ) ^ 2 ≤ ((a - v) ^ 2 : ℝ) := by exact_mod_cast hsurd0.2")
    add("      linarith")
    add("    have hblt : (b : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hb")
    add("    have hbn : 0 ≤ (-(b : ℝ)) * √3 := mul_nonneg (by linarith) h3nn")
    add("    nlinarith")
    add("")
    add("theorem sqrt128_le_L8 {m : ℝ} (hm : 48 ≤ m) : √(128 * m) ≤ L8 m := by")
    add("  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)")
    add("  have hlo := sqrt3_gt")
    add("  have hhi := sqrt3_lt")
    add("  have hLnn : 0 ≤ L8 m := L8_nonneg (by linarith)")
    add("  refine (Real.sqrt_le_iff).mpr ⟨hLnn, ?_⟩")
    add("  unfold L8")
    add("  have hd : 0 ≤ m - 48 := by linarith")
    add("  have h1 : 2 * (32 - m) + 2 * √3 * (m - 16) =")
    add("      (64 * √3 - 32) + (2 * √3 - 2) * (m - 48) := by ring")
    add("  rw [h1]")
    add("  have hval48 : 128 * 48 < (64 * √3 - 32) ^ 2 := by nlinarith [h3, hlo, hhi]")
    add("  have hslope : 128 < 2 * (64 * √3 - 32) * (2 * √3 - 2) := by nlinarith [h3, hlo, hhi]")
    add("  nlinarith [sq_nonneg ((2 * √3 - 2) * (m - 48))]")
    add("")
    add("/-- Borne affine en dimension 8 pour toute classe orientée de `HalfSignVec 8`. -/")
    add("theorem dim8_class_vecNorm_le_L8 (S : Finset (HalfSignVec 8)) (σ : HalfSignVec 8 → Bool) :")
    add("    vecNorm (classSum S σ) ≤ L8 (S.card : ℝ) := by")
    add("  by_cases h47 : S.card ≤ 47")
    add("  · let f : HalfSignVec 8 → SignVec 8 := fun x => if σ x then x.1 else fun j => !(x.1 j)")
    add("    have hinj : Set.InjOn f S := by")
    add("      intro x hx y hy hxy")
    add("      apply Subtype.ext")
    add("      dsimp only [f] at hxy")
    add("      cases hxσ : σ x <;> cases hyσ : σ y <;> simp [hxσ, hyσ] at hxy")
    add("      · ext j; exact Bool.not_inj (congrFun hxy j)")
    add("      · exfalso")
    add("        have h0 := congrFun hxy 0")
    add("        simp [x.2, y.2] at h0")
    add("      · exfalso")
    add("        have h0 := congrFun hxy 0")
    add("        simp [x.2, y.2] at h0")
    add("      · exact hxy")
    add("    let T : Finset (SignVec 8) := S.image f")
    add("    have hTcard : T.card = S.card := Finset.card_image_of_injOn hinj")
    add("    have hsum_eq : ∀ j : Fin 8, classSum S σ j = (subsetSumInt T j : ℝ) := by")
    add("      intro j")
    add("      unfold classSum subsetSumInt")
    add("      rw [Finset.sum_image hinj]")
    add("      push_cast")
    add("      refine Finset.sum_congr rfl fun x _ => ?_")
    add("      rw [signVal_eq_cast]")
    add("      dsimp only [f]")
    add("      cases hσ : σ x <;> cases hx : x.1 j <;> simp [signInt, signVal, hx]")
    add("    have hnorm : vecNorm (classSum S σ) = √(listNormSq (absList (subsetSumInt T)) : ℝ) := by")
    add("      simp only [vecNorm, rowNormSq, hsum_eq, absList_normSq]")
    add("    rw [hnorm]")
    add("    refine (Real.sqrt_le_iff).mpr ⟨L8_nonneg (Nat.cast_nonneg _), ?_⟩")
    add("    have hc : listNormSq (absList (subsetSumInt T)) ≤ floorL8Sq.getD S.card 0 := by")
    add("      rw [← hTcard]; exact dim8_normSq_le_floorL8Sq T (by omega)")
    add("    exact (show (listNormSq (absList (subsetSumInt T)) : ℝ) ≤ (floorL8Sq.getD S.card 0 : ℝ) by exact_mod_cast hc).trans")
    add("      (floorL8Sq_le_L8_sq S.card h47)")
    add("  · calc vecNorm (classSum S σ)")
    add("        ≤ √(((2 ^ (8 - 1) : ℕ) : ℝ) * (S.card : ℝ)) := class_vecNorm_le S σ")
    add("      _ = √(128 * (S.card : ℝ)) := by norm_num")
    add("      _ ≤ L8 (S.card : ℝ) := sqrt128_le_L8 (by exact_mod_cast (by omega : 48 ≤ S.card))")
    add("")
    add("/-- **Théorème exact en dimension 8 (inconditionnel)** : `M_8 = 2`. -/")
    add("theorem M8_exact :")
    add("    IsGreatest { v : ℝ | ∃ A : UnitRowMat 8, expectedNormInf A.1 = v } 2 :=")
    add("  M8_exact_cond dim8_class_vecNorm_le_L8")
    add("")
    add("end Dim8Exact")
    add("")
    add("end Open100.Open065")
    add("")

    path.parent.mkdir(parents=True, exist_ok=True)
    text = "\n".join(lines)
    path.write_text(text, encoding="utf-8")
    phys_lines = len(text.splitlines())
    print(f"Wrote {path} ({phys_lines} lines, {path.stat().st_size} bytes)")


def main():
    parser = argparse.ArgumentParser(description="Verify OPEN-065 dim-8 certificate and optionally emit Lean 4.")
    parser.add_argument("--emit-lean", type=Path, default=None, help="Output path for Open065Dim8.lean")
    args = parser.parse_args()
    data = compute_and_verify()
    if args.emit_lean is not None:
        emit_lean(args.emit_lean, data)


if __name__ == "__main__":
    main()
