import Open100.Open075

namespace Open100.Open075Ext

open scoped BigOperators
open Finset Open100.Open075

/-!
# OPEN-075 — Companion Extension Theorems

Self-contained companion module to `Open100.Open075` (without modifying it), formalizing:
1. **Combinatorial palindrome reduction** (Section 2 of `paper.tex`):
   for palindromic `W : AltWeights (2 * k + 1)`, `CondD W.w ↔ CondD (halfWeights k W hpal).w`.
2. **Drury (2009) correspondence** (`prop:drury`):
   exact equivalence between `CondD` and Drury's suffix-sum / `(P_j, Q_j)` conditions.
3. **Exact 13 four-decimal target thresholds of Table 1** (`tab:certs13`):
   target-parameterized Sylvester–Rayleigh certificates `CertTargetValid`, soundness over `ℝ`,
   and kernel verification of all 13 printed 4-decimal bounds (zero `native_decide`).
4. **Multi-matrix `m = 3` exact witnesses** (`thm:m3-fail` & `cor:deg222`):
   - `m = 3, p = q = r = 1` over `S_2^{++}(ℤ)`: trace `209`, squared Frobenius `36461` vs `2660861`.
   - Negative trace witness over `S_2^{++}(ℚ)`: `tr(ABC) = -309/500`, `tr(A^2B^2C^2) = -6760819/500000`.
   - `m = 3, p = q = r = 2` over `S_2^{++}(ℤ)`: all 6 ordered traces `634`, `‖A^2B^2C^2‖_F^2 = 1829320`,
     `(ABC)^2`, `ABCCBA`, `ABACBC` strictly exceeding all 6 ordered traces and `‖A^2B^2C^2‖_F^2`
     (note: `‖C^2A^2B^2‖_F^2 = 1474759240` is strictly larger than all three unordered words).
   - Degree-`(2, 2, 2)` pairwise distinct rational `S_3^{++}(ℚ)` triple (`A^2CBCB` beats all 6 ordered
     products `X^2 Y^2 Z^2` by strict factor `> 137/100`).
5. **Exact `2×2` extremal ratio algebraic core** (`thm:ratios`):
   Cayley–Hamilton / trace / Frobenius identities, factorization
   `b^2 - 2 κ₁ κ₂ a^2 = (κ₁^2 + κ₂^2) (κ₁^2 κ₂^2 + 1)`, sharp AM–GM minimum `Φ(κ₁, κ₂)` and upper
   bound `1`, and global envelope `(4 + 2√2) κ^3 / (κ + 1)^4 ≤ Φ(κ, κ) ≤ (4 + 2√2) / κ`.
-/

/-! ### Part 1: Combinatorial palindrome reduction -/

/-- Half-word normalized weights for a palindromic `W : AltWeights (2 * k + 1)`:
`w'_i = 2 w_i` for `i < k`, and `w'_k = w_k`. -/
def halfWeights (k : ℕ) (W : AltWeights (2 * k + 1))
    (hpal : ∀ i : Fin (2 * k + 1), W.w ⟨2 * k - i.val, by omega⟩ = W.w i) :
    AltWeights (k + 1) where
  w := fun i => if i.val < k then 2 * W.w ⟨i.val, by omega⟩ else W.w ⟨k, by omega⟩
  pos := fun i => by
    split_ifs
    · linarith [W.pos ⟨i.val, by omega⟩]
    · exact W.pos ⟨k, by omega⟩
  sum_even := by
    have hsum : ∀ p : ℕ, p < 2 →
        ∑ i ∈ univ.filter (fun i : Fin (k + 1) => i.val % 2 = p),
          (if i.val < k then 2 * W.w ⟨i.val, by omega⟩ else W.w ⟨k, by omega⟩) =
        ∑ r ∈ univ.filter (fun r : Fin (2 * k + 1) => r.val % 2 = p), W.w r := by
      intro p hp
      let lo := univ.filter (fun r : Fin (2 * k + 1) => r.val % 2 = p ∧ r.val < k)
      let hi := univ.filter (fun r : Fin (2 * k + 1) => r.val % 2 = p ∧ k < r.val)
      let mid := univ.filter (fun r : Fin (2 * k + 1) => r.val % 2 = p ∧ r.val = k)
      have hpart : univ.filter (fun r : Fin (2 * k + 1) => r.val % 2 = p) = lo ∪ mid ∪ hi := by
        ext r; simp only [lo, mid, hi, mem_filter, mem_union, mem_univ, true_and]; omega
      have hd1 : Disjoint lo mid := Finset.disjoint_left.mpr fun r h1 h2 => by
        simp only [lo, mid, mem_filter, mem_univ, true_and] at h1 h2; omega
      have hd2 : Disjoint (lo ∪ mid) hi := Finset.disjoint_left.mpr fun r h1 h2 => by
        simp only [lo, mid, hi, mem_union, mem_filter, mem_univ, true_and] at h1 h2; omega
      rw [hpart, sum_union hd2, sum_union hd1]
      have hhi_eq : ∑ r ∈ hi, W.w r = ∑ r ∈ lo, W.w r := by
        refine Finset.sum_bij (fun r _ => ⟨2 * k - r.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro r hr; simp only [hi, lo, mem_filter, mem_univ, true_and] at hr ⊢; omega
        · intro a ha b hb h
          have ha' := (mem_filter.mp ha).2.2; have hb' := (mem_filter.mp hb).2.2
          have hv := congrArg Fin.val h; ext; dsimp at hv; omega
        · intro r hr
          simp only [lo, mem_filter, mem_univ, true_and] at hr
          refine ⟨⟨2 * k - r.val, by omega⟩, by simp only [hi, mem_filter, mem_univ, true_and]; omega, ?_⟩
          ext; dsimp; omega
        · intro r _; exact (hpal r).symm
      rw [hhi_eq]
      let lo' := univ.filter (fun i : Fin (k + 1) => i.val % 2 = p ∧ i.val < k)
      let mid' := univ.filter (fun i : Fin (k + 1) => i.val % 2 = p ∧ i.val = k)
      have hpart' : univ.filter (fun i : Fin (k + 1) => i.val % 2 = p) = lo' ∪ mid' := by
        ext i; simp only [lo', mid', mem_filter, mem_union, mem_univ, true_and]; omega
      have hd' : Disjoint lo' mid' := Finset.disjoint_left.mpr fun i h1 h2 => by
        simp only [lo', mid', mem_filter, mem_univ, true_and] at h1 h2; omega
      rw [hpart', sum_union hd']
      have hL : ∑ i ∈ lo', (if i.val < k then 2 * W.w ⟨i.val, by omega⟩ else W.w ⟨k, by omega⟩) =
          2 * ∑ r ∈ lo, W.w r := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro i hi; simp only [lo', lo, mem_filter, mem_univ, true_and] at hi ⊢; exact hi
        · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin (2 * k + 1) => x.val) h)
        · intro r hr; simp only [lo, mem_filter, mem_univ, true_and] at hr
          exact ⟨⟨r.val, by omega⟩, by simp only [lo', mem_filter, mem_univ, true_and]; exact hr, by ext; rfl⟩
        · intro i hi; have hlt := (mem_filter.mp hi).2.2; simp [hlt]
      have hM : ∑ i ∈ mid', (if i.val < k then 2 * W.w ⟨i.val, by omega⟩ else W.w ⟨k, by omega⟩) =
          ∑ r ∈ mid, W.w r := by
        refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro i hi; simp only [mid', mid, mem_filter, mem_univ, true_and] at hi ⊢; exact hi
        · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin (2 * k + 1) => x.val) h)
        · intro r hr; simp only [mid, mem_filter, mem_univ, true_and] at hr
          exact ⟨⟨r.val, by omega⟩, by simp only [mid', mem_filter, mem_univ, true_and]; exact hr, by ext; rfl⟩
        · intro i hi; have heq := (mem_filter.mp hi).2.2; simp [heq]
      rw [hL, hM]; ring
    rw [hsum 0 (by omega), W.sum_even]
  sum_odd := by
    let lo := univ.filter (fun r : Fin (2 * k + 1) => r.val % 2 = 1 ∧ r.val < k)
    let hi := univ.filter (fun r : Fin (2 * k + 1) => r.val % 2 = 1 ∧ k < r.val)
    let mid := univ.filter (fun r : Fin (2 * k + 1) => r.val % 2 = 1 ∧ r.val = k)
    have hpart : univ.filter (fun r : Fin (2 * k + 1) => r.val % 2 = 1) = lo ∪ mid ∪ hi := by
      ext r; simp only [lo, mid, hi, mem_filter, mem_union, mem_univ, true_and]; omega
    have hd1 : Disjoint lo mid := Finset.disjoint_left.mpr fun r h1 h2 => by
      simp only [lo, mid, mem_filter, mem_univ, true_and] at h1 h2; omega
    have hd2 : Disjoint (lo ∪ mid) hi := Finset.disjoint_left.mpr fun r h1 h2 => by
      simp only [lo, mid, hi, mem_union, mem_filter, mem_univ, true_and] at h1 h2; omega
    have hhi_eq : ∑ r ∈ hi, W.w r = ∑ r ∈ lo, W.w r := by
      refine Finset.sum_bij (fun r _ => ⟨2 * k - r.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro r hr; simp only [hi, lo, mem_filter, mem_univ, true_and] at hr ⊢; omega
      · intro a ha b hb h
        have ha' := (mem_filter.mp ha).2.2; have hb' := (mem_filter.mp hb).2.2
        have hv := congrArg Fin.val h; ext; dsimp at hv; omega
      · intro r hr
        simp only [lo, mem_filter, mem_univ, true_and] at hr
        refine ⟨⟨2 * k - r.val, by omega⟩, by simp only [hi, mem_filter, mem_univ, true_and]; omega, ?_⟩
        ext; dsimp; omega
      · intro r _; exact (hpal r).symm
    let lo' := univ.filter (fun i : Fin (k + 1) => i.val % 2 = 1 ∧ i.val < k)
    let mid' := univ.filter (fun i : Fin (k + 1) => i.val % 2 = 1 ∧ i.val = k)
    have hpart' : univ.filter (fun i : Fin (k + 1) => i.val % 2 = 1) = lo' ∪ mid' := by
      ext i; simp only [lo', mid', mem_filter, mem_union, mem_univ, true_and]; omega
    have hd' : Disjoint lo' mid' := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [lo', mid', mem_filter, mem_univ, true_and] at h1 h2; omega
    rw [hpart', sum_union hd']
    have hL : ∑ i ∈ lo', (if i.val < k then 2 * W.w ⟨i.val, by omega⟩ else W.w ⟨k, by omega⟩) =
        2 * ∑ r ∈ lo, W.w r := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro i hi; simp only [lo', lo, mem_filter, mem_univ, true_and] at hi ⊢; exact hi
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin (2 * k + 1) => x.val) h)
      · intro r hr; simp only [lo, mem_filter, mem_univ, true_and] at hr
        exact ⟨⟨r.val, by omega⟩, by simp only [lo', mem_filter, mem_univ, true_and]; exact hr, by ext; rfl⟩
      · intro i hi; have hlt := (mem_filter.mp hi).2.2; simp [hlt]
    have hM : ∑ i ∈ mid', (if i.val < k then 2 * W.w ⟨i.val, by omega⟩ else W.w ⟨k, by omega⟩) =
        ∑ r ∈ mid, W.w r := by
      refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mid', mid, mem_filter, mem_univ, true_and] at hi ⊢; exact hi
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin (2 * k + 1) => x.val) h)
      · intro r hr; simp only [mid, mem_filter, mem_univ, true_and] at hr
        exact ⟨⟨r.val, by omega⟩, by simp only [mid', mem_filter, mem_univ, true_and]; exact hr, by ext; rfl⟩
      · intro i hi; have heq := (mem_filter.mp hi).2.2; simp [heq]
    have htot := W.sum_odd
    rw [hpart, sum_union hd2, sum_union hd1, hhi_eq] at htot
    rw [hL, hM]; linarith

/-- Partial-sum relation for palindromes: first half `D_r = D'_r / 2` (`r ≤ k`). -/
lemma partialAlt_palindrome_left (k : ℕ) (W : AltWeights (2 * k + 1))
    (hpal : ∀ i : Fin (2 * k + 1), W.w ⟨2 * k - i.val, by omega⟩ = W.w i)
    (r : ℕ) (hr : r ≤ k) :
    partialAlt W.w r = partialAlt (halfWeights k W hpal).w r / 2 := by
  have h2 : partialAlt (halfWeights k W hpal).w r = 2 * partialAlt W.w r := by
    unfold partialAlt
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi
    · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin (2 * k + 1) => x.val) h)
    · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj
      exact ⟨⟨j.val, by omega⟩, by simp only [mem_filter, mem_univ, true_and]; exact hj, by ext; rfl⟩
    · intro i hi
      have hlt : i.val < k := lt_of_lt_of_le (mem_filter.mp hi).2 hr
      simp only [halfWeights, hlt, ↓reduceIte]; split_ifs <;> ring
  linarith

/-- Reversal antisymmetry of alternating partial sums for palindromes:
`D_{2k+1-r} = -D_r` for all `r ≤ 2k + 1`. -/
lemma partialAlt_palindrome_sym (k : ℕ) (W : AltWeights (2 * k + 1))
    (hpal : ∀ i : Fin (2 * k + 1), W.w ⟨2 * k - i.val, by omega⟩ = W.w i)
    (r : ℕ) (hr : r ≤ 2 * k + 1) :
    partialAlt W.w (2 * k + 1 - r) = -partialAlt W.w r := by
  have hfull := partialAlt_full W
  unfold partialAlt at hfull ⊢
  let lo := univ.filter (fun j : Fin (2 * k + 1) => j.val < 2 * k + 1 - r)
  let hi := univ.filter (fun j : Fin (2 * k + 1) => 2 * k + 1 - r ≤ j.val)
  have hpart : univ.filter (fun j : Fin (2 * k + 1) => j.val < 2 * k + 1) = lo ∪ hi := by
    ext j; simp only [lo, hi, mem_filter, mem_union, mem_univ, true_and]; omega
  have hdisj : Disjoint lo hi := Finset.disjoint_left.mpr fun j h1 h2 => by
    simp only [lo, hi, mem_filter, mem_univ, true_and] at h1 h2; omega
  rw [hpart, sum_union hdisj] at hfull
  have hhi_eq : ∑ j ∈ hi, (if j.val % 2 = 0 then W.w j else -W.w j) =
      ∑ j ∈ univ.filter (fun j : Fin (2 * k + 1) => j.val < r),
        (if j.val % 2 = 0 then W.w j else -W.w j) := by
    refine Finset.sum_bij (fun j _ => ⟨2 * k - j.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro j hj; simp only [hi, mem_filter, mem_univ, true_and] at hj ⊢; omega
    · intro a _ b _ h; have hv := congrArg Fin.val h; ext; dsimp at hv; omega
    · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj
      exact ⟨⟨2 * k - j.val, by omega⟩, by simp only [hi, mem_filter, mem_univ, true_and]; omega, by ext; dsimp; omega⟩
    · intro j _
      have hpar : ((2 * k - j.val) % 2 = 0) ↔ (j.val % 2 = 0) := by omega
      simp only [hpar, hpal j]
  change (∑ j ∈ lo, _) = -(∑ j ∈ univ.filter (fun j : Fin (2 * k + 1) => j.val < r), _)
  linarith

/-- **Palindrome reduction** (`paper.tex` Section 2):
`u X^c u^*` satisfies `(D)` if and only if the half-word `u X^{c/2}` satisfies `(D)`. -/
theorem palindrome_condD_iff (k : ℕ) (W : AltWeights (2 * k + 1))
    (hpal : ∀ i : Fin (2 * k + 1), W.w ⟨2 * k - i.val, by omega⟩ = W.w i) :
    CondD W.w ↔ CondD (halfWeights k W hpal).w := by
  constructor
  · intro hD r hr1 hrk
    have hL := partialAlt_palindrome_left k W hpal r (by omega)
    have h := hD r hr1 (by omega)
    constructor
    · intro hodd; linarith [h.1 hodd]
    · intro hev; linarith [h.2 hev]
  · intro hD r hr1 hrM
    by_cases hle : r ≤ k
    · rw [partialAlt_palindrome_left k W hpal r hle]
      have h := hD r hr1 (by omega)
      constructor
      · intro hodd; linarith [h.1 hodd]
      · intro hev; linarith [h.2 hev]
    · by_cases heq : r = k + 1
      · subst heq
        have hs := partialAlt_step W.w k (by omega)
        have hhalf_step := partialAlt_step (halfWeights k W hpal).w k (by omega)
        rw [partialAlt_full (halfWeights k W hpal)] at hhalf_step
        have hwk : (halfWeights k W hpal).w ⟨k, by omega⟩ = W.w ⟨k, by omega⟩ := by
          simp [halfWeights]
        rw [hwk] at hhalf_step
        have hleft := partialAlt_palindrome_left k W hpal k le_rfl
        have hval : partialAlt W.w (k + 1) =
            (if k % 2 = 0 then W.w ⟨k, by omega⟩ else -W.w ⟨k, by omega⟩) / 2 := by
          split_ifs at hs hhalf_step ⊢ <;> linarith
        rw [hval]
        constructor
        · intro hodd
          have hk0 : k % 2 = 0 := by omega
          simp only [hk0, ↓reduceIte]; linarith [W.pos ⟨k, by omega⟩]
        · intro hev
          have hk1 : ¬(k % 2 = 0) := by omega
          simp only [hk1, ↓reduceIte]; linarith [W.pos ⟨k, by omega⟩]
      · set s := 2 * k + 1 - r
        have hs1 : 1 ≤ s := by omega
        have hsk : s < k + 1 := by omega
        have hsym := partialAlt_palindrome_sym k W hpal s (by omega)
        rw [show 2 * k + 1 - s = r by omega] at hsym
        rw [hsym, partialAlt_palindrome_left k W hpal s (by omega)]
        have h := hD s hs1 hsk
        constructor
        · intro hodd; linarith [h.2 (by omega)]
        · intro hev; linarith [h.1 (by omega)]

/-! ### Part 2: Drury (2009) correspondence (`prop:drury`) -/

/-- Prefix sum of even-indexed (`A`) weights before index `k`. -/
def alphaPref {m : ℕ} (w : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ univ.filter (fun r : Fin m => r.val % 2 = 0 ∧ r.val < k), w r

/-- Prefix sum of odd-indexed (`B`) weights before index `k`. -/
def betaPref {m : ℕ} (w : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ univ.filter (fun r : Fin m => r.val % 2 = 1 ∧ r.val < k), w r

/-- Suffix sum of even-indexed (`A`) weights from index `k` onward. -/
def alphaSuff {m : ℕ} (w : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ univ.filter (fun r : Fin m => r.val % 2 = 0 ∧ k ≤ r.val), w r

/-- Suffix sum of odd-indexed (`B`) weights from index `k` onward. -/
def betaSuff {m : ℕ} (w : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ univ.filter (fun r : Fin m => r.val % 2 = 1 ∧ k ≤ r.val), w r

lemma partialAlt_eq_pref_diff {m : ℕ} (w : Fin m → ℝ) (k : ℕ) :
    partialAlt w k = alphaPref w k - betaPref w k := by
  unfold partialAlt alphaPref betaPref
  let e := univ.filter (fun r : Fin m => r.val % 2 = 0 ∧ r.val < k)
  let o := univ.filter (fun r : Fin m => r.val % 2 = 1 ∧ r.val < k)
  have hpart : univ.filter (fun r : Fin m => r.val < k) = e ∪ o := by
    ext r; simp only [e, o, mem_filter, mem_union, mem_univ, true_and]; omega
  have hdisj : Disjoint e o := Finset.disjoint_left.mpr fun r h1 h2 => by
    simp only [e, o, mem_filter, mem_univ, true_and] at h1 h2; omega
  rw [hpart, sum_union hdisj]
  have he : ∑ r ∈ e, (if r.val % 2 = 0 then w r else -w r) = ∑ r ∈ e, w r :=
    sum_congr rfl fun r hr => ite_eq_left (mem_filter.mp hr).2.1
  have ho : ∑ r ∈ o, (if r.val % 2 = 0 then w r else -w r) = -∑ r ∈ o, w r := by
    calc ∑ r ∈ o, (if r.val % 2 = 0 then w r else -w r)
        = ∑ r ∈ o, (-w r) := sum_congr rfl fun r hr => ite_eq_right (by have := (mem_filter.mp hr).2.1; omega)
      _ = -∑ r ∈ o, w r := sum_neg_distrib _
  rw [he, ho]; ring

lemma pref_add_suff_eq_one {m : ℕ} (W : AltWeights m) (k : ℕ) :
    alphaPref W.w k + alphaSuff W.w k = 1 ∧ betaPref W.w k + betaSuff W.w k = 1 := by
  have aux : ∀ p : ℕ,
      (∑ r ∈ univ.filter (fun r : Fin m => r.val % 2 = p ∧ r.val < k), W.w r) +
      (∑ r ∈ univ.filter (fun r : Fin m => r.val % 2 = p ∧ k ≤ r.val), W.w r) =
      ∑ r ∈ univ.filter (fun r : Fin m => r.val % 2 = p), W.w r := by
    intro p
    rw [← sum_union (Finset.disjoint_left.mpr fun r h1 h2 => by
      simp only [mem_filter, mem_univ, true_and] at h1 h2; omega)]
    congr 1; ext r; simp only [mem_filter, mem_union, mem_univ, true_and]; omega
  exact ⟨by simpa [alphaPref, alphaSuff, W.sum_even] using aux 0,
         by simpa [betaPref, betaSuff, W.sum_odd] using aux 1⟩

/-- Exact prefix-to-suffix identities from `prop:drury`:
- `P_j - Q_{j-1} = ∑_{i ≥ j} β_i - ∑_{i > j} α_i` (at `k = 2j - 1`),
- `Q_j - P_j = ∑_{i > j} α_i - ∑_{i > j} β_i` (at `k = 2j`). -/
theorem drury_suffix_identities {m : ℕ} (W : AltWeights m) (k : ℕ) :
    alphaPref W.w k - betaPref W.w k = betaSuff W.w k - alphaSuff W.w k ∧
    betaPref W.w k - alphaPref W.w k = alphaSuff W.w k - betaSuff W.w k := by
  obtain ⟨hA, hB⟩ := pref_add_suff_eq_one W k
  constructor <;> linarith

/-- Drury's (2009) alternating suffix-sum condition (`prop:drury`, Tables 1 & 2 of Drury 2009). -/
def CondDrurySuffix {m : ℕ} (w : Fin m → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < m →
    (k % 2 = 1 → alphaSuff w k ≤ betaSuff w k) ∧
    (k % 2 = 0 → betaSuff w k ≤ alphaSuff w k)

/-- **Proposition (`prop:drury`, unified)**: `CondD W.w ↔ CondDrurySuffix W.w`. -/
theorem condD_iff_condDrurySuffix {m : ℕ} (W : AltWeights m) :
    CondD W.w ↔ CondDrurySuffix W.w := by
  refine forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  have hEq : partialAlt W.w k = betaSuff W.w k - alphaSuff W.w k := by
    rw [partialAlt_eq_pref_diff, (drury_suffix_identities W k).1]
  rw [hEq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => by linarith [h1 h], fun h => by linarith [h2 h]⟩,
         fun ⟨h1, h2⟩ => ⟨fun h => by linarith [h1 h], fun h => by linarith [h2 h]⟩⟩

/-- **Proposition (`prop:drury`, explicit `(P_j, Q_j)` form for even `m = 2r`)**:
`CondD` holds iff `Q_{j-1} ≤ P_j` (`1 ≤ j ≤ r`) and `P_j ≤ Q_j` (`1 ≤ j < r`). -/
theorem condD_iff_drury_even {r : ℕ} (W : AltWeights (2 * r)) :
    CondD W.w ↔
      (∀ j : ℕ, 1 ≤ j → j ≤ r → betaPref W.w (2 * j - 1) ≤ alphaPref W.w (2 * j - 1)) ∧
      (∀ j : ℕ, 1 ≤ j → j < r → alphaPref W.w (2 * j) ≤ betaPref W.w (2 * j)) := by
  constructor
  · intro hD
    refine ⟨fun j hj1 hjr => ?_, fun j hj1 hjr => ?_⟩
    · have h := (hD (2 * j - 1) (by omega) (by omega)).1 (by omega)
      rw [partialAlt_eq_pref_diff] at h; linarith
    · have h := (hD (2 * j) (by omega) (by omega)).2 (by omega)
      rw [partialAlt_eq_pref_diff] at h; linarith
  · rintro ⟨hodd, hev⟩ k hk1 hkm
    rw [partialAlt_eq_pref_diff]
    constructor
    · intro hk
      have h := hodd ((k + 1) / 2) (by omega) (by omega)
      rw [show 2 * ((k + 1) / 2) - 1 = k by omega] at h; linarith
    · intro hk
      have h := hev (k / 2) (by omega) (by omega)
      rw [show 2 * (k / 2) = k by omega] at h; linarith

/-- **Proposition (`prop:drury`, explicit `(P_j, Q_j)` form for odd `m = 2r - 1`)**:
`CondD` holds iff `Q_{j-1} ≤ P_j` (`1 ≤ j < r`) and `P_j ≤ Q_j` (`1 ≤ j < r`). -/
theorem condD_iff_drury_odd {r : ℕ} (hr : 1 ≤ r) (W : AltWeights (2 * r - 1)) :
    CondD W.w ↔
      (∀ j : ℕ, 1 ≤ j → j < r → betaPref W.w (2 * j - 1) ≤ alphaPref W.w (2 * j - 1)) ∧
      (∀ j : ℕ, 1 ≤ j → j < r → alphaPref W.w (2 * j) ≤ betaPref W.w (2 * j)) := by
  constructor
  · intro hD
    refine ⟨fun j hj1 hjr => ?_, fun j hj1 hjr => ?_⟩
    · have h := (hD (2 * j - 1) (by omega) (by omega)).1 (by omega)
      rw [partialAlt_eq_pref_diff] at h; linarith
    · have h := (hD (2 * j) (by omega) (by omega)).2 (by omega)
      rw [partialAlt_eq_pref_diff] at h; linarith
  · rintro ⟨hodd, hev⟩ k hk1 hkm
    rw [partialAlt_eq_pref_diff]
    constructor
    · intro hk
      have h := hodd ((k + 1) / 2) (by omega) (by omega)
      rw [show 2 * ((k + 1) / 2) - 1 = k by omega] at h; linarith
    · intro hk
      have h := hev (k / 2) (by omega) (by omega)
      rw [show 2 * (k / 2) = k by omega] at h; linarith

/-! ### Part 3: Exact 13 four-decimal target thresholds of Table 1 (`tab:certs13`) -/

/-- Target-parameterized exact integer Sylvester certificate proving
`‖W v‖ / ‖v‖ > (tNum / tDen) * ‖O‖_op` for `A, B ∈ S_3^{++}(ℝ)`. -/
def CertTargetValid (A B : Matrix (Fin 3) (Fin 3) ℤ) (blocks : List (Bool × ℕ)) (p q : ℕ)
    (v : Fin 3 → ℤ) (tNum tDen : ℤ) : Prop :=
  let W := evalWord3Z A B blocks
  let O := mul3Z (pow3Z A p) (pow3Z B q)
  let OtO := mul3Z (fun i j => O j i) O
  let lhs := tDen ^ 2 * normSq3Z (mv3Z W v)
  let rhs := tNum ^ 2 * normSq3Z v
  let gap := fun i j => (if i = j then lhs else 0) - rhs * OtO i j
  isSPD3Z A ∧ isSPD3Z B ∧ 0 < normSq3Z v ∧ 0 < tNum ∧ 0 < tDen ∧ isSPD3Z gap

/-- Soundness of `CertTargetValid`: for all `x ≠ 0`,
`(tNum / tDen)^2 * (‖O x‖^2 / ‖x‖^2) < ‖W v‖^2 / ‖v‖^2`. -/
theorem certTargetValid_sound {A B : Matrix (Fin 3) (Fin 3) ℤ} {blocks : List (Bool × ℕ)}
    {p q : ℕ} {v : Fin 3 → ℤ} {tNum tDen : ℤ}
    (hc : CertTargetValid A B blocks p q v tNum tDen) :
    (∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < ∑ i, x i * ∑ j, toReal3 A i j * x j) ∧
    (∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < ∑ i, x i * ∑ j, toReal3 B i j * x j) ∧
    (0 < ∑ i : Fin 3, ((v i : ℝ)) ^ 2) ∧
    (∀ x : Fin 3 → ℝ, x ≠ 0 →
      ((tNum : ℝ) / (tDen : ℝ)) ^ 2 *
        ((∑ i, (∑ j, toReal3 (mul3Z (pow3Z A p) (pow3Z B q)) i j * x j) ^ 2) /
         (∑ i, (x i) ^ 2)) <
      (∑ i, (∑ j, toReal3 (evalWord3Z A B blocks) i j * (v j : ℝ)) ^ 2) /
        (∑ i, ((v i : ℝ)) ^ 2)) := by
  rcases hc with ⟨hA, hB, hv, _, htDen, hgap⟩
  have hvR : 0 < ∑ i : Fin 3, ((v i : ℝ)) ^ 2 := by
    have : (0 : ℝ) < ((normSq3Z v : ℤ) : ℝ) := by exact_mod_cast hv
    simpa [normSq3Z, dot3Z, Fin.sum_univ_three, sq] using this
  have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDen
  refine ⟨isSPD3Z_implies_posDef A hA, isSPD3Z_implies_posDef B hB, hvR, fun x hx => ?_⟩
  have hxR : 0 < ∑ i : Fin 3, (x i) ^ 2 := by
    by_contra h; push Not at h
    have h0 := le_antisymm h (sum_nonneg fun i _ => sq_nonneg (x i))
    exact hx (funext fun i => sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (x k)).mp h0 i (mem_univ i)))
  have hpd := isSPD3Z_implies_posDef _ hgap x hx
  set W := evalWord3Z A B blocks
  set O := mul3Z (pow3Z A p) (pow3Z B q)
  set lhs : ℤ := tDen ^ 2 * normSq3Z (mv3Z W v)
  set rhs : ℤ := tNum ^ 2 * normSq3Z v
  have hid : ∑ i : Fin 3, x i * ∑ j : Fin 3, (((if i = j then lhs else 0) -
        rhs * (O 0 i * O 0 j + O 1 i * O 1 j + O 2 i * O 2 j) : ℤ) : ℝ) * x j =
      (lhs : ℝ) * ∑ i : Fin 3, (x i) ^ 2 -
      (rhs : ℝ) * ∑ i : Fin 3, (∑ j : Fin 3, (O i j : ℝ) * x j) ^ 2 := by
    simp only [Fin.sum_univ_three, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_ite, Int.cast_zero, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    ring
  change 0 < ∑ i : Fin 3, x i * ∑ j : Fin 3, (((if i = j then lhs else 0) -
        rhs * (O 0 i * O 0 j + O 1 i * O 1 j + O 2 i * O 2 j) : ℤ) : ℝ) * x j at hpd
  rw [hid] at hpd
  have hmul : (rhs : ℝ) * ∑ i : Fin 3, (∑ j : Fin 3, (O i j : ℝ) * x j) ^ 2 <
      (lhs : ℝ) * ∑ i : Fin 3, (x i) ^ 2 := sub_pos.mp hpd
  have hWcast : (lhs : ℝ) = (tDen : ℝ) ^ 2 *
      ∑ i : Fin 3, (∑ j : Fin 3, toReal3 W i j * (v j : ℝ)) ^ 2 := by
    simp [lhs, normSq3Z, dot3Z, mv3Z, toReal3, Fin.sum_univ_three, sq]
  have hRcast : (rhs : ℝ) = (tNum : ℝ) ^ 2 * ∑ i : Fin 3, ((v i : ℝ)) ^ 2 := by
    simp [rhs, normSq3Z, dot3Z, Fin.sum_univ_three, sq]
  rw [hWcast, hRcast] at hmul
  have hden : 0 < (tDen : ℝ) ^ 2 * (∑ i : Fin 3, (x i) ^ 2) * (∑ i : Fin 3, ((v i : ℝ)) ^ 2) := by
    positivity
  have hrewrite :
      ((tNum : ℝ) / (tDen : ℝ)) ^ 2 *
        ((∑ i, (∑ j, toReal3 O i j * x j) ^ 2) / (∑ i, (x i) ^ 2)) =
      ((tNum : ℝ) ^ 2 * (∑ i : Fin 3, ((v i : ℝ)) ^ 2) *
        (∑ i, (∑ j, (O i j : ℝ) * x j) ^ 2)) /
        ((tDen : ℝ) ^ 2 * (∑ i : Fin 3, (x i) ^ 2) * (∑ i : Fin 3, ((v i : ℝ)) ^ 2)) := by
    field_simp [htDenR.ne', hxR.ne', hvR.ne']; rfl
  have hrewrite2 :
      (∑ i, (∑ j, toReal3 W i j * (v j : ℝ)) ^ 2) / (∑ i, ((v i : ℝ)) ^ 2) =
      ((tDen : ℝ) ^ 2 * (∑ i, (∑ j, toReal3 W i j * (v j : ℝ)) ^ 2) *
        (∑ i : Fin 3, (x i) ^ 2)) /
        ((tDen : ℝ) ^ 2 * (∑ i : Fin 3, (x i) ^ 2) * (∑ i : Fin 3, ((v i : ℝ)) ^ 2)) := by
    field_simp [htDenR.ne', hxR.ne', hvR.ne']
  rw [hrewrite, hrewrite2]
  exact div_lt_div_of_pos_right hmul hden

/-- Shared 3-matrix target certificate used for `cor:deg222` (comparing `W` against `O`). -/
def CertPairTargetValid (A B W O : Matrix (Fin 3) (Fin 3) ℤ)
    (v : Fin 3 → ℤ) (tNum tDen : ℤ) : Prop :=
  let OtO := mul3Z (fun i j => O j i) O
  let lhs := tDen ^ 2 * normSq3Z (mv3Z W v)
  let rhs := tNum ^ 2 * normSq3Z v
  let gap := fun i j => (if i = j then lhs else 0) - rhs * OtO i j
  isSPD3Z A ∧ isSPD3Z B ∧ 0 < normSq3Z v ∧ 0 < tNum ∧ 0 < tDen ∧ isSPD3Z gap

private theorem certPairTargetValid_ratio {A B W O : Matrix (Fin 3) (Fin 3) ℤ}
    {v : Fin 3 → ℤ} {tNum tDen : ℤ}
    (hc : CertPairTargetValid A B W O v tNum tDen) :
    ∀ x : Fin 3 → ℝ, x ≠ 0 →
      ((tNum : ℝ) / (tDen : ℝ)) ^ 2 *
        ((∑ i, (∑ j, toReal3 O i j * x j) ^ 2) / (∑ i, (x i) ^ 2)) <
      (∑ i, (∑ j, toReal3 W i j * (v j : ℝ)) ^ 2) / (∑ i, ((v i : ℝ)) ^ 2) := by
  rcases hc with ⟨_, _, hv, _, htDen, hgap⟩
  have hvR : 0 < ∑ i : Fin 3, ((v i : ℝ)) ^ 2 := by
    have : (0 : ℝ) < ((normSq3Z v : ℤ) : ℝ) := by exact_mod_cast hv
    simpa [normSq3Z, dot3Z, Fin.sum_univ_three, sq] using this
  have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDen
  intro x hx
  have hxR : 0 < ∑ i : Fin 3, (x i) ^ 2 := by
    by_contra h; push Not at h
    have h0 := le_antisymm h (sum_nonneg fun i _ => sq_nonneg (x i))
    exact hx (funext fun i => sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (x k)).mp h0 i (mem_univ i)))
  have hpd := isSPD3Z_implies_posDef _ hgap x hx
  set lhs : ℤ := tDen ^ 2 * normSq3Z (mv3Z W v)
  set rhs : ℤ := tNum ^ 2 * normSq3Z v
  have hid : ∑ i : Fin 3, x i * ∑ j : Fin 3, (((if i = j then lhs else 0) -
        rhs * (O 0 i * O 0 j + O 1 i * O 1 j + O 2 i * O 2 j) : ℤ) : ℝ) * x j =
      (lhs : ℝ) * ∑ i : Fin 3, (x i) ^ 2 -
      (rhs : ℝ) * ∑ i : Fin 3, (∑ j : Fin 3, (O i j : ℝ) * x j) ^ 2 := by
    simp only [Fin.sum_univ_three, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_ite, Int.cast_zero, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    ring
  change 0 < ∑ i : Fin 3, x i * ∑ j : Fin 3, (((if i = j then lhs else 0) -
        rhs * (O 0 i * O 0 j + O 1 i * O 1 j + O 2 i * O 2 j) : ℤ) : ℝ) * x j at hpd
  rw [hid] at hpd
  have hmul : (rhs : ℝ) * ∑ i : Fin 3, (∑ j : Fin 3, (O i j : ℝ) * x j) ^ 2 <
      (lhs : ℝ) * ∑ i : Fin 3, (x i) ^ 2 := sub_pos.mp hpd
  have hWcast : (lhs : ℝ) = (tDen : ℝ) ^ 2 *
      ∑ i : Fin 3, (∑ j : Fin 3, toReal3 W i j * (v j : ℝ)) ^ 2 := by
    simp [lhs, normSq3Z, dot3Z, mv3Z, toReal3, Fin.sum_univ_three, sq]
  have hRcast : (rhs : ℝ) = (tNum : ℝ) ^ 2 * ∑ i : Fin 3, ((v i : ℝ)) ^ 2 := by
    simp [rhs, normSq3Z, dot3Z, Fin.sum_univ_three, sq]
  rw [hWcast, hRcast] at hmul
  have hden : 0 < (tDen : ℝ) ^ 2 * (∑ i : Fin 3, (x i) ^ 2) * (∑ i : Fin 3, ((v i : ℝ)) ^ 2) := by
    positivity
  have h1 :
      ((tNum : ℝ) / (tDen : ℝ)) ^ 2 *
        ((∑ i, (∑ j, toReal3 O i j * x j) ^ 2) / (∑ i, (x i) ^ 2)) =
      ((tNum : ℝ) ^ 2 * (∑ i : Fin 3, ((v i : ℝ)) ^ 2) *
        (∑ i, (∑ j, (O i j : ℝ) * x j) ^ 2)) /
        ((tDen : ℝ) ^ 2 * (∑ i : Fin 3, (x i) ^ 2) * (∑ i : Fin 3, ((v i : ℝ)) ^ 2)) := by
    field_simp [htDenR.ne', hxR.ne', hvR.ne']; rfl
  have h2 :
      (∑ i, (∑ j, toReal3 W i j * (v j : ℝ)) ^ 2) / (∑ i, ((v i : ℝ)) ^ 2) =
      ((tDen : ℝ) ^ 2 * (∑ i, (∑ j, toReal3 W i j * (v j : ℝ)) ^ 2) *
        (∑ i : Fin 3, (x i) ^ 2)) /
        ((tDen : ℝ) ^ 2 * (∑ i : Fin 3, (x i) ^ 2) * (∑ i : Fin 3, ((v i : ℝ)) ^ 2)) := by
    field_simp [htDenR.ne', hxR.ne', hvR.ne']
  rw [h1, h2]
  exact div_lt_div_of_pos_right hmul hden

local macro "check_cert_target" : tactic =>
  `(tactic| (unfold CertTargetValid isSPD3Z
             norm_num [mat3, vec3, normSq3Z, dot3Z, mv3Z, evalWord3Z, pow3Z, mul3Z, eye3Z, Fin.sum_univ_three]))

theorem cert_t_A2BAB :
    CertTargetValid (mat3 1000 0 0  0 100 0  0 0 1)
      (mat3 24 18 (-18)  18 1021 979  (-18) 979 1021)
      [(false, 2), (true, 1), (false, 1), (true, 1)] 3 2 (vec3 18 82 54) 10682 10000 := by
  check_cert_target

theorem cert_t_A3BAB :
    CertTargetValid (mat3 1000 0 0  0 250 0  0 0 1)
      (mat3 54 48 (-48)  48 1051 949  (-48) 949 1051)
      [(false, 3), (true, 1), (false, 1), (true, 1)] 4 2 (vec3 18 84 51) 14412 10000 := by
  check_cert_target

theorem cert_t_A2BAB2 :
    CertTargetValid (mat3 3000 0 0  0 1000 0  0 0 3)
      (mat3 204 198 (-198)  198 1201 799  (-198) 799 1201)
      [(false, 2), (true, 1), (false, 1), (true, 2)] 3 3 (vec3 14 82 55) 11034 10000 := by
  check_cert_target

theorem cert_t_A4BAB :
    CertTargetValid (mat3 3000 0 0  0 1000 0  0 0 3)
      (mat3 54 48 (-48)  48 1051 949  (-48) 949 1051)
      [(false, 4), (true, 1), (false, 1), (true, 1)] 5 2 (vec3 15 82 55) 18568 10000 := by
  check_cert_target

theorem cert_t_A3BA2B :
    CertTargetValid (mat3 10000 0 0  0 1000 0  0 0 1)
      (mat3 24 18 (-18)  18 10021 9979  (-18) 9979 10021)
      [(false, 3), (true, 1), (false, 2), (true, 1)] 5 2 (vec3 17 81 56) 10634 10000 := by
  check_cert_target

theorem cert_t_A3BABA :
    CertTargetValid (mat3 3000000 0 0  0 100000 0  0 0 3)
      (mat3 204 198 (-198)  198 1000201 999799  (-198) 999799 1000201)
      [(false, 3), (true, 1), (false, 1), (true, 1), (false, 1)] 5 2 (vec3 18 98 0) 11023 10000 := by
  check_cert_target

theorem cert_t_A3BAB2 :
    CertTargetValid (mat3 3000 0 0  0 1000 0  0 0 3)
      (mat3 204 198 (-198)  198 1201 799  (-198) 799 1201)
      [(false, 3), (true, 1), (false, 1), (true, 2)] 4 3 (vec3 16 84 52) 15935 10000 := by
  check_cert_target

theorem cert_t_A3B2AB :
    CertTargetValid (mat3 1000 0 0  0 25 0  0 0 1)
      (mat3 9 3 (-3)  3 1006 994  (-3) 994 1006)
      [(false, 3), (true, 2), (false, 1), (true, 1)] 4 3 (vec3 32 77 55) 11706 10000 := by
  check_cert_target

theorem cert_t_A2BA2B2 :
    CertTargetValid (mat3 1000 0 0  0 125 0  0 0 1)
      (mat3 54 48 (-48)  48 1051 949  (-48) 949 1051)
      [(false, 2), (true, 1), (false, 2), (true, 2)] 4 3 (vec3 17 84 51) 12022 10000 := by
  check_cert_target

theorem cert_t_A2BABAB :
    CertTargetValid (mat3 3000 0 0  0 200 0  0 0 3)
      (mat3 24 18 (-18)  18 1021 979  (-18) 979 1021)
      [(false, 2), (true, 1), (false, 1), (true, 1), (false, 1), (true, 1)] 4 3 (vec3 10 78 62) 12857 10000 := by
  check_cert_target

theorem cert_t_A2BAB2A :
    CertTargetValid (mat3 3000 0 0  0 200 0  0 0 3)
      (mat3 24 18 (-18)  18 1021 979  (-18) 979 1021)
      [(false, 2), (true, 1), (false, 1), (true, 2), (false, 1)] 4 3 (vec3 18 98 1) 13430 10000 := by
  check_cert_target

theorem cert_t_ABA2BAB :
    CertTargetValid (mat3 300000000 0 0  0 100000 0  0 0 3)
      (mat3 2004 1998 (-1998)  1998 100002001 99997999  (-1998) 99997999 100002001)
      [(false, 1), (true, 1), (false, 2), (true, 1), (false, 1), (true, 1)] 4 3 (vec3 4 75 66) 15321 10000 := by
  check_cert_target

theorem cert_t_ABAB3A :
    CertTargetValid (mat3 24 18 (-18)  18 100021 99979  (-18) 99979 100021)
      (mat3 100000 0 0  0 200 0  0 0 1)
      [(false, 1), (true, 1), (false, 1), (true, 3), (false, 1)] 3 4 (vec3 68 63 (-38)) 14629 10000 := by
  check_cert_target

/-! ### Part 4: Multi-matrix `m = 3` exact witnesses (`thm:m3-fail` & `cor:deg222`) -/

def mat2 (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => match i.val, j.val with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | _, _ => d

def mul2Z (A B : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j

def tr2Z (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ := M 0 0 + M 1 1

def frobSq2Z (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2

def det2Z (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ := M 0 0 * M 1 1 - M 0 1 * M 1 0

def isSPD2Z (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  M 0 1 = M 1 0 ∧ 0 < M 0 0 ∧ 0 < det2Z M

/-- Soundness of the `2×2` integer Sylvester criterion over `ℝ² \ {0}`. -/
theorem isSPD2Z_implies_posDef (M : Matrix (Fin 2) (Fin 2) ℤ) (h : isSPD2Z M)
    (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    0 < ∑ i : Fin 2, x i * ∑ j : Fin 2, (M i j : ℝ) * x j := by
  rcases h with ⟨hsym, ha, hdet⟩
  have hsymR : (M 1 0 : ℝ) = (M 0 1 : ℝ) := by exact_mod_cast hsym.symm
  have haR : (0 : ℝ) < (M 0 0 : ℝ) := by exact_mod_cast ha
  have hdR : (0 : ℝ) < (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) ^ 2 := by
    have : (0 : ℝ) < ((det2Z M : ℤ) : ℝ) := by exact_mod_cast hdet
    simpa [det2Z, hsym, sq] using this
  have hq : ∑ i : Fin 2, x i * ∑ j : Fin 2, (M i j : ℝ) * x j =
      (M 0 0 : ℝ) * (x 0) ^ 2 + 2 * (M 0 1 : ℝ) * x 0 * x 1 + (M 1 1 : ℝ) * (x 1) ^ 2 := by
    simp only [Fin.sum_univ_two, hsymR]; ring
  rw [hq]
  have hid : (M 0 0 : ℝ) * ((M 0 0 : ℝ) * (x 0) ^ 2 + 2 * (M 0 1 : ℝ) * x 0 * x 1 +
        (M 1 1 : ℝ) * (x 1) ^ 2) =
      ((M 0 0 : ℝ) * x 0 + (M 0 1 : ℝ) * x 1) ^ 2 +
      ((M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) ^ 2) * (x 1) ^ 2 := by ring
  have hpos : 0 < ((M 0 0 : ℝ) * x 0 + (M 0 1 : ℝ) * x 1) ^ 2 +
      ((M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) ^ 2) * (x 1) ^ 2 := by
    by_contra hc; push Not at hc
    have ht1 : ((M 0 0 : ℝ) * x 0 + (M 0 1 : ℝ) * x 1) ^ 2 = 0 := by nlinarith [sq_nonneg ((M 0 0 : ℝ) * x 0 + (M 0 1 : ℝ) * x 1), sq_nonneg (x 1)]
    have ht2 : ((M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) ^ 2) * (x 1) ^ 2 = 0 := by nlinarith [sq_nonneg ((M 0 0 : ℝ) * x 0 + (M 0 1 : ℝ) * x 1), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht2).resolve_left hdR.ne')
    have hlin := sq_eq_zero_iff.mp ht1; rw [hx1, mul_zero, add_zero] at hlin
    have hx0 : x 0 = 0 := (mul_eq_zero.mp hlin).resolve_left haR.ne'
    exact hx (by ext i; fin_cases i <;> assumption)
  nlinarith

/-- **`thm:m3-fail`(a)**: `m = 3, p = q = r = 1` over `S_2^{++}(ℤ)`. All 6 permutations share
trace `209`, while squared Frobenius norms split into `36461` vs `2660861` (ratio `> 72`). -/
theorem m3_perm_norm_fail :
    let A := mat2 1 0 0 10
    let B := mat2 10 9 9 10
    let C := mat2 10 (-9) (-9) 10
    isSPD2Z A ∧ isSPD2Z B ∧ isSPD2Z C ∧
    tr2Z (mul2Z (mul2Z A B) C) = 209 ∧
    tr2Z (mul2Z (mul2Z C B) A) = 209 ∧
    tr2Z (mul2Z (mul2Z B C) A) = 209 ∧
    tr2Z (mul2Z (mul2Z A C) B) = 209 ∧
    tr2Z (mul2Z (mul2Z C A) B) = 209 ∧
    tr2Z (mul2Z (mul2Z B A) C) = 209 ∧
    frobSq2Z (mul2Z (mul2Z A B) C) = 36461 ∧
    frobSq2Z (mul2Z (mul2Z C B) A) = 36461 ∧
    frobSq2Z (mul2Z (mul2Z B C) A) = 36461 ∧
    frobSq2Z (mul2Z (mul2Z A C) B) = 36461 ∧
    frobSq2Z (mul2Z (mul2Z C A) B) = 2660861 ∧
    frobSq2Z (mul2Z (mul2Z B A) C) = 2660861 ∧
    (72 : ℚ) < (2660861 : ℚ) / (36461 : ℚ) := by
  norm_num [isSPD2Z, det2Z, tr2Z, frobSq2Z, mul2Z, mat2]

/-- **`thm:m3-fail`(c)**: negative traces over `S_2^{++}(ℚ)` (matrices scaled by `1/10`):
`tr(ABC) = -309/500 < 0` and `tr(A^2 B^2 C^2) = -6760819/500000 < 0`. -/
theorem m3_negative_trace :
    let A := mat2 11 0 0 1
    let B := mat2 11 10 10 11
    let C := mat2 11 (-20) (-20) 41
    isSPD2Z A ∧ isSPD2Z B ∧ isSPD2Z C ∧
    (tr2Z (mul2Z (mul2Z A B) C) : ℚ) / (10 : ℚ) ^ 3 = -309 / 500 ∧
    (tr2Z (mul2Z (mul2Z (mul2Z A A) (mul2Z B B)) (mul2Z C C)) : ℚ) / (10 : ℚ) ^ 6 = -6760819 / 500000 ∧
    (tr2Z (mul2Z (mul2Z A B) C) : ℚ) / (10 : ℚ) ^ 3 < 0 ∧
    (tr2Z (mul2Z (mul2Z (mul2Z A A) (mul2Z B B)) (mul2Z C C)) : ℚ) / (10 : ℚ) ^ 6 < 0 := by
  norm_num [isSPD2Z, det2Z, tr2Z, mul2Z, mat2]

/-- **`thm:m3-fail`(d)**: single `S_2^{++}(ℤ)` triple refuting `(ABC)^2`, `ABCCBA`, and `ABACBC`
against all 6 ordered traces (`634`) and against `‖A^2B^2C^2‖_F^2 = 1829320` (with equal det).
Note: `‖C^2A^2B^2‖_F^2 = 1474759240` strictly exceeds all three unordered words. -/
theorem m3_deg222_s2_fail :
    let A := mat2 5 1 1 1
    let B := mat2 4 2 2 5
    let C := mat2 5 (-4) (-4) 5
    let A2 := mul2Z A A; let B2 := mul2Z B B; let C2 := mul2Z C C
    let ordAABBCC := mul2Z (mul2Z A2 B2) C2
    let wABC2 := mul2Z (mul2Z (mul2Z A B) C) (mul2Z (mul2Z A B) C)
    let wABCCBA := mul2Z (mul2Z (mul2Z (mul2Z (mul2Z A B) C) C) B) A
    let wABACBC := mul2Z (mul2Z (mul2Z (mul2Z (mul2Z A B) A) C) B) C
    isSPD2Z A ∧ isSPD2Z B ∧ isSPD2Z C ∧
    det2Z A = 4 ∧ det2Z B = 16 ∧ det2Z C = 9 ∧
    tr2Z ordAABBCC = 634 ∧
    tr2Z (mul2Z (mul2Z B2 C2) A2) = 634 ∧
    tr2Z (mul2Z (mul2Z C2 A2) B2) = 634 ∧
    tr2Z (mul2Z (mul2Z C2 B2) A2) = 634 ∧
    tr2Z (mul2Z (mul2Z A2 C2) B2) = 634 ∧
    tr2Z (mul2Z (mul2Z B2 A2) C2) = 634 ∧
    frobSq2Z ordAABBCC = 1829320 ∧
    frobSq2Z (mul2Z (mul2Z C2 A2) B2) = 1474759240 ∧
    tr2Z wABC2 = 2569 ∧ frobSq2Z wABC2 = 6773434 ∧
    tr2Z wABCCBA = 2794 ∧ frobSq2Z wABCCBA = 7142884 ∧
    tr2Z wABACBC = 6665 ∧ frobSq2Z wABACBC = 157032122 ∧
    det2Z wABC2 = det2Z ordAABBCC ∧
    det2Z wABCCBA = det2Z ordAABBCC ∧
    det2Z wABACBC = det2Z ordAABBCC := by
  norm_num [isSPD2Z, det2Z, tr2Z, frobSq2Z, mul2Z, mat2]

/-- **`cor:deg222`(b)**: pairwise distinct rational `S_3^{++}(ℚ)` triple (scaled by `1000`)
such that `A^2 C B C B` strictly beats ALL 6 ordered products `X^2 Y^2 Z^2` by factor `> 137/100`
with test vector `v = (0, 1, 1)`. -/
theorem cor_deg222_distinct :
    let A := mat3 1000 0 0  0 250 0  0 0 1
    let B := mat3 54 48 (-48)  48 1051 949  (-48) 949 1051
    let C := mat3 1000 0 0  0 250 0  0 0 2
    let A2 := mul3Z A A; let B2 := mul3Z B B; let C2 := mul3Z C C
    let W := mul3Z (mul3Z (mul3Z (mul3Z A2 C) B) C) B
    let v := vec3 0 1 1
    A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
    isSPD3Z A ∧ isSPD3Z B ∧ isSPD3Z C ∧
    CertPairTargetValid A B W (mul3Z (mul3Z A2 B2) C2) v 137 100 ∧
    CertPairTargetValid A B W (mul3Z (mul3Z A2 C2) B2) v 137 100 ∧
    CertPairTargetValid A B W (mul3Z (mul3Z B2 A2) C2) v 137 100 ∧
    CertPairTargetValid A B W (mul3Z (mul3Z B2 C2) A2) v 137 100 ∧
    CertPairTargetValid A B W (mul3Z (mul3Z C2 A2) B2) v 137 100 ∧
    CertPairTargetValid A B W (mul3Z (mul3Z C2 B2) A2) v 137 100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrFun (congrFun h 0) 0; norm_num [mat3] at this
  · intro h; have := congrFun (congrFun h 0) 0; norm_num [mat3] at this
  · intro h; have := congrFun (congrFun h 2) 2; norm_num [mat3] at this
  · norm_num [isSPD3Z, mat3]
  · norm_num [isSPD3Z, mat3]
  · norm_num [isSPD3Z, mat3]
  all_goals
    unfold CertPairTargetValid isSPD3Z
    norm_num [mat3, vec3, normSq3Z, dot3Z, mv3Z, mul3Z, Fin.sum_univ_three]

/-- Real operator-norm-ratio corollary extracted from `cor_deg222_distinct`. -/
theorem cor_deg222_distinct_sound :
    let A := mat3 1000 0 0  0 250 0  0 0 1
    let B := mat3 54 48 (-48)  48 1051 949  (-48) 949 1051
    let C := mat3 1000 0 0  0 250 0  0 0 2
    let A2 := mul3Z A A; let B2 := mul3Z B B; let C2 := mul3Z C C
    let W := mul3Z (mul3Z (mul3Z (mul3Z A2 C) B) C) B
    let v := vec3 0 1 1
    ∀ O ∈ ([mul3Z (mul3Z A2 B2) C2, mul3Z (mul3Z A2 C2) B2,
            mul3Z (mul3Z B2 A2) C2, mul3Z (mul3Z B2 C2) A2,
            mul3Z (mul3Z C2 A2) B2, mul3Z (mul3Z C2 B2) A2] : List (Matrix (Fin 3) (Fin 3) ℤ)),
      ∀ x : Fin 3 → ℝ, x ≠ 0 →
        ((137 : ℝ) / 100) ^ 2 *
          ((∑ i, (∑ j, toReal3 O i j * x j) ^ 2) / (∑ i, (x i) ^ 2)) <
        (∑ i, (∑ j, toReal3 W i j * (v j : ℝ)) ^ 2) / (∑ i, ((v i : ℝ)) ^ 2) := by
  have h := cor_deg222_distinct
  rcases h with ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6⟩
  intro A B C A2 B2 C2 W v O hO
  rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton] at hO
  rcases hO with rfl | rfl | rfl | rfl | rfl | rfl
  · exact certPairTargetValid_ratio h1
  · exact certPairTargetValid_ratio h2
  · exact certPairTargetValid_ratio h3
  · exact certPairTargetValid_ratio h4
  · exact certPairTargetValid_ratio h5
  · exact certPairTargetValid_ratio h6

/-! ### Part 5: Exact `2×2` extremal ratio algebraic core (`thm:ratios`) -/

/-- `2×2` Cayley–Hamilton trace identities over any commutative ring. -/
theorem trace2_cayley_identities {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B * A * B).trace = (A * B).trace ^ 2 - 2 * (A.det * B.det) ∧
    (A * A * (B * B)).trace =
      A.trace * B.trace * (A * B).trace -
      A.trace ^ 2 * B.det - B.trace ^ 2 * A.det + 2 * (A.det * B.det) := by
  constructor <;>
    (simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]; ring)

/-- `2×2` Frobenius-to-trace identities for symmetric matrices (`thm:ratios`(b)). -/
theorem frobSq2_sym_identities {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R)
    (hA : A 0 1 = A 1 0) (hB : B 0 1 = B 1 0) :
    (∑ i : Fin 2, ∑ j : Fin 2, (A * B * A) i j ^ 2) = (A * A * B * (A * A * B)).trace ∧
    (∑ i : Fin 2, ∑ j : Fin 2, (A * A * B) i j ^ 2) = (A * A * A * A * (B * B)).trace := by
  constructor <;>
    (simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hA, hB]; ring)

/-- Exact discriminant factorization in `thm:ratios`:
`b^2 - 2 κ₁ κ₂ a^2 = (κ₁^2 + κ₂^2) (κ₁^2 κ₂^2 + 1)`. -/
theorem phi_disc_identity (κ₁ κ₂ : ℝ) :
    let a := (κ₁ + 1) * (κ₂ + 1)
    let b := (κ₁ + κ₂) * (κ₁ * κ₂ + 1) + 2 * κ₁ * κ₂
    b = a * (κ₁ * κ₂ + 1) - (κ₁ ^ 2 * κ₂ ^ 2 + 1) ∧
    b ^ 2 - 2 * κ₁ * κ₂ * a ^ 2 = (κ₁ ^ 2 + κ₂ ^ 2) * (κ₁ ^ 2 * κ₂ ^ 2 + 1) := by
  constructor <;> ring

/-- Exact closed-form `2×2` extremal ratio envelope `Φ(κ₁, κ₂)` from `thm:ratios`. -/
noncomputable def Phi (κ₁ κ₂ : ℝ) : ℝ :=
  2 * ((κ₁ + κ₂) * (κ₁ * κ₂ + 1) + 2 * κ₁ * κ₂ +
       Real.sqrt ((κ₁ ^ 2 + κ₂ ^ 2) * (κ₁ ^ 2 * κ₂ ^ 2 + 1))) /
  ((κ₁ + 1) ^ 2 * (κ₂ + 1) ^ 2)

/-- **Theorem (`thm:ratios`, AM–GM minimum & feasible interval `[v_min, v_max]`)**:
for all `κ₁, κ₂ ≥ 1` and `v ∈ [κ₁^2 + κ₂^2, κ₁^2 κ₂^2 + 1]`, writing `u = (v + b)/a`,
`Φ(κ₁, κ₂) ≤ (u^2 - 2κ₁κ₂)/v ≤ 1`, with minimum attained at `v_* = √((κ₁^2 + κ₂^2)(κ₁^2 κ₂^2 + 1))`
and maximum `1` attained at both endpoints. -/
theorem phi_amgm_sharp {κ₁ κ₂ : ℝ} (h₁ : 1 ≤ κ₁) (h₂ : 1 ≤ κ₂) :
    let a := (κ₁ + 1) * (κ₂ + 1)
    let b := (κ₁ + κ₂) * (κ₁ * κ₂ + 1) + 2 * κ₁ * κ₂
    let vmin := κ₁ ^ 2 + κ₂ ^ 2
    let vmax := κ₁ ^ 2 * κ₂ ^ 2 + 1
    let vstar := Real.sqrt (vmin * vmax)
    (vmin ≤ vstar ∧ vstar ≤ vmax) ∧
    (∀ v : ℝ, vmin ≤ v → v ≤ vmax →
      let u := (v + b) / a
      Phi κ₁ κ₂ ≤ (u ^ 2 - 2 * κ₁ * κ₂) / v ∧ (u ^ 2 - 2 * κ₁ * κ₂) / v ≤ 1) ∧
    (((vstar + b) / a) ^ 2 - 2 * κ₁ * κ₂) / vstar = Phi κ₁ κ₂ := by
  intro a b vmin vmax vstar
  have ha_pos : 0 < a := by positivity
  have hmin_pos : 0 < vmin := by positivity
  have hmin_le_max : vmin ≤ vmax := by
    have : 0 ≤ (κ₁ ^ 2 - 1) * (κ₂ ^ 2 - 1) := mul_nonneg (by nlinarith) (by nlinarith)
    linarith
  have hmax_pos : 0 < vmax := by linarith
  have hvstar_sq : vstar ^ 2 = vmin * vmax := Real.sq_sqrt (by positivity)
  have hvstar_pos : 0 < vstar := Real.sqrt_pos.mpr (by positivity)
  have hdisc : b ^ 2 - 2 * κ₁ * κ₂ * a ^ 2 = vmin * vmax := (phi_disc_identity κ₁ κ₂).2
  have hratio : ∀ v : ℝ, 0 < v →
      (((v + b) / a) ^ 2 - 2 * κ₁ * κ₂) / v =
      (v + 2 * b + vmin * vmax / v) / a ^ 2 := by
    intro v hv
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha_pos.ne'
    have hcalc : ((v + b) / a) ^ 2 - 2 * κ₁ * κ₂ =
        (v ^ 2 + 2 * b * v + (b ^ 2 - 2 * κ₁ * κ₂ * a ^ 2)) / a ^ 2 := by
      field_simp [ha_pos.ne']; ring
    rw [hcalc, hdisc]
    field_simp [ha2, hv.ne']
  have hPhi_eq : Phi κ₁ κ₂ = 2 * (b + vstar) / a ^ 2 := by
    simp only [Phi, b, vstar, vmin, vmax, a]; ring
  refine ⟨⟨?_, ?_⟩, fun v hvl hvu => ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hmin_le_max hmin_pos.le]
  · nlinarith [mul_le_mul_of_nonneg_right hmin_le_max hmax_pos.le]
  · have hv_pos : 0 < v := by linarith
    dsimp only
    rw [hratio v hv_pos, hPhi_eq]
    constructor
    · rw [div_le_div_iff_of_pos_right (pow_pos ha_pos 2)]
      have hsq : 0 ≤ (v - vstar) ^ 2 := sq_nonneg _
      have hvv : 2 * vstar ≤ v + vmin * vmax / v := by
        rw [show v + vmin * vmax / v = (v ^ 2 + vstar ^ 2) / v by rw [hvstar_sq]; field_simp [hv_pos.ne']]
        rw [le_div_iff₀ hv_pos]; nlinarith
      linarith
    · rw [div_le_one (pow_pos ha_pos 2)]
      have ha2_eq : a ^ 2 - 2 * b = vmin + vmax := by simp only [a, b, vmin, vmax]; ring
      have hprod : (v - vmin) * (vmax - v) ≥ 0 := mul_nonneg (by linarith) (by linarith)
      have h1 : v + vmin * vmax / v ≤ vmin + vmax := by
        rw [show v + vmin * vmax / v = (v ^ 2 + vmin * vmax) / v by field_simp [hv_pos.ne']]
        rw [div_le_iff₀ hv_pos]; nlinarith
      linarith
  · rw [hratio vstar hvstar_pos, hPhi_eq]
    congr 1
    rw [show vmin * vmax / vstar = vstar by
      rw [← hvstar_sq]; field_simp [hvstar_pos.ne']]
    ring

/-- **Theorem (`thm:ratios`(c))**: global envelope bounds for `κ₁ = κ₂ = κ ≥ 1`:
`(4 + 2√2) κ^3 / (κ + 1)^4 ≤ Φ(κ, κ) ≤ (4 + 2√2) / κ`. -/
theorem phi_global_envelope {κ : ℝ} (hκ : 1 ≤ κ) :
    (4 + 2 * Real.sqrt 2) * κ ^ 3 / (κ + 1) ^ 4 ≤ Phi κ κ ∧
    Phi κ κ ≤ (4 + 2 * Real.sqrt 2) / κ := by
  have hκp : 0 < κ := by linarith
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsqrt_eq : Real.sqrt ((κ ^ 2 + κ ^ 2) * (κ ^ 2 * κ ^ 2 + 1)) =
      κ * Real.sqrt 2 * Real.sqrt (κ ^ 4 + 1) := by
    have heq : (κ ^ 2 + κ ^ 2) * (κ ^ 2 * κ ^ 2 + 1) = (κ ^ 2 * 2) * (κ ^ 4 + 1) := by ring
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hκp.le]
  have hPhi_diag : Phi κ κ =
      2 * κ * (2 * κ ^ 2 + 2 * κ + 2 + Real.sqrt 2 * Real.sqrt (κ ^ 4 + 1)) / (κ + 1) ^ 4 := by
    simp only [Phi, hsqrt_eq]; ring
  rw [hPhi_diag]
  have hlo_sq : κ ^ 2 ≤ Real.sqrt (κ ^ 4 + 1) := by
    rw [show κ ^ 2 = Real.sqrt (κ ^ 4) by
      rw [show κ ^ 4 = (κ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg κ)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hhi_sq : Real.sqrt (κ ^ 4 + 1) ≤ κ ^ 2 + 1 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ κ ^ 2 + 1)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg κ])
  constructor
  · rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hlo_sq hs2_nn]
  · rw [div_le_div_iff₀ (by positivity) hκp]
    have h1 : 2 * κ ^ 2 * (2 * κ ^ 2 + 2 * κ + 2 + Real.sqrt 2 * Real.sqrt (κ ^ 4 + 1)) ≤
        2 * κ ^ 2 * (2 * κ ^ 2 + 2 * κ + 2 + Real.sqrt 2 * (κ ^ 2 + 1)) := by
      nlinarith [mul_le_mul_of_nonneg_left hhi_sq hs2_nn]
    have h2 : 0 ≤ (4 + 2 * Real.sqrt 2) * (κ + 1) ^ 4 -
        2 * κ ^ 2 * (2 * κ ^ 2 + 2 * κ + 2 + Real.sqrt 2 * (κ ^ 2 + 1)) := by
      have hid : (4 + 2 * Real.sqrt 2) * (κ + 1) ^ 4 -
          2 * κ ^ 2 * (2 * κ ^ 2 + 2 * κ + 2 + Real.sqrt 2 * (κ ^ 2 + 1)) =
          (12 + 8 * Real.sqrt 2) * κ ^ 3 + (20 + 10 * Real.sqrt 2) * κ ^ 2 +
          (16 + 8 * Real.sqrt 2) * κ + (4 + 2 * Real.sqrt 2) := by ring
      rw [hid]; positivity
    linarith

end Open100.Open075Ext
