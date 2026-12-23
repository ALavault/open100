import Open100.Open012
import Open100.Open012Ext
import Open100.Open012Natural.Formula
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# OPEN-012 Proposition 2 (`prop:corner-a1`): One-corner overhangs `a = 1`

For every `b ≥ 1` and `c ≥ 0`, let `D := skew2Row 1 b c` (the two-row skew diagram
`(q + 1, p) / (1)` with `p = 1 + b ≥ 2` and `q = b + c ≥ p - 1`).

Following `paper.tex` (`prop:corner-a1`), we formalize:
1. `Fpoly m r (t) = ∑_{k=0}^m C(m, k) C(r, k) t^k` (`1 ≤ m ≤ r`) via Leibniz's rule on
   `X^m * (1 + X)^r` and iterated Rolle's theorem: `Fpoly m r` and its derivative
   `(Fpoly m r).derivative` have only simple strictly negative real roots and positive value at `0`.
2. The first-order Euler operator lemma: if `H` has degree `d ≥ 1` and `d` simple strictly negative
   roots with `H(0) > 0`, and `A > 0`, `A + B * d ≥ 0`, then `G := (A + B * X * d/dX) H` has degree
   `d - 1` (if `A + B * d = 0`) or `d` (if `A + B * d > 0`), and only simple strictly negative
   real roots.
3. Exact Euler-operator identities linking both `skew2RowQuot 1 b c` (where
   `descentPoly (skew2Row 1 b c) = X * skew2RowQuot 1 b c`) and `Open100.Natural012.N (skew2Row 1 b c)`
   to `(A + B * X * d/dX) (Fpoly m r).derivative`.
4. Full Proposition 2 for both `descentPoly (skew2Row 1 b c)` and
   `Open100.Natural012.N (skew2Row 1 b c)`.
-/

namespace Open100.Open012Extensions

open scoped BigOperators
open Polynomial Finset Filter
open Open100.Open012 Open100.Open012Ext Open100.Natural012

noncomputable section

/-! ## 1. Simple strictly negative real roots -/

/-- `P : ℝ[X]` has degree `d`, positive value at `0`, and `d` strictly negative roots given by a
strictly increasing sequence `r`. -/
def HasSimpleNegRoots (P : ℝ[X]) (d : ℕ) : Prop :=
  P.natDegree = d ∧
  0 < P.eval 0 ∧
  ∃ r : ℕ → ℝ, StrictMono r ∧ ∀ i < d, r i < 0 ∧ P.eval (r i) = 0

lemma HasSimpleNegRoots.ne_zero {P : ℝ[X]} {d : ℕ} (h : HasSimpleNegRoots P d) : P ≠ 0 := by
  rintro rfl
  simp [HasSimpleNegRoots] at h

lemma HasSimpleNegRoots.roots_props {P : ℝ[X]} {d : ℕ} (h : HasSimpleNegRoots P d) :
    P.Splits ∧ P.roots.card = d ∧ P.roots.toFinset.card = d ∧ P.roots.Nodup ∧
      ∀ x ∈ P.roots, x < 0 := by
  classical
  have hne : P ≠ 0 := h.ne_zero
  obtain ⟨hdeg, _, r, hr_mono, hr⟩ := h
  let S : Finset ℝ := (Finset.range d).image r
  have hScard : S.card = d := by
    rw [Finset.card_image_of_injective _ hr_mono.injective, Finset.card_range]
  have hsub : S ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hr i (Finset.mem_range.mp hi)).2)
  have h1 : d ≤ P.roots.toFinset.card := hScard ▸ Finset.card_le_card hsub
  have h2 : P.roots.toFinset.card ≤ P.roots.card := P.roots.toFinset_card_le
  have h3 : P.roots.card ≤ d := hdeg ▸ card_roots' P
  have hcard : P.roots.card = d := by omega
  have hfin : P.roots.toFinset.card = d := by omega
  have hSeq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hnodup : P.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  have hsplits : P.Splits := splits_iff_card_roots.mpr (by rw [hcard, hdeg])
  refine ⟨hsplits, hcard, hfin, hnodup, ?_⟩
  intro x hx
  have hxS : x ∈ S := hSeq ▸ Multiset.mem_toFinset.mpr hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxS
  exact (hr i (Finset.mem_range.mp hi)).1

lemma HasSimpleNegRoots.scale_pos {P : ℝ[X]} {d : ℕ} {c : ℝ}
    (hc : 0 < c) (h : HasSimpleNegRoots P d) :
    HasSimpleNegRoots (C c * P) d := by
  obtain ⟨hdeg, h0, r, hr_mono, hr⟩ := h
  refine ⟨?_, ?_, r, hr_mono, ?_⟩
  · rw [natDegree_C_mul hc.ne', hdeg]
  · rw [eval_mul, eval_C]; exact mul_pos hc h0
  · intro i hi
    exact ⟨(hr i hi).1, by rw [eval_mul, eval_C, (hr i hi).2, mul_zero]⟩

lemma HasSimpleNegRoots.of_scale_pos {P : ℝ[X]} {d : ℕ} {c : ℝ}
    (hc : 0 < c) (h : HasSimpleNegRoots (C c * P) d) :
    HasSimpleNegRoots P d := by
  have hinv := h.scale_pos (inv_pos.mpr hc)
  have heq : C c⁻¹ * (C c * P) = P := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc.ne', map_one, one_mul]
  rwa [heq] at hinv

private lemma eq_leadingCoeff_mul_prod {P : ℝ[X]} {d : ℕ} {r : ℕ → ℝ}
    (hdeg : P.natDegree = d) (hne : P ≠ 0) (hr_mono : StrictMono r)
    (hr : ∀ i < d, P.eval (r i) = 0) :
    P = C P.leadingCoeff * ∏ j ∈ Finset.range d, (X - C (r j)) := by
  classical
  let S : Finset ℝ := (Finset.range d).image r
  have hScard : S.card = d := by
    rw [Finset.card_image_of_injective _ hr_mono.injective, Finset.card_range]
  have hsub : S ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hr i (Finset.mem_range.mp hi)))
  have h1 : d ≤ P.roots.toFinset.card := hScard ▸ Finset.card_le_card hsub
  have h2 : P.roots.toFinset.card ≤ P.roots.card := P.roots.toFinset_card_le
  have h3 : P.roots.card ≤ d := hdeg ▸ card_roots' P
  have hcard : P.roots.card = d := by omega
  have hSeq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hnodup : P.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  have hroots_eq : P.roots = S.val := by
    rw [hSeq, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  have hsplits : P.Splits := splits_iff_card_roots.mpr (by rw [hcard, hdeg])
  have hfac := hsplits.eq_prod_roots
  rw [hroots_eq] at hfac
  have hprod : (S.val.map fun a : ℝ ↦ X - C a).prod = ∏ j ∈ Finset.range d, (X - C (r j)) := by
    change ∏ a ∈ S, (X - C a) = _
    exact Finset.prod_image fun a _ b _ hab ↦ hr_mono.injective hab
  rw [hprod] at hfac
  exact hfac

private lemma prod_X_add_C_coeff_pos {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 < a i) :
    ∀ k ≤ s.card, 0 < (∏ i ∈ s, (X + C (a i))).coeff k := by
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp
  | @insert j s hj ih =>
    intro k hk
    have hha : ∀ i ∈ s, 0 < a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have haj : 0 < a j := ha j (Finset.mem_insert_self j s)
    rw [Finset.prod_insert hj]
    have hcard : (insert j s).card = s.card + 1 := Finset.card_insert_of_notMem hj
    rw [hcard] at hk
    let Q := ∏ i ∈ s, (X + C (a i))
    have hQpos : ∀ m ≤ s.card, 0 < Q.coeff m := ih hha
    have hQnonneg : ∀ m, 0 ≤ Q.coeff m := by
      intro m
      by_cases hm : m ≤ s.card
      · exact (hQpos m hm).le
      · have hdegQ : Q.natDegree ≤ s.card := by
          have h1 : Q.natDegree ≤ ∑ i ∈ s, (X + C (a i)).natDegree :=
            natDegree_prod_le s (fun i ↦ X + C (a i))
          have h2 : ∑ i ∈ s, (X + C (a i)).natDegree ≤ ∑ _i ∈ s, 1 :=
            Finset.sum_le_sum fun i _ ↦ (natDegree_add_le _ _).trans (by simp)
          simpa using h1.trans h2
        rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [add_mul]
    cases k with
    | zero =>
      simp only [coeff_add, coeff_X_mul_zero, coeff_C_mul, zero_add]
      exact mul_pos haj (hQpos 0 (Nat.zero_le _))
    | succ m =>
      simp only [coeff_add, coeff_X_mul, coeff_C_mul]
      have h1 : 0 < Q.coeff m := hQpos m (by omega)
      have h2 : 0 ≤ a j * Q.coeff (m + 1) := mul_nonneg haj.le (hQnonneg (m + 1))
      linarith

lemma HasSimpleNegRoots.leadingCoeff_pos {P : ℝ[X]} {d : ℕ} (h : HasSimpleNegRoots P d) :
    0 < P.leadingCoeff := by
  have hne := h.ne_zero
  obtain ⟨hdeg, h0, r, hr_mono, hr⟩ := h
  have hfac := eq_leadingCoeff_mul_prod hdeg hne hr_mono (fun i hi ↦ (hr i hi).2)
  have hev := congrArg (eval 0) hfac
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, zero_sub] at hev
  have hprod_pos : 0 < ∏ j ∈ Finset.range d, -r j :=
    Finset.prod_pos fun j hj ↦ neg_pos.mpr (hr j (Finset.mem_range.mp hj)).1
  rw [hev] at h0
  exact pos_of_mul_pos_left h0 hprod_pos.le

lemma HasSimpleNegRoots.coeff_pos {P : ℝ[X]} {d : ℕ} (h : HasSimpleNegRoots P d)
    {k : ℕ} (hk : k ≤ d) : 0 < P.coeff k := by
  have hne := h.ne_zero
  have hlead := h.leadingCoeff_pos
  obtain ⟨hdeg, _, r, hr_mono, hr⟩ := h
  have hfac := eq_leadingCoeff_mul_prod hdeg hne hr_mono (fun i hi ↦ (hr i hi).2)
  have hrew : ∏ j ∈ Finset.range d, (X - C (r j)) =
      ∏ j ∈ Finset.range d, (X + C (-r j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_neg, sub_eq_add_neg]
  rw [hfac, hrew, coeff_C_mul]
  refine mul_pos hlead (prod_X_add_C_coeff_pos (Finset.range d) (fun j ↦ -r j) ?_ k ?_)
  · intro j hj
    exact neg_pos.mpr (hr j (Finset.mem_range.mp hj)).1
  · simpa using hk

private lemma derivative_finset_prod_linear {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) :
    (∏ j ∈ s, (X - C (a j))).derivative =
      ∑ k ∈ s, ∏ j ∈ s.erase k, (X - C (a j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, derivative_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul, ih, Finset.sum_insert hi, Finset.erase_insert hi, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
    rw [Finset.erase_insert_of_ne hki.symm,
      Finset.prod_insert (fun hm ↦ hi (Finset.mem_of_mem_erase hm))]

lemma HasSimpleNegRoots.deriv_sign {P : ℝ[X]} {d : ℕ} {r : ℕ → ℝ}
    (hdeg : P.natDegree = d) (h0 : 0 < P.eval 0) (hr_mono : StrictMono r)
    (hr : ∀ i < d, r i < 0 ∧ P.eval (r i) = 0) :
    ∀ i < d, 0 < (-1 : ℝ) ^ (d - 1 - i) * P.derivative.eval (r i) := by
  have hH : HasSimpleNegRoots P d := ⟨hdeg, h0, r, hr_mono, hr⟩
  have hlead : 0 < P.leadingCoeff := hH.leadingCoeff_pos
  have hfac := eq_leadingCoeff_mul_prod hdeg hH.ne_zero hr_mono (fun i hi ↦ (hr i hi).2)
  have hder : P.derivative = C P.leadingCoeff *
      ∑ k ∈ Finset.range d, ∏ j ∈ (Finset.range d).erase k, (X - C (r j)) := by
    conv_lhs => rw [hfac]
    rw [derivative_C_mul, derivative_finset_prod_linear]
  intro i hi
  have hev : P.derivative.eval (r i) =
      P.leadingCoeff * ∏ j ∈ (Finset.range d).erase i, (r i - r j) := by
    rw [hder, eval_mul, eval_C, eval_finsetSum]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [eval_prod]
    · intro k _ hki
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_range.mpr hi⟩)
        (by simp)
    · intro hni
      exact (hni (Finset.mem_range.mpr hi)).elim
  have hsplit : (Finset.range d).erase i = Finset.range i ∪ Finset.Ioo i d := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo]
    omega
  have hdisj : Disjoint (Finset.range i) (Finset.Ioo i d) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Ioo] at hj1 hj2
    omega
  have hcard : (Finset.Ioo i d).card = d - 1 - i := by
    rw [Nat.card_Ioo]
    omega
  have hprod_right :
      (-1 : ℝ) ^ (d - 1 - i) * ∏ j ∈ Finset.Ioo i d, (r i - r j) =
        ∏ j ∈ Finset.Ioo i d, (r j - r i) := by
    rw [← hcard, ← Finset.prod_const (-1 : ℝ), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hev, hsplit, Finset.prod_union hdisj]
  have hrw : (-1 : ℝ) ^ (d - 1 - i) *
      (P.leadingCoeff * ((∏ j ∈ Finset.range i, (r i - r j)) *
        ∏ j ∈ Finset.Ioo i d, (r i - r j))) =
      P.leadingCoeff * (∏ j ∈ Finset.range i, (r i - r j)) *
        ((-1 : ℝ) ^ (d - 1 - i) * ∏ j ∈ Finset.Ioo i d, (r i - r j)) := by ring
  rw [hrw, hprod_right]
  refine mul_pos (mul_pos hlead ?_) ?_
  · exact Finset.prod_pos fun j hj ↦ sub_pos.mpr (hr_mono (Finset.mem_range.mp hj))
  · exact Finset.prod_pos fun j hj ↦ sub_pos.mpr (hr_mono (Finset.mem_Ioo.mp hj).1)

/-! ## 2. IVT / Rolle helpers and `F_{m, r}` -/

private lemma alt_neg (n i : ℕ) (hi : i < n) (x y : ℝ)
    (hx : 0 < (-1 : ℝ) ^ (n - i) * x) (hy : 0 < (-1 : ℝ) ^ (n - (i + 1)) * y) : x * y < 0 := by
  rw [show n - i = n - (i + 1) + 1 by omega, pow_succ, mul_neg_one, neg_mul, neg_pos] at hx
  have hh := mul_neg_of_neg_of_pos hx hy
  rw [mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at hh
  exact hh

private lemma far_left_sign (P : ℝ[X]) (h : 0 < P.leadingCoeff) :
    ∀ᶠ x : ℝ in atBot, 0 < (-1 : ℝ) ^ P.natDegree * P.eval x := by
  let c : ℝ → ℝ := fun _ ↦ (-1 : ℝ) ^ P.natDegree
  have hc : Asymptotics.IsEquivalent atBot c c := Asymptotics.IsEquivalent.refl
  apply (hc.mul P.isEquivalent_atBot_lead).eventually_pos
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  change 0 < (-1 : ℝ) ^ P.natDegree * (P.leadingCoeff * x ^ P.natDegree)
  rw [mul_left_comm, ← mul_pow, neg_one_mul]
  exact mul_pos h (pow_pos (neg_pos.mpr hx) _)

private lemma roots_from_sign_changes (P : ℝ[X]) (n : ℕ) (u : ℕ → ℝ) (hu : StrictMono u)
    (hs : ∀ i < n, P.eval (u i) * P.eval (u (i + 1)) < 0)
    (b : ℝ) (hb : u n ≤ b) :
    ∃ w : ℕ → ℝ, StrictMono w ∧ ∀ i < n, w i < b ∧ P.eval (w i) = 0 := by
  have hex : ∀ i : ℕ, ∃ r : ℝ,
      i < n → u i < r ∧ r < u (i + 1) ∧ P.eval r = 0 := by
    intro i
    by_cases hi : i < n
    · have h := hs i hi
      have hab := (hu (Nat.lt_succ_self i)).le
      have h0 : (0 : ℝ) ∈ (fun x ↦ P.eval x) '' Set.Icc (u i) (u (i + 1)) := by
        rcases mul_neg_iff.mp h with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · exact intermediate_value_Icc' hab P.continuous.continuousOn ⟨hr.le, hl.le⟩
        · exact intermediate_value_Icc hab P.continuous.continuousOn ⟨hl.le, hr.le⟩
      obtain ⟨r, hr, hz⟩ := h0
      change P.eval r = 0 at hz
      refine ⟨r, fun _ ↦ ⟨hr.1.lt_of_ne ?_, hr.2.lt_of_ne ?_, hz⟩⟩
      · intro heq; rw [heq, hz, zero_mul] at h; exact (lt_irrefl _) h
      · intro heq; rw [← heq, hz, mul_zero] at h; exact (lt_irrefl _) h
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose r hr using hex
  let w : ℕ → ℝ := fun i ↦ if i < n then r i else b + (i : ℝ)
  refine ⟨w, ?_, ?_⟩
  · intro i j hij
    dsimp only [w]
    split_ifs with hi hj hj
    · exact (hr i hi).2.1.trans ((hu.monotone (by omega)).trans_lt (hr j hj).1)
    · have hlt : r i < b := ((hr i hi).2.1.trans_le (hu.monotone (by omega))).trans_le hb
      have hnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    · omega
    · have : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
      linarith
  · intro i hi
    simp only [w, hi, ↓reduceIte]
    exact ⟨((hr i hi).2.1.trans_le (hu.monotone (by omega))).trans_le hb, (hr i hi).2.2⟩

lemma HasSimpleNegRoots.derivative {P : ℝ[X]} {m : ℕ} (hm : 2 ≤ m)
    (h : HasSimpleNegRoots P m) :
    HasSimpleNegRoots P.derivative (m - 1) := by
  have hcm : 0 < P.coeff m := h.coeff_pos le_rfl
  have hc1 : 0 < P.coeff 1 := h.coeff_pos (show 1 ≤ m by omega)
  obtain ⟨hdeg, _, r, hr_mono, hr⟩ := h
  have htop : P.derivative.coeff (m - 1) ≠ 0 := by
    rw [coeff_derivative, show m - 1 + 1 = m by omega]
    have hmpos : ((m - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    exact mul_ne_zero hcm.ne' hmpos
  have hdeg' : P.derivative.natDegree = m - 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ htop
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have h0' : 0 < P.derivative.eval 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simpa using hc1
  have hrolle : ∀ i : ℕ, ∃ w : ℝ,
      i < m - 1 → r i < w ∧ w < r (i + 1) ∧ P.derivative.eval w = 0 := by
    intro i
    by_cases hi : i < m - 1
    · have hlt : r i < r (i + 1) := hr_mono (Nat.lt_succ_self i)
      have heq : P.eval (r i) = P.eval (r (i + 1)) := by
        rw [(hr i (by omega)).2, (hr (i + 1) (by omega)).2]
      obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hlt P.continuous.continuousOn heq
      have hcd : deriv (fun x ↦ P.eval x) c = P.derivative.eval c := (P.hasDerivAt c).deriv
      exact ⟨c, fun _ ↦ ⟨hc.1, hc.2, hcd.symm.trans hderiv⟩⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose w hw using hrolle
  let u : ℕ → ℝ := fun i ↦ if i < m - 1 then w i else (i : ℝ)
  refine ⟨hdeg', h0', u, ?_, ?_⟩
  · intro i j hij
    dsimp only [u]
    split_ifs with hi hj hj
    · exact (hw i hi).2.1.trans ((hr_mono.monotone (by omega)).trans_lt (hw j hj).1)
    · have hneg : w i < 0 := (hw i hi).2.1.trans (hr (i + 1) (by omega)).1
      have hnonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    · omega
    · exact_mod_cast hij
  · intro i hi
    simp only [u, hi, ↓reduceIte]
    exact ⟨(hw i hi).2.1.trans (hr (i + 1) (by omega)).1, (hw i hi).2.2⟩

/-- The hypergeometric / Jacobi-type polynomial `F_{m, r}(t) = ∑_{k=0}^m C(m, k) C(r, k) t^k`. -/
def Fpoly (m r : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (m + 1), C ((m.choose k : ℝ) * (r.choose k : ℝ)) * X ^ k

lemma Fpoly_coeff (m r k : ℕ) :
    (Fpoly m r).coeff k = (m.choose k : ℝ) * (r.choose k : ℝ) := by
  simp only [Fpoly, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < m + 1
  · simp [hk]
  · simp [hk, Nat.choose_eq_zero_of_lt (show m < k by omega)]

private lemma pow_sub_dvd_iterate_derivative (a : ℝ) (n : ℕ) :
    ∀ j ≤ n, ∀ Q : ℝ[X], (X - C a) ^ (n - j) ∣ (derivative^[j] ((X - C a) ^ n * Q)) := by
  intro j
  induction j with
  | zero =>
    intro _ Q
    simp
  | succ j ih =>
    intro hj Q
    obtain ⟨R, hR⟩ := ih (by omega) Q
    rw [Function.iterate_succ_apply', hR, derivative_mul, derivative_pow]
    have hpow : (X - C a) ^ (n - j) = (X - C a) ^ (n - (j + 1)) * (X - C a) := by
      rw [← pow_succ, show n - (j + 1) + 1 = n - j by omega]
    rw [show n - j - 1 = n - (j + 1) by omega]
    refine dvd_add ?_ ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _
    · rw [hpow, mul_assoc]
      exact dvd_mul_right _ _

private lemma iterate_derivative_leibniz (n : ℕ) (P Q : ℝ[X]) :
    derivative^[n] (P * Q) =
      ∑ k ∈ Finset.range (n + 1),
        C (n.choose k : ℝ) * derivative^[n - k] P * derivative^[k] Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (C (n.choose k : ℝ) * derivative^[n - k] P * derivative^[k] Q).derivative =
          C (n.choose k : ℝ) * derivative^[n + 1 - k] P * derivative^[k] Q +
          C (n.choose k : ℝ) * derivative^[n - k] P * derivative^[k + 1] Q := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add,
        ← Function.iterate_succ_apply' derivative (n - k) P,
        ← Function.iterate_succ_apply' derivative k Q,
        Nat.succ_eq_add_one, Nat.succ_eq_add_one,
        show n - k + 1 = n + 1 - k by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (f := fun k ↦ C (n.choose k : ℝ) * derivative^[n + 1 - k] P * derivative^[k] Q)]
    rw [Finset.sum_range_succ (f := fun k ↦ C (n.choose k : ℝ) * derivative^[n - k] P * derivative^[k + 1] Q)]
    rw [Finset.sum_range_succ' (f := fun k ↦ C ((n + 1).choose k : ℝ) * derivative^[n + 1 - k] P * derivative^[k] Q)]
    rw [Finset.sum_range_succ (f := fun k ↦ C ((n + 1).choose (k + 1) : ℝ) * derivative^[n + 1 - (k + 1)] P * derivative^[k + 1] Q)]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      Nat.add_sub_add_right, Function.iterate_zero_apply]
    have hmid :
        (∑ k ∈ Finset.range n, C (n.choose (k + 1) : ℝ) * derivative^[n - k] P * derivative^[k + 1] Q) +
        (∑ k ∈ Finset.range n, C (n.choose k : ℝ) * derivative^[n - k] P * derivative^[k + 1] Q) =
        ∑ k ∈ Finset.range n, C ((n + 1).choose (k + 1) : ℝ) * derivative^[n - k] P * derivative^[k + 1] Q := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, map_add]
      ring
    linear_combination hmid

private lemma iterate_derivative_X_add_C_pow (a : ℝ) (r k : ℕ) :
    derivative^[k] ((X + C a) ^ r) = C (r.descFactorial k : ℝ) * (X + C a) ^ (r - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_pow,
      derivative_add, derivative_X, derivative_C, add_zero, mul_one,
      Nat.descFactorial_succ, Nat.cast_mul, map_mul, show r - k - 1 = r - (k + 1) by omega]
    by_cases h : k ≤ r
    · rw [Nat.cast_sub h]; ring
    · have h0 : r.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]

private lemma descFactorial_mul_descFactorial_eq (m r k : ℕ) (hk : k ≤ m) :
    m.choose k * m.descFactorial (m - k) * r.descFactorial k =
      m.factorial * (m.choose k * r.choose k) := by
  have h1 : m.descFactorial (m - k) * k.factorial = m.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hk]
    have h2 := Nat.choose_mul_factorial_mul_factorial hk
    linarith [show (m - k).factorial * m.choose k * k.factorial =
      m.choose k * k.factorial * (m - k).factorial by ring]
  rw [Nat.descFactorial_eq_factorial_mul_choose r k]
  calc m.choose k * m.descFactorial (m - k) * (k.factorial * r.choose k)
      = (m.descFactorial (m - k) * k.factorial) * (m.choose k * r.choose k) := by ring
    _ = m.factorial * (m.choose k * r.choose k) := by rw [h1]

private lemma leibniz_Fpoly_eval (m r : ℕ) (hmr : m ≤ r) (x : ℝ) (hx : 1 + x ≠ 0) :
    (derivative^[m] (X ^ m * (X + C 1) ^ r)).eval x =
      (m.factorial : ℝ) * (1 + x) ^ r * (Fpoly m r).eval (x / (1 + x)) := by
  rw [iterate_derivative_leibniz]
  simp only [eval_finsetSum, eval_mul, eval_C]
  have hF : (Fpoly m r).eval (x / (1 + x)) =
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * (r.choose k : ℝ) * (x / (1 + x)) ^ k := by
    simp [Fpoly, eval_finsetSum]
  rw [hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : derivative^[m - k] (X ^ m : ℝ[X]) =
      C (m.descFactorial (m - k) : ℝ) * X ^ k := by
    simpa [add_zero, map_zero, show m - (m - k) = k by omega] using
      iterate_derivative_X_add_C_pow 0 m (m - k)
  have h2 := iterate_derivative_X_add_C_pow 1 r k
  rw [h1, h2]
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
  have hfac : (m.choose k : ℝ) * (m.descFactorial (m - k) : ℝ) * (r.descFactorial k : ℝ) =
      (m.factorial : ℝ) * ((m.choose k : ℝ) * (r.choose k : ℝ)) := by
    exact_mod_cast descFactorial_mul_descFactorial_eq m r k hkm
  have hpow : (1 + x) ^ r * (x / (1 + x)) ^ k = x ^ k * (x + 1) ^ (r - k) := by
    rw [div_pow, add_comm 1 x]
    conv_lhs => rw [show r = (r - k) + k by omega]
    rw [pow_add]
    have hxk : (x + 1) ^ k ≠ 0 := pow_ne_zero k (by rwa [add_comm])
    field_simp [hxk]
  calc (m.choose k : ℝ) * ((m.descFactorial (m - k) : ℝ) * x ^ k) *
        ((r.descFactorial k : ℝ) * (x + 1) ^ (r - k))
      = ((m.choose k : ℝ) * (m.descFactorial (m - k) : ℝ) * (r.descFactorial k : ℝ)) *
        (x ^ k * (x + 1) ^ (r - k)) := by ring
    _ = ((m.factorial : ℝ) * ((m.choose k : ℝ) * (r.choose k : ℝ))) *
        ((1 + x) ^ r * (x / (1 + x)) ^ k) := by rw [hfac, hpow]
    _ = (m.factorial : ℝ) * (1 + x) ^ r *
        ((m.choose k : ℝ) * (r.choose k : ℝ) * (x / (1 + x)) ^ k) := by ring

lemma Fpoly_hasSimpleNegRoots (m r : ℕ) (_hm : 1 ≤ m) (hmr : m ≤ r) :
    HasSimpleNegRoots (Fpoly m r) m := by
  have htop : 0 < (Fpoly m r).coeff m := by
    rw [Fpoly_coeff, Nat.choose_self, Nat.cast_one, one_mul]
    exact_mod_cast Nat.choose_pos hmr
  have hdeg : (Fpoly m r).natDegree = m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ htop.ne'
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [Fpoly_coeff, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul]
  have h0 : 0 < (Fpoly m r).eval 0 := by
    rw [← coeff_zero_eq_eval_zero, Fpoly_coeff]
    simp
  let g : ℝ[X] := X ^ m * (X + C 1) ^ r
  have hg_zero : ∀ j < m, (derivative^[j] g).eval 0 = 0 := by
    intro j hj
    have hdvd := pow_sub_dvd_iterate_derivative 0 m j hj.le ((X + C 1) ^ r)
    simp only [map_zero, sub_zero] at hdvd
    obtain ⟨Q, hQ⟩ := hdvd
    change (derivative^[j] (X ^ m * (X + C 1) ^ r)).eval 0 = 0
    rw [hQ, eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
  have hg_neg1 : ∀ j < m, (derivative^[j] g).eval (-1) = 0 := by
    intro j hj
    have hdvd := pow_sub_dvd_iterate_derivative (-1) r j (by omega) (X ^ m)
    have hrew : (X - C (-1 : ℝ)) ^ r * X ^ m = g := by
      simp only [g, map_neg, sub_neg_eq_add, mul_comm]
    rw [hrew] at hdvd
    obtain ⟨Q, hQ⟩ := hdvd
    rw [hQ, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by omega), zero_mul]
  have hiter : ∀ j ≤ m, ∃ z : ℕ → ℝ, StrictMono z ∧
      ∀ i < j, -1 < z i ∧ z i < 0 ∧ (derivative^[j] g).eval (z i) = 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨fun i ↦ (i : ℝ), Nat.strictMono_cast, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
    | succ j ih =>
      intro hj
      obtain ⟨z, hz_mono, hz⟩ := ih (by omega)
      let b : ℕ → ℝ := fun i ↦
        if i = 0 then -1 else if i ≤ j then z (i - 1) else (i - (j + 1) : ℕ)
      have hb_strict : StrictMono b := by
        apply strictMono_nat_of_lt_succ
        intro i
        dsimp only [b]
        by_cases h0 : i = 0
        · subst h0
          by_cases hj0 : j = 0
          · subst hj0; simp
          · simp only [↓reduceIte, show 1 ≤ j by omega, Nat.sub_self]
            exact (hz 0 (by omega)).1
        · by_cases hij : i < j
          · simp only [h0, ↓reduceIte, show i ≤ j by omega, Nat.succ_ne_zero,
              show i + 1 ≤ j by omega, Nat.add_sub_cancel]
            exact hz_mono (by omega)
          · by_cases hje : i = j
            · subst hje
              simp only [h0, ↓reduceIte, le_refl, Nat.succ_ne_zero,
                show ¬ i + 1 ≤ i by omega, Nat.sub_self, Nat.cast_zero]
              exact (hz (i - 1) (by omega)).2.1
            · simp only [h0, ↓reduceIte, show ¬ i ≤ j by omega, Nat.succ_ne_zero,
                show ¬ i + 1 ≤ j by omega]
              exact_mod_cast (show i - (j + 1) < i + 1 - (j + 1) by omega)
      have hb0 : b 0 = -1 := by simp [b]
      have hbj1 : b (j + 1) = 0 := by simp [b]
      have hb_root : ∀ i ≤ j + 1, (derivative^[j] g).eval (b i) = 0 := by
        intro i hi
        by_cases h0 : i = 0
        · subst h0; rw [hb0]; exact hg_neg1 j (by omega)
        · by_cases hij : i ≤ j
          · simp only [b, h0, hij, ↓reduceIte]
            exact (hz (i - 1) (by omega)).2.2
          · have : i = j + 1 := by omega
            subst this; rw [hbj1]; exact hg_zero j (by omega)
      have hrolle : ∀ i : ℕ, ∃ w : ℝ,
          i < j + 1 → b i < w ∧ w < b (i + 1) ∧ (derivative^[j + 1] g).eval w = 0 := by
        intro i
        by_cases hi : i < j + 1
        · have hlt : b i < b (i + 1) := hb_strict (Nat.lt_succ_self i)
          have heq : (derivative^[j] g).eval (b i) = (derivative^[j] g).eval (b (i + 1)) := by
            rw [hb_root i hi.le, hb_root (i + 1) hi]
          obtain ⟨c, hc, hderiv⟩ :=
            exists_deriv_eq_zero hlt (derivative^[j] g).continuous.continuousOn heq
          have hcd : deriv (fun x ↦ (derivative^[j] g).eval x) c =
              (derivative^[j + 1] g).eval c := by
            rw [Function.iterate_succ_apply']
            exact ((derivative^[j] g).hasDerivAt c).deriv
          exact ⟨c, fun _ ↦ ⟨hc.1, hc.2, hcd.symm.trans hderiv⟩⟩
        · exact ⟨0, fun h ↦ (hi h).elim⟩
      choose w hw using hrolle
      let z' : ℕ → ℝ := fun i ↦ if i < j + 1 then w i else (i : ℝ)
      refine ⟨z', ?_, ?_⟩
      · intro i k hik
        dsimp only [z']
        split_ifs with hi hk hk
        · exact (hw i hi).2.1.trans ((hb_strict.monotone (by omega)).trans_lt (hw k hk).1)
        · have hneg : w i < 0 := (hw i hi).2.1.trans_le (hbj1 ▸ hb_strict.monotone (by omega))
          have hnn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith
        · omega
        · exact_mod_cast hik
      · intro i hi
        simp only [z', hi, ↓reduceIte]
        have hlo : -1 < w i := (hb0 ▸ hb_strict.monotone (Nat.zero_le i)).trans_lt (hw i hi).1
        have hhi : w i < 0 := (hw i hi).2.1.trans_le (hbj1 ▸ hb_strict.monotone hi)
        exact ⟨hlo, hhi, (hw i hi).2.2⟩
  obtain ⟨z, hz_mono, hz⟩ := hiter m le_rfl
  let phi : ℝ → ℝ := fun x ↦ x / (1 + x)
  let rseq : ℕ → ℝ := fun i ↦ if i < m then phi (z i) else (i : ℝ)
  refine ⟨hdeg, h0, rseq, ?_, ?_⟩
  · intro i j hij
    dsimp only [rseq]
    split_ifs with hi hj hj
    · have h1i : 0 < 1 + z i := by linarith [(hz i hi).1]
      have h1j : 0 < 1 + z j := by linarith [(hz j hj).1]
      have hlt : z i < z j := hz_mono hij
      dsimp only [phi]
      rw [div_lt_div_iff₀ h1i h1j]
      nlinarith
    · have h1i : 0 < 1 + z i := by linarith [(hz i hi).1]
      have hneg : phi (z i) < 0 := div_neg_of_neg_of_pos (hz i hi).2.1 h1i
      have hnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    · omega
    · exact_mod_cast hij
  · intro i hi
    simp only [rseq, hi, ↓reduceIte]
    have h1i : 0 < 1 + z i := by linarith [(hz i hi).1]
    have hneg : phi (z i) < 0 := div_neg_of_neg_of_pos (hz i hi).2.1 h1i
    have hleib := leibniz_Fpoly_eval m r hmr (z i) h1i.ne'
    have hg0 : (derivative^[m] (X ^ m * (X + C 1) ^ r)).eval (z i) = 0 := (hz i hi).2.2
    rw [hg0] at hleib
    have hfac_pos : 0 < (m.factorial : ℝ) * (1 + z i) ^ r := by
      have hmfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
      exact mul_pos hmfac (pow_pos h1i r)
    have hF0 : (Fpoly m r).eval (phi (z i)) = 0 := by
      rcases mul_eq_zero.mp hleib.symm with h | h
      · exact (hfac_pos.ne' h).elim
      · exact h
    exact ⟨hneg, hF0⟩

lemma Fpoly_deriv_hasSimpleNegRoots (m r : ℕ) (hm : 2 ≤ m) (hmr : m ≤ r) :
    HasSimpleNegRoots (Fpoly m r).derivative (m - 1) :=
  (Fpoly_hasSimpleNegRoots m r (by omega) hmr).derivative hm

/-! ## 3. First-order Euler operator preservation -/

lemma eulerOp_coeff (H : ℝ[X]) (A B : ℝ) (k : ℕ) :
    (C A * H + C B * X * H.derivative).coeff k = (A + B * (k : ℝ)) * H.coeff k := by
  rw [coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul]
  cases k with
  | zero => simp
  | succ j =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

/-- **Euler operator lemma**: if `H` has degree `d ≥ 1` and only simple strictly negative roots,
and `A > 0`, `A + B * d ≥ 0`, then `G := (A + B * X * d/dX) H` has degree `d - 1` (when
`A + B * d = 0`) or `d` (when `A + B * d > 0`), and only simple strictly negative roots. -/
theorem eulerOp_hasSimpleNegRoots {H : ℝ[X]} {d : ℕ} (hd : 1 ≤ d)
    (hH : HasSimpleNegRoots H d) {A B : ℝ} (hA : 0 < A) (hAB : 0 ≤ A + B * (d : ℝ)) :
    HasSimpleNegRoots (C A * H + C B * X * H.derivative)
      (if A + B * (d : ℝ) = 0 then d - 1 else d) := by
  let G : ℝ[X] := C A * H + C B * X * H.derivative
  have hH_coeff : ∀ k ≤ d, 0 < H.coeff k := fun k hk ↦ hH.coeff_pos hk
  obtain ⟨hdegH, h0H, r, hr_mono, hr⟩ := hH
  have hG0 : 0 < G.eval 0 := by
    simp only [G, eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_mul, add_zero]
    exact mul_pos hA h0H
  have hG_coeff_gt : ∀ k, d < k → G.coeff k = 0 := by
    intro k hk
    rw [eulerOp_coeff, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have hG_deg_lead :
      G.natDegree = (if A + B * (d : ℝ) = 0 then d - 1 else d) ∧ 0 < G.leadingCoeff := by
    by_cases hzero : A + B * (d : ℝ) = 0
    · simp only [hzero, ↓reduceIte]
      have hBneg : B < 0 := by
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        nlinarith
      have hcoef_pos : 0 < G.coeff (d - 1) := by
        rw [eulerOp_coeff]
        have hfac : 0 < A + B * ((d - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hd, Nat.cast_one]
          linarith
        exact mul_pos hfac (hH_coeff (d - 1) (by omega))
      have hdegG : G.natDegree = d - 1 := by
        apply natDegree_eq_of_le_of_coeff_ne_zero _ hcoef_pos.ne'
        apply natDegree_le_iff_coeff_eq_zero.mpr
        intro k hk
        by_cases hkd : k = d
        · subst hkd; rw [eulerOp_coeff, hzero, zero_mul]
        · exact hG_coeff_gt k (by omega)
      exact ⟨hdegG, by rwa [leadingCoeff, hdegG]⟩
    · simp only [hzero, ↓reduceIte]
      have hABpos : 0 < A + B * (d : ℝ) := lt_of_le_of_ne hAB (Ne.symm hzero)
      have hcoef_pos : 0 < G.coeff d := by
        rw [eulerOp_coeff]
        exact mul_pos hABpos (hH_coeff d le_rfl)
      have hdegG : G.natDegree = d := by
        apply natDegree_eq_of_le_of_coeff_ne_zero _ hcoef_pos.ne'
        apply natDegree_le_iff_coeff_eq_zero.mpr
        exact hG_coeff_gt
      exact ⟨hdegG, by rwa [leadingCoeff, hdegG]⟩
  have hder_sign : ∀ i < d, 0 < (-1 : ℝ) ^ (d - 1 - i) * H.derivative.eval (r i) :=
    HasSimpleNegRoots.deriv_sign hdegH h0H hr_mono hr
  have hG_at_r : ∀ i < d, G.eval (r i) = B * r i * H.derivative.eval (r i) := by
    intro i hi
    simp only [G, eval_add, eval_mul, eval_C, eval_X, (hr i hi).2, mul_zero, zero_add]
  rcases lt_trichotomy B 0 with hBneg | rfl | hBpos
  · -- Case `B < 0`
    have hsign_r : ∀ i < d, 0 < (-1 : ℝ) ^ (d - 1 - i) * G.eval (r i) := by
      intro i hi
      rw [hG_at_r i hi]
      have hBr : 0 < B * r i := mul_pos_of_neg_of_neg hBneg (hr i hi).1
      have hrw : (-1 : ℝ) ^ (d - 1 - i) * (B * r i * H.derivative.eval (r i)) =
          (B * r i) * ((-1 : ℝ) ^ (d - 1 - i) * H.derivative.eval (r i)) := by ring
      rw [hrw]
      exact mul_pos hBr (hder_sign i hi)
    by_cases hzero : A + B * (d : ℝ) = 0
    · -- Subcase `A + B * d = 0`: degree drops to `d - 1`
      simp only [hzero, ↓reduceIte] at hG_deg_lead ⊢
      have hneg : ∀ i < d - 1, G.eval (r i) * G.eval (r (i + 1)) < 0 := by
        intro i hi
        exact alt_neg (d - 1) i hi _ _ (hsign_r i (by omega)) (hsign_r (i + 1) (by omega))
      obtain ⟨w, hw_mono, hw⟩ :=
        roots_from_sign_changes G (d - 1) r hr_mono hneg (r (d - 1)) le_rfl
      refine ⟨hG_deg_lead.1, hG0, w, hw_mono, ?_⟩
      intro i hi
      exact ⟨(hw i hi).1.trans (hr (d - 1) (by omega)).1, (hw i hi).2⟩
    · -- Subcase `A + B * d > 0`: degree stays `d`, extra root to the left of `r 0`
      simp only [hzero, ↓reduceIte] at hG_deg_lead ⊢
      have hleft := far_left_sign G hG_deg_lead.2
      rw [hG_deg_lead.1] at hleft
      obtain ⟨x₀, hx₀_lt, hx₀_pos⟩ := ((eventually_lt_atBot (r 0)).and hleft).exists
      let u : ℕ → ℝ
        | 0 => x₀
        | i + 1 => r i
      have hu_mono : StrictMono u := by
        apply strictMono_nat_of_lt_succ
        intro i
        cases i with
        | zero => exact hx₀_lt
        | succ i => exact hr_mono (Nat.lt_succ_self i)
      have hu_sign : ∀ i ≤ d, 0 < (-1 : ℝ) ^ (d - i) * G.eval (u i) := by
        intro i hi
        cases i with
        | zero => simpa [u] using hx₀_pos
        | succ j =>
          have hj : j < d := by omega
          simpa [u, show d - (j + 1) = d - 1 - j by omega] using hsign_r j hj
      have hud : u d = r (d - 1) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        subst hk; rfl
      have hneg : ∀ i < d, G.eval (u i) * G.eval (u (i + 1)) < 0 :=
        fun i hi ↦ alt_neg d i hi _ _ (hu_sign i hi.le) (hu_sign (i + 1) hi)
      obtain ⟨w, hw_mono, hw⟩ :=
        roots_from_sign_changes G d u hu_mono hneg (r (d - 1)) hud.le
      refine ⟨hG_deg_lead.1, hG0, w, hw_mono, ?_⟩
      intro i hi
      exact ⟨(hw i hi).1.trans (hr (d - 1) (by omega)).1, (hw i hi).2⟩
  · -- Case `B = 0`
    have hne0 : A + (0 : ℝ) * (d : ℝ) ≠ 0 := by linarith
    simp only [hne0, ↓reduceIte]
    have hGeq : G = C A * H := by simp [G]
    change HasSimpleNegRoots G d
    rw [hGeq]
    exact HasSimpleNegRoots.scale_pos hA ⟨hdegH, h0H, r, hr_mono, hr⟩
  · -- Case `B > 0`
    have hne0 : A + B * (d : ℝ) ≠ 0 := by
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      nlinarith
    simp only [hne0, ↓reduceIte] at hG_deg_lead ⊢
    let u : ℕ → ℝ := fun i ↦ if i < d then r i else ((i - d : ℕ) : ℝ)
    have hu_mono : StrictMono u := by
      intro i j hij
      dsimp only [u]
      split_ifs with hi hj hj
      · exact hr_mono hij
      · have hri : r i < 0 := (hr i hi).1
        have hnonneg : (0 : ℝ) ≤ ((j - d : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      · omega
      · exact_mod_cast (show i - d < j - d by omega)
    have hud : u d = 0 := by simp [u]
    have hu_sign : ∀ i ≤ d, 0 < (-1 : ℝ) ^ (d - i) * G.eval (u i) := by
      intro i hi
      by_cases hid : i < d
      · simp only [u, hid, ↓reduceIte]
        rw [hG_at_r i hid]
        have hnegBr : 0 < -(B * r i) := neg_pos.mpr (mul_neg_of_pos_of_neg hBpos (hr i hid).1)
        have hpow : d - i = (d - 1 - i) + 1 := by omega
        have hrw : (-1 : ℝ) ^ (d - i) * (B * r i * H.derivative.eval (r i)) =
            (-(B * r i)) * ((-1 : ℝ) ^ (d - 1 - i) * H.derivative.eval (r i)) := by
          rw [hpow, pow_succ]
          ring
        rw [hrw]
        exact mul_pos hnegBr (hder_sign i hid)
      · have hid' : i = d := by omega
        subst hid'
        simpa [hud] using hG0
    have hneg : ∀ i < d, G.eval (u i) * G.eval (u (i + 1)) < 0 :=
      fun i hi ↦ alt_neg d i hi _ _ (hu_sign i hi.le) (hu_sign (i + 1) hi)
    obtain ⟨w, hw_mono, hw⟩ :=
      roots_from_sign_changes G d u hu_mono hneg 0 hud.le
    exact ⟨hG_deg_lead.1, hG0, w, hw_mono, hw⟩

/-! ## 4. Exact binomial identities for `a = 1` -/

private lemma choose_mul_succ_R (n k : ℕ) :
    (n.choose k : ℝ) * ((n : ℝ) + 1) = ((n + 1).choose k : ℝ) * ((n : ℝ) + 1 - k) := by
  by_cases hk : k ≤ n + 1
  · have h := congrArg (fun z : ℕ ↦ (z : ℝ)) (Nat.choose_mul_succ_eq n k)
    simpa [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_add] using h
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k),
      Nat.choose_eq_zero_of_lt (by omega : n + 1 < k)]
    simp

private lemma choose_sub_two_R (n k : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ) * ((n : ℝ) - 1)) * ((n - 2).choose k : ℝ) =
      ((n : ℝ) - k) * ((n : ℝ) - k - 1) * (n.choose k : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 := choose_mul_succ_R m k
  have h2 := choose_mul_succ_R (m + 1) k
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h1 h2 ⊢
  linear_combination ((m : ℝ) + 2) * h1 + ((m : ℝ) + 1 - k) * h2

private lemma succ_mul_choose_R (n k : ℕ) :
    ((k : ℝ) + 1) * ((n + 1).choose (k + 1) : ℝ) = ((n : ℝ) + 1) * (n.choose k : ℝ) := by
  have h := congrArg (fun z : ℕ ↦ (z : ℝ)) (Nat.add_one_mul_choose_eq n k)
  push_cast at h
  linarith

private lemma choose_add_two_R (n k : ℕ) :
    ((n : ℝ) + 1) * ((n : ℝ) + 2) * (n.choose k : ℝ) =
      ((k : ℝ) + 1) * ((n : ℝ) + 1 - k) * ((n + 2).choose (k + 1) : ℝ) := by
  have h1 := choose_mul_succ_R n k
  have h2 := succ_mul_choose_R (n + 1) k
  push_cast at h1 h2
  linear_combination ((n : ℝ) + 2) * h1 - ((n : ℝ) + 1 - k) * h2

private lemma choose_add_two_pred_R (n j : ℕ) :
    ((n : ℝ) + 1) * ((n : ℝ) + 2) * (n.choose j : ℝ) =
      ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((n + 2).choose (j + 2) : ℝ) := by
  have h1 := succ_mul_choose_R n j
  have h2 := succ_mul_choose_R (n + 1) (j + 1)
  push_cast at h1 h2
  linear_combination -((n : ℝ) + 2) * h1 - ((j : ℝ) + 1) * h2

/-- Exact Euler-operator identity for the ordinary quotient `skew2RowQuot 1 b c`. -/
theorem ordinary_corner_a1_euler_eq (b c : ℕ) (hb : 1 ≤ b) :
    let p : ℕ := 1 + b
    let r : ℕ := b + c + 2
    let H : ℝ[X] := (Fpoly p r).derivative
    let A : ℝ := 2 * ((p : ℝ) - 1) * ((r : ℝ) - 1)
    let B : ℝ := -((p : ℝ) + r - 1)
    C ((p : ℝ) * ((p : ℝ) - 1) * r * ((r : ℝ) - 1)) *
        (skew2RowQuot 1 b c).map (Int.castRingHom ℝ) =
      C ((r : ℝ) - p) * (C A * H + C B * X * H.derivative) := by
  intro p r H A B
  ext j
  rw [coeff_C_mul, coeff_C_mul, eulerOp_coeff, coeff_map, coeff_skew2RowQuot 1 b c j hb,
    coeff_descentPoly_skew2Row 1 b c (j + 1) hb]
  simp only [Int.coe_castRingHom, Int.cast_sub, Nat.cast_mul]
  have hH : H.coeff j = ((j : ℝ) + 1) * (p.choose (j + 1) : ℝ) * (r.choose (j + 1) : ℝ) := by
    simp only [H, coeff_derivative, Fpoly_coeff]
    ring
  rw [hH]
  have hp2 : 2 ≤ p := by dsimp [p]; omega
  have hr2 : 2 ≤ r := by dsimp [r]; omega
  have hbc : b + c = r - 2 := by dsimp [r]; omega
  have hb1 : b - 1 = p - 2 := by dsimp [p]; omega
  have habc : 1 + b + c + 1 = r := by dsimp [r]; omega
  rw [hbc, hb1, habc, show (1 + b : ℕ) = p from rfl]
  have hcr := choose_sub_two_R r (j + 1) hr2
  have hcp := choose_sub_two_R p (j + 1) hp2
  push_cast at hcr hcp ⊢
  dsimp only [A, B]
  linear_combination ((p : ℝ) * ((p : ℝ) - 1) * (p.choose (j + 1) : ℝ)) * hcr -
    ((r : ℝ) * ((r : ℝ) - 1) * (r.choose (j + 1) : ℝ)) * hcp

/-- Exact Euler-operator identity for the natural descent polynomial `N (skew2Row 1 b c)`. -/
theorem natural_corner_a1_euler_eq (b c : ℕ) :
    let p : ℕ := 1 + b
    let q : ℕ := b + c
    let H : ℝ[X] := (Fpoly (p + 1) (q + 2)).derivative
    let A : ℝ := (q : ℝ) + 1
    let B : ℝ := (q : ℝ) - p
    C (((p : ℝ) + 1) * ((q : ℝ) + 1) * ((q : ℝ) + 2)) *
        (N (skew2Row 1 b c)).map (Int.castRingHom ℝ) =
      C A * H + C B * X * H.derivative := by
  intro p q H A B
  ext k
  rw [coeff_C_mul, eulerOp_coeff, coeff_map, formula]
  simp only [Int.coe_castRingHom]
  have hH : H.coeff k =
      ((k : ℝ) + 1) * ((p + 1).choose (k + 1) : ℝ) * ((q + 2).choose (k + 1) : ℝ) := by
    simp only [H, coeff_derivative, Fpoly_coeff]
    ring
  rw [hH]
  have hsub : p + q - b - 1 = q := by dsimp [p, q]; omega
  have hb1 : b + 1 = p := by dsimp [p]; omega
  change ((p : ℝ) + 1) * ((q : ℝ) + 1) * ((q : ℝ) + 2) * ((count p q b k : ℤ) : ℝ) = _
  unfold count
  rw [hsub, hb1]
  cases k with
  | zero =>
    simp only [↓reduceIte, sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Int.cast_one, Nat.cast_zero, mul_zero, add_zero, zero_add, Nat.choose_one_right]
    dsimp only [A]
    push_cast
    ring
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast]
    have h1 := succ_mul_choose_R p (j + 1)
    have h2 := choose_add_two_R q (j + 1)
    have h3 := choose_add_two_pred_R q j
    have h4 := choose_mul_succ_R p (j + 2)
    push_cast at h1 h2 h3 h4 ⊢
    dsimp only [A, B]
    linear_combination
      ((q : ℝ) + 1) * ((q : ℝ) + 2) * (q.choose (j + 1) : ℝ) * (-h1) +
      ((j : ℝ) + 2) * ((p + 1).choose (j + 2) : ℝ) * h2 -
      ((p : ℝ) + 1) * (p.choose (j + 2) : ℝ) * h3 -
      ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((q + 2).choose (j + 2) : ℝ) * h4

/-! ## 5. Main theorems: Proposition 2 (`prop:corner-a1`) -/

/-- The quotient `skew2RowQuot 1 b c` has degree `min (1 + b) (b + c) - 1` and only simple
strictly negative real roots. -/
theorem ordinary_corner_a1_quot_simpleNegRoots (b c : ℕ) (hb : 1 ≤ b) :
    HasSimpleNegRoots ((skew2RowQuot 1 b c).map (Int.castRingHom ℝ))
      (min (1 + b) (b + c) - 1) := by
  let p : ℕ := 1 + b
  let r : ℕ := b + c + 2
  have hp2 : 2 ≤ p := by dsimp [p]; omega
  have hpr : p ≤ r := by dsimp [p, r]; omega
  have hH : HasSimpleNegRoots (Fpoly p r).derivative (p - 1) :=
    Fpoly_deriv_hasSimpleNegRoots p r hp2 hpr
  let A : ℝ := 2 * ((p : ℝ) - 1) * ((r : ℝ) - 1)
  let B : ℝ := -((p : ℝ) + r - 1)
  have hA : 0 < A := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      linarith
    have hr1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (3 : ℝ) ≤ r := by exact_mod_cast (show 3 ≤ r by dsimp [r]; omega)
      linarith
    dsimp [A]
    nlinarith
  have hAB_eq : A + B * ((p - 1 : ℕ) : ℝ) = (b : ℝ) * (c : ℝ) := by
    rw [show p - 1 = b by dsimp [p]; omega]
    dsimp [A, B, p, r]
    push_cast
    ring
  have hAB : 0 ≤ A + B * ((p - 1 : ℕ) : ℝ) := by
    rw [hAB_eq]
    positivity
  have heul := eulerOp_hasSimpleNegRoots (show 1 ≤ p - 1 by dsimp [p]; omega) hH hA hAB
  have hdeg_eq : (if A + B * ((p - 1 : ℕ) : ℝ) = 0 then p - 1 - 1 else p - 1) =
      min (1 + b) (b + c) - 1 := by
    rw [hAB_eq]
    by_cases hc : c = 0
    · subst hc
      simp [p]
    · have hbc_ne : (b : ℝ) * (c : ℝ) ≠ 0 := by
        have hb' : (0 : ℝ) < b := by exact_mod_cast hb
        have hc' : (0 : ℝ) < c := by exact_mod_cast (Nat.pos_of_ne_zero hc)
        exact (mul_pos hb' hc').ne'
      simp only [hbc_ne, ↓reduceIte]
      dsimp [p]
      omega
  rw [hdeg_eq] at heul
  have hrp : 0 < (r : ℝ) - p := by
    dsimp [p, r]; push_cast; linarith
  have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) * r * ((r : ℝ) - 1) := by
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have hr' : (3 : ℝ) ≤ r := by exact_mod_cast (show 3 ≤ r by dsimp [r]; omega)
    nlinarith
  have hscaled : HasSimpleNegRoots
      (C ((p : ℝ) * ((p : ℝ) - 1) * r * ((r : ℝ) - 1)) *
        (skew2RowQuot 1 b c).map (Int.castRingHom ℝ))
      (min (1 + b) (b + c) - 1) := by
    rw [ordinary_corner_a1_euler_eq b c hb]
    exact heul.scale_pos hrp
  exact hscaled.of_scale_pos hden

/-- Full degree, real-rootedness, simplicity, and strict negativity of the reduced ordinary
quotient `skew2RowQuot 1 b c`. -/
theorem ordinary_corner_a1_quot (b c : ℕ) (hb : 1 ≤ b) :
    let Q := (skew2RowQuot 1 b c).map (Int.castRingHom ℝ)
    let d := min (1 + b) (b + c) - 1
    (skew2RowQuot 1 b c).natDegree = d ∧
    Q.natDegree = d ∧
    Q.Splits ∧
    Q.roots.card = d ∧
    Q.roots.toFinset.card = d ∧
    Q.roots.Nodup ∧
    ∀ x ∈ Q.roots, x < 0 := by
  have h := ordinary_corner_a1_quot_simpleNegRoots b c hb
  obtain ⟨hsp, hcard, hfin, hnodup, hneg⟩ := h.roots_props
  have hdegZ : (skew2RowQuot 1 b c).natDegree = min (1 + b) (b + c) - 1 := by
    rw [← natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℝ) from
      Int.cast_injective)]
    exact h.1
  exact ⟨hdegZ, h.1, hsp, hcard, hfin, hnodup, hneg⟩

/-- **Proposition 2 (`prop:corner-a1`, ordinary real-rootedness)**:
for all `b ≥ 1` and `c ≥ 0`, `descentPoly (skew2Row 1 b c)` is real-rooted. -/
theorem ordinary_corner_a1_realRooted (b c : ℕ) (hb : 1 ≤ b) :
    Open100.Open012.RealRooted (Open100.Open012.descentPoly (Open100.Open012.skew2Row 1 b c)) := by
  rw [RealRooted, descentPoly_skew2Row_eq_X_mul_quot 1 b c hb, Polynomial.map_mul, Polynomial.map_X]
  exact Splits.mul Splits.X (ordinary_corner_a1_quot_simpleNegRoots b c hb).roots_props.1

/-- **Proposition 2 (`prop:corner-a1`, full ordinary statement)**:
for all `b ≥ 1` and `c ≥ 0`, `W_D := descentPoly (skew2Row 1 b c)` has degree
`min (1 + b) (b + c)`, is real-rooted, and has only simple real zeros — all strictly negative
except one simple zero at `0`. -/
theorem ordinary_corner_a1 (b c : ℕ) (hb : 1 ≤ b) :
    let W_Z := descentPoly (skew2Row 1 b c)
    let W := W_Z.map (Int.castRingHom ℝ)
    let d := min (1 + b) (b + c)
    W_Z.natDegree = d ∧
    RealRooted W_Z ∧
    W.roots.card = d ∧
    W.roots.toFinset.card = d ∧
    W.roots.Nodup ∧
    W.rootMultiplicity 0 = 1 ∧
    ∀ x ∈ W.roots, x = 0 ∨ x < 0 := by
  have hQ := ordinary_corner_a1_quot_simpleNegRoots b c hb
  obtain ⟨_, hQcard, _, hQnodup, hQneg⟩ := hQ.roots_props
  have hQne : (skew2RowQuot 1 b c).map (Int.castRingHom ℝ) ≠ 0 := hQ.ne_zero
  have hQ0 : (0 : ℝ) ∉ ((skew2RowQuot 1 b c).map (Int.castRingHom ℝ)).roots := by
    intro hmem
    exact (lt_irrefl (0 : ℝ)) (hQneg 0 hmem)
  have hW_eq : (descentPoly (skew2Row 1 b c)).map (Int.castRingHom ℝ) =
      X * (skew2RowQuot 1 b c).map (Int.castRingHom ℝ) := by
    rw [descentPoly_skew2Row_eq_X_mul_quot 1 b c hb, Polynomial.map_mul, Polynomial.map_X]
  have hWroots : ((descentPoly (skew2Row 1 b c)).map (Int.castRingHom ℝ)).roots =
      0 ::ₘ ((skew2RowQuot 1 b c).map (Int.castRingHom ℝ)).roots := by
    rw [hW_eq, roots_mul (mul_ne_zero X_ne_zero hQne), roots_X]
    simp
  have hWdeg : ((descentPoly (skew2Row 1 b c)).map (Int.castRingHom ℝ)).natDegree =
      min (1 + b) (b + c) := by
    rw [hW_eq, natDegree_X_mul hQne, hQ.1]
    omega
  have hWZdeg : (descentPoly (skew2Row 1 b c)).natDegree = min (1 + b) (b + c) := by
    rw [← natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℝ) from
      Int.cast_injective)]
    exact hWdeg
  have hWcard : ((descentPoly (skew2Row 1 b c)).map (Int.castRingHom ℝ)).roots.card =
      min (1 + b) (b + c) := by
    rw [hWroots, Multiset.card_cons, hQcard]
    omega
  have hWnodup : ((descentPoly (skew2Row 1 b c)).map (Int.castRingHom ℝ)).roots.Nodup := by
    rw [hWroots]
    exact Multiset.nodup_cons.mpr ⟨hQ0, hQnodup⟩
  have hWfin : ((descentPoly (skew2Row 1 b c)).map (Int.castRingHom ℝ)).roots.toFinset.card =
      min (1 + b) (b + c) := by
    rw [Multiset.toFinset_card_eq_card_iff_nodup.mpr hWnodup, hWcard]
  have hWmult0 : ((descentPoly (skew2Row 1 b c)).map (Int.castRingHom ℝ)).rootMultiplicity 0 = 1 := by
    rw [← count_roots, hWroots, Multiset.count_cons_self, Multiset.count_eq_zero.mpr hQ0]
  have hWsign : ∀ x ∈ ((descentPoly (skew2Row 1 b c)).map (Int.castRingHom ℝ)).roots,
      x = 0 ∨ x < 0 := by
    intro x hx
    rw [hWroots, Multiset.mem_cons] at hx
    rcases hx with rfl | hxQ
    · exact Or.inl rfl
    · exact Or.inr (hQneg x hxQ)
  exact ⟨hWZdeg, ordinary_corner_a1_realRooted b c hb, hWcard, hWfin, hWnodup, hWmult0, hWsign⟩

/-- The natural descent polynomial `N (skew2Row 1 b c)` has degree `min (1 + b) (b + c)` and
only simple strictly negative real roots. -/
theorem natural_corner_a1_simpleNegRoots (b c : ℕ) (hb : 1 ≤ b) :
    HasSimpleNegRoots ((N (skew2Row 1 b c)).map (Int.castRingHom ℝ))
      (min (1 + b) (b + c)) := by
  let p : ℕ := 1 + b
  let q : ℕ := b + c
  have hm2 : 2 ≤ p + 1 := by dsimp [p]; omega
  have hmr : p + 1 ≤ q + 2 := by dsimp [p, q]; omega
  have hH : HasSimpleNegRoots (Fpoly (p + 1) (q + 2)).derivative p := by
    simpa [Nat.add_sub_cancel] using Fpoly_deriv_hasSimpleNegRoots (p + 1) (q + 2) hm2 hmr
  let A : ℝ := (q : ℝ) + 1
  let B : ℝ := (q : ℝ) - p
  have hA : 0 < A := by dsimp [A]; positivity
  have hAB_eq : A + B * (p : ℝ) = ((b : ℝ) + 2) * (c : ℝ) := by
    dsimp [A, B, p, q]
    push_cast
    ring
  have hAB : 0 ≤ A + B * (p : ℝ) := by
    rw [hAB_eq]
    positivity
  have heul := eulerOp_hasSimpleNegRoots (show 1 ≤ p by dsimp [p]; omega) hH hA hAB
  have hdeg_eq : (if A + B * (p : ℝ) = 0 then p - 1 else p) = min (1 + b) (b + c) := by
    rw [hAB_eq]
    by_cases hc : c = 0
    · subst hc
      simp [p]
    · have hne : ((b : ℝ) + 2) * (c : ℝ) ≠ 0 := by
        have hc' : (0 : ℝ) < c := by exact_mod_cast (Nat.pos_of_ne_zero hc)
        exact (mul_pos (by positivity) hc').ne'
      simp only [hne, ↓reduceIte]
      dsimp [p]
      omega
  rw [hdeg_eq] at heul
  have hden : 0 < ((p : ℝ) + 1) * ((q : ℝ) + 1) * ((q : ℝ) + 2) := by positivity
  have hscaled : HasSimpleNegRoots
      (C (((p : ℝ) + 1) * ((q : ℝ) + 1) * ((q : ℝ) + 2)) *
        (N (skew2Row 1 b c)).map (Int.castRingHom ℝ))
      (min (1 + b) (b + c)) := by
    rw [natural_corner_a1_euler_eq b c]
    exact heul
  exact hscaled.of_scale_pos hden

/-- **Proposition 2 (`prop:corner-a1`, natural real-rootedness)**:
for all `b ≥ 1` and `c ≥ 0`, `N (skew2Row 1 b c)` is real-rooted. -/
theorem natural_corner_a1_realRooted (b c : ℕ) (hb : 1 ≤ b) :
    Open100.Open012.RealRooted (Open100.Natural012.N (Open100.Open012.skew2Row 1 b c)) :=
  (natural_corner_a1_simpleNegRoots b c hb).roots_props.1

/-- **Proposition 2 (`prop:corner-a1`, full natural statement)**:
for all `b ≥ 1` and `c ≥ 0`, `N_D := N (skew2Row 1 b c)` has degree `min (1 + b) (b + c)`,
is real-rooted, and has only simple strictly negative real zeros. -/
theorem natural_corner_a1 (b c : ℕ) (hb : 1 ≤ b) :
    let N_Z := N (skew2Row 1 b c)
    let P := N_Z.map (Int.castRingHom ℝ)
    let d := min (1 + b) (b + c)
    N_Z.natDegree = d ∧
    RealRooted N_Z ∧
    P.roots.card = d ∧
    P.roots.toFinset.card = d ∧
    P.roots.Nodup ∧
    ∀ x ∈ P.roots, x < 0 := by
  have h := natural_corner_a1_simpleNegRoots b c hb
  obtain ⟨hsp, hcard, hfin, hnodup, hneg⟩ := h.roots_props
  have hdegZ : (N (skew2Row 1 b c)).natDegree = min (1 + b) (b + c) := by
    rw [← natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℝ) from
      Int.cast_injective)]
    exact h.1
  exact ⟨hdegZ, hsp, hcard, hfin, hnodup, hneg⟩

/-- **Proposition 2 (`prop:corner-a1`, combined statement)** for `D = skew2Row 1 b c`
(`b ≥ 1`, `c ≥ 0`): both `W_D` and `N_D` have degree `min (1 + b) (b + c)` and only simple real
zeros, with all zeros of `N_D` strictly negative and all zeros of `W_D` strictly negative except
one simple zero at `0`. -/
theorem prop_corner_a1 (b c : ℕ) (hb : 1 ≤ b) :
    let D := skew2Row 1 b c
    let d := min (1 + b) (b + c)
    let W := (descentPoly D).map (Int.castRingHom ℝ)
    let P := (N D).map (Int.castRingHom ℝ)
    ((descentPoly D).natDegree = d ∧ RealRooted (descentPoly D) ∧
      W.roots.card = d ∧ W.roots.Nodup ∧ W.rootMultiplicity 0 = 1 ∧
      ∀ x ∈ W.roots, x = 0 ∨ x < 0) ∧
    ((N D).natDegree = d ∧ RealRooted (N D) ∧
      P.roots.card = d ∧ P.roots.Nodup ∧
      ∀ x ∈ P.roots, x < 0) := by
  obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ := ordinary_corner_a1 b c hb
  obtain ⟨k1, k2, k3, _, k5, k6⟩ := natural_corner_a1 b c hb
  exact ⟨⟨h1, h2, h3, h5, h6, h7⟩, ⟨k1, k2, k3, k5, k6⟩⟩

end


end Open100.Open012Extensions
