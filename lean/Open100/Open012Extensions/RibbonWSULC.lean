import Open100.Open012Ext

/-!
# OPEN-012 Extension: Theorem 9(a) — Width-3 Ribbons `S(P, Q, R)` (Ordinary Descents)

Formalization of Theorem 9(a) (`thm:ribbon-ulc`, part (a)) of OPEN-012 (zero `sorry`,
zero `admit`, zero `native_decide`, standard axioms only):

1. Explicit ordinary-descent quotient polynomial `wsQuot P Q R` and full polynomial
   `wsPoly P Q R = X ^ R * wsQuot P Q R` for `0 ≤ P ≤ Q` and `R ≥ 1`.
2. Exact degree `wsQuot_natDegree : (wsQuot P Q R).natDegree = P` and strict ultra-log-concavity
   `strictULC_wsQuot : StrictULC (wsQuot P Q R) P` via the exact adjacent-coefficient recurrence.
   We also record (`not_strictULC_wsPoly_of_two_le`) that for `R ≥ 2`, `wsPoly P Q R` itself is not
   strictly ULC in degree `R + P` because its low coefficients `0, ..., R - 1` vanish.
3. End-to-end combinatorial bridge from `Open100.Open012.SkewShape` and `descentPoly`:
   defining `ribbonS P Q R : SkewShape` for `(P + 1, 1^{R-1}, Q + 1)` (all adjacent overlaps `1`)
   and proving `descentPoly (ribbonS P Q R) = wsPoly P Q R` directly from `SYT (ribbonS P Q R)`
   via a descent-preserving bijection with valid ternary words and binary run expansion.
-/

namespace Open100.Open012Extensions

open scoped BigOperators
open Polynomial Finset Open100.Open012 Open100.Open012Ext

/-! ## 1. Explicit ordinary-descent polynomials `wsQuot` and `wsPoly` -/

/-- The `j`-th coefficient of `W_{S(P,Q,R)}(t) / t^R`:
`C(R + j - 1, j) * C(P + R, P - j) * C(Q + R, Q - j)`. -/
def wsCoeff (P Q R j : ℕ) : ℕ :=
  (R + j - 1).choose j * (P + R).choose (P - j) * (Q + R).choose (Q - j)

/-- Explicit ordinary-descent quotient polynomial `W_{S(P,Q,R)}(t) / t^R` from Theorem 9(a). -/
noncomputable def wsQuot (P Q R : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (P + 1),
    C ((((R + j - 1).choose j * (P + R).choose (P - j) * (Q + R).choose (Q - j) : ℕ) : ℤ)) * X ^ j

/-- Explicit ordinary-descent polynomial `W_{S(P,Q,R)}(t) = t^R * wsQuot P Q R`. -/
noncomputable def wsPoly (P Q R : ℕ) : Polynomial ℤ :=
  X ^ R * wsQuot P Q R

lemma coeff_wsQuot (P Q R j : ℕ) :
    (wsQuot P Q R).coeff j = if j ≤ P then (wsCoeff P Q R j : ℤ) else 0 := by
  unfold wsQuot wsCoeff
  change (Polynomial.lcoeff ℤ j) (∑ i ∈ Finset.range (P + 1), _) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ P
  · rw [ite_eq_left_iff.mpr (fun h => absurd hj h), Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hj), Finset.sum_eq_zero]
    intro b hb
    rw [Finset.mem_range] at hb
    simp [show j ≠ b by omega]

lemma wsCoeff_pos (P Q R j : ℕ) (hPQ : P ≤ Q) (hR : 1 ≤ R) (hj : j ≤ P) :
    0 < wsCoeff P Q R j := by
  unfold wsCoeff
  exact Nat.mul_pos (Nat.mul_pos
    (Nat.choose_pos (by omega))
    (Nat.choose_pos (by omega)))
    (Nat.choose_pos (by omega))

/-- Exact degree of `wsQuot P Q R`: `natDegree = P` for `0 ≤ P ≤ Q`, `1 ≤ R`. -/
theorem wsQuot_natDegree (P Q R : ℕ) (hPQ : P ≤ Q) (hR : 1 ≤ R) :
    (wsQuot P Q R).natDegree = P := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_wsQuot]
    simp [show ¬(k ≤ P) by omega]
  · rw [coeff_wsQuot]
    simp only [le_refl, ↓reduceIte]
    exact_mod_cast (wsCoeff_pos P Q R P hPQ hR le_rfl).ne'

/-- Exact degree of `wsPoly P Q R`: `natDegree = R + P` for `0 ≤ P ≤ Q`, `1 ≤ R`. -/
theorem wsPoly_natDegree (P Q R : ℕ) (hPQ : P ≤ Q) (hR : 1 ≤ R) :
    (wsPoly P Q R).natDegree = R + P := by
  have hne : wsQuot P Q R ≠ 0 := by
    intro h
    have hc : (wsQuot P Q R).coeff P = 0 := by rw [h, Polynomial.coeff_zero]
    rw [coeff_wsQuot] at hc
    simp only [le_refl, ↓reduceIte] at hc
    exact (wsCoeff_pos P Q R P hPQ hR le_rfl).ne' (by exact_mod_cast hc)
  unfold wsPoly
  rw [Polynomial.natDegree_mul (pow_ne_zero R Polynomial.X_ne_zero) hne,
    Polynomial.natDegree_X_pow, wsQuot_natDegree P Q R hPQ hR]

/-! ## 2. Strict ultra-log-concavity of `wsQuot P Q R` -/

/-- Exact integer recurrence between consecutive coefficients of `wsQuot P Q R`:
`c_{j+1} * (j + 1) * (R + j + 1)^2 = c_j * (R + j) * (P - j) * (Q - j)`. -/
lemma wsCoeff_succ_recurrence (P Q R j : ℕ) (hPQ : P ≤ Q) (hR : 1 ≤ R) (hj : j < P) :
    wsCoeff P Q R (j + 1) * (j + 1) * (R + j + 1) ^ 2 =
      wsCoeff P Q R j * (R + j) * (P - j) * (Q - j) := by
  have h1 : (R + (j + 1) - 1).choose (j + 1) * (j + 1) = (R + j - 1).choose j * (R + j) := by
    have h := Nat.add_one_mul_choose_eq (R + j - 1) j
    have heq : R + j - 1 + 1 = R + j := by omega
    rw [heq] at h
    rw [show R + (j + 1) - 1 = R + j by omega]
    linarith
  have h2 : (P + R).choose (P - (j + 1)) * (R + j + 1) = (P + R).choose (P - j) * (P - j) := by
    have h := Nat.choose_succ_right_eq (P + R) (P - (j + 1))
    have hsub1 : P - (j + 1) + 1 = P - j := by omega
    have hsub2 : P + R - (P - (j + 1)) = R + j + 1 := by omega
    rw [hsub1, hsub2] at h
    exact h.symm
  have h3 : (Q + R).choose (Q - (j + 1)) * (R + j + 1) = (Q + R).choose (Q - j) * (Q - j) := by
    have h := Nat.choose_succ_right_eq (Q + R) (Q - (j + 1))
    have hsub1 : Q - (j + 1) + 1 = Q - j := by omega
    have hsub2 : Q + R - (Q - (j + 1)) = R + j + 1 := by omega
    rw [hsub1, hsub2] at h
    exact h.symm
  unfold wsCoeff
  calc
    (R + (j + 1) - 1).choose (j + 1) * (P + R).choose (P - (j + 1)) *
        (Q + R).choose (Q - (j + 1)) * (j + 1) * (R + j + 1) ^ 2
      = ((R + (j + 1) - 1).choose (j + 1) * (j + 1)) *
          ((P + R).choose (P - (j + 1)) * (R + j + 1)) *
          ((Q + R).choose (Q - (j + 1)) * (R + j + 1)) := by ring
    _ = ((R + j - 1).choose j * (R + j)) *
          ((P + R).choose (P - j) * (P - j)) *
          ((Q + R).choose (Q - j) * (Q - j)) := by rw [h1, h2, h3]
    _ = (R + j - 1).choose j * (P + R).choose (P - j) * (Q + R).choose (Q - j) *
          (R + j) * (P - j) * (Q - j) := by ring

/-- **Theorem 9(a) (analytic core)**: for all `0 ≤ P ≤ Q` and `1 ≤ R`, `wsQuot P Q R` is
strictly ultra-log-concave in its intrinsic degree `P`. -/
theorem strictULC_wsQuot (P Q R : ℕ) (hPQ : P ≤ Q) (hR : 1 ≤ R) :
    Open100.Open012Ext.StrictULC (wsQuot P Q R) P := by
  intro k hk1 hkP
  rw [coeff_wsQuot, coeff_wsQuot, coeff_wsQuot]
  simp only [show k ≤ P by omega, show k - 1 ≤ P by omega, show k + 1 ≤ P by omega, ↓reduceIte]
  have hprev := wsCoeff_succ_recurrence P Q R (k - 1) hPQ hR (by omega)
  have hnext := wsCoeff_succ_recurrence P Q R k hPQ hR (by omega)
  rw [show k - 1 + 1 = k by omega,
    show R + (k - 1) + 1 = R + k by omega,
    show R + (k - 1) = R + k - 1 by omega,
    show P - (k - 1) = P - k + 1 by omega,
    show Q - (k - 1) = Q - k + 1 by omega] at hprev
  have hnat :
      wsCoeff P Q R (k - 1) * wsCoeff P Q R (k + 1) * (k + 1) * (P - k + 1) *
        ((R + k - 1) * (Q - k + 1) * (R + k + 1) ^ 2) =
      wsCoeff P Q R k ^ 2 * k * (P - k) * ((R + k) ^ 3 * (Q - k)) := by
    calc
      wsCoeff P Q R (k - 1) * wsCoeff P Q R (k + 1) * (k + 1) * (P - k + 1) *
          ((R + k - 1) * (Q - k + 1) * (R + k + 1) ^ 2)
        = (wsCoeff P Q R (k - 1) * (R + k - 1) * (P - k + 1) * (Q - k + 1)) *
            (wsCoeff P Q R (k + 1) * (k + 1) * (R + k + 1) ^ 2) := by ring
      _ = (wsCoeff P Q R k * k * (R + k) ^ 2) *
            (wsCoeff P Q R k * (R + k) * (P - k) * (Q - k)) := by rw [← hprev, hnext]
      _ = wsCoeff P Q R k ^ 2 * k * (P - k) * ((R + k) ^ 3 * (Q - k)) := by ring
  have hM : (R + k) ^ 3 * (Q - k) < (R + k - 1) * (Q - k + 1) * (R + k + 1) ^ 2 := by
    have hM_z :
        (((R + k) ^ 3 * (Q - k) : ℕ) : ℤ) <
          (((R + k - 1) * (Q - k + 1) * (R + k + 1) ^ 2 : ℕ) : ℤ) := by
      have hsub : ((R + k - 1 : ℕ) : ℤ) = (R : ℤ) + (k : ℤ) - 1 := by omega
      push_cast
      rw [hsub]
      set u : ℤ := (R : ℤ) + (k : ℤ)
      set v : ℤ := ((Q - k : ℕ) : ℤ)
      have hu : 2 ≤ u := by dsimp [u]; omega
      have hv : 1 ≤ v := by dsimp [v]; omega
      have hdiff : (u - 1) * (v + 1) * (u + 1) ^ 2 - u ^ 3 * v =
          u ^ 3 + (u ^ 2 - u - 1) * (v + 1) := by ring
      have hquad : 0 < u ^ 2 - u - 1 := by nlinarith
      have hcube : 0 < u ^ 3 := by positivity
      nlinarith
    exact_mod_cast hM_z
  have hLpos : 0 < wsCoeff P Q R k ^ 2 * k * (P - k) := by
    have hc := wsCoeff_pos P Q R k hPQ hR (by omega)
    have hPk : 0 < P - k := by omega
    positivity
  have hmul :
      wsCoeff P Q R (k - 1) * wsCoeff P Q R (k + 1) * (k + 1) * (P - k + 1) *
        ((R + k - 1) * (Q - k + 1) * (R + k + 1) ^ 2) <
      wsCoeff P Q R k ^ 2 * k * (P - k) *
        ((R + k - 1) * (Q - k + 1) * (R + k + 1) ^ 2) := by
    rw [hnat]
    exact Nat.mul_lt_mul_of_pos_left hM hLpos
  have hstrict_nat :
      wsCoeff P Q R (k - 1) * wsCoeff P Q R (k + 1) * (k + 1) * (P - k + 1) <
      wsCoeff P Q R k ^ 2 * k * (P - k) :=
    Nat.lt_of_mul_lt_mul_right hmul
  exact_mod_cast hstrict_nat

/-- For `R ≥ 2`, `wsPoly P Q R` is *not* strictly ULC in degree `R + P` because its `X^1`
coefficient vanishes (only the quotient `wsQuot = W_S / t^R` is strictly ULC, matching
Theorem 9(a)). -/
theorem not_strictULC_wsPoly_of_two_le (P Q R : ℕ) (hR : 2 ≤ R) :
    ¬ Open100.Open012Ext.StrictULC (wsPoly P Q R) (R + P) := by
  intro h
  have h1 := h 1 le_rfl (by omega)
  have hc1 : (wsPoly P Q R).coeff 1 = 0 := by
    unfold wsPoly
    rw [Polynomial.coeff_X_pow_mul']
    simp [show ¬(R ≤ 1) by omega]
  have hc0 : (wsPoly P Q R).coeff 0 = 0 := by
    unfold wsPoly
    rw [Polynomial.coeff_X_pow_mul']
    simp [show ¬(R ≤ 0) by omega]
  simp [hc1, hc0] at h1

/-! ## 3. Combinatorial SYT bridge: `descentPoly (ribbonS P Q R) = wsPoly P Q R` -/

/-- The width-3 ribbon skew shape `S(P, Q, R) = (P + 1, 1^{R-1}, Q + 1)` with all adjacent
overlaps equal to `1` and size `P + Q + R + 1` (for `R ≥ 1`). -/
def ribbonS (P Q R : ℕ) : SkewShape where
  lam := (Q + P + 1) :: List.replicate R (Q + 1)
  mu := List.replicate R Q ++ [0]
  lam_anti := by
    rw [List.pairwise_cons]
    refine ⟨fun x hx => ?_, List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
    rw [List.mem_replicate] at hx
    omega
  mu_anti := by
    rw [List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), List.pairwise_singleton _ _, ?_⟩
    intro a _ b hb
    rw [List.mem_singleton] at hb
    omega
  mu_le_lam := by
    intro i
    simp only [List.getD_eq_getElem?_getD]
    cases i with
    | zero =>
      cases R with
      | zero => simp
      | succ R => simp; omega
    | succ i =>
      by_cases hi : i < R
      · have hlam : ((Q + P + 1) :: List.replicate R (Q + 1))[i + 1]? = some (Q + 1) := by
          simp [hi]
        have hmu : (List.replicate R Q ++ [0])[i + 1]? = some (if i + 1 < R then Q else 0) := by
          by_cases h1 : i + 1 < R
          · simp [List.getElem?_append_left, h1]
          · have heq : i + 1 = R := by omega
            simp [heq]
        rw [hlam, hmu]
        split_ifs <;> simp
      · have hlam : ((Q + P + 1) :: List.replicate R (Q + 1))[i + 1]? = none := by
          apply List.getElem?_eq_none
          simp; omega
        have hmu : (List.replicate R Q ++ [0])[i + 1]? = none := by
          apply List.getElem?_eq_none
          simp; omega
        rw [hlam, hmu]

lemma mem_cells_ribbonS (P Q R : ℕ) (hR : 1 ≤ R) (p : ℕ × ℕ) :
    p ∈ (ribbonS P Q R).cells ↔
      (p.1 = 0 ∧ Q + 1 ≤ p.2 ∧ p.2 < Q + P + 1) ∨
      (p.1 ≤ R ∧ p.2 = Q) ∨
      (p.1 = R ∧ p.2 < Q) := by
  rw [SkewShape.mem_cells_iff]
  rcases p with ⟨r, c⟩
  simp only [ribbonS, List.getD_eq_getElem?_getD]
  by_cases hr0 : r = 0
  · subst hr0
    have hmu0 : (List.replicate R Q ++ [0])[0]? = some Q := by
      rw [List.getElem?_append_left (by simp; omega)]
      simp [show 0 < R by omega]
    simp only [List.getElem?_cons_zero, hmu0, Option.getD_some, true_and, Nat.zero_le,
      show (0 : ℕ) ≠ R by omega, false_and, or_false]
    omega
  · by_cases hrR : r < R
    · have hlam : ((Q + P + 1) :: List.replicate R (Q + 1))[r]? = some (Q + 1) := by
        cases r with
        | zero => omega
        | succ r' => simp [show r' < R by omega]
      have hmu : (List.replicate R Q ++ [0])[r]? = some Q := by
        rw [List.getElem?_append_left (by simp; omega)]
        simp [hrR]
      rw [hlam, hmu]
      simp only [Option.getD_some, hr0, false_and, false_or, show r ≠ R by omega, or_false]
      omega
    · by_cases hreq : r = R
      · rw [hreq]
        have hlam : ((Q + P + 1) :: List.replicate R (Q + 1))[R]? = some (Q + 1) := by
          cases R with
          | zero => omega
          | succ R' => simp
        have hmu : (List.replicate R Q ++ [0])[R]? = some 0 := by
          rw [List.getElem?_append_right (by simp)]
          simp
        rw [hlam, hmu]
        simp only [Option.getD_some, show R ≠ 0 by omega, false_and, false_or, le_rfl, true_and]
        omega
      · have hlam : ((Q + P + 1) :: List.replicate R (Q + 1))[r]? = none := by
          apply List.getElem?_eq_none
          simp; omega
        have hmu : (List.replicate R Q ++ [0])[r]? = none := by
          apply List.getElem?_eq_none
          simp; omega
        rw [hlam, hmu]
        simp only [Option.getD_none]
        omega

lemma size_ribbonS (P Q R : ℕ) (hR : 1 ≤ R) :
    (ribbonS P Q R).size = P + Q + R + 1 := by
  unfold SkewShape.size
  let setA := (Finset.range P).image (fun k => (0, Q + 1 + k))
  let setV := (Finset.range (R + 1)).image (fun r => (r, Q))
  let setB := (Finset.range Q).image (fun k => (R, k))
  have heq : (ribbonS P Q R).cells = setA ∪ setV ∪ setB := by
    ext ⟨r, c⟩
    rw [mem_cells_ribbonS P Q R hR]
    simp only [setA, setV, setB, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, h1, h2⟩ | ⟨h1, rfl⟩ | ⟨rfl, h1⟩)
      · left; left; exact ⟨c - (Q + 1), by omega, rfl, by omega⟩
      · left; right; exact ⟨r, by omega, rfl, rfl⟩
      · right; exact ⟨c, h1, rfl, rfl⟩
    · rintro ((⟨k, hk, rfl, rfl⟩ | ⟨r', hr', rfl, rfl⟩) | ⟨k, hk, rfl, rfl⟩)
      · left; exact ⟨rfl, by omega, by omega⟩
      · right; left; exact ⟨by omega, rfl⟩
      · right; right; exact ⟨rfl, hk⟩
  have hdAV : Disjoint setA setV := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [setA, setV, Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; simp at h; omega
  have hdAB : Disjoint setA setB := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [setA, setB, Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; simp at h; omega
  have hdVB : Disjoint setV setB := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [setV, setB, Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨k, hk, h⟩
    simp only [Finset.mem_range] at hk; simp at h; omega
  rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdAB, hdVB⟩),
    Finset.card_union_of_disjoint hdAV,
    Finset.card_image_of_injective _ (fun _ _ h => by simp at h; omega),
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    Finset.card_range, Finset.card_range, Finset.card_range]
  omega

/-- Three-letter alphabet classifying cells of `S(P, Q, R)`:
`A` (top arm, col `> Q`), `V` (vertical spine, col `= Q`), `B` (bottom arm, col `< Q`). -/
inductive RibbonLetter
  | A
  | V
  | B
  deriving DecidableEq, Repr

/-- Classify a cell of `ribbonS P Q R` by its column relative to `Q`. -/
def cellLetter (Q : ℕ) (p : ℕ × ℕ) : RibbonLetter :=
  if p.2 < Q then .B else if p.2 = Q then .V else .A

lemma cellLetter_eq_A_iff (Q : ℕ) (p : ℕ × ℕ) : cellLetter Q p = .A ↔ Q < p.2 := by
  unfold cellLetter; split_ifs <;> simp <;> omega

lemma cellLetter_eq_V_iff (Q : ℕ) (p : ℕ × ℕ) : cellLetter Q p = .V ↔ p.2 = Q := by
  unfold cellLetter; split_ifs <;> simp <;> omega

lemma cellLetter_eq_B_iff (Q : ℕ) (p : ℕ × ℕ) : cellLetter Q p = .B ↔ p.2 < Q := by
  unfold cellLetter; split_ifs <;> simp <;> omega

/-- Descent count on ternary words: a step `(x, y)` is a descent iff `x ∈ {A, V}` and
`y ∈ {V, B}`. -/
def ribDes : List RibbonLetter → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if x != .B && y != .A then 1 else 0) + ribDes (y :: rest)

/-- Ascent (`true` followed by `false`) count on binary words. -/
def listAsc : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if x && !y then 1 else 0) + listAsc (y :: rest)

lemma listDes_append_false (w : List Bool) : listDes (w ++ [false]) = listDes w := by
  induction w with
  | nil => simp [listDes]
  | cons x xs ih =>
    cases xs with
    | nil => cases x <;> simp [listDes]
    | cons y ys =>
      simp only [List.cons_append, listDes] at ih ⊢
      omega

lemma listAsc_sub_listDes_cons (x : Bool) (xs : List Bool) :
    (listAsc (x :: xs) : ℤ) - (listDes (x :: xs) : ℤ) =
      (if x then 1 else 0) - (if (x :: xs).getLast (List.cons_ne_nil _ _) then 1 else 0) := by
  induction xs generalizing x with
  | nil => cases x <;> simp [listAsc, listDes]
  | cons y ys ih =>
    have hstep : ((if x && !y then 1 else 0 : ℕ) : ℤ) - ((if !x && y then 1 else 0 : ℕ) : ℤ) =
        (if x then 1 else 0) - (if y then 1 else 0) := by
      cases x <;> cases y <;> simp
    have hlast : (x :: y :: ys).getLast (List.cons_ne_nil _ _) =
        (y :: ys).getLast (List.cons_ne_nil _ _) := by simp
    rw [hlast]
    have h := ih y
    simp only [listAsc, listDes, Nat.cast_add]
    linarith

lemma listAsc_wrap (v : List Bool) :
    listAsc (true :: (v ++ [false])) = listDes v + 1 := by
  have h := listAsc_sub_listDes_cons true (v ++ [false])
  have hlast : (true :: (v ++ [false])).getLast (List.cons_ne_nil _ _) = false := by
    simp
  rw [hlast] at h
  have hdes : listDes (true :: (v ++ [false])) = listDes v := by
    rw [listDes_cons_true, listDes_append_false]
  rw [hdes] at h
  simp only [↓reduceIte, Bool.false_eq_true, sub_zero] at h
  omega

/-- Expand a ternary word to a binary word via `A ↦ [false]`, `B ↦ [true]`, `V ↦ [true, false]`. -/
def expand : List RibbonLetter → List Bool
  | [] => []
  | .A :: rest => false :: expand rest
  | .B :: rest => true :: expand rest
  | .V :: rest => true :: false :: expand rest

/-- Extract the boolean mask marking which `true :: false` occurrences in `expand w` came from
`.V` (`true`) versus `.B :: .A` (`false`). -/
def extractMask : List RibbonLetter → List Bool
  | [] => []
  | .V :: rest => true :: extractMask rest
  | .B :: .A :: rest => false :: extractMask rest
  | .B :: rest => extractMask rest
  | .A :: rest => extractMask rest

/-- Inverse of `(expand, extractMask)`: contract a binary word using a mask over its
`true :: false` pairs. -/
def contract : List Bool → List Bool → List RibbonLetter
  | [], _ => []
  | [false], _ => [.A]
  | [true], _ => [.B]
  | true :: false :: rest, true :: bs => .V :: contract rest bs
  | true :: false :: rest, false :: bs => .B :: .A :: contract rest bs
  | true :: false :: rest, [] => .B :: .A :: contract rest []
  | false :: y :: rest, bs => .A :: contract (y :: rest) bs
  | true :: true :: rest, bs => .B :: contract (true :: rest) bs

lemma listDes_expand (w : List RibbonLetter) : listDes (expand w) = ribDes w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => cases x <;> simp [expand, listDes, ribDes]
    | cons y ys =>
      cases x <;> cases y <;> simp [expand, listDes, ribDes] at ih ⊢ <;> omega

lemma listAsc_expand (w : List RibbonLetter) : listAsc (expand w) = (extractMask w).length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => cases x <;> simp [expand, listAsc, extractMask]
    | cons y ys =>
      cases x <;> cases y <;> simp [expand, listAsc, extractMask] at ih ⊢ <;> omega

lemma contract_expand_extractMask_aux (n : ℕ) :
    ∀ w : List RibbonLetter, w.length ≤ n → contract (expand w) (extractMask w) = w := by
  induction n with
  | zero =>
    intro w hw
    cases w with
    | nil => rfl
    | cons _ _ => simp at hw
  | succ n ih =>
    intro w hw
    match w with
    | [] => rfl
    | [x] => cases x <;> rfl
    | .V :: y :: ys =>
      simp only [expand, extractMask, contract]
      exact congrArg (.V :: ·) (ih (y :: ys) (by simp only [List.length_cons] at hw ⊢; omega))
    | .A :: y :: ys =>
      have hne : expand (y :: ys) ≠ [] := by cases y <;> simp [expand]
      cases he : expand (y :: ys) with
      | nil => exact absurd he hne
      | cons b bs =>
        simp only [expand, extractMask]
        rw [he]
        simp only [contract, ← he]
        exact congrArg (.A :: ·) (ih (y :: ys) (by simp only [List.length_cons] at hw ⊢; omega))
    | .B :: .A :: ys =>
      simp only [expand, extractMask, contract]
      exact congrArg (fun l => .B :: .A :: l)
        (ih ys (by simp only [List.length_cons] at hw ⊢; omega))
    | .B :: .B :: ys =>
      simp only [expand, extractMask, contract]
      have hrec := ih (.B :: ys) (by simp only [List.length_cons] at hw ⊢; omega)
      simp only [expand] at hrec
      exact congrArg (.B :: ·) hrec
    | .B :: .V :: ys =>
      simp only [expand, extractMask, contract]
      have hrec := ih (.V :: ys) (by simp only [List.length_cons] at hw ⊢; omega)
      simp only [expand] at hrec
      exact congrArg (.B :: ·) hrec

lemma contract_expand_extractMask (w : List RibbonLetter) :
    contract (expand w) (extractMask w) = w :=
  contract_expand_extractMask_aux w.length w le_rfl

lemma expand_contract_aux (n : ℕ) :
    ∀ (u bs : List Bool), u.length ≤ n → bs.length = listAsc u →
      expand (contract u bs) = u ∧
      extractMask (contract u bs) = bs ∧
      (contract u bs).count .V = bs.count true ∧
      (contract u bs).count .A + bs.count true = u.count false ∧
      (contract u bs).count .B + bs.count true = u.count true := by
  induction n with
  | zero =>
    intro u bs hu hbs
    cases u with
    | nil =>
      cases bs with
      | nil => simp [contract, expand, extractMask]
      | cons _ _ => simp [listAsc] at hbs
    | cons _ _ => simp at hu
  | succ n ih =>
    intro u bs hu hbs
    match u with
    | [] =>
      cases bs with
      | nil => simp [contract, expand, extractMask]
      | cons _ _ => simp [listAsc] at hbs
    | [false] =>
      cases bs with
      | nil => simp [contract, expand, extractMask]
      | cons _ _ => simp [listAsc] at hbs
    | [true] =>
      cases bs with
      | nil => simp [contract, expand, extractMask]
      | cons _ _ => simp [listAsc] at hbs
    | true :: false :: rest =>
      have hasc : listAsc (true :: false :: rest) = 1 + listAsc rest := by
        cases rest with
        | nil => simp [listAsc]
        | cons z zs => simp [listAsc]
      rw [hasc] at hbs
      cases bs with
      | nil => simp at hbs; omega
      | cons b bs' =>
        have hlen' : bs'.length = listAsc rest := by simp at hbs; omega
        have hrec := ih rest bs' (by simp only [List.length_cons] at hu ⊢; omega) hlen'
        rcases hrec with ⟨h1, h2, h3, h4, h5⟩
        cases b with
        | true =>
          refine ⟨by simp [contract, expand, h1], by simp [contract, extractMask, h2], ?_, ?_, ?_⟩
          · simp [contract, h3]
          · simp [contract]; omega
          · simp [contract]; omega
        | false =>
          refine ⟨by simp [contract, expand, h1], by simp [contract, extractMask, h2], ?_, ?_, ?_⟩
          · simp [contract, h3]
          · simp [contract]; omega
          · simp [contract]; omega
    | false :: y :: rest =>
      have hasc : listAsc (false :: y :: rest) = listAsc (y :: rest) := by simp [listAsc]
      rw [hasc] at hbs
      have hrec := ih (y :: rest) bs (by simp only [List.length_cons] at hu ⊢; omega) hbs
      rcases hrec with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨by simp [contract, expand, h1], by simp [contract, extractMask, h2], ?_, ?_, ?_⟩
      · simp [contract, h3]
      · rw [contract, List.count_cons]
        conv_rhs => rw [List.count_cons]
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · rw [contract, List.count_cons, List.count_cons]; simp; exact h5
    | true :: true :: rest =>
      have hasc : listAsc (true :: true :: rest) = listAsc (true :: rest) := by simp [listAsc]
      rw [hasc] at hbs
      have hrec := ih (true :: rest) bs (by simp only [List.length_cons] at hu ⊢; omega) hbs
      rcases hrec with ⟨h1, h2, h3, h4, h5⟩
      have hnotA : ∀ xs, contract (true :: rest) bs ≠ .A :: xs := by
        intro xs hcon
        have := congrArg expand hcon
        rw [h1] at this
        simp [expand] at this
      have hextr : extractMask (.B :: contract (true :: rest) bs) =
          extractMask (contract (true :: rest) bs) := by
        cases hc : contract (true :: rest) bs with
        | nil => rfl
        | cons z zs =>
          cases z with
          | A => exact absurd hc (hnotA zs)
          | V => rfl
          | B => rfl
      refine ⟨by simp [contract, expand, h1], by rw [contract, hextr, h2], ?_, ?_, ?_⟩
      · simp [contract, h3]
      · rw [contract, List.count_cons, List.count_cons]; simp; exact h4
      · rw [contract, List.count_cons]
        conv_rhs => rw [List.count_cons]
        simp only [beq_self_eq_true, ↓reduceIte]
        omega

lemma expand_contract (u bs : List Bool) (h : bs.length = listAsc u) :
    expand (contract u bs) = u :=
  (expand_contract_aux u.length u bs le_rfl h).1

lemma extractMask_contract (u bs : List Bool) (h : bs.length = listAsc u) :
    extractMask (contract u bs) = bs :=
  (expand_contract_aux u.length u bs le_rfl h).2.1

lemma count_V_contract (u bs : List Bool) (h : bs.length = listAsc u) :
    (contract u bs).count .V = bs.count true :=
  (expand_contract_aux u.length u bs le_rfl h).2.2.1

lemma count_A_contract (u bs : List Bool) (h : bs.length = listAsc u) :
    (contract u bs).count .A + bs.count true = u.count false :=
  (expand_contract_aux u.length u bs le_rfl h).2.2.2.1

lemma count_B_contract (u bs : List Bool) (h : bs.length = listAsc u) :
    (contract u bs).count .B + bs.count true = u.count true :=
  (expand_contract_aux u.length u bs le_rfl h).2.2.2.2

/-- Recursive check: `w` contains a `.V` and no `.A` precedes the first `.V`. -/
def noABeforeV : List RibbonLetter → Bool
  | [] => false
  | .V :: _ => true
  | .B :: rest => noABeforeV rest
  | .A :: _ => false

/-- Swap `.A` and `.B`, preserving `.V`. -/
def flipLetter : RibbonLetter → RibbonLetter
  | .A => .B
  | .V => .V
  | .B => .A

lemma noABeforeV_iff_head (w : List RibbonLetter) :
    noABeforeV w = true ↔
      (expand w).head? = some true ∧ (extractMask w).head? = some true := by
  induction w with
  | nil => simp [noABeforeV, expand, extractMask]
  | cons x xs ih =>
    cases x with
    | A => simp [noABeforeV, expand]
    | V => simp [noABeforeV, expand, extractMask]
    | B =>
      cases xs with
      | nil => simp [noABeforeV, expand, extractMask]
      | cons y ys =>
        cases y with
        | A => simp [noABeforeV, expand, extractMask]
        | V => simp [noABeforeV, expand, extractMask]
        | B =>
          simp only [noABeforeV, expand, extractMask, List.head?_cons, true_and] at ih ⊢
          exact ih

lemma expand_map_flip_reverse (w : List RibbonLetter) :
    expand (w.map flipLetter).reverse = ((expand w).map Bool.not).reverse := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have happ : ∀ u v : List RibbonLetter, expand (u ++ v) = expand u ++ expand v := by
      intro u v
      induction u with
      | nil => rfl
      | cons a as iha => cases a <;> simp [expand, iha]
    cases x <;> simp [flipLetter, expand, happ, ih]

lemma extractMask_append_single (u : List RibbonLetter) (x : RibbonLetter) :
    extractMask (u ++ [x]) =
      match x with
      | .V => extractMask u ++ [true]
      | .B => extractMask u
      | .A => if u.getLast? = some .B then extractMask u ++ [false] else extractMask u := by
  induction u with
  | nil => cases x <;> rfl
  | cons a as ih =>
    cases as with
    | nil => cases a <;> cases x <;> rfl
    | cons b bs =>
      cases a with
      | V =>
        simp only [List.cons_append, extractMask, List.getLast?_cons_cons] at ih ⊢
        cases x with
        | A => rw [ih]; split_ifs <;> rfl
        | V => simp [ih]
        | B => simp [ih]
      | A =>
        simp only [List.cons_append, extractMask, List.getLast?_cons_cons] at ih ⊢
        cases x with
        | A => exact ih
        | V => simp [ih]
        | B => simp [ih]
      | B =>
        cases b with
        | A =>
          have ih' := ih
          simp only [List.cons_append, extractMask, List.getLast?_cons_cons] at ih' ⊢
          cases x with
          | V => simp [ih']
          | B => simp [ih']
          | A =>
            cases bs with
            | nil => simp [extractMask]
            | cons c cs =>
              simp only [List.getLast?_cons_cons] at ih' ⊢
              rw [ih']
              split_ifs <;> rfl
        | V =>
          simp only [List.cons_append, extractMask, List.getLast?_cons_cons] at ih ⊢
          cases x with
          | A => exact ih
          | V => simp [ih]
          | B => simp [ih]
        | B =>
          simp only [List.cons_append, extractMask, List.getLast?_cons_cons] at ih ⊢
          cases x with
          | A => exact ih
          | V => simp [ih]
          | B => simp [ih]

lemma extractMask_map_flip_reverse (w : List RibbonLetter) :
    extractMask (w.map flipLetter).reverse = (extractMask w).reverse := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.reverse_cons]
    rw [extractMask_append_single]
    cases x with
    | V =>
      simp only [flipLetter, extractMask, List.reverse_cons, ih]
    | A =>
      simp only [flipLetter, extractMask, ih]
    | B =>
      simp only [flipLetter]
      cases xs with
      | nil => simp [extractMask]
      | cons y ys =>
        have hlast : ((y :: ys).map flipLetter).reverse.getLast? = some (flipLetter y) := by
          simp
        rw [hlast]
        cases y with
        | A =>
          simp only [flipLetter, ↓reduceIte, extractMask, List.reverse_cons] at ih ⊢
          rw [ih]
        | V =>
          simp only [flipLetter, Option.some.injEq, reduceCtorEq, ↓reduceIte, extractMask] at ih ⊢
          exact ih
        | B =>
          simp only [flipLetter, Option.some.injEq, reduceCtorEq, ↓reduceIte, extractMask] at ih ⊢
          exact ih

lemma noABeforeV_iff_forall (w : List RibbonLetter) (hV : 0 < w.count .V) :
    noABeforeV w = true ↔
      ∀ i (hi : i < w.length), w[i] = .A → 0 < (w.take i).count .V := by
  induction w with
  | nil => simp at hV
  | cons x xs ih =>
    cases x with
    | V =>
      simp only [noABeforeV, true_iff]
      intro i hi hA
      cases i with
      | zero => simp at hA
      | succ i => simp [List.take_succ_cons]
    | A =>
      simp only [noABeforeV, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨0, by simp, rfl, by simp⟩
    | B =>
      have hV' : 0 < xs.count .V := by
        simp only [List.count_cons, show (RibbonLetter.B == .V) = false by rfl,
          Bool.false_eq_true, ↓reduceIte, add_zero] at hV
        exact hV
      rw [noABeforeV, ih hV']
      constructor
      · intro h i hi hA
        cases i with
        | zero => simp at hA
        | succ i =>
          have := h i (by simp at hi; omega) (by simpa using hA)
          simpa [List.take_succ_cons, List.count_cons] using this
      · intro h i hi hA
        have := h (i + 1) (by simp; omega) (by simpa using hA)
        simpa [List.take_succ_cons, List.count_cons] using this

lemma count_V_map_flip_reverse (w : List RibbonLetter) :
    (w.map flipLetter).reverse.count .V = w.count .V := by
  rw [List.count_reverse]
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [flipLetter, ih]

lemma noBAfterLastV_iff_forall (w : List RibbonLetter) (hV : 0 < w.count .V) :
    noABeforeV (w.map flipLetter).reverse = true ↔
      ∀ i (hi : i < w.length), w[i] = .B → (w.take i).count .V < w.count .V := by
  have hV' : 0 < (w.map flipLetter).reverse.count .V := by
    rw [count_V_map_flip_reverse]; exact hV
  rw [noABeforeV_iff_forall _ hV']
  have hlen : (w.map flipLetter).reverse.length = w.length := by simp
  constructor
  · intro h i hi hB
    set j := w.length - 1 - i
    have hj : j < (w.map flipLetter).reverse.length := by omega
    have hjA : (w.map flipLetter).reverse[j] = .A := by
      rw [List.getElem_reverse, List.getElem_map]
      simp only [show (w.map flipLetter).length - 1 - j = i by simp; omega, hB, flipLetter]
    have hpos := h j hj hjA
    have hdrop : (w.map flipLetter).reverse.take j = ((w.drop (i + 1)).map flipLetter).reverse := by
      rw [List.take_reverse, List.map_drop, show (w.map flipLetter).length - j = i + 1 by simp; omega]
    rw [hdrop, count_V_map_flip_reverse] at hpos
    have hsplit : w = w.take (i + 1) ++ w.drop (i + 1) := (List.take_append_drop (i + 1) w).symm
    have htake : w.take (i + 1) = w.take i ++ [w[i]] := List.take_succ_eq_append_getElem hi
    have hcnt : w.count .V = (w.take i).count .V + [w[i]].count .V + (w.drop (i + 1)).count .V := by
      conv_lhs => rw [hsplit]
      rw [List.count_append, htake, List.count_append]
    rw [hB] at hcnt
    simp only [List.count_singleton, show (RibbonLetter.B == .V) = false by rfl,
      Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
    omega
  · intro h j hj hjA
    set i := w.length - 1 - j
    have hi : i < w.length := by omega
    have hget : (w.map flipLetter).reverse[j] = flipLetter w[i] := by
      rw [List.getElem_reverse, List.getElem_map]
      simp only [show (w.map flipLetter).length - 1 - j = i by simp; omega]
    rw [hget] at hjA
    have hB : w[i] = .B := by cases hwi : w[i] <;> simp [hwi, flipLetter] at hjA ⊢
    have hlt := h i hi hB
    have hdrop : (w.map flipLetter).reverse.take j = ((w.drop (i + 1)).map flipLetter).reverse := by
      rw [List.take_reverse, List.map_drop, show (w.map flipLetter).length - j = i + 1 by simp; omega]
    rw [hdrop, count_V_map_flip_reverse]
    have hsplit : w = w.take (i + 1) ++ w.drop (i + 1) := (List.take_append_drop (i + 1) w).symm
    have htake : w.take (i + 1) = w.take i ++ [w[i]] := List.take_succ_eq_append_getElem hi
    have hcnt : w.count .V = (w.take i).count .V + [w[i]].count .V + (w.drop (i + 1)).count .V := by
      conv_lhs => rw [hsplit]
      rw [List.count_append, htake, List.count_append]
    rw [hB] at hcnt
    simp only [List.count_singleton, show (RibbonLetter.B == .V) = false by rfl,
      Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
    omega

lemma noBAfterLastV_iff_last (w : List RibbonLetter) :
    noABeforeV (w.map flipLetter).reverse = true ↔
      (expand w).getLast? = some false ∧ (extractMask w).getLast? = some true := by
  rw [noABeforeV_iff_head, expand_map_flip_reverse, extractMask_map_flip_reverse,
    List.head?_reverse, List.head?_reverse]
  have hmap : ∀ l : List Bool, (l.map Bool.not).getLast? = l.getLast?.map Bool.not := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      cases as with
      | nil => rfl
      | cons b bs => simpa [List.getLast?_cons_cons] using ih
  rw [hmap]
  cases (expand w).getLast? with
  | none => simp
  | some b => cases b <;> simp

lemma card_words (p q : ℕ) : (words p q).card = Nat.choose (p + q) p := by
  suffices h : ∀ n p q, p + q = n → (words p q).card = Nat.choose n p from h (p + q) p q rfl
  intro n
  induction n with
  | zero =>
    intro p q hpq
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp hq; simp [words]
  | succ n ih =>
    intro p q hpq
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q => simp [words]
    | succ p =>
      cases q with
      | zero =>
        have : p = n := by omega
        subst this; simp [words]
      | succ q =>
        simp only [words]
        have hdisj : Disjoint ((words p (q + 1)).image (false :: ·))
            ((words (p + 1) q).image (true :: ·)) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          simp only [Finset.mem_image] at h1 h2
          rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          ih p (q + 1) (by omega), ih (p + 1) q (by omega), Nat.choose_succ_succ]

lemma bool_count_add (l : List Bool) : l.count false + l.count true = l.length := by
  induction l with
  | nil => simp
  | cons b rest ih => cases b <;> simp <;> omega

/-- Valid ternary words for `S(P, Q, R)` with `k` descents, constructed directly via the
bijection with `(v, bs_mid) ∈ words (P + R) (Q + R) × words (k - R) (R - 1)`. -/
def validRibbonWordsDes (P Q R k : ℕ) : Finset (List RibbonLetter) :=
  if R ≤ k then
    (((words (P + R) (Q + R)).filter (fun v => listDes v = k)) ×ˢ
      words (k - R) (R - 1)).image fun p =>
        contract (true :: (p.1 ++ [false])) (true :: (p.2 ++ [true]))
  else ∅

lemma mem_validRibbonWordsDes_iff (P Q R k : ℕ) (hR : 1 ≤ R) (w : List RibbonLetter) :
    w ∈ validRibbonWordsDes P Q R k ↔
      w.count .A = P ∧ w.count .V = R + 1 ∧ w.count .B = Q ∧
      noABeforeV w = true ∧ noABeforeV (w.map flipLetter).reverse = true ∧
      ribDes w = k := by
  constructor
  · intro hw
    unfold validRibbonWordsDes at hw
    split_ifs at hw with hRk
    · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Prod.exists] at hw
      rcases hw with ⟨v, bs, ⟨⟨hv, hdes⟩, hbs⟩, rfl⟩
      have hv_cnt := (mem_words_iff v (P + R) (Q + R)).mp hv
      have hbs_cnt := (mem_words_iff bs (k - R) (R - 1)).mp hbs
      have hbs_len : bs.length = k - 1 := by
        have := bool_count_add bs; omega
      have hmask_len : (true :: (bs ++ [true])).length = listAsc (true :: (v ++ [false])) := by
        rw [listAsc_wrap]; simp [hbs_len]; omega
      have hexp := expand_contract (true :: (v ++ [false])) (true :: (bs ++ [true])) hmask_len
      have hmsk := extractMask_contract (true :: (v ++ [false])) (true :: (bs ++ [true])) hmask_len
      have hcV := count_V_contract (true :: (v ++ [false])) (true :: (bs ++ [true])) hmask_len
      have hcA := count_A_contract (true :: (v ++ [false])) (true :: (bs ++ [true])) hmask_len
      have hcB := count_B_contract (true :: (v ++ [false])) (true :: (bs ++ [true])) hmask_len
      have hbst : (true :: (bs ++ [true])).count true = R + 1 := by
        simp [List.count_append, hbs_cnt.2]; omega
      have huf : (true :: (v ++ [false])).count false = P + R + 1 := by
        simp [List.count_append, hv_cnt.1]
      have hut : (true :: (v ++ [false])).count true = Q + R + 1 := by
        simp [List.count_append, hv_cnt.2]
      refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
      · rw [noABeforeV_iff_head, hexp, hmsk]; simp
      · rw [noBAfterLastV_iff_last, hexp, hmsk, ← List.cons_append, ← List.cons_append,
          List.getLast?_concat, List.getLast?_concat]
        exact ⟨rfl, rfl⟩
      · rw [← listDes_expand, hexp, listDes_cons_true, listDes_append_false, hdes]
    · simp at hw
  · rintro ⟨hA, hV, hB, h1, h2, hdes⟩
    have hhead := (noABeforeV_iff_head w).mp h1
    have hlast := (noBAfterLastV_iff_last w).mp h2
    have hmsk_cnt_t : (extractMask w).count true = R + 1 := by
      have := count_V_contract (expand w) (extractMask w) (listAsc_expand w).symm
      rw [contract_expand_extractMask] at this
      omega
    have huf_full : (expand w).count false = P + R + 1 := by
      have := count_A_contract (expand w) (extractMask w) (listAsc_expand w).symm
      rw [contract_expand_extractMask] at this
      omega
    have hut_full : (expand w).count true = Q + R + 1 := by
      have := count_B_contract (expand w) (extractMask w) (listAsc_expand w).symm
      rw [contract_expand_extractMask] at this
      omega
    have hexp_len : (expand w).length ≥ 2 := by
      have := bool_count_add (expand w); omega
    have hu_form : ∃ v : List Bool, expand w = true :: (v ++ [false]) := by
      cases hu : expand w with
      | nil => rw [hu] at hhead; simp at hhead
      | cons a as =>
        rw [hu] at hhead hlast hexp_len
        simp only [List.head?_cons, Option.some.injEq] at hhead
        have ha : a = true := hhead.1
        subst ha
        cases as using List.reverseRecOn with
        | nil => simp at hexp_len
        | append_singleton v b =>
          have hb : b = false := by
            have : (true :: (v ++ [b])).getLast? = some b := by
              rw [← List.cons_append, List.getLast?_concat]
            rw [this] at hlast
            exact Option.some.inj hlast.1
          subst hb
          exact ⟨v, rfl⟩
    rcases hu_form with ⟨v, hv_eq⟩
    have hmsk_len_ge : (extractMask w).length ≥ R + 1 := by
      have := List.count_le_length (a := true) (l := extractMask w)
      omega
    have hbs_form : ∃ bs : List Bool, extractMask w = true :: (bs ++ [true]) := by
      cases hm : extractMask w with
      | nil => rw [hm] at hhead; simp at hhead
      | cons a as =>
        rw [hm] at hhead hlast hmsk_len_ge
        simp only [List.head?_cons, Option.some.injEq] at hhead
        have ha : a = true := hhead.2
        subst ha
        cases as using List.reverseRecOn with
        | nil => simp at hmsk_len_ge; omega
        | append_singleton bs b =>
          have hb : b = true := by
            have : (true :: (bs ++ [b])).getLast? = some b := by
              rw [← List.cons_append, List.getLast?_concat]
            rw [this] at hlast
            exact Option.some.inj hlast.2
          subst hb
          exact ⟨bs, rfl⟩
    rcases hbs_form with ⟨bs, hbs_eq⟩
    have hv_des : listDes v = k := by
      rw [← hdes, ← listDes_expand, hv_eq, listDes_cons_true, listDes_append_false]
    have hmlen : (extractMask w).length = k + 1 := by
      rw [← listAsc_expand, hv_eq, listAsc_wrap, hv_des]
    have hRk : R ≤ k := by omega
    unfold validRibbonWordsDes
    rw [ite_eq_left_iff.mpr (fun h => absurd hRk h), Finset.mem_image]
    refine ⟨(v, bs), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter]
      rw [hv_eq] at huf_full hut_full
      simp [List.count_append] at huf_full hut_full
      rw [hbs_eq] at hmsk_cnt_t hmlen
      simp [List.count_append] at hmsk_cnt_t hmlen
      have hbs_sum := bool_count_add bs
      exact ⟨⟨(mem_words_iff v (P + R) (Q + R)).mpr ⟨by omega, by omega⟩, hv_des⟩,
        (mem_words_iff bs (k - R) (R - 1)).mpr ⟨by omega, by omega⟩⟩
    · rw [← hv_eq, ← hbs_eq, contract_expand_extractMask]

lemma card_validRibbonWordsDes (P Q R k : ℕ) (hR : 1 ≤ R) :
    (validRibbonWordsDes P Q R k).card =
      if R ≤ k then
        (R + (k - R) - 1).choose (k - R) * (P + R).choose k * (Q + R).choose k
      else 0 := by
  unfold validRibbonWordsDes
  split_ifs with hRk
  · rw [Finset.card_image_of_injOn]
    · rw [Finset.card_product, card_words_des, card_words]
      have hch : Nat.choose (k - R + (R - 1)) (k - R) = (R + (k - R) - 1).choose (k - R) := by
        congr 1; omega
      rw [hch]; ring
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
      have hlen : ∀ (v bs : List Bool), listDes v = k → bs ∈ words (k - R) (R - 1) →
          (true :: (bs ++ [true])).length = listAsc (true :: (v ++ [false])) := by
        intro v bs hv hbs
        have hc := (mem_words_iff bs (k - R) (R - 1)).mp hbs
        have hsum := bool_count_add bs
        rw [listAsc_wrap, hv]; simp; omega
      have hl1 := hlen p₁.1 p₁.2 hp₁.1.2 hp₁.2
      have hl2 := hlen p₂.1 p₂.2 hp₂.1.2 hp₂.2
      have hu := congrArg expand heq
      rw [expand_contract _ _ hl1, expand_contract _ _ hl2] at hu
      have hm := congrArg extractMask heq
      rw [extractMask_contract _ _ hl1, extractMask_contract _ _ hl2] at hm
      simp only [List.cons.injEq, true_and, List.append_cancel_right_eq] at hu hm
      exact Prod.ext hu hm
  · simp

/-- Convert an SYT of `ribbonS P Q R` to its ternary word of length `P + Q + R + 1`. -/
def ribbonSytToWord {P Q R : ℕ} (T : SYT (ribbonS P Q R)) : List RibbonLetter :=
  List.ofFn fun i : Fin (ribbonS P Q R).size => cellLetter Q (T.pos i)

lemma count_take_ofFn_ribbon {n : ℕ} (f : Fin n → RibbonLetter) (v : RibbonLetter)
    (m : ℕ) (hm : m ≤ n) :
    ((List.ofFn f).take m).count v =
      ((Finset.univ : Finset (Fin n)).filter fun j => j.val < m ∧ f j = v).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have htake : (List.ofFn f).take (m + 1) = (List.ofFn f).take m ++ [f ⟨m, by omega⟩] := by
      have : m < (List.ofFn f).length := by simp; omega
      rw [List.take_succ_eq_append_getElem this]; simp
    rw [htake, List.count_append, ih (by omega)]
    have hsplit : ((Finset.univ : Finset (Fin n)).filter fun j => j.val < m + 1 ∧ f j = v) =
        ((Finset.univ : Finset (Fin n)).filter fun j => j.val < m ∧ f j = v) ∪
        ((Finset.univ : Finset (Fin n)).filter fun j => j.val = m ∧ f j = v) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro ⟨h1, h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with h | h
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin n)).filter fun j => j.val < m ∧ f j = v)
        ((Finset.univ : Finset (Fin n)).filter fun j => j.val = m ∧ f j = v) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    by_cases hf : f ⟨m, by omega⟩ = v
    · have heq : ((Finset.univ : Finset (Fin n)).filter fun j => j.val = m ∧ f j = v) =
          {⟨m, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hj, _⟩; exact Fin.ext hj
        · rintro rfl; exact ⟨rfl, hf⟩
      rw [heq, Finset.card_singleton, List.count_singleton, hf]; simp
    · have heq : ((Finset.univ : Finset (Fin n)).filter fun j => j.val = m ∧ f j = v) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨hj, hv⟩
        have : j = ⟨m, by omega⟩ := Fin.ext hj
        rw [this] at hv; exact hf hv
      rw [heq, Finset.card_empty, List.count_singleton]
      have : (f ⟨m, by omega⟩ == v) = false := beq_eq_false_iff_ne.mpr hf
      simp [this]

lemma ribbonSytToWord_pos_eq {P Q R : ℕ} (hR : 1 ≤ R) (T : SYT (ribbonS P Q R))
    (i : Fin (ribbonS P Q R).size) :
    (cellLetter Q (T.pos i) = .A →
      T.pos i = (0, Q + 1 + ((ribbonSytToWord T).take i.val).count .A)) ∧
    (cellLetter Q (T.pos i) = .V →
      T.pos i = (((ribbonSytToWord T).take i.val).count .V, Q)) ∧
    (cellLetter Q (T.pos i) = .B →
      T.pos i = (R, ((ribbonSytToWord T).take i.val).count .B)) := by
  let f : Fin (ribbonS P Q R).size → RibbonLetter := fun j => cellLetter Q (T.pos j)
  have hmem := (mem_cells_ribbonS P Q R hR (T.pos i)).mp (T.mem i)
  refine ⟨?_, ?_, ?_⟩
  · intro hA
    have hgtQ : Q < (T.pos i).2 := (cellLetter_eq_A_iff Q _).mp hA
    have hiA : (T.pos i).1 = 0 ∧ Q + 1 ≤ (T.pos i).2 ∧ (T.pos i).2 < Q + P + 1 := by
      rcases hmem with h | ⟨_, hc⟩ | ⟨_, hc⟩ <;> [exact h; omega; omega]
    rw [show ribbonSytToWord T = List.ofFn f from rfl,
      count_take_ofFn_ribbon f .A i.val i.isLt.le]
    have hbij : ((Finset.univ : Finset (Fin (ribbonS P Q R).size)).filter
        fun j => j.val < i.val ∧ f j = .A).card = (Finset.Ico (Q + 1) (T.pos i).2).card := by
      refine Finset.card_bij (fun j _ => (T.pos j).2) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hj
        have hjgt : Q < (T.pos j).2 := (cellLetter_eq_A_iff Q _).mp hj.2
        have hmj := (mem_cells_ribbonS P Q R hR (T.pos j)).mp (T.mem j)
        have hjA : (T.pos j).1 = 0 ∧ Q + 1 ≤ (T.pos j).2 := by
          rcases hmj with ⟨h1, h2, _⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> [exact ⟨h1, h2⟩; omega; omega]
        have hlt : (T.pos j).2 < (T.pos i).2 := by
          by_contra hc; push Not at hc
          rcases eq_or_lt_of_le hc with heq | hgt
          · have := T.inj (Prod.ext (by omega) heq); omega
          · have := T.mono_row i j (by omega) hgt; omega
        exact Finset.mem_Ico.mpr ⟨hjA.2, hlt⟩
      · intro j₁ hj₁ j₂ hj₂ hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hj₁ hj₂
        have hg1 : Q < (T.pos j₁).2 := (cellLetter_eq_A_iff Q _).mp hj₁.2
        have hg2 : Q < (T.pos j₂).2 := (cellLetter_eq_A_iff Q _).mp hj₂.2
        have hm1 := (mem_cells_ribbonS P Q R hR (T.pos j₁)).mp (T.mem j₁)
        have hm2 := (mem_cells_ribbonS P Q R hR (T.pos j₂)).mp (T.mem j₂)
        have hr1 : (T.pos j₁).1 = 0 := by
          rcases hm1 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h; omega; omega]
        have hr2 : (T.pos j₂).1 = 0 := by
          rcases hm2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h; omega; omega]
        exact T.inj (Prod.ext (by omega) hc)
      · intro col hcol
        rw [Finset.mem_Ico] at hcol
        have hcell : (0, col) ∈ (ribbonS P Q R).cells :=
          (mem_cells_ribbonS P Q R hR _).mpr (Or.inl ⟨rfl, hcol.1, by omega⟩)
        let j := T.entry ⟨(0, col), hcell⟩
        have hposj : T.pos j = (0, col) := T.pos_entry ⟨(0, col), hcell⟩
        have hji : j < i := T.mono_row j i (by rw [hposj, hiA.1]) (by rw [hposj]; exact hcol.2)
        refine ⟨j, ?_, by rw [hposj]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, hposj, cellLetter_eq_A_iff]
        exact ⟨hji, by omega⟩
    rw [hbij, Nat.card_Ico]
    exact Prod.ext hiA.1 (by omega)
  · intro hV
    have heqQ : (T.pos i).2 = Q := (cellLetter_eq_V_iff Q _).mp hV
    have hiV : (T.pos i).1 ≤ R ∧ (T.pos i).2 = Q := by
      rcases hmem with ⟨_, hc, _⟩ | h | ⟨_, hc⟩ <;> [omega; exact h; omega]
    rw [show ribbonSytToWord T = List.ofFn f from rfl,
      count_take_ofFn_ribbon f .V i.val i.isLt.le]
    have hbij : ((Finset.univ : Finset (Fin (ribbonS P Q R).size)).filter
        fun j => j.val < i.val ∧ f j = .V).card = (Finset.range (T.pos i).1).card := by
      refine Finset.card_bij (fun j _ => (T.pos j).1) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hj
        have hjV : (T.pos j).2 = Q := (cellLetter_eq_V_iff Q _).mp hj.2
        have hlt : (T.pos j).1 < (T.pos i).1 := by
          by_contra hr; push Not at hr
          rcases eq_or_lt_of_le hr with heq | hgt
          · have := T.inj (Prod.ext heq (by omega)); omega
          · have := T.mono_col i j (by omega) hgt; omega
        exact Finset.mem_range.mpr hlt
      · intro j₁ hj₁ j₂ hj₂ hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hj₁ hj₂
        have hc1 : (T.pos j₁).2 = Q := (cellLetter_eq_V_iff Q _).mp hj₁.2
        have hc2 : (T.pos j₂).2 = Q := (cellLetter_eq_V_iff Q _).mp hj₂.2
        exact T.inj (Prod.ext hr (by omega))
      · intro r hr
        rw [Finset.mem_range] at hr
        have hcell : (r, Q) ∈ (ribbonS P Q R).cells :=
          (mem_cells_ribbonS P Q R hR _).mpr (Or.inr (Or.inl ⟨by omega, rfl⟩))
        let j := T.entry ⟨(r, Q), hcell⟩
        have hposj : T.pos j = (r, Q) := T.pos_entry ⟨(r, Q), hcell⟩
        have hji : j < i := T.mono_col j i (by rw [hposj, hiV.2]) (by rw [hposj]; exact hr)
        refine ⟨j, ?_, by rw [hposj]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, hposj, cellLetter_eq_V_iff]
        exact ⟨hji, trivial⟩
    rw [hbij, Finset.card_range]
    exact Prod.ext rfl hiV.2
  · intro hB
    have hltQ : (T.pos i).2 < Q := (cellLetter_eq_B_iff Q _).mp hB
    have hiB : (T.pos i).1 = R ∧ (T.pos i).2 < Q := by
      rcases hmem with ⟨_, hc, _⟩ | ⟨_, hc⟩ | h <;> [omega; omega; exact h]
    rw [show ribbonSytToWord T = List.ofFn f from rfl,
      count_take_ofFn_ribbon f .B i.val i.isLt.le]
    have hbij : ((Finset.univ : Finset (Fin (ribbonS P Q R).size)).filter
        fun j => j.val < i.val ∧ f j = .B).card = (Finset.range (T.pos i).2).card := by
      refine Finset.card_bij (fun j _ => (T.pos j).2) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hj
        have hjlt : (T.pos j).2 < Q := (cellLetter_eq_B_iff Q _).mp hj.2
        have hmj := (mem_cells_ribbonS P Q R hR (T.pos j)).mp (T.mem j)
        have hjB : (T.pos j).1 = R := by
          rcases hmj with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [omega; omega; exact h]
        have hlt : (T.pos j).2 < (T.pos i).2 := by
          by_contra hc; push Not at hc
          rcases eq_or_lt_of_le hc with heq | hgt
          · have := T.inj (Prod.ext (by omega) heq); omega
          · have := T.mono_row i j (by omega) hgt; omega
        exact Finset.mem_range.mpr hlt
      · intro j₁ hj₁ j₂ hj₂ hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hj₁ hj₂
        have hl1 : (T.pos j₁).2 < Q := (cellLetter_eq_B_iff Q _).mp hj₁.2
        have hl2 : (T.pos j₂).2 < Q := (cellLetter_eq_B_iff Q _).mp hj₂.2
        have hm1 := (mem_cells_ribbonS P Q R hR (T.pos j₁)).mp (T.mem j₁)
        have hm2 := (mem_cells_ribbonS P Q R hR (T.pos j₂)).mp (T.mem j₂)
        have hr1 : (T.pos j₁).1 = R := by
          rcases hm1 with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [omega; omega; exact h]
        have hr2 : (T.pos j₂).1 = R := by
          rcases hm2 with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [omega; omega; exact h]
        exact T.inj (Prod.ext (by omega) hc)
      · intro col hcol
        rw [Finset.mem_range] at hcol
        have hcell : (R, col) ∈ (ribbonS P Q R).cells :=
          (mem_cells_ribbonS P Q R hR _).mpr (Or.inr (Or.inr ⟨rfl, by omega⟩))
        let j := T.entry ⟨(R, col), hcell⟩
        have hposj : T.pos j = (R, col) := T.pos_entry ⟨(R, col), hcell⟩
        have hji : j < i := T.mono_row j i (by rw [hposj, hiB.1]) (by rw [hposj]; exact hcol)
        refine ⟨j, ?_, by rw [hposj]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, hposj, cellLetter_eq_B_iff]
        exact ⟨hji, by omega⟩
    rw [hbij, Finset.card_range]
    exact Prod.ext hiB.1 rfl

lemma ribDes_getElem_eq (w : List RibbonLetter) :
    ribDes w = ((Finset.range (w.length - 1)).filter fun i =>
      if h : i + 1 < w.length then (w[i] != .B) && (w[i + 1] != .A) else false).card := by
  induction w with
  | nil => simp [ribDes]
  | cons x xs ih =>
    cases xs with
    | nil => simp [ribDes]
    | cons y ys =>
      have hlen : (x :: y :: ys).length - 1 = ys.length + 1 := by simp
      have hlen' : (y :: ys).length - 1 = ys.length := by simp
      rw [hlen, Finset.range_add_one', Finset.filter_insert]
      have hnotmem : 0 ∉ ((Finset.range ys.length).filter
          (fun i => if h : i + 1 < (y :: ys).length then
            ((y :: ys)[i] != .B) && ((y :: ys)[i + 1] != .A) else false)).image (· + 1) := by
        simp
      have hcard_img : (((Finset.range ys.length).filter fun i =>
            if h : i + 1 < (y :: ys).length then
              ((y :: ys)[i] != .B) && ((y :: ys)[i + 1] != .A) else false).image (· + 1)).card =
          ribDes (y :: ys) := by
        rw [Finset.card_image_of_injective _ Nat.succ_injective, ← hlen', ← ih]
      have hfilt_shift :
          (Finset.map ⟨fun i => i + 1, Nat.succ_injective⟩ (Finset.range ys.length)).filter
            (fun i => if h : i + 1 < (x :: y :: ys).length then
              ((x :: y :: ys)[i] != .B) && ((x :: y :: ys)[i + 1] != .A) else false) =
          ((Finset.range ys.length).filter
            (fun i => if h : i + 1 < (y :: ys).length then
              ((y :: ys)[i] != .B) && ((y :: ys)[i + 1] != .A) else false)).image (· + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_image, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨i, hi, rfl⟩, hp⟩
          refine ⟨i, ⟨hi, ?_⟩, rfl⟩
          have h1 : i + 1 < (y :: ys).length := by simp; omega
          have h2 : i + 1 + 1 < (x :: y :: ys).length := by simp; omega
          simpa [h1, h2] using hp
        · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
          refine ⟨⟨i, hi, rfl⟩, ?_⟩
          have h1 : i + 1 < (y :: ys).length := by simp; omega
          have h2 : i + 1 + 1 < (x :: y :: ys).length := by simp; omega
          simpa [h1, h2] using hp
      have h0cond : (if h : 0 + 1 < (x :: y :: ys).length then
          ((x :: y :: ys)[0] != .B) && ((x :: y :: ys)[0 + 1] != .A) else false) =
          ((x != .B) && (y != .A)) := by simp
      rw [h0cond]
      simp only [ribDes]
      by_cases hxy : ((x != .B) && (y != .A)) = true
      · simp only [hxy, ite_true]
        rw [hfilt_shift, Finset.card_insert_of_notMem hnotmem, hcard_img]; omega
      · simp only [hxy, Bool.false_eq_true, ite_false]
        rw [hfilt_shift, hcard_img, zero_add]

lemma ribbonSytToWord_mem_valid {P Q R : ℕ} (hR : 1 ≤ R) (T : SYT (ribbonS P Q R)) :
    ribbonSytToWord T ∈ validRibbonWordsDes P Q R T.des := by
  set w := ribbonSytToWord T
  have hwlen : w.length = (ribbonS P Q R).size := by simp [w, ribbonSytToWord]
  have hcnt : ∀ c : RibbonLetter, w.count c =
      ((Finset.univ : Finset (Fin (ribbonS P Q R).size)).filter
        fun j => cellLetter Q (T.pos j) = c).card := by
    intro c
    have htake : w.take (ribbonS P Q R).size = w := List.take_of_length_le (by omega)
    rw [← htake]
    simpa [w, ribbonSytToWord] using
      count_take_ofFn_ribbon (fun j : Fin (ribbonS P Q R).size => cellLetter Q (T.pos j))
        c (ribbonS P Q R).size le_rfl
  have hA : w.count .A = P := by
    rw [hcnt .A]
    have hbij : ((Finset.univ : Finset (Fin (ribbonS P Q R).size)).filter
        fun j => cellLetter Q (T.pos j) = .A).card = (Finset.range P).card := by
      refine Finset.card_bij (fun j _ => (T.pos j).2 - (Q + 1)) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cellLetter_eq_A_iff] at hj
        have hm := (mem_cells_ribbonS P Q R hR (T.pos j)).mp (T.mem j)
        rcases hm with ⟨_, h1, h2⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact Finset.mem_range.mpr (by omega)
        · omega
        · omega
      · intro j₁ hj₁ j₂ hj₂ hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cellLetter_eq_A_iff] at hj₁ hj₂
        have hm1 := (mem_cells_ribbonS P Q R hR (T.pos j₁)).mp (T.mem j₁)
        have hm2 := (mem_cells_ribbonS P Q R hR (T.pos j₂)).mp (T.mem j₂)
        have hr1 : (T.pos j₁).1 = 0 := by
          rcases hm1 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h; omega; omega]
        have hr2 : (T.pos j₂).1 = 0 := by
          rcases hm2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h; omega; omega]
        exact T.inj (Prod.ext (by omega) (by omega))
      · intro k hk
        rw [Finset.mem_range] at hk
        have hcell : (0, Q + 1 + k) ∈ (ribbonS P Q R).cells :=
          (mem_cells_ribbonS P Q R hR _).mpr (Or.inl ⟨rfl, by omega, by omega⟩)
        refine ⟨T.entry ⟨(0, Q + 1 + k), hcell⟩, ?_, by rw [T.pos_entry]; dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T.pos_entry, cellLetter_eq_A_iff]
        omega
    rw [hbij, Finset.card_range]
  have hV : w.count .V = R + 1 := by
    rw [hcnt .V]
    have hbij : ((Finset.univ : Finset (Fin (ribbonS P Q R).size)).filter
        fun j => cellLetter Q (T.pos j) = .V).card = (Finset.range (R + 1)).card := by
      refine Finset.card_bij (fun j _ => (T.pos j).1) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cellLetter_eq_V_iff] at hj
        have hm := (mem_cells_ribbonS P Q R hR (T.pos j)).mp (T.mem j)
        rcases hm with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · omega
        · exact Finset.mem_range.mpr (by omega)
        · omega
      · intro j₁ hj₁ j₂ hj₂ hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cellLetter_eq_V_iff] at hj₁ hj₂
        exact T.inj (Prod.ext hr (by omega))
      · intro r hr
        rw [Finset.mem_range] at hr
        have hcell : (r, Q) ∈ (ribbonS P Q R).cells :=
          (mem_cells_ribbonS P Q R hR _).mpr (Or.inr (Or.inl ⟨by omega, rfl⟩))
        refine ⟨T.entry ⟨(r, Q), hcell⟩, ?_, by rw [T.pos_entry]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T.pos_entry, cellLetter_eq_V_iff]
    rw [hbij, Finset.card_range]
  have hB : w.count .B = Q := by
    rw [hcnt .B]
    have hbij : ((Finset.univ : Finset (Fin (ribbonS P Q R).size)).filter
        fun j => cellLetter Q (T.pos j) = .B).card = (Finset.range Q).card := by
      refine Finset.card_bij (fun j _ => (T.pos j).2) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cellLetter_eq_B_iff] at hj
        exact Finset.mem_range.mpr hj
      · intro j₁ hj₁ j₂ hj₂ hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cellLetter_eq_B_iff] at hj₁ hj₂
        have hm1 := (mem_cells_ribbonS P Q R hR (T.pos j₁)).mp (T.mem j₁)
        have hm2 := (mem_cells_ribbonS P Q R hR (T.pos j₂)).mp (T.mem j₂)
        have hr1 : (T.pos j₁).1 = R := by
          rcases hm1 with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [omega; omega; exact h]
        have hr2 : (T.pos j₂).1 = R := by
          rcases hm2 with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [omega; omega; exact h]
        exact T.inj (Prod.ext (by omega) hc)
      · intro k hk
        rw [Finset.mem_range] at hk
        have hcell : (R, k) ∈ (ribbonS P Q R).cells :=
          (mem_cells_ribbonS P Q R hR _).mpr (Or.inr (Or.inr ⟨rfl, hk⟩))
        refine ⟨T.entry ⟨(R, k), hcell⟩, ?_, by rw [T.pos_entry]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T.pos_entry, cellLetter_eq_B_iff]
        exact hk
    rw [hbij, Finset.card_range]
  have hVpos : 0 < w.count .V := by omega
  have hnoA : noABeforeV w = true := by
    rw [noABeforeV_iff_forall w hVpos]
    intro i hi hwi
    have hi' : i < (ribbonS P Q R).size := by omega
    have hcellA : cellLetter Q (T.pos ⟨i, hi'⟩) = .A := by simpa [w, ribbonSytToWord] using hwi
    have hposA := (ribbonSytToWord_pos_eq hR T ⟨i, hi'⟩).1 hcellA
    have hcell0 : (0, Q) ∈ (ribbonS P Q R).cells :=
      (mem_cells_ribbonS P Q R hR _).mpr (Or.inr (Or.inl ⟨Nat.zero_le R, rfl⟩))
    let j0 := T.entry ⟨(0, Q), hcell0⟩
    have hj0_pos : T.pos j0 = (0, Q) := T.pos_entry ⟨(0, Q), hcell0⟩
    have hj0_lt : j0.val < i :=
      T.mono_row j0 ⟨i, hi'⟩ (by rw [hj0_pos, hposA]) (by rw [hj0_pos, hposA]; omega)
    rw [show w = List.ofFn (fun j : Fin (ribbonS P Q R).size => cellLetter Q (T.pos j)) from rfl,
      count_take_ofFn_ribbon _ .V i hi'.le]
    refine Finset.card_pos.mpr ⟨j0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj0_pos, cellLetter_eq_V_iff]
    exact ⟨hj0_lt, trivial⟩
  have hnoB : noABeforeV (w.map flipLetter).reverse = true := by
    rw [noBAfterLastV_iff_forall w hVpos]
    intro i hi hwi
    have hi' : i < (ribbonS P Q R).size := by omega
    have hcellB : cellLetter Q (T.pos ⟨i, hi'⟩) = .B := by simpa [w, ribbonSytToWord] using hwi
    have hposB := (ribbonSytToWord_pos_eq hR T ⟨i, hi'⟩).2.2 hcellB
    have hcellR : (R, Q) ∈ (ribbonS P Q R).cells :=
      (mem_cells_ribbonS P Q R hR _).mpr (Or.inr (Or.inl ⟨le_rfl, rfl⟩))
    let jR := T.entry ⟨(R, Q), hcellR⟩
    have hjR_pos : T.pos jR = (R, Q) := T.pos_entry ⟨(R, Q), hcellR⟩
    have hjR_gt : i < jR.val := by
      have hcolB : (T.pos ⟨i, hi'⟩).2 < Q := (cellLetter_eq_B_iff Q _).mp hcellB
      exact T.mono_row ⟨i, hi'⟩ jR (by rw [hjR_pos, hposB]) (by rw [hjR_pos]; exact hcolB)
    have hsub : (Finset.univ.filter fun j : Fin (ribbonS P Q R).size =>
          j.val < i ∧ cellLetter Q (T.pos j) = .V) ⊂
        (Finset.univ.filter fun j : Fin (ribbonS P Q R).size =>
          cellLetter Q (T.pos j) = .V) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun j hj => by simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩, ?_⟩
      intro heq
      have hmemR : jR ∈ Finset.univ.filter (fun j : Fin (ribbonS P Q R).size =>
          cellLetter Q (T.pos j) = .V) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hjR_pos, cellLetter_eq_V_iff]
      rw [← heq] at hmemR
      simp only [Finset.mem_filter] at hmemR
      omega
    rw [hcnt .V,
      show w = List.ofFn (fun j : Fin (ribbonS P Q R).size => cellLetter Q (T.pos j)) from rfl,
      count_take_ofFn_ribbon _ .V i hi'.le]
    exact Finset.card_lt_card hsub
  have hdes : ribDes w = T.des := by
    rw [ribDes_getElem_eq, SYT.des, SYT.descentSet]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, hwlen]
    constructor <;> rintro ⟨hi, hcond⟩ <;> refine ⟨hi, ?_⟩
    · have h1 : i + 1 < (ribbonS P Q R).size := by omega
      simp only [h1, ↓reduceDIte] at hcond ⊢
      have hwi : w[i] = cellLetter Q (T.pos ⟨i, by omega⟩) := by simp [w, ribbonSytToWord]
      have hwi1 : w[i + 1] = cellLetter Q (T.pos ⟨i + 1, h1⟩) := by simp [w, ribbonSytToWord]
      rw [hwi, hwi1] at hcond
      have hp0 := ribbonSytToWord_pos_eq hR T ⟨i, by omega⟩
      have hp1 := ribbonSytToWord_pos_eq hR T ⟨i + 1, h1⟩
      have htake1 : (w.take (i + 1)).count .V =
          (w.take i).count .V + if cellLetter Q (T.pos ⟨i, by omega⟩) = .V then 1 else 0 := by
        rw [List.take_succ_eq_append_getElem (by omega : i < w.length), List.count_append, hwi,
          List.count_singleton]
        cases cellLetter Q (T.pos ⟨i, by omega⟩) <;> simp
      cases hc0 : cellLetter Q (T.pos ⟨i, by omega⟩) <;>
        cases hc1 : cellLetter Q (T.pos ⟨i + 1, h1⟩) <;>
        simp [hc0, hc1] at hcond
      · -- A -> V
        have h0 := hp0.1 hc0; have h2 := hp1.2.1 hc1
        have hvi : 0 < (w.take i).count .V :=
          (noABeforeV_iff_forall w hVpos).mp hnoA i (by omega) (by rw [hwi, hc0])
        rw [h0, h2]; dsimp [w] at htake1 hvi ⊢; rw [hc0] at htake1; simp at htake1; omega
      · -- A -> B
        have h0 := hp0.1 hc0; have h2 := hp1.2.2 hc1
        rw [h0, h2]; omega
      · -- V -> V
        have h0 := hp0.2.1 hc0; have h2 := hp1.2.1 hc1
        rw [h0, h2]; dsimp [w] at htake1 ⊢; rw [hc0] at htake1; simp at htake1; omega
      · -- V -> B
        have h0 := hp0.2.1 hc0; have h2 := hp1.2.2 hc1
        have hv1 : (w.take (i + 1)).count .V < R + 1 := by
          rw [← hV]
          exact (noBAfterLastV_iff_forall w hVpos).mp hnoB (i + 1) (by omega) (by rw [hwi1, hc1])
        rw [h0, h2]; dsimp [w] at htake1 hv1 ⊢; rw [hc0] at htake1; simp at htake1; omega
    · have h1 : i + 1 < (ribbonS P Q R).size := by omega
      have h1w : i + 1 < w.length := by omega
      simp only [h1, ↓reduceDIte] at hcond ⊢
      have hwi : w[i] = cellLetter Q (T.pos ⟨i, by omega⟩) := by simp [w, ribbonSytToWord]
      have hwi1 : w[i + 1] = cellLetter Q (T.pos ⟨i + 1, h1⟩) := by simp [w, ribbonSytToWord]
      rw [hwi, hwi1]
      have hp0 := ribbonSytToWord_pos_eq hR T ⟨i, by omega⟩
      have hp1 := ribbonSytToWord_pos_eq hR T ⟨i + 1, h1⟩
      cases hc0 : cellLetter Q (T.pos ⟨i, by omega⟩) <;>
        cases hc1 : cellLetter Q (T.pos ⟨i + 1, h1⟩) <;> simp
      · -- A -> A
        have h0 := hp0.1 hc0; have h2 := hp1.1 hc1; rw [h0, h2] at hcond; omega
      · -- V -> A
        have h0 := hp0.2.1 hc0; have h2 := hp1.1 hc1; rw [h0, h2] at hcond; omega
      · -- B -> A
        have h0 := hp0.2.2 hc0; have h2 := hp1.1 hc1; rw [h0, h2] at hcond; omega
      · -- B -> V
        have h0 := hp0.2.2 hc0; have h2 := hp1.2.1 hc1
        have hleV : (w.take (i + 1)).count .V < w.count .V := by
          have hsplit : w = w.take (i + 2) ++ w.drop (i + 2) := (List.take_append_drop _ w).symm
          have ht2 : w.take (i + 2) = w.take (i + 1) ++ [w[i + 1]] :=
            List.take_succ_eq_append_getElem h1w
          have hc : w.count .V = (w.take (i + 1)).count .V + [w[i + 1]].count .V +
              (w.drop (i + 2)).count .V := by
            conv_lhs => rw [hsplit]; rw [List.count_append, ht2, List.count_append]
          rw [hwi1, hc1] at hc; simp at hc; omega
        rw [h0, h2] at hcond; dsimp [w] at hleV hV hcond; omega
      · -- B -> B
        have h0 := hp0.2.2 hc0; have h2 := hp1.2.2 hc1; rw [h0, h2] at hcond; omega
  exact (mem_validRibbonWordsDes_iff P Q R T.des hR w).mpr ⟨hA, hV, hB, hnoA, hnoB, hdes⟩

lemma ribbonSytToWord_injective {P Q R : ℕ} (hR : 1 ≤ R) :
    Function.Injective (ribbonSytToWord (P := P) (Q := Q) (R := R)) := by
  intro T₁ T₂ h
  apply SYT.ext
  funext i
  have hletter : cellLetter Q (T₁.pos i) = cellLetter Q (T₂.pos i) := by
    have hget := congrArg (fun l => l[i.val]?) h
    simp [ribbonSytToWord] at hget
    exact hget
  have hp1 := ribbonSytToWord_pos_eq hR T₁ i
  have hp2 := ribbonSytToWord_pos_eq hR T₂ i
  cases hc : cellLetter Q (T₁.pos i) with
  | A => rw [hp1.1 hc, hp2.1 (hletter.symm.trans hc), h]
  | V => rw [hp1.2.1 hc, hp2.2.1 (hletter.symm.trans hc), h]
  | B => rw [hp1.2.2 hc, hp2.2.2 (hletter.symm.trans hc), h]

lemma ribbonWord_to_syt {P Q R k : ℕ} (hR : 1 ≤ R) (w : List RibbonLetter)
    (hw : w ∈ validRibbonWordsDes P Q R k) :
    ∃ T : SYT (ribbonS P Q R), ribbonSytToWord T = w ∧ T.des = k := by
  rcases (mem_validRibbonWordsDes_iff P Q R k hR w).mp hw with ⟨hA, hV, hB, hnoA, hnoB, hdes⟩
  have hsum : w.count .A + w.count .V + w.count .B = w.length := by
    clear * -; induction w with
    | nil => simp
    | cons x xs ih => cases x <;> simp <;> omega
  have hwlen : w.length = (ribbonS P Q R).size := by
    rw [size_ribbonS P Q R hR]; omega
  have hVpos : 0 < w.count .V := by omega
  have htake_lt : ∀ (c : RibbonLetter) (i : ℕ) (hi : i < w.length),
      w[i] = c → (w.take i).count c < w.count c := by
    intro c i hi hwc
    have hsplit : w = w.take (i + 1) ++ w.drop (i + 1) := (List.take_append_drop _ w).symm
    have ht : w.take (i + 1) = w.take i ++ [w[i]] := List.take_succ_eq_append_getElem hi
    have hc : w.count c = (w.take i).count c + [w[i]].count c + (w.drop (i + 1)).count c := by
      conv_lhs => rw [hsplit]; rw [List.count_append, ht, List.count_append]
    rw [hwc, List.count_singleton] at hc; simp at hc; omega
  have htake_strict : ∀ (c : RibbonLetter) (i j : ℕ) (hi : i < j) (hj : j < w.length),
      w[i] = c → (w.take i).count c < (w.take j).count c := by
    intro c i j hij hj hwc
    have hsplit : w.take j = w.take (i + 1) ++ (w.take j).drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop (i + 1) (w.take j)]
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have ht : w.take (i + 1) = w.take i ++ [w[i]] := List.take_succ_eq_append_getElem (by omega)
    have hc : (w.take j).count c = (w.take i).count c + [w[i]].count c +
        ((w.take j).drop (i + 1)).count c := by
      conv_lhs => rw [hsplit]; rw [List.count_append, ht, List.count_append]
    rw [hwc, List.count_singleton] at hc; simp at hc; omega
  let posFun : Fin (ribbonS P Q R).size → ℕ × ℕ := fun i =>
    match w[i.val]'(by omega) with
    | .A => (0, Q + 1 + (w.take i.val).count .A)
    | .V => ((w.take i.val).count .V, Q)
    | .B => (R, (w.take i.val).count .B)
  have hmem : ∀ i, posFun i ∈ (ribbonS P Q R).cells := by
    intro i
    rw [mem_cells_ribbonS P Q R hR]
    dsimp only [posFun]
    cases hwi : w[i.val]'(by omega) with
    | A =>
      dsimp only
      have := htake_lt .A i.val (by omega) hwi
      exact Or.inl ⟨rfl, by omega, by omega⟩
    | V =>
      dsimp only
      have := htake_lt .V i.val (by omega) hwi
      exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    | B =>
      dsimp only
      have := htake_lt .B i.val (by omega) hwi
      exact Or.inr (Or.inr ⟨rfl, by omega⟩)
  have hcol_sep : ∀ (i j : Fin (ribbonS P Q R).size),
      (posFun i).2 = (posFun j).2 → w[i.val]'(by omega) = w[j.val]'(by omega) := by
    intro i j hc
    dsimp only [posFun] at hc
    cases hwi : w[i.val]'(by omega) with
    | A =>
      cases hwj : w[j.val]'(by omega) with
      | A => rfl
      | V => simp only [hwi, hwj] at hc; omega
      | B => simp only [hwi, hwj] at hc; have := htake_lt .B j.val (by omega) hwj; omega
    | V =>
      cases hwj : w[j.val]'(by omega) with
      | A => simp only [hwi, hwj] at hc; omega
      | V => rfl
      | B => simp only [hwi, hwj] at hc; have := htake_lt .B j.val (by omega) hwj; omega
    | B =>
      cases hwj : w[j.val]'(by omega) with
      | A => simp only [hwi, hwj] at hc; have := htake_lt .B i.val (by omega) hwi; omega
      | V => simp only [hwi, hwj] at hc; have := htake_lt .B i.val (by omega) hwi; omega
      | B => rfl
  have hmono_row : ∀ i j : Fin (ribbonS P Q R).size,
      (posFun i).1 = (posFun j).1 → (posFun i).2 < (posFun j).2 → i < j := by
    intro i j hr hc
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hji
    · omega
    · dsimp only [posFun] at hr hc
      cases hwi : w[i.val]'(by omega) with
      | A =>
        cases hwj : w[j.val]'(by omega) with
        | A =>
          simp only [hwi, hwj] at hc
          have := htake_strict .A j.val i.val hji (by omega) hwj; omega
        | V => simp only [hwi, hwj] at hc; omega
        | B => simp only [hwi, hwj] at hr; omega
      | V =>
        cases hwj : w[j.val]'(by omega) with
        | A =>
          simp only [hwi, hwj] at hr
          have hjV : 0 < (w.take j.val).count .V :=
            (noABeforeV_iff_forall w hVpos).mp hnoA j.val (by omega) hwj
          have hleV : (w.take j.val).count .V ≤ (w.take i.val).count .V := by
            have : w.take i.val = w.take j.val ++ (w.take i.val).drop j.val := by
              conv_lhs => rw [← List.take_append_drop j.val (w.take i.val)]
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [this, List.count_append]; omega
          omega
        | V => simp only [hwi, hwj] at hc; omega
        | B =>
          simp only [hwi, hwj] at hc
          have := htake_lt .B j.val (by omega) hwj; omega
      | B =>
        cases hwj : w[j.val]'(by omega) with
        | A => simp only [hwi, hwj] at hr; omega
        | V =>
          simp only [hwi, hwj] at hr
          have hiV : (w.take i.val).count .V < R + 1 := by
            rw [← hV]
            exact (noBAfterLastV_iff_forall w hVpos).mp hnoB i.val (by omega) hwi
          have hgtV := htake_strict .V j.val i.val hji (by omega) hwj
          omega
        | B =>
          simp only [hwi, hwj] at hc
          have := htake_strict .B j.val i.val hji (by omega) hwj; omega
  have hmono_col : ∀ i j : Fin (ribbonS P Q R).size,
      (posFun i).2 = (posFun j).2 → (posFun i).1 < (posFun j).1 → i < j := by
    intro i j hc hr
    have hsame := hcol_sep i j hc
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hji
    · omega
    · dsimp only [posFun] at hr
      cases hwi : w[i.val]'(by omega) with
      | A => simp only [hwi, ← hsame] at hr; omega
      | V =>
        have hwj : w[j.val]'(by omega) = .V := hsame.symm.trans hwi
        simp only [hwi, hwj] at hr
        have := htake_strict .V j.val i.val hji (by omega) hwj; omega
      | B => simp only [hwi, ← hsame] at hr; omega
  have hinj : Function.Injective posFun := by
    intro i j heq
    have hsame := hcol_sep i j (congrArg Prod.snd heq)
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · dsimp only [posFun] at heq
      cases hwi : w[i.val]'(by omega) with
      | A =>
        simp only [hwi, ← hsame, Prod.mk.injEq] at heq
        have := htake_strict .A i.val j.val hlt (by omega) hwi; omega
      | V =>
        simp only [hwi, ← hsame, Prod.mk.injEq] at heq
        have := htake_strict .V i.val j.val hlt (by omega) hwi; omega
      | B =>
        simp only [hwi, ← hsame, Prod.mk.injEq] at heq
        have := htake_strict .B i.val j.val hlt (by omega) hwi; omega
    · dsimp only [posFun] at heq
      cases hwj : w[j.val]'(by omega) with
      | A =>
        simp only [hwj, hsame, Prod.mk.injEq] at heq
        have := htake_strict .A j.val i.val hgt (by omega) hwj; omega
      | V =>
        simp only [hwj, hsame, Prod.mk.injEq] at heq
        have := htake_strict .V j.val i.val hgt (by omega) hwj; omega
      | B =>
        simp only [hwj, hsame, Prod.mk.injEq] at heq
        have := htake_strict .B j.val i.val hgt (by omega) hwj; omega
  let T : SYT (ribbonS P Q R) := ⟨posFun, hmem, hinj, hmono_row, hmono_col⟩
  have hTw : ribbonSytToWord T = w := by
    apply List.ext_getElem (by simp [ribbonSytToWord, hwlen])
    intro i h1 h2
    simp only [ribbonSytToWord, List.getElem_ofFn, T, posFun]
    cases hwi : w[i]'h2 with
    | A => dsimp only; rw [cellLetter_eq_A_iff]; omega
    | V => dsimp only; rw [cellLetter_eq_V_iff]
    | B =>
      dsimp only
      have := htake_lt .B i h2 hwi
      rw [cellLetter_eq_B_iff]; omega
  have hTmem := ribbonSytToWord_mem_valid hR T
  rw [hTw] at hTmem
  have hTdes := ((mem_validRibbonWordsDes_iff P Q R T.des hR w).mp hTmem).2.2.2.2.2
  exact ⟨T, hTw, hTdes.symm.trans hdes⟩

lemma card_syt_ribbonS_des (P Q R k : ℕ) (hR : 1 ≤ R) :
    ((Finset.univ : Finset (SYT (ribbonS P Q R))).filter fun T => T.des = k).card =
      if R ≤ k then
        (R + (k - R) - 1).choose (k - R) * (P + R).choose k * (Q + R).choose k
      else 0 := by
  rw [← card_validRibbonWordsDes P Q R k hR]
  refine Finset.card_bij (fun T _ => ribbonSytToWord T) ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [← hT]
    exact ribbonSytToWord_mem_valid hR T
  · intro T₁ _ T₂ _ h
    exact ribbonSytToWord_injective hR h
  · intro w hw
    obtain ⟨T, hTw, hTdes⟩ := ribbonWord_to_syt hR w hw
    exact ⟨T, by simp [hTdes], hTw⟩

/-- **Theorem 9(a) (combinatorial formula)**: the ordinary descent polynomial of the width-3
ribbon `S(P, Q, R)` equals `wsPoly P Q R = X ^ R * wsQuot P Q R` for all `0 ≤ P ≤ Q`, `1 ≤ R`. -/
theorem descentPoly_ribbonS (P Q R : ℕ) (hPQ : P ≤ Q) (hR : 1 ≤ R) :
    descentPoly (ribbonS P Q R) = wsPoly P Q R := by
  ext k
  have hL : (descentPoly (ribbonS P Q R)).coeff k =
      (((Finset.univ : Finset (SYT (ribbonS P Q R))).filter fun T => T.des = k).card : ℤ) := by
    unfold descentPoly
    change (Polynomial.lcoeff ℤ k) (∑ T : SYT (ribbonS P Q R), X ^ T.des) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    rw [Finset.sum_boole]
    exact_mod_cast congrArg Finset.card (by ext T; simp [eq_comm])
  rw [hL, card_syt_ribbonS_des P Q R k hR]
  unfold wsPoly
  rw [Polynomial.coeff_X_pow_mul']
  by_cases hRk : R ≤ k
  · simp only [hRk, ↓reduceIte, coeff_wsQuot]
    by_cases hkP : k - R ≤ P
    · simp only [hkP, ↓reduceIte]
      unfold wsCoeff
      have h1 : (P + R).choose k = (P + R).choose (P - (k - R)) := by
        rw [← Nat.choose_symm (show k ≤ P + R by omega)]
        congr 1; omega
      have h2 : (Q + R).choose k = (Q + R).choose (Q - (k - R)) := by
        rw [← Nat.choose_symm (show k ≤ Q + R by omega)]
        congr 1; omega
      rw [h1, h2]
    · simp only [hkP, ↓reduceIte]
      have h0 : (P + R).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  · simp [hRk]

/-- **Theorem 9(a) (end-to-end strict intrinsic ULC)**: for any `0 ≤ P ≤ Q`, `1 ≤ R`, and any
quotient `q` with `descentPoly (ribbonS P Q R) = X ^ R * q`, `q` has `natDegree = P` and is
strictly ultra-log-concave in its intrinsic degree `P`. -/
theorem strictULC_ribbonS_quot (P Q R : ℕ) (hPQ : P ≤ Q) (hR : 1 ≤ R)
    (q : Polynomial ℤ) (hq : descentPoly (ribbonS P Q R) = X ^ R * q) :
    q.natDegree = P ∧ Open100.Open012Ext.StrictULC q P := by
  have heq : q = wsQuot P Q R := by
    have hX : (X : Polynomial ℤ) ^ R ≠ 0 := pow_ne_zero R Polynomial.X_ne_zero
    exact mul_left_cancel₀ hX (hq.symm.trans (descentPoly_ribbonS P Q R hPQ hR))
  subst heq
  exact ⟨wsQuot_natDegree P Q R hPQ hR, strictULC_wsQuot P Q R hPQ hR⟩


end Open100.Open012Extensions
