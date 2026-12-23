import Open100.Open012ULC

/-!
# Theorem 5 (`thm:Dr-ulc`): Arbitrary-Height Family `D_r(p, q, b)` and Strict Reduced ULC

Formalization of the two-term formula polynomial `W_{D_r(p,q,b)}(t)` from Eq. (8) of `paper.tex`
and Theorem 5 (`thm:Dr-ulc`):
1. Exact coefficient and polynomial definitions `drCoeff`, `drQuot`, `drPoly`, `drReduced`.
2. Exact bridge `drPoly 1 p q b = Open100.Open012Ext.W3Formula p q b` (and `drQuot 1` to
   `W3FormulaQuot`) for all `b ≤ p`, `b ≤ q`, `1 ≤ b`.
3. Exact valuation dichotomy `drCoeff r p q b 0 = 0 ↔ p = b` (in particular, when `q = b < p`,
   `drCoeff r p b b 0 > 0` and no extra `X` factor is stripped).
4. Strict reduced ULC in the intrinsic degree for all `r ≥ 1`, `p, q ≥ b ≥ 1`:
   - Case `b < p`: `(drQuot r p q b).natDegree = min p q` and
     `StrictULC (drQuot r p q b) (min p q)` via `Open100.ULC.gap`.
   - Case `p = b`: `drQuot r b q b = X * drReduced r b q b`,
     `(drReduced r b q b).natDegree = b - 1`, and `StrictULC (drReduced r b q b) (b - 1)` via
     the closed-form binomial identity.
-/

namespace Open100.Open012Extensions.DrULC

open scoped BigOperators
open Polynomial Finset

/-! ## 1. Definitions -/

/-- First (positive) term `A_j` in Eq. (8) for `D_r(p, q, b)`. -/
def drA (r p q j : ℕ) : ℤ :=
  (((p + r - 1).choose r * p.choose j * (q + r).choose (j + r) : ℕ) : ℤ)

/-- Second (subtracted) term `B_j` in Eq. (8) for `D_r(p, q, b)` with `L = p + q - b + 1`. -/
def drB (r p q b j : ℕ) : ℤ :=
  let L := p + q - b + 1
  (((L + r - 1).choose r * L.choose j * (b - 1 + r).choose (j + r) : ℕ) : ℤ)

/-- Coefficient `w_j` from Eq. (8) of `paper.tex`:
`w_j = C(p+r-1, r) C(p, j) C(q+r, j+r) - C(L+r-1, r) C(L, j) C(b-1+r, j+r)`
where `L = p + q - b + 1`. -/
def drCoeff (r p q b j : ℕ) : ℤ :=
  drA r p q j - drB r p q b j

/-- Quotient polynomial `∑_{j=0}^{min(p,q)} w_j X^j` after dividing `W_{D_r(p,q,b)}` by `X^r`. -/
noncomputable def drQuot (r p q b : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (min p q + 1), C (drCoeff r p q b j) * X ^ j

/-- Full descent formula polynomial `W_{D_r(p,q,b)}(X) = X^r * drQuot r p q b`. -/
noncomputable def drPoly (r p q b : ℕ) : Polynomial ℤ :=
  X ^ r * drQuot r p q b

/-- Reduced polynomial `\widehat{W}_{D_r(p,q,b)}(X)`: equals `drQuot r p q b` when `p ≠ b`,
and strips the single extra factor of `X` when `p = b`. -/
noncomputable def drReduced (r p q b : ℕ) : Polynomial ℤ :=
  if p = b then
    ∑ i ∈ Finset.range b, C (drCoeff r p q b (i + 1)) * X ^ i
  else
    drQuot r p q b

/-! ## 2. Basic coefficient extraction and bridge to `W3Formula` -/

private lemma coeff_sum_range_C_mul_X_pow (n : ℕ) (f : ℕ → ℤ) (j : ℕ) :
    (∑ k ∈ Finset.range n, C (f k) * X ^ k : Polynomial ℤ).coeff j =
      if j < n then f j else 0 := by
  change (Polynomial.lcoeff ℤ j) (∑ k ∈ Finset.range n, C (f k) * X ^ k) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hj : j < n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk
      simp [show j ≠ k by omega]

lemma drCoeff_eq_zero_of_gt_min (r p q b j : ℕ) (hp : b ≤ p) (hq : b ≤ q) (hj : min p q < j) :
    drCoeff r p q b j = 0 := by
  have hb_lt : b - 1 + r < j + r := by omega
  have hB : drB r p q b j = 0 := by
    simp [drB, Nat.choose_eq_zero_of_lt hb_lt]
  have hA : drA r p q j = 0 := by
    rcases lt_or_ge p j with hpj | hjp
    · simp [drA, Nat.choose_eq_zero_of_lt hpj]
    · have hqj : q + r < j + r := by omega
      simp [drA, Nat.choose_eq_zero_of_lt hqj]
  simp [drCoeff, hA, hB]

lemma coeff_drQuot (r p q b j : ℕ) (hp : b ≤ p) (hq : b ≤ q) :
    (drQuot r p q b).coeff j = drCoeff r p q b j := by
  unfold drQuot
  rw [coeff_sum_range_C_mul_X_pow]
  split_ifs with h
  · rfl
  · exact (drCoeff_eq_zero_of_gt_min r p q b j hp hq (by omega)).symm

lemma coeff_drReduced_of_eq (r q b i : ℕ) (hq : b ≤ q) :
    (drReduced r b q b).coeff i = drCoeff r b q b (i + 1) := by
  unfold drReduced
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, coeff_sum_range_C_mul_X_pow]
  split_ifs with h
  · rfl
  · exact (drCoeff_eq_zero_of_gt_min r b q b (i + 1) le_rfl hq (by omega)).symm

/-- Exact bridge at `r = 1` between `drQuot` and the frozen `W3FormulaQuot`. -/
theorem drQuot_one_eq_W3FormulaQuot (p q b : ℕ) (hp : b ≤ p) (hq : b ≤ q) (hb : 1 ≤ b) :
    drQuot 1 p q b = Open100.Open012Ext.W3FormulaQuot p q b := by
  ext j
  rw [coeff_drQuot 1 p q b j hp hq]
  unfold Open100.Open012Ext.W3FormulaQuot
  rw [coeff_sum_range_C_mul_X_pow]
  split_ifs with hjp
  · have hb1 : b - 1 + 1 = b := by omega
    simp [drCoeff, drA, drB, hb1]
  · exact drCoeff_eq_zero_of_gt_min 1 p q b j hp hq (by omega)

/-- Exact bridge at `r = 1` between `drPoly` and the frozen `W3Formula`. -/
theorem drPoly_one_eq_W3Formula (p q b : ℕ) (hp : b ≤ p) (hq : b ≤ q) (hb : 1 ≤ b) :
    drPoly 1 p q b = Open100.Open012Ext.W3Formula p q b := by
  rw [drPoly, pow_one, drQuot_one_eq_W3FormulaQuot p q b hp hq hb,
    Open100.Open012Ext.W3Formula_eq_X_mul_quot]

/-! ## 3. Exact integer recurrences and positivity -/

private lemma choose_succ_mul_int (n k : ℕ) :
    (n.choose (k + 1) : ℤ) * ((k : ℤ) + 1) = (n.choose k : ℤ) * ((n : ℤ) - k) := by
  by_cases h : k ≤ n
  · have e := congrArg (fun m : ℕ ↦ (m : ℤ)) (Nat.choose_succ_right_eq n k)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] using e
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 1),
      Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp

private lemma drA_next (r p q j : ℕ) :
    drA r p q (j + 1) * ((j : ℤ) + 1) * ((j : ℤ) + r + 1) =
      drA r p q j * ((p : ℤ) - j) * ((q : ℤ) - j) := by
  have h1 := choose_succ_mul_int p j
  have h2 := choose_succ_mul_int (q + r) (j + r)
  have h2' : ((q + r).choose (j + 1 + r) : ℤ) * ((j : ℤ) + r + 1) =
      ((q + r).choose (j + r) : ℤ) * ((q : ℤ) - j) := by
    have hidx : j + 1 + r = j + r + 1 := by omega
    rw [hidx]
    push_cast at h2
    convert h2 using 2; ring
  unfold drA
  push_cast
  calc
    ((p + r - 1).choose r : ℤ) * (p.choose (j + 1) : ℤ) * ((q + r).choose (j + 1 + r) : ℤ) *
        ((j : ℤ) + 1) * ((j : ℤ) + r + 1)
      = ((p + r - 1).choose r : ℤ) *
          ((p.choose (j + 1) : ℤ) * ((j : ℤ) + 1)) *
          (((q + r).choose (j + 1 + r) : ℤ) * ((j : ℤ) + r + 1)) := by ring
    _ = ((p + r - 1).choose r : ℤ) *
          ((p.choose j : ℤ) * ((p : ℤ) - j)) *
          (((q + r).choose (j + r) : ℤ) * ((q : ℤ) - j)) := by rw [h1, h2']
    _ = _ := by ring

private lemma drB_next (r p q b j : ℕ) :
    drB r p q b (j + 1) * ((j : ℤ) + 1) * ((j : ℤ) + r + 1) =
      drB r p q b j * (((p + q - b + 1 : ℕ) : ℤ) - j) * (((b - 1 : ℕ) : ℤ) - j) := by
  let L := p + q - b + 1
  have h1 := choose_succ_mul_int L j
  have h2 := choose_succ_mul_int (b - 1 + r) (j + r)
  have h2' : ((b - 1 + r).choose (j + 1 + r) : ℤ) * ((j : ℤ) + r + 1) =
      ((b - 1 + r).choose (j + r) : ℤ) * (((b - 1 : ℕ) : ℤ) - j) := by
    have hidx : j + 1 + r = j + r + 1 := by omega
    rw [hidx]
    push_cast at h2
    convert h2 using 2; ring
  unfold drB
  dsimp only
  change (((L + r - 1).choose r * L.choose (j + 1) * (b - 1 + r).choose (j + 1 + r) : ℕ) : ℤ) *
      ((j : ℤ) + 1) * ((j : ℤ) + r + 1) =
    (((L + r - 1).choose r * L.choose j * (b - 1 + r).choose (j + r) : ℕ) : ℤ) *
      ((L : ℤ) - j) * (((b - 1 : ℕ) : ℤ) - j)
  push_cast
  calc
    ((L + r - 1).choose r : ℤ) * (L.choose (j + 1) : ℤ) * ((b - 1 + r).choose (j + 1 + r) : ℤ) *
        ((j : ℤ) + 1) * ((j : ℤ) + r + 1)
      = ((L + r - 1).choose r : ℤ) *
          ((L.choose (j + 1) : ℤ) * ((j : ℤ) + 1)) *
          (((b - 1 + r).choose (j + 1 + r) : ℤ) * ((j : ℤ) + r + 1)) := by ring
    _ = ((L + r - 1).choose r : ℤ) *
          ((L.choose j : ℤ) * ((L : ℤ) - j)) *
          (((b - 1 + r).choose (j + r) : ℤ) * (((b - 1 : ℕ) : ℤ) - j)) := by rw [h1, h2']
    _ = _ := by ring

private lemma drA_prev (r p q j : ℕ) (hj : 1 ≤ j) :
    drA r p q (j - 1) * ((p : ℤ) - j + 1) * ((q : ℤ) - j + 1) =
      drA r p q j * (j : ℤ) * ((j : ℤ) + r) := by
  have h := drA_next r p q (j - 1)
  rw [Nat.sub_add_cancel hj, Nat.cast_sub hj, Nat.cast_one] at h
  have h1 : (j : ℤ) - 1 + 1 = (j : ℤ) := by ring
  have h2 : (j : ℤ) - 1 + r + 1 = (j : ℤ) + r := by ring
  have h3 : (p : ℤ) - ((j : ℤ) - 1) = (p : ℤ) - j + 1 := by ring
  have h4 : (q : ℤ) - ((j : ℤ) - 1) = (q : ℤ) - j + 1 := by ring
  rw [h1, h2, h3, h4] at h
  exact h.symm

private lemma drB_prev (r p q b j : ℕ) (hj : 1 ≤ j) :
    drB r p q b (j - 1) * (((p + q - b + 1 : ℕ) : ℤ) - j + 1) * (((b - 1 : ℕ) : ℤ) - j + 1) =
      drB r p q b j * (j : ℤ) * ((j : ℤ) + r) := by
  have h := drB_next r p q b (j - 1)
  rw [Nat.sub_add_cancel hj, Nat.cast_sub hj, Nat.cast_one] at h
  have h1 : (j : ℤ) - 1 + 1 = (j : ℤ) := by ring
  have h2 : (j : ℤ) - 1 + r + 1 = (j : ℤ) + r := by ring
  have h3 : ((p + q - b + 1 : ℕ) : ℤ) - ((j : ℤ) - 1) = ((p + q - b + 1 : ℕ) : ℤ) - j + 1 := by
    ring
  have h4 : ((b - 1 : ℕ) : ℤ) - ((j : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) - j + 1 := by ring
  rw [h1, h2, h3, h4] at h
  exact h.symm

private lemma add_one_mul_choose (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  by_cases hk : k ≤ n
  · have hsum : k + 1 + (n - k) = n + 1 := by omega
    calc (n + 1) * n.choose k
        = n.choose k * (k + 1 + (n - k)) := by rw [hsum, mul_comm]
      _ = n.choose k * (k + 1) + n.choose k * (n - k) := by rw [mul_add]
      _ = n.choose k * (k + 1) + n.choose (k + 1) * (k + 1) := by rw [Nat.choose_succ_right_eq]
      _ = (n.choose k + n.choose (k + 1)) * (k + 1) := by rw [add_mul]
      _ = (n + 1).choose (k + 1) * (k + 1) := by rw [Nat.choose_succ_succ]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k),
      Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1)]
    simp

private lemma drA_zero_step (r p q : ℕ) (hp : 1 ≤ p) :
    drA (r + 1) p q 0 * ((r : ℤ) + 1) ^ 2 = drA r p q 0 * ((p : ℤ) + r) * ((q : ℤ) + 1 + r) := by
  have h1 : (p + r).choose (r + 1) * (r + 1) = (p + r) * (p + r - 1).choose r := by
    have := add_one_mul_choose (p + r - 1) r
    rw [show p + r - 1 + 1 = p + r by omega] at this
    exact this.symm
  have h2 : (q + r + 1).choose (r + 1) * (r + 1) = (q + r + 1) * (q + r).choose r :=
    (add_one_mul_choose (q + r) r).symm
  have h1z : ((p + (r + 1) - 1).choose (r + 1) : ℤ) * ((r : ℤ) + 1) =
      ((p : ℤ) + r) * ((p + r - 1).choose r : ℤ) := by
    have e := congrArg (fun m : ℕ ↦ (m : ℤ)) h1
    rw [show p + (r + 1) - 1 = p + r by omega]
    push_cast at e ⊢
    exact e
  have h2z : ((q + (r + 1)).choose (0 + (r + 1)) : ℤ) * ((r : ℤ) + 1) =
      ((q : ℤ) + 1 + r) * ((q + r).choose (0 + r) : ℤ) := by
    have e := congrArg (fun m : ℕ ↦ (m : ℤ)) h2
    rw [show q + (r + 1) = q + r + 1 by omega, zero_add, zero_add]
    push_cast at e ⊢
    convert e using 1
    ring
  unfold drA
  simp only [Nat.choose_zero_right, mul_one]
  push_cast
  calc
    ((p + (r + 1) - 1).choose (r + 1) : ℤ) * ((q + (r + 1)).choose (0 + (r + 1)) : ℤ) *
        ((r : ℤ) + 1) ^ 2
      = (((p + (r + 1) - 1).choose (r + 1) : ℤ) * ((r : ℤ) + 1)) *
          (((q + (r + 1)).choose (0 + (r + 1)) : ℤ) * ((r : ℤ) + 1)) := by ring
    _ = (((p : ℤ) + r) * ((p + r - 1).choose r : ℤ)) *
          (((q : ℤ) + 1 + r) * ((q + r).choose (0 + r) : ℤ)) := by rw [h1z, h2z]
    _ = _ := by ring

private lemma drB_zero_step (r p q b : ℕ) (hb : 1 ≤ b) :
    drB (r + 1) p q b 0 * ((r : ℤ) + 1) ^ 2 =
      drB r p q b 0 * (((p + q - b + 1 : ℕ) : ℤ) + r) * ((b : ℤ) + r) := by
  let L := p + q - b + 1
  have h1 : (L + r).choose (r + 1) * (r + 1) = (L + r) * (L + r - 1).choose r := by
    have := add_one_mul_choose (L + r - 1) r
    rw [show L + r - 1 + 1 = L + r by omega] at this
    exact this.symm
  have h2 : (b - 1 + (r + 1)).choose (r + 1) * (r + 1) = (b + r) * (b - 1 + r).choose r := by
    have := add_one_mul_choose (b - 1 + r) r
    rw [show b - 1 + r + 1 = b + r by omega] at this
    rw [show b - 1 + (r + 1) = b + r by omega]
    exact this.symm
  have h1z : ((L + (r + 1) - 1).choose (r + 1) : ℤ) * ((r : ℤ) + 1) =
      ((L : ℤ) + r) * ((L + r - 1).choose r : ℤ) := by
    have e := congrArg (fun m : ℕ ↦ (m : ℤ)) h1
    rw [show L + (r + 1) - 1 = L + r by omega]
    push_cast at e ⊢
    exact e
  have h2z : ((b - 1 + (r + 1)).choose (0 + (r + 1)) : ℤ) * ((r : ℤ) + 1) =
      ((b : ℤ) + r) * ((b - 1 + r).choose (0 + r) : ℤ) := by
    have e := congrArg (fun m : ℕ ↦ (m : ℤ)) h2
    rw [zero_add, zero_add]
    push_cast at e ⊢
    exact e
  unfold drB
  dsimp only
  change (((L + (r + 1) - 1).choose (r + 1) * L.choose 0 *
      (b - 1 + (r + 1)).choose (0 + (r + 1)) : ℕ) : ℤ) * ((r : ℤ) + 1) ^ 2 =
    (((L + r - 1).choose r * L.choose 0 * (b - 1 + r).choose (0 + r) : ℕ) : ℤ) *
      ((L : ℤ) + r) * ((b : ℤ) + r)
  simp only [Nat.choose_zero_right, mul_one]
  push_cast
  calc
    ((L + (r + 1) - 1).choose (r + 1) : ℤ) * ((b - 1 + (r + 1)).choose (0 + (r + 1)) : ℤ) *
        ((r : ℤ) + 1) ^ 2
      = (((L + (r + 1) - 1).choose (r + 1) : ℤ) * ((r : ℤ) + 1)) *
          (((b - 1 + (r + 1)).choose (0 + (r + 1)) : ℤ) * ((r : ℤ) + 1)) := by ring
    _ = (((L : ℤ) + r) * ((L + r - 1).choose r : ℤ)) *
          (((b : ℤ) + r) * ((b - 1 + r).choose (0 + r) : ℤ)) := by rw [h1z, h2z]
    _ = _ := by ring

lemma drCoeff_zero_of_eq (r q b : ℕ) (hb : 1 ≤ b) : drCoeff r b q b 0 = 0 := by
  have hL : b + q - b + 1 = q + 1 := by omega
  have h1 : b + r - 1 = b - 1 + r := by omega
  have h2 : q + 1 + r - 1 = q + r := by omega
  unfold drCoeff drA drB
  simp only [hL, h1, h2, Nat.choose_zero_right, mul_one, zero_add]
  push_cast
  ring

lemma drB_zero_lt_drA_zero (r p q b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) (hp : b < p) (hq : b ≤ q) :
    drB r p q b 0 < drA r p q 0 := by
  have hstep : ∀ k : ℕ,
      (((p + q - b + 1 : ℕ) : ℤ) + k) * ((b : ℤ) + k) <
        ((p : ℤ) + k) * ((q : ℤ) + 1 + k) := by
    intro k
    have hL : ((p + q - b + 1 : ℕ) : ℤ) = (p : ℤ) + q - b + 1 := by omega
    rw [hL]
    have hdiff : ((p : ℤ) + k) * ((q : ℤ) + 1 + k) -
        ((p : ℤ) + q - b + 1 + k) * ((b : ℤ) + k) =
        ((p : ℤ) - b) * ((q : ℤ) + 1 - b) := by ring
    have hpos : (0 : ℤ) < ((p : ℤ) - b) * ((q : ℤ) + 1 - b) :=
      mul_pos (by omega) (by omega)
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction m with
  | zero =>
    have h1 := drA_zero_step 0 p q (by omega)
    have h2 := drB_zero_step 0 p q b hb
    have hA0 : drA 0 p q 0 = 1 := by simp [drA]
    have hB0 : drB 0 p q b 0 = 1 := by simp [drB]
    have hs := hstep 0
    simp only [Nat.cast_zero, add_zero] at hs
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one, add_zero, hA0, hB0, one_mul] at h1 h2
    linarith
  | succ m ih =>
    have hprev := ih
    have hBpos : 0 < drB (1 + m) p q b 0 := by
      unfold drB
      dsimp only
      exact_mod_cast Nat.mul_pos
        (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (Nat.zero_le _)))
        (Nat.choose_pos (by omega))
    have hApos : 0 < drA (1 + m) p q 0 := by linarith
    have hfpos : 0 < (((p + q - b + 1 : ℕ) : ℤ) + (1 + m : ℕ)) * ((b : ℤ) + (1 + m : ℕ)) := by
      positivity
    have hA := drA_zero_step (1 + m) p q (by omega)
    have hB := drB_zero_step (1 + m) p q b hb
    have hcmp : drB (1 + m) p q b 0 *
        ((((p + q - b + 1 : ℕ) : ℤ) + (1 + m : ℕ)) * ((b : ℤ) + (1 + m : ℕ))) <
      drA (1 + m) p q 0 * (((p : ℤ) + (1 + m : ℕ)) * ((q : ℤ) + 1 + (1 + m : ℕ))) :=
      lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right hprev.le hfpos.le)
        (mul_lt_mul_of_pos_left (hstep (1 + m)) hApos)
    have hscaled : drB (1 + m + 1) p q b 0 * (((1 + m : ℕ) : ℤ) + 1) ^ 2 <
        drA (1 + m + 1) p q 0 * (((1 + m : ℕ) : ℤ) + 1) ^ 2 := by
      rw [hA, hB, mul_assoc, mul_assoc]
      exact hcmp
    exact lt_of_mul_lt_mul_right hscaled (sq_nonneg _)

/-- Exact vanishing characterization of the constant term `w_0`: `w_0 = 0 ↔ p = b`.
In particular, when `q = b < p`, `w_0 > 0` and no extra `X` factor is stripped. -/
theorem drCoeff_zero_eq_zero_iff (r p q b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hp : b ≤ p) (hq : b ≤ q) :
    drCoeff r p q b 0 = 0 ↔ p = b := by
  constructor
  · intro h0
    rcases hp.eq_or_lt with rfl | hlt
    · rfl
    · have hpos : 0 < drCoeff r p q b 0 := sub_pos.mpr (drB_zero_lt_drA_zero r p q b hr hb hlt hq)
      omega
  · rintro rfl
    exact drCoeff_zero_of_eq r q p hb

lemma drB_lt_drA (r p q b j : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hp : b < p) (hq : b ≤ q) (hj : j ≤ min p q) :
    drB r p q b j < drA r p q j := by
  have hApos : ∀ k ≤ min p q, 0 < drA r p q k := by
    intro k hk
    unfold drA
    exact_mod_cast Nat.mul_pos
      (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
      (Nat.choose_pos (by omega))
  have hgap : ∀ k : ℕ,
      (((p + q - b + 1 : ℕ) : ℤ) - k) * (((b - 1 : ℕ) : ℤ) - k) <
        ((p : ℤ) - k) * ((q : ℤ) - k) := by
    intro k
    have hL : ((p + q - b + 1 : ℕ) : ℤ) = (p : ℤ) + q - ((b - 1 : ℕ) : ℤ) := by omega
    rw [hL]
    have hid : ((p : ℤ) - k) * ((q : ℤ) - k) -
        ((p : ℤ) + q - ((b - 1 : ℕ) : ℤ) - k) * (((b - 1 : ℕ) : ℤ) - k) =
        ((p : ℤ) - ((b - 1 : ℕ) : ℤ)) * ((q : ℤ) - ((b - 1 : ℕ) : ℤ)) := by ring
    have hpos : (0 : ℤ) < ((p : ℤ) - ((b - 1 : ℕ) : ℤ)) * ((q : ℤ) - ((b - 1 : ℕ) : ℤ)) :=
      mul_pos (by omega) (by omega)
    linarith
  induction j with
  | zero => exact drB_zero_lt_drA_zero r p q b hr hb hp hq
  | succ k ih =>
    by_cases hh : b - 1 < k + 1
    · have hB0 : drB r p q b (k + 1) = 0 := by
        simp [drB, Nat.choose_eq_zero_of_lt (show b - 1 + r < k + 1 + r by omega)]
      rw [hB0]
      exact hApos (k + 1) hj
    · have hk : k ≤ min p q := by omega
      have hf : 0 ≤ (((p + q - b + 1 : ℕ) : ℤ) - k) * (((b - 1 : ℕ) : ℤ) - k) :=
        mul_nonneg (by omega) (by omega)
      have hcmp := lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (ih hk).le hf)
        (mul_lt_mul_of_pos_left (hgap k) (hApos k hk))
      have hscaled : drB r p q b (k + 1) * (((k : ℤ) + 1) * ((k : ℤ) + r + 1)) <
          drA r p q (k + 1) * (((k : ℤ) + 1) * ((k : ℤ) + r + 1)) := by
        rw [← mul_assoc, ← mul_assoc, drB_next, drA_next, mul_assoc, mul_assoc]
        exact hcmp
      exact lt_of_mul_lt_mul_right hscaled (by positivity)

lemma drCoeff_pos_of_lt (r p q b j : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hp : b < p) (hq : b ≤ q) (hj : j ≤ min p q) :
    0 < drCoeff r p q b j :=
  sub_pos.mpr (drB_lt_drA r p q b j hr hb hp hq hj)

/-! ## 4. Case `b < p`: Ratio-distortion bound via `Open100.ULC.gap` -/

private lemma dr_transfer (A x y z u l r_next j rr : ℤ)
    (ha : 0 < A) (hx : 0 < x) (hy : 1 ≤ y) (hz : 0 ≤ z) (hu : 0 < u)
    (hj : 1 ≤ j) (hrr : 1 ≤ rr) (hs : A - x * y ≤ 2 * x)
    (hl : l * (x + 1) * (y + 1) * A ≤ j * (j + rr) * (u * A - z))
    (hr : r_next * (j + 1) * (j + rr + 1) = u * (x * y) + z) :
    u ^ 2 * j * x > l * r_next * (j + 1) * (x + 1) := by
  have hmid : l * r_next * (x + 1) * (j + 1) * (j + rr + 1) ≤ j * (j + rr) * u ^ 2 * x := by
    have hp : 0 < (y + 1) * A := by positivity
    apply le_of_mul_le_mul_right _ hp
    have hn : 0 ≤ u * (x * y) + z := by positivity
    have hgap := Open100.ULC.gap A x y z u ha hx hy hz hu hs
    calc
      l * r_next * (x + 1) * (j + 1) * (j + rr + 1) * ((y + 1) * A)
        = (l * (x + 1) * (y + 1) * A) * (r_next * (j + 1) * (j + rr + 1)) := by ring
      _ ≤ (j * (j + rr) * (u * A - z)) * (u * (x * y) + z) := by
          rw [hr]; exact mul_le_mul_of_nonneg_right hl hn
      _ = j * (j + rr) * ((u * A - z) * (u * (x * y) + z)) := by ring
      _ ≤ j * (j + rr) * (u ^ 2 * A * x * (y + 1)) :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = j * (j + rr) * u ^ 2 * x * ((y + 1) * A) := by ring
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ j + rr + 1 by omega)
  have hpos : 0 < u ^ 2 * j * x := by positivity
  calc
    l * r_next * (j + 1) * (x + 1) * (j + rr + 1)
      = l * r_next * (x + 1) * (j + 1) * (j + rr + 1) := by ring
    _ ≤ j * (j + rr) * u ^ 2 * x := hmid
    _ < u ^ 2 * j * x * (j + rr + 1) := by nlinarith only [hpos]

private lemma dr_interior (r p q b j : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hp : b < p) (hq : b ≤ q) (hj1 : 1 ≤ j) (hjm : j < min p q) :
    drCoeff r p q b j ^ 2 * (j : ℤ) * ((min p q - j : ℕ) : ℤ) >
      drCoeff r p q b (j - 1) * drCoeff r p q b (j + 1) *
        ((j + 1 : ℕ) : ℤ) * ((min p q - j + 1 : ℕ) : ℤ) := by
  let P := min p q
  let Q := max p q
  have hPQ_sum : (p : ℤ) + q = (P : ℤ) + Q := by
    dsimp only [P, Q]
    rcases le_total p q with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  have hPQ_mul : (p : ℤ) * q = (P : ℤ) * Q := by
    dsimp only [P, Q]
    rcases le_total p q with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  let x : ℤ := (P : ℤ) - j
  let y : ℤ := (Q : ℤ) - j
  have hx : 0 < x := by dsimp only [x, P]; omega
  have hy : 1 ≤ y := by dsimp only [y, Q]; omega
  have hu : 0 < drCoeff r p q b j := drCoeff_pos_of_lt r p q b j hr hb hp hq hjm.le
  have hcast_x : ((min p q - j : ℕ) : ℤ) = x := by dsimp only [x, P]; omega
  have hcast_x1 : ((min p q - j + 1 : ℕ) : ℤ) = x + 1 := by dsimp only [x, P]; omega
  have hcast_j1 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
  rw [hcast_x, hcast_x1, hcast_j1]
  have hxy_eq : ((p : ℤ) - j) * ((q : ℤ) - j) = x * y := by
    dsimp only [x, y]
    linear_combination hPQ_mul - (j : ℤ) * hPQ_sum
  have hxy1_eq : ((p : ℤ) - j + 1) * ((q : ℤ) - j + 1) = (x + 1) * (y + 1) := by
    dsimp only [x, y]
    linear_combination hPQ_mul - ((j : ℤ) - 1) * hPQ_sum
  have pl : drA r p q (j - 1) * (x + 1) * (y + 1) = drA r p q j * (j : ℤ) * ((j : ℤ) + r) := by
    have := drA_prev r p q j hj1
    calc
      drA r p q (j - 1) * (x + 1) * (y + 1)
        = drA r p q (j - 1) * ((x + 1) * (y + 1)) := by ring
      _ = drA r p q (j - 1) * (((p : ℤ) - j + 1) * ((q : ℤ) - j + 1)) := by rw [← hxy1_eq]
      _ = drA r p q (j - 1) * ((p : ℤ) - j + 1) * ((q : ℤ) - j + 1) := by ring
      _ = _ := this
  have pr : drA r p q (j + 1) * ((j : ℤ) + 1) * ((j : ℤ) + r + 1) = drA r p q j * (x * y) := by
    have := drA_next r p q j
    rw [mul_assoc (drA r p q j), hxy_eq] at this
    exact this
  by_cases hh : b - 1 < j
  · have hB0 : drB r p q b j = 0 := by
      simp [drB, Nat.choose_eq_zero_of_lt (show b - 1 + r < j + r by omega)]
    have hB1 : drB r p q b (j + 1) = 0 := by
      simp [drB, Nat.choose_eq_zero_of_lt (show b - 1 + r < j + 1 + r by omega)]
    apply dr_transfer (x * y) x y 0 (drCoeff r p q b j) (drCoeff r p q b (j - 1))
      (drCoeff r p q b (j + 1)) j r (by positivity) hx hy le_rfl hu (by omega) (by omega)
      (by omega)
    · unfold drCoeff
      rw [hB0, sub_zero, sub_zero]
      have hBnon : 0 ≤ drB r p q b (j - 1) := by unfold drB; positivity
      have hpos : 0 ≤ (x + 1) * (y + 1) * (x * y) := by positivity
      calc
        (drA r p q (j - 1) - drB r p q b (j - 1)) * (x + 1) * (y + 1) * (x * y)
          = (drA r p q (j - 1) - drB r p q b (j - 1)) * ((x + 1) * (y + 1) * (x * y)) := by ring
        _ ≤ drA r p q (j - 1) * ((x + 1) * (y + 1) * (x * y)) :=
            mul_le_mul_of_nonneg_right (sub_le_self _ hBnon) hpos
        _ = (drA r p q (j - 1) * (x + 1) * (y + 1)) * (x * y) := by ring
        _ = (drA r p q j * (j : ℤ) * ((j : ℤ) + r)) * (x * y) := by rw [pl]
        _ = _ := by ring
    · unfold drCoeff
      rw [hB0, hB1, sub_zero, sub_zero, add_zero]
      exact pr
  · let h := b - 1
    let L := p + q - b + 1
    let A : ℤ := ((L : ℤ) - j + 1) * ((h : ℤ) - j + 1)
    let D : ℤ := ((P : ℤ) - h) * ((Q : ℤ) - h)
    have hL : (L : ℤ) = (P : ℤ) + Q - h := by dsimp only [L, h]; omega
    have ha : 0 < A := by
      dsimp only [A, L, h]
      exact mul_pos (by omega) (by omega)
    have hd : 0 < D := by
      dsimp only [D, P, Q, h]
      exact mul_pos (by omega) (by omega)
    have hz : 0 ≤ D * drB r p q b j := mul_nonneg hd.le (by unfold drB; positivity)
    have da : (x + 1) * (y + 1) - A = D := by
      dsimp only [x, y, A, D]
      rw [hL]
      ring
    have db : x * y - ((L : ℤ) - j) * ((h : ℤ) - j) = D := by
      dsimp only [x, y, D]
      rw [hL]
      ring
    have hs : A - x * y ≤ 2 * x := by
      have he : y - x + 1 ≤ D := by
        have h1 : 1 * ((Q : ℤ) - h) ≤ D := by
          dsimp only [D]
          exact mul_le_mul_of_nonneg_right (by dsimp only [P, h]; omega)
            (by dsimp only [Q, h]; omega)
        dsimp only [x, y, P, Q, h] at h1 ⊢
        omega
      nlinarith only [da, he]
    apply dr_transfer A x y (D * drB r p q b j) (drCoeff r p q b j)
      (drCoeff r p q b (j - 1)) (drCoeff r p q b (j + 1)) j r
      ha hx hy hz hu (by omega) (by omega) hs
    · apply le_of_eq
      have tl : drB r p q b (j - 1) * A = drB r p q b j * (j : ℤ) * ((j : ℤ) + r) := by
        simpa only [A, L, h, mul_assoc] using drB_prev r p q b j hj1
      unfold drCoeff
      linear_combination A * pl - (x + 1) * (y + 1) * tl -
        (j : ℤ) * ((j : ℤ) + r) * drB r p q b j * da
    · have tr : drB r p q b (j + 1) * ((j : ℤ) + 1) * ((j : ℤ) + r + 1) =
          drB r p q b j * (((L : ℤ) - j) * ((h : ℤ) - j)) := by
        simpa only [L, h, mul_assoc] using drB_next r p q b j
      unfold drCoeff
      linear_combination pr - tr + drB r p q b j * db

/-- **Theorem 5 (`thm:Dr-ulc`), Case `b < p`**: for all `r ≥ 1`, `b ≥ 1`, `p > b`, `q ≥ b`
(including `q = b < p`), `drQuot r p q b` has exact degree `min p q` and is strictly ULC. -/
theorem strictULC_drQuot_of_lt (r p q b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hp : b < p) (hq : b ≤ q) :
    (drQuot r p q b).natDegree = min p q ∧
      Open100.Open012Ext.StrictULC (drQuot r p q b) (min p q) := by
  constructor
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [coeff_drQuot r p q b j hp.le hq]
      exact drCoeff_eq_zero_of_gt_min r p q b j hp.le hq hj
    · rw [coeff_drQuot r p q b (min p q) hp.le hq]
      exact (drCoeff_pos_of_lt r p q b (min p q) hr hb hp hq le_rfl).ne'
  · intro j hj1 hjd
    rw [coeff_drQuot r p q b j hp.le hq, coeff_drQuot r p q b (j - 1) hp.le hq,
      coeff_drQuot r p q b (j + 1) hp.le hq]
    exact dr_interior r p q b j hr hb hp hq hj1 (by omega)

/-! ## 5. Case `p = b`: Closed-form binomial identity and strict reduced ULC -/

private lemma drB_eq_ratio_drA_of_eq (r q b j : ℕ) (hb : 1 ≤ b) (hj : j ≤ b) :
    drB r b q b j * (b : ℤ) * ((q : ℤ) + 1 - j) =
      drA r b q j * ((q : ℤ) + 1) * ((b : ℤ) - j) := by
  induction j with
  | zero =>
    have h0 : drB r b q b 0 = drA r b q 0 := by
      have := drCoeff_zero_of_eq r q b hb
      unfold drCoeff at this
      linarith
    rw [h0]
    ring
  | succ k ih =>
    have hk : k ≤ b := by omega
    have hprev := ih hk
    have hA := drA_next r b q k
    have hB := drB_next r b q b k
    have hL : ((b + q - b + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by omega
    have hh : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
    rw [hL, hh] at hB
    have hscaled :
        drB r b q b (k + 1) * (b : ℤ) * ((q : ℤ) + 1 - ((k + 1 : ℕ) : ℤ)) *
          (((k : ℤ) + 1) * ((k : ℤ) + r + 1)) =
        drA r b q (k + 1) * ((q : ℤ) + 1) * ((b : ℤ) - ((k + 1 : ℕ) : ℤ)) *
          (((k : ℤ) + 1) * ((k : ℤ) + r + 1)) := by
      push_cast
      calc
        drB r b q b (k + 1) * (b : ℤ) * ((q : ℤ) + 1 - ((k : ℤ) + 1)) *
            (((k : ℤ) + 1) * ((k : ℤ) + r + 1))
          = (drB r b q b (k + 1) * ((k : ℤ) + 1) * ((k : ℤ) + r + 1)) *
              (b : ℤ) * ((q : ℤ) - k) := by ring
        _ = (drB r b q b k * ((q : ℤ) + 1 - k) * ((b : ℤ) - 1 - k)) *
              (b : ℤ) * ((q : ℤ) - k) := by rw [hB]
        _ = (drB r b q b k * (b : ℤ) * ((q : ℤ) + 1 - k)) *
              (((b : ℤ) - 1 - k) * ((q : ℤ) - k)) := by ring
        _ = (drA r b q k * ((q : ℤ) + 1) * ((b : ℤ) - k)) *
              (((b : ℤ) - 1 - k) * ((q : ℤ) - k)) := by rw [hprev]
        _ = (drA r b q k * ((b : ℤ) - k) * ((q : ℤ) - k)) *
              ((q : ℤ) + 1) * ((b : ℤ) - ((k : ℤ) + 1)) := by ring
        _ = (drA r b q (k + 1) * ((k : ℤ) + 1) * ((k : ℤ) + r + 1)) *
              ((q : ℤ) + 1) * ((b : ℤ) - ((k : ℤ) + 1)) := by rw [← hA]
        _ = _ := by ring
    exact mul_right_cancel₀ (by positivity : (((k : ℤ) + 1) * ((k : ℤ) + r + 1)) ≠ 0) hscaled

/-- Closed-form binomial identity for `p = b`:
`(q + r + 1) w_j = (q + 1 - b) C(b+r-1, r) C(b-1, j-1) C(q+r+1, j+r)` for `1 ≤ j ≤ b`. -/
theorem drCoeff_eq_case_formula (r q b j : ℕ) (hb : 1 ≤ b) (hq : b ≤ q)
    (hj1 : 1 ≤ j) (hjb : j ≤ b) :
    ((q + r + 1 : ℕ) : ℤ) * drCoeff r b q b j =
      ((q + 1 - b : ℕ) : ℤ) * ((b + r - 1).choose r : ℤ) *
        ((b - 1).choose (j - 1) : ℤ) * ((q + r + 1).choose (j + r) : ℤ) := by
  have hratio := drB_eq_ratio_drA_of_eq r q b j hb hjb
  have hcoeff : drCoeff r b q b j * ((b : ℤ) * ((q : ℤ) + 1 - j)) =
      drA r b q j * (j : ℤ) * ((q + 1 - b : ℕ) : ℤ) := by
    have hqb : ((q + 1 - b : ℕ) : ℤ) = (q : ℤ) + 1 - b := by omega
    rw [hqb]
    unfold drCoeff
    linear_combination -hratio
  have hbin1 : (b.choose j : ℤ) * (j : ℤ) = ((b - 1).choose (j - 1) : ℤ) * (b : ℤ) := by
    have e := add_one_mul_choose (b - 1) (j - 1)
    rw [Nat.sub_add_cancel hb, Nat.sub_add_cancel hj1] at e
    have ez := congrArg (fun m : ℕ ↦ (m : ℤ)) e.symm
    push_cast at ez
    linarith
  have hbin2 : ((q + r).choose (j + r) : ℤ) * ((q + r + 1 : ℕ) : ℤ) =
      ((q + r + 1).choose (j + r) : ℤ) * ((q : ℤ) + 1 - j) := by
    have e := add_one_mul_choose (q + r) (q - j)
    have hs1 : (q + r).choose (q - j) = (q + r).choose (j + r) := by
      have := Nat.choose_symm (show j + r ≤ q + r by omega)
      rwa [show q + r - (j + r) = q - j by omega] at this
    have hs2 : (q + r + 1).choose (q - j + 1) = (q + r + 1).choose (j + r) := by
      have := Nat.choose_symm (show j + r ≤ q + r + 1 by omega)
      rwa [show q + r + 1 - (j + r) = q - j + 1 by omega] at this
    rw [hs1, hs2] at e
    have ez := congrArg (fun m : ℕ ↦ (m : ℤ)) e
    push_cast at ez
    have hqj : ((q - j : ℕ) : ℤ) + 1 = (q : ℤ) + 1 - j := by omega
    rw [hqj] at ez
    push_cast
    linarith
  have hden : (b : ℤ) * ((q : ℤ) + 1 - j) ≠ 0 := by
    have h1 : (0 : ℤ) < b := by omega
    have h2 : (0 : ℤ) < (q : ℤ) + 1 - j := by omega
    exact (mul_pos h1 h2).ne'
  apply mul_right_cancel₀ hden
  calc
    ((q + r + 1 : ℕ) : ℤ) * drCoeff r b q b j * ((b : ℤ) * ((q : ℤ) + 1 - j))
      = ((q + r + 1 : ℕ) : ℤ) * (drCoeff r b q b j * ((b : ℤ) * ((q : ℤ) + 1 - j))) := by ring
    _ = ((q + r + 1 : ℕ) : ℤ) * (drA r b q j * (j : ℤ) * ((q + 1 - b : ℕ) : ℤ)) := by
        rw [hcoeff]
    _ = ((q + 1 - b : ℕ) : ℤ) * ((b + r - 1).choose r : ℤ) *
          ((b.choose j : ℤ) * (j : ℤ)) *
          (((q + r).choose (j + r) : ℤ) * ((q + r + 1 : ℕ) : ℤ)) := by
        unfold drA; push_cast; ring
    _ = ((q + 1 - b : ℕ) : ℤ) * ((b + r - 1).choose r : ℤ) *
          (((b - 1).choose (j - 1) : ℤ) * (b : ℤ)) *
          (((q + r + 1).choose (j + r) : ℤ) * ((q : ℤ) + 1 - j)) := by rw [hbin1, hbin2]
    _ = _ := by ring

lemma drQuot_eq_X_mul_drReduced_of_eq (r q b : ℕ) (hb : 1 ≤ b) (hq : b ≤ q) :
    drQuot r b q b = X * drReduced r b q b := by
  ext j
  rw [coeff_drQuot r b q b j le_rfl hq]
  cases j with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, drCoeff_zero_of_eq r q b hb]
  | succ i =>
    rw [Polynomial.coeff_X_mul, coeff_drReduced_of_eq r q b i hq]

private lemma choose_sq_mul_eq' (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (n.choose k : ℤ) ^ 2 * (k : ℤ) * ((n - k : ℕ) : ℤ) =
      (n.choose (k - 1) : ℤ) * (n.choose (k + 1) : ℤ) *
        ((k + 1 : ℕ) : ℤ) * ((n - k + 1 : ℕ) : ℤ) := by
  have h1 : n.choose k * k = n.choose (k - 1) * (n - k + 1) := by
    simpa [show k - 1 + 1 = k by omega, show n - (k - 1) = n - k + 1 by omega]
      using Nat.choose_succ_right_eq n (k - 1)
  have h2 : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
    Nat.choose_succ_right_eq n k
  have hnat : n.choose k * n.choose k * k * (n - k) =
      n.choose (k - 1) * n.choose (k + 1) * (k + 1) * (n - k + 1) :=
    calc n.choose k * n.choose k * k * (n - k)
        = (n.choose k * k) * (n.choose k * (n - k)) := by ring
      _ = (n.choose (k - 1) * (n - k + 1)) * (n.choose (k + 1) * (k + 1)) := by rw [h1, h2]
      _ = n.choose (k - 1) * n.choose (k + 1) * (k + 1) * (n - k + 1) := by ring
  have hz := congrArg (fun m : ℕ ↦ (m : ℤ)) hnat
  push_cast at hz
  rw [sq]
  exact hz

private lemma choose_sq_gt' (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (n.choose k : ℤ) ^ 2 > (n.choose (k - 1) : ℤ) * (n.choose (k + 1) : ℤ) := by
  have h := choose_sq_mul_eq' n k hk1 hkn
  have hpos : (0 : ℤ) < (n.choose (k - 1) : ℤ) * (n.choose (k + 1) : ℤ) :=
    mul_pos (by exact_mod_cast Nat.choose_pos (by omega))
      (by exact_mod_cast Nat.choose_pos (by omega))
  have hlt : (k : ℤ) * ((n - k : ℕ) : ℤ) < ((k + 1 : ℕ) : ℤ) * ((n - k + 1 : ℕ) : ℤ) := by
    have : (0 : ℤ) ≤ ((n - k : ℕ) : ℤ) := by omega
    push_cast
    nlinarith
  have hnk : (0 : ℤ) < (k : ℤ) * ((n - k : ℕ) : ℤ) := mul_pos (by omega) (by omega)
  nlinarith

/-- **Theorem 5 (`thm:Dr-ulc`), Case `p = b`**: `drQuot r b q b = X * drReduced r b q b`,
where `drReduced r b q b` has exact degree `b - 1` and is strictly ULC. -/
theorem strictULC_drReduced_of_eq (r q b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) (hq : b ≤ q) :
    drQuot r b q b = X * drReduced r b q b ∧
      (drReduced r b q b).natDegree = b - 1 ∧
      Open100.Open012Ext.StrictULC (drReduced r b q b) (b - 1) := by
  refine ⟨drQuot_eq_X_mul_drReduced_of_eq r q b hb hq, ?_, ?_⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [coeff_drReduced_of_eq r q b i hq]
      exact drCoeff_eq_zero_of_gt_min r b q b (i + 1) le_rfl hq (by omega)
    · rw [coeff_drReduced_of_eq r q b (b - 1) hq, Nat.sub_add_cancel hb]
      have hf := drCoeff_eq_case_formula r q b b hb hq hb le_rfl
      have hRpos : (0 : ℤ) < ((q + 1 - b : ℕ) : ℤ) * ((b + r - 1).choose r : ℤ) *
          ((b - 1).choose (b - 1) : ℤ) * ((q + r + 1).choose (b + r) : ℤ) := by
        have hc1 := Nat.choose_pos (show r ≤ b + r - 1 by omega)
        have hc2 := Nat.choose_pos (show b - 1 ≤ b - 1 by omega)
        have hc3 := Nat.choose_pos (show b + r ≤ q + r + 1 by omega)
        have hqb : 0 < q + 1 - b := by omega
        positivity
      have hden : (0 : ℤ) < ((q + r + 1 : ℕ) : ℤ) := by omega
      have hpos : 0 < drCoeff r b q b b := by nlinarith
      exact hpos.ne'
  · intro i hi1 hid
    rw [coeff_drReduced_of_eq r q b i hq, coeff_drReduced_of_eq r q b (i - 1) hq,
      coeff_drReduced_of_eq r q b (i + 1) hq, Nat.sub_add_cancel hi1]
    set M : ℤ := ((q + r + 1 : ℕ) : ℤ)
    set K : ℤ := ((q + 1 - b : ℕ) : ℤ) * ((b + r - 1).choose r : ℤ)
    have hMpos : 0 < M := by dsimp only [M]; omega
    have hKpos : 0 < K := by
      dsimp only [K]
      have hc := Nat.choose_pos (show r ≤ b + r - 1 by omega)
      have hqb : 0 < q + 1 - b := by omega
      positivity
    have hf0 := drCoeff_eq_case_formula r q b i hb hq (by omega) (by omega)
    have hf1 := drCoeff_eq_case_formula r q b (i + 1) hb hq (by omega) (by omega)
    have hf2 := drCoeff_eq_case_formula r q b (i + 2) hb hq (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hf1
    rw [show i + 2 - 1 = i + 1 by omega] at hf2
    have hbeq := choose_sq_mul_eq' (b - 1) i hi1 hid
    have hqgt : ((q + r + 1).choose (i + 1 + r) : ℤ) ^ 2 >
        ((q + r + 1).choose (i + r) : ℤ) * ((q + r + 1).choose (i + 2 + r) : ℤ) := by
      have h := choose_sq_gt' (q + r + 1) (i + 1 + r) (by omega) (by omega)
      rwa [show i + 1 + r - 1 = i + r by omega, show i + 1 + r + 1 = i + 2 + r by omega] at h
    have hfac_pos : 0 < K ^ 2 * ((b - 1).choose (i - 1) : ℤ) * ((b - 1).choose (i + 1) : ℤ) *
        ((i + 1 : ℕ) : ℤ) * ((b - 1 - i + 1 : ℕ) : ℤ) := by
      have hc1 := Nat.choose_pos (show i - 1 ≤ b - 1 by omega)
      have hc2 := Nat.choose_pos (show i + 1 ≤ b - 1 by omega)
      positivity
    have hscaled :
        M ^ 2 * (drCoeff r b q b (i + 1) ^ 2 * (i : ℤ) * ((b - 1 - i : ℕ) : ℤ)) >
        M ^ 2 * (drCoeff r b q b i * drCoeff r b q b (i + 2) *
          ((i + 1 : ℕ) : ℤ) * ((b - 1 - i + 1 : ℕ) : ℤ)) := by
      calc
        M ^ 2 * (drCoeff r b q b (i + 1) ^ 2 * (i : ℤ) * ((b - 1 - i : ℕ) : ℤ))
          = (M * drCoeff r b q b (i + 1)) ^ 2 * (i : ℤ) * ((b - 1 - i : ℕ) : ℤ) := by ring
        _ = (K * ((b - 1).choose i : ℤ) * ((q + r + 1).choose (i + 1 + r) : ℤ)) ^ 2 *
              (i : ℤ) * ((b - 1 - i : ℕ) : ℤ) := by rw [hf1]
        _ = K ^ 2 * (((b - 1).choose i : ℤ) ^ 2 * (i : ℤ) * ((b - 1 - i : ℕ) : ℤ)) *
              ((q + r + 1).choose (i + 1 + r) : ℤ) ^ 2 := by ring
        _ = (K ^ 2 * ((b - 1).choose (i - 1) : ℤ) * ((b - 1).choose (i + 1) : ℤ) *
              ((i + 1 : ℕ) : ℤ) * ((b - 1 - i + 1 : ℕ) : ℤ)) *
              ((q + r + 1).choose (i + 1 + r) : ℤ) ^ 2 := by rw [hbeq]; ring
        _ > (K ^ 2 * ((b - 1).choose (i - 1) : ℤ) * ((b - 1).choose (i + 1) : ℤ) *
              ((i + 1 : ℕ) : ℤ) * ((b - 1 - i + 1 : ℕ) : ℤ)) *
              (((q + r + 1).choose (i + r) : ℤ) * ((q + r + 1).choose (i + 2 + r) : ℤ)) :=
            mul_lt_mul_of_pos_left hqgt hfac_pos
        _ = (K * ((b - 1).choose (i - 1) : ℤ) * ((q + r + 1).choose (i + r) : ℤ)) *
              (K * ((b - 1).choose (i + 1) : ℤ) * ((q + r + 1).choose (i + 2 + r) : ℤ)) *
              ((i + 1 : ℕ) : ℤ) * ((b - 1 - i + 1 : ℕ) : ℤ) := by ring
        _ = (M * drCoeff r b q b i) * (M * drCoeff r b q b (i + 2)) *
              ((i + 1 : ℕ) : ℤ) * ((b - 1 - i + 1 : ℕ) : ℤ) := by rw [← hf0, ← hf2]
        _ = M ^ 2 * (drCoeff r b q b i * drCoeff r b q b (i + 2) *
              ((i + 1 : ℕ) : ℤ) * ((b - 1 - i + 1 : ℕ) : ℤ)) := by ring
    exact lt_of_mul_lt_mul_left hscaled (sq_nonneg M)

/-- Existential form of Case `p = b` (`drQuot r b q b = X * P`). -/
theorem strictULC_drQuot_of_eq (r q b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) (hq : b ≤ q) :
    ∃ P : Polynomial ℤ,
      drQuot r b q b = X * P ∧
      P.natDegree = b - 1 ∧
      Open100.Open012Ext.StrictULC P (b - 1) :=
  ⟨drReduced r b q b, strictULC_drReduced_of_eq r q b hr hb hq⟩

/-! ## 6. Unified intrinsic Theorem 5 (`thm:Dr-ulc`) -/

/-- **Theorem 5 (`thm:Dr-ulc`, unified intrinsic form)**:
For all `r ≥ 1` and `p, q ≥ b ≥ 1`, `W_{D_r(p,q,b)}(X) = X^ν * drReduced r p q b` with
`ν = r + 1` if `p = b` and `ν = r` if `p > b`, constant term `> 0`, exact degree
`if p = b then b - 1 else min p q`, and `drReduced r p q b` is strictly ULC in its intrinsic
degree. -/
theorem strictULC_drReduced_intrinsic (r p q b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hp : b ≤ p) (hq : b ≤ q) :
    drPoly r p q b = X ^ (if p = b then r + 1 else r) * drReduced r p q b ∧
      0 < (drReduced r p q b).coeff 0 ∧
      (drReduced r p q b).natDegree = (if p = b then b - 1 else min p q) ∧
      Open100.Open012Ext.StrictULC (drReduced r p q b) (drReduced r p q b).natDegree := by
  rcases hp.eq_or_lt with rfl | hlt
  · obtain ⟨hfac, hdeg, hulc⟩ := strictULC_drReduced_of_eq r q b hr hb hq
    have hc0 : 0 < (drReduced r b q b).coeff 0 := by
      rw [coeff_drReduced_of_eq r q b 0 hq]
      have hf := drCoeff_eq_case_formula r q b 1 hb hq le_rfl hb
      have hRpos : (0 : ℤ) < ((q + 1 - b : ℕ) : ℤ) * ((b + r - 1).choose r : ℤ) *
          ((b - 1).choose 0 : ℤ) * ((q + r + 1).choose (1 + r) : ℤ) := by
        have hc1 := Nat.choose_pos (show r ≤ b + r - 1 by omega)
        have hc2 := Nat.choose_pos (Nat.zero_le (b - 1))
        have hc3 := Nat.choose_pos (show 1 + r ≤ q + r + 1 by omega)
        have hqb : 0 < q + 1 - b := by omega
        positivity
      have hden : (0 : ℤ) < ((q + r + 1 : ℕ) : ℤ) := by omega
      nlinarith
    refine ⟨?_, hc0, ?_, ?_⟩
    · simp only [↓reduceIte]
      rw [drPoly, hfac, pow_succ, mul_assoc]
    · simp only [↓reduceIte]; exact hdeg
    · rw [hdeg]; exact hulc
  · have hne : p ≠ b := hlt.ne'
    have hred : drReduced r p q b = drQuot r p q b := by simp [drReduced, hne]
    obtain ⟨hdeg, hulc⟩ := strictULC_drQuot_of_lt r p q b hr hb hlt hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [hne, ↓reduceIte, hred, drPoly]
    · rw [hred, coeff_drQuot r p q b 0 hp hq]
      exact drCoeff_pos_of_lt r p q b 0 hr hb hlt hq (Nat.zero_le _)
    · simp only [hne, ↓reduceIte, hred]; exact hdeg
    · rw [hred, hdeg]; exact hulc


end Open100.Open012Extensions.DrULC
