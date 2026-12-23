import Open100.Open012Natural.Jacobi.Extrema
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Jacobi.LaguerreTail (PILLAR) — Reversal, jets, symmetry, majorants, Laguerre tail oracle & persistence witnesses
-/

namespace Open100.Natural012
open Polynomial Open100.Open012

/-! ## Rev -/

theorem rev_split (P : ℝ[X]) (h : P.Splits) : P.reverse.Splits := by
  change P ∈ Submonoid.closure ({C a | a : ℝ} ∪ {X + C a | a : ℝ}) at h
  induction h using Submonoid.closure_induction with
  | mem f hf =>
    rcases hf with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simpa only [reverse_C] using Splits.C a
    · apply Splits.of_natDegree_le_one
      exact (reverse_natDegree_le (X + C a)).trans (natDegree_X_add_C a).le
  | one =>
    rw [← C_1, reverse_C]
    exact Splits.C (1 : ℝ)
  | mul f g _ _ ihf ihg =>
    rw [reverse_mul_of_domain]
    exact ihf.mul ihg

theorem rev_turan (P : ℝ[X]) (h : P.Splits) (x : ℝ) : 0 ≤ turan P.reverse x :=
  turan_nonneg_of_splits (rev_split P h) x

/-! ## Jet -/

private theorem jet_monomial (a : ℝ) (j k : ℕ) :
    (derivative^[k]) (monomial j a) =
      monomial (j - k) (a * (j.descFactorial k : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_monomial, Nat.descFactorial_succ,
      Nat.cast_mul, ← Nat.sub_sub]
    congr 1
    ring

theorem rev_jet (P : ℝ[X]) (p k : ℕ) (hd : P.natDegree = p) (_hp : 0 < p) (x : ℝ) :
    ((derivative^[k]) P.reverse).eval (x / (p : ℝ)^2) / (p : ℝ)^(2*k) =
      ∑ j ∈ Finset.range (p+1),
        P.coeff (p-j) * (j.descFactorial k : ℝ) * x^(j-k) / (p : ℝ)^(2*j) := by
  have hdeg : P.reverse.natDegree < p + 1 := by
    exact Nat.lt_succ_of_le (P.reverse_natDegree_le.trans hd.le)
  conv_lhs => rw [P.reverse.as_sum_range' _ hdeg]
  rw [iterate_derivative_sum, eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjp : j ≤ p := Finset.mem_range_succ_iff.mp hj
  rw [jet_monomial, eval_monomial, coeff_reverse, hd, revAt_le hjp]
  by_cases hjk : k ≤ j
  · rw [div_pow, ← mul_div_assoc, div_div, ← pow_mul, ← pow_add,
      ← Nat.mul_add, Nat.sub_add_cancel hjk]
  · have hz : j.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [hz]

/-! ## Sym -/

theorem sym_coeff (a d p j : ℕ) (ha : 0 < a) (hp : a < p) (hj : j < p) :
    (jN (a-1) (p-a) d).coeff (p-j) =
      (p.choose j : ℝ) * (p+d).choose (j+d) -
        (if a ≤ j then ((p-(a-1)).choose (j-a) : ℝ) *
          (p+d+(a-1)).choose (j+d+a) else 0) := by
  rw [jN, coeff_map, formula]
  unfold count
  rw [show a - 1 + 1 + (p - a) = p by omega,
    show p - a + (a - 1 + 1 + d) = p + d by omega,
    show p + (p + d) - (p - a) - 1 = p + d + (a - 1) by omega,
    show p - a + 1 = p - (a - 1) by omega,
    Nat.choose_symm hj.le,
    show (p + d).choose (p - j) = (p + d).choose (j + d) by
      rw [← Nat.choose_symm (show j + d ≤ p + d by omega),
        show p + d - (j + d) = p - j by omega]]
  simp only [Int.coe_castRingHom, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  rw [ite_eq_right (show ¬ p - j = 0 by omega)]
  push_cast
  by_cases h : a ≤ j
  · rw [ite_eq_left h,
      show p - j - 1 = p + d + (a - 1) - (j + d + a) by omega,
      show p - j + 1 = p - (a - 1) - (j - a) by omega,
      Nat.choose_symm (show j + d + a ≤ p + d + (a - 1) by omega),
      Nat.choose_symm (show j - a ≤ p - (a - 1) by omega)]
    ring
  · rw [ite_eq_right h,
      Nat.choose_eq_zero_of_lt (show p - (a - 1) < p - j + 1 by omega)]
    simp

theorem sym_bounds (a d p j : ℕ) (ha : 0 < a) (hp : a < p) (hj : j ≤ p) :
    0 ≤ (jN (a-1) (p-a) d).coeff (p-j) ∧
      (jN (a-1) (p-a) d).coeff (p-j) ≤ (p.choose j : ℝ) * (p+d).choose (j+d) := by
  constructor
  · rw [jN, coeff_map, N, finsetSum_coeff, Int.coe_castRingHom]
    apply Int.cast_nonneg
    apply Finset.sum_nonneg
    intro T _
    simp only [coeff_X_pow]
    split <;> norm_num
  · rcases hj.eq_or_lt with rfl | hj
    · rw [jN_eq _ _ _ j (by omega)]
      simp [jb_coeff]
    · rw [sym_coeff a d p j ha hp hj]
      apply sub_le_self
      split <;> positivity

/-! ## Major -/

theorem jet_major (p d j : ℕ) (_hj : j ≤ p) :
    (p.choose j : ℝ) * (p + d).choose (j + d) ≤
      ((p + d).choose d : ℝ) * (p : ℝ) ^ (2 * j) / (j.factorial : ℝ) ^ 2 := by
  have hchoose : (p+d).choose (j+d) ≤ (p+d).choose d * p.choose j := by
    calc
      (p+d).choose (j+d) ≤ (p+d).choose (j+d) * (j+d).choose d := by
        exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
      _ = (p+d).choose d * p.choose j := by
        rw [Nat.choose_mul (show d ≤ j+d by omega), Nat.add_sub_cancel,
          Nat.add_sub_cancel]
  have hchooseR : ((p+d).choose (j+d) : ℝ) ≤ ((p+d).choose d : ℝ) * p.choose j := by
    exact_mod_cast hchoose
  have hbound : (p.choose j : ℝ) ≤ (p : ℝ)^j / j.factorial := Nat.choose_le_pow_div j p
  calc
    (p.choose j : ℝ) * (p+d).choose (j+d) ≤
        (p.choose j : ℝ) * (((p+d).choose d : ℝ) * p.choose j) :=
      mul_le_mul_of_nonneg_left hchooseR (by positivity)
    _ = ((p+d).choose d : ℝ) * (p.choose j : ℝ)^2 := by ring
    _ ≤ ((p+d).choose d : ℝ) * ((p : ℝ)^j / j.factorial)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbound _) (by positivity)
    _ = _ := by rw [div_pow, ← pow_mul, Nat.mul_comm j 2, ← mul_div_assoc]

/-! ## Tail -/

open scoped BigOperators Nat

private noncomputable def tailMajorant (x : ℝ) (k j : ℕ) : ℝ :=
  x ^ (j - k) / ((j - k).factorial * (j.factorial : ℝ))

private theorem tailMajorant_nonneg (x : ℝ) (hx : 0 ≤ x) (k j : ℕ) :
    0 ≤ tailMajorant x k j := by
  unfold tailMajorant
  positivity

private theorem tailMajorant_step (x : ℝ) (k J j : ℕ) (hx : 0 < x)
    (hk : k ≤ J) (hj : J + 1 ≤ j)
    (hr : 2 * x ≤ ((J + 2 - k : ℕ) : ℝ) * (J + 2)) :
    2 * tailMajorant x k (j + 1) ≤ tailMajorant x k j := by
  have hs : j + 1 - k = (j - k) + 1 := by omega
  have ha : ((J + 2 - k : ℕ) : ℝ) ≤ ((j - k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show J + 2 - k ≤ j - k + 1 by omega)
  have hb : ((J + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show J + 2 ≤ j + 1 by omega)
  push_cast at ha hb
  have hd : 2 * x ≤ ((j - k + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    push_cast
    exact hr.trans (mul_le_mul ha hb (by positivity) (by positivity))
  unfold tailMajorant
  rw [hs, pow_succ, Nat.factorial_succ (j - k), Nat.factorial_succ j]
  push_cast
  have h₁ : (0 : ℝ) < ((j - k).factorial : ℝ) := by positivity
  have h₂ : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have h₃ : (0 : ℝ) < (j - k : ℕ) + 1 := by positivity
  have h₄ : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  push_cast at hd
  calc
    _ = (x ^ (j - k) / ((j - k).factorial * (j.factorial : ℝ))) *
        (2 * x / (((j - k : ℕ) : ℝ) + 1) / ((j : ℝ) + 1)) := by
          field_simp
    _ ≤ _ := by
      conv_rhs => rw [← mul_one (x ^ (j - k) / ((j - k).factorial * (j.factorial : ℝ)))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ h₄, div_le_iff₀ h₃]
      linarith only [hd, mul_comm (((j - k : ℕ) : ℝ) + 1) ((j : ℝ) + 1)]

private theorem tailMajorant_sum (x : ℝ) (k J m : ℕ) (hx : 0 < x)
    (hk : k ≤ J) (hm : J + 1 ≤ m)
    (hr : 2 * x ≤ ((J + 2 - k : ℕ) : ℝ) * (J + 2)) :
    (∑ j ∈ Finset.range m, tailMajorant x k j) -
      (∑ j ∈ Finset.range (J + 1), tailMajorant x k j) ≤
      2 * tailMajorant x k (J + 1) - 2 * tailMajorant x k m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih, tailMajorant_step x k J m hx hk hm hr]

/-- A factorial majorant for the omitted terms of a finite jet. -/
theorem jet_tail (f : ℕ → ℝ) (p k J : ℕ) (x A ε : ℝ)
    (hp : J < p) (hk : k ≤ J) (hx : 0 < x) (hA : 0 < A)
    (hf : ∀ j ≤ p, 0 ≤ f j ∧ f j ≤ A * (p : ℝ) ^ (2 * j) / (j.factorial : ℝ) ^ 2)
    (hr : 2 * x ≤ ((J + 2 - k : ℕ) : ℝ) * (J + 2))
    (he : 2 * x ^ (J + 1 - k) ≤ ε * ((J + 1 - k).factorial : ℝ) * (J + 1).factorial) :
    let g := fun j : ℕ ↦ f j * (j.descFactorial k : ℝ) * (-x) ^ (j - k) /
      (p : ℝ) ^ (2 * j)
    |(∑ j ∈ Finset.range (p + 1), g j) - ∑ j ∈ Finset.range (J + 1), g j| ≤ A * ε := by
  intro g
  have hpm : J + 1 ≤ p + 1 := by omega
  rw [← Finset.sum_Ico_eq_sub g hpm]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.Ico (J + 1) (p + 1), A * tailMajorant x k j := by
      apply Finset.sum_le_sum
      intro j hj
      have hh := Finset.mem_Ico.mp hj
      have hjp : j ≤ p := by omega
      have hkj : k ≤ j := by omega
      have hd : ((j - k).factorial : ℝ) * (j.descFactorial k : ℝ) = j.factorial := by
        exact_mod_cast Nat.factorial_mul_descFactorial hkj
      have hn : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      have h₁ : (0 : ℝ) < (j.factorial : ℝ) := by positivity
      have h₂ : (0 : ℝ) < ((j - k).factorial : ℝ) := by positivity
      have hdesc : (j.descFactorial k : ℝ) = (j.factorial : ℝ) / (j - k).factorial := by
        apply (eq_div_iff h₂.ne').mpr
        rwa [mul_comm]
      dsimp [g]
      rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg hx.le,
        abs_of_nonneg (hf j hjp).1, abs_of_nonneg (by positivity : 0 ≤ (j.descFactorial k : ℝ)),
        abs_of_nonneg (by positivity : 0 ≤ (p : ℝ) ^ (2 * j))]
      calc
        _ ≤ (A * (p : ℝ) ^ (2 * j) / (j.factorial : ℝ) ^ 2) *
            (j.descFactorial k : ℝ) * x ^ (j - k) / (p : ℝ) ^ (2 * j) := by
          gcongr
          exact (hf j hjp).2
        _ = A * tailMajorant x k j := by
          rw [hdesc]
          unfold tailMajorant
          field_simp
    _ ≤ A * (2 * tailMajorant x k (J + 1) - 2 * tailMajorant x k (p + 1)) := by
      rw [← Finset.mul_sum, Finset.sum_Ico_eq_sub _ hpm]
      exact mul_le_mul_of_nonneg_left (tailMajorant_sum x k J (p + 1) hx hk hpm hr) hA.le
    _ ≤ A * ε := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      have hfirst : 2 * tailMajorant x k (J + 1) ≤ ε := by
        unfold tailMajorant
        rw [← mul_div_assoc, div_le_iff₀ (by positivity), ← mul_assoc]
        exact he
      linarith only [hfirst, tailMajorant_nonneg x hx.le k (p + 1)]

/-! ## Diff -/
section
open fwdDiff

private def diffNonneg : ℕ → List ℤ → Bool
  | _, [] => false
  | 0, x :: _ => decide (0 ≤ x)
  | d + 1, x :: xs =>
    decide (0 ≤ x) && diffNonneg d (List.zipWith (· - ·) xs (x :: xs))

/-- Check the strict positivity of the initial value and nonnegativity of the first differences
through order `d` at the initial index. -/
def diffOK : ℕ → List ℤ → Bool
  | _, [] => false
  | 0, x :: _ => decide (0 < x)
  | d + 1, x :: xs =>
    decide (0 < x) && diffNonneg d (List.zipWith (· - ·) xs (x :: xs))

private theorem diff_row (d : ℕ) (f : ℕ → ℤ) :
    List.zipWith (· - ·) ((List.range (d + 1)).map f).tail ((List.range (d + 1)).map f) =
      (List.range d).map (Δ_[1] f) := by
  have ht : ((List.range (d + 1)).map f).tail =
      (List.range d).map (fun i ↦ f (i + 1)) := by
    rw [List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, Nat.succ_eq_add_one]
  rw [ht, List.range_succ, List.map_append]
  nth_rw 1 [← List.append_nil ((List.range d).map (fun i ↦ f (i + 1)))]
  rw [List.zipWith_append (by simp)]
  simp [List.zipWith_map, List.zipWith_self, fwdDiff]

private theorem diffNonneg_sound (d : ℕ) (f : ℕ → ℤ)
    (h : diffNonneg d ((List.range (d+1)).map f) = true) (i : ℕ) (hi : i ≤ d) :
    0 ≤ Δ_[1]^[i] f 0 := by
  induction d generalizing f i with
  | zero =>
    have : i = 0 := by omega
    subst i
    simpa [diffNonneg, List.range_succ_eq_map] using h
  | succ d ih =>
    have hr : (List.range (d + 1 + 1)).map f =
        f 0 :: (List.range (d+1)).map (fun i ↦ f (i+1)) := by
      rw [List.range_succ_eq_map]
      simp [List.map_map, Function.comp_def, Nat.succ_eq_add_one]
    rw [hr] at h
    simp only [diffNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [Function.iterate_succ_apply]
      apply ih _ _ i (by omega)
      have hd := diff_row (d + 1) f
      rw [hr] at hd
      rw [← hd]
      exact h.2

private theorem cast_diff (f : ℕ → ℤ) (P : ℝ[X]) (s : ℕ)
    (he : ∀ i : ℕ, (f i : ℝ) = P.eval ((s:ℝ)+i)) (k j : ℕ) :
    ((Δ_[1]^[k] f j : ℤ) : ℝ) = Δ_[(1:ℝ)]^[k] P.eval ((s:ℝ)+j) := by
  induction k generalizing j with
  | zero => exact he j
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change ((Δ_[1]^[k] f (j+1) - Δ_[1]^[k] f j : ℤ) : ℝ) = _
    rw [Int.cast_sub, ih, ih]
    simp only [fwdDiff, Nat.cast_add, Nat.cast_one, add_assoc]

/-- A successful forward-difference check certifies positivity at every integer at or above
the starting point. -/
theorem diff_pos (f : ℕ → ℤ) (P : ℝ[X]) (s d : ℕ) (hd : P.natDegree ≤ d)
    (he : ∀ i : ℕ, (f i : ℝ) = P.eval ((s:ℝ)+i))
    (h : diffOK d ((List.range (d+1)).map f) = true) (p : ℕ) (hp : s ≤ p) :
    0 < P.eval (p:ℝ) := by
  have h0 : 0 < f 0 := by
    cases d <;> simp only [List.range_succ_eq_map, List.map_cons, diffOK, Bool.and_eq_true,
      decide_eq_true_eq] at h
    · exact h
    · exact h.1
  apply jacobi_newton P d s hd _ _ p hp
  · have hh : (0 : ℝ) < (f 0 : ℝ) := by exact_mod_cast h0
    rw [he 0] at hh
    simpa using hh
  · intro i hi hid
    have hn : diffNonneg d ((List.range (d+1)).map f) = true := by
      cases d <;> simp only [List.range_succ_eq_map, List.map_cons, diffOK, diffNonneg,
        Bool.and_eq_true, decide_eq_true_eq] at *
      · exact h.le
      · exact ⟨h.1.le, h.2⟩
    have hh : (0 : ℝ) ≤ ((Δ_[1]^[i] f 0 : ℤ) : ℝ) := by
      exact_mod_cast diffNonneg_sound d f hn i hid
    rw [cast_diff f P s he i 0] at hh
    simpa using hh

#print axioms diff_pos

end

/-! ## Oracle -/

def coeffZ (a d p j : ℕ) : ℤ :=
  (binom p j : ℤ) * binom (p+d) (j+d) -
    if a ≤ j then (binom (p-(a-1)) (j-a) : ℤ) * binom (p+d+(a-1)) (j+d+a) else 0

def weightZ (J x m k j : ℕ) : ℤ :=
  (j.descFactorial k : ℤ) * (-(x:ℤ))^(j-k) * (↑(m^(J-(j-k))) : ℤ)

def jetZ (a d J x m k p : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => jetZ a d J x m k p j +
      coeffZ a d p j * weightZ J x m k j * (↑(p^(2*(J-j))) : ℤ)

def gapZ (a d J x m E p : ℕ) : ℤ :=
  let v := jetZ a d J x m 0 p (J+1)
  let w := jetZ a d J x m 1 p (J+1)
  let u := jetZ a d J x m 2 p (J+1)
  let b : ℤ := ↑(binom (p+d) d * p^(2*J) * m^J)
  (E:ℤ)*(v*u-w*w)-(v*v+2*w*w+u*u+6*b*b)

def gapOK (a d J x m E s : ℕ) : Bool :=
  diffOK (4*J+2*d) ((List.range (4*J+2*d+1)).map fun i ↦ gapZ a d J x m E (s+i))

/-! ## Scale -/

open scoped BigOperators

theorem jet_scale (a d J x m k p : ℕ) (ha : 0 < a) (hp : a < p) (hJ : J < p)
    (hm : 0 < m) :
    (jetZ a d J x m k p (J+1) : ℝ) =
      (∑ j ∈ Finset.range (J+1), (jN (a-1) (p-a) d).coeff (p-j) *
        (j.descFactorial k : ℝ) * (-(x:ℝ)/m)^(j-k) / (p:ℝ)^(2*j)) *
        ((p:ℝ)^(2*J)*m^J) := by
  have hsum (n : ℕ) : jetZ a d J x m k p n =
      ∑ j ∈ Finset.range n, coeffZ a d p j * weightZ J x m k j * (↑(p^(2*(J-j))) : ℤ) := by
    induction n with
    | zero => simp [jetZ]
    | succ n ih => rw [jetZ, ih, Finset.sum_range_succ]
  rw [hsum, Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjJ : j ≤ J := by simpa using Finset.mem_range.mp hj
  have hjp : j < p := lt_of_le_of_lt hjJ hJ
  have hcoeff : (coeffZ a d p j : ℝ) = (jN (a-1) (p-a) d).coeff (p-j) := by
    rw [sym_coeff a d p j ha hp hjp]
    unfold coeffZ
    simp only [choose_binom, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    split <;> simp [*]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpPow : (p : ℝ) ^ (2*J) = (p : ℝ) ^ (2*(J-j)) * (p : ℝ) ^ (2*j) := by
    rw [← pow_add]
    congr 1
    omega
  have hmPow : (m : ℝ) ^ J = (m : ℝ) ^ (J-(j-k)) * (m : ℝ) ^ (j-k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [Int.cast_mul, Int.cast_mul, hcoeff, weightZ]
  push_cast
  rw [div_pow, hpPow, hmPow]
  field_simp

/-! ## Error -/

theorem turan_error (v w u V W U B E : ℝ) (hb : 0 < B) (he : 1 ≤ E)
    (hv : |V-v| ≤ B/E) (hw : |W-w| ≤ B/E) (hu : |U-u| ≤ B/E)
    (hg : 0 < E*(v*u-w*w)-(v*v+2*w*w+u*u+6*B*B)) : W^2 < V*U := by
  have he_pos : 0 < E := lt_of_lt_of_le zero_lt_one he
  have scaled {a : ℝ} (ha : |a| ≤ B / E) : E * |a| ≤ B := by
    rw [mul_comm]
    exact (le_div_iff₀ he_pos).mp ha
  have unscaled {a : ℝ} (ha : |a| ≤ B / E) : |a| ≤ B :=
    le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr he) (abs_nonneg a)]) (scaled ha)
  have linear {a : ℝ} (ha : |a| ≤ B / E) (x : ℝ) :
      |E * (x * a)| ≤ x*x + B*B := by
    calc
      |E * (x * a)| = |x| * (E * |a|) := by
        rw [abs_mul, abs_mul, abs_of_pos he_pos]
        ring
      _ ≤ |x| * B := mul_le_mul_of_nonneg_left (scaled ha) (abs_nonneg x)
      _ ≤ x*x + B*B := by
        nlinarith [sq_nonneg (|x| - B), sq_abs x, mul_nonneg (abs_nonneg x) hb.le]
  have quadratic {a b : ℝ} (ha : |a| ≤ B / E) (hb' : |b| ≤ B / E) :
      |E * (a * b)| ≤ B*B := by
    calc
      |E * (a * b)| = (E * |a|) * |b| := by
        rw [abs_mul, abs_mul, abs_of_pos he_pos]
        ring
      _ ≤ B*B := mul_le_mul (scaled ha) (unscaled hb') (abs_nonneg b) hb.le
  have h₁ := (abs_le.mp (linear hu v)).1
  have h₂ := (abs_le.mp (linear hv u)).1
  have h₃ := (abs_le.mp (linear hw w)).2
  have h₄ := (abs_le.mp (quadratic hv hu)).1
  have h₅ := (abs_le.mp (quadratic hw hw)).2
  have hscaled : 0 < E * (V*U - W^2) := by
    linarith only [hg, h₁, h₂, h₃, h₄, h₅, show
      E * (V*U - W^2) = E*(v*u-w*w) + E*(v*(U-u)) + E*(u*(V-v)) -
        2*(E*(w*(W-w))) + E*((V-v)*(U-u)) - E*((W-w)*(W-w)) by ring]
  exact sub_pos.mp (pos_of_mul_pos_right hscaled he_pos.le)

/-! ## Poly -/

noncomputable section

def cbP (i : ℕ) (Q : ℝ[X]) : ℝ[X] :=
  C (1/(i.factorial:ℝ)) * (descPochhammer ℝ i).comp Q

lemma cbP_deg (i : ℕ) (Q : ℝ[X]) (h : Q.natDegree ≤ 1) : (cbP i Q).natDegree ≤ i := by
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_comp_le.trans
  rw [descPochhammer_natDegree]
  simpa using Nat.mul_le_mul_left i h

lemma cbP_eval (i n : ℕ) (Q : ℝ[X]) (x : ℝ) (h : Q.eval x = n) :
    (cbP i Q).eval x = (binom n i : ℝ) := by
  rw [cbP, eval_mul, eval_C, eval_comp, h, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, choose_binom]
  have : (i.factorial:ℝ) ≠ 0 := by positivity
  field_simp

def coeffP (a d j : ℕ) : ℝ[X] :=
  cbP j X * cbP (j+d) (X + C (d:ℝ)) -
    if a ≤ j then cbP (j-a) (X - C ((a-1:ℕ):ℝ)) * cbP (j+d+a) (X+C (d:ℝ)+C ((a-1:ℕ):ℝ))
    else 0

lemma coeffP_deg (a d j : ℕ) : (coeffP a d j).natDegree ≤ 2*j+d := by
  unfold coeffP
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    have h := cbP_deg j X (by simp)
    have h' := cbP_deg (j+d) (X+C (d:ℝ)) ((natDegree_add_le _ _).trans (by simp))
    omega
  split
  · apply natDegree_mul_le.trans
    have h := cbP_deg (j-a) (X-C ((a-1:ℕ):ℝ)) ((natDegree_sub_le _ _).trans (by simp))
    have h' := cbP_deg (j+d+a) (X+C (d:ℝ)+C ((a-1:ℕ):ℝ))
      ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (by simp)) (by simp)))
    omega
  · simp

lemma coeffP_eval (a d j p : ℕ) (hp : a ≤ p) :
    (coeffP a d j).eval (p:ℝ) = (coeffZ a d p j : ℝ) := by
  unfold coeffP coeffZ
  rw [eval_sub, eval_mul, cbP_eval j p _ _ (by simp), cbP_eval (j+d) (p+d) _ _ (by simp)]
  split
  · rw [eval_mul, cbP_eval (j-a) (p-(a-1)) _ _
      (by rw [Nat.cast_sub (by omega : a-1 ≤ p)]; simp),
      cbP_eval (j+d+a) (p+d+(a-1)) _ _ (by simp)]
    push_cast
    rfl
  · simp

def jetP (a d J x m k : ℕ) : ℕ → ℝ[X]
  | 0 => 0
  | j+1 => jetP a d J x m k j +
      coeffP a d j * C (weightZ J x m k j : ℝ) * X^(2*(J-j))

lemma jetP_deg (a d J x m k n : ℕ) (hn : n ≤ J+1) :
    (jetP a d J x m k n).natDegree ≤ 2*J+d := by
  induction n with
  | zero => simp [jetP]
  | succ n ih =>
    rw [jetP]
    apply (natDegree_add_le _ _).trans
    apply max_le (ih (by omega))
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    exact (Nat.add_le_add_right ((natDegree_mul_C_le _ _).trans (coeffP_deg a d n)) _).trans (by omega)

lemma jetP_eval (a d J x m k n p : ℕ) (hp : a ≤ p) :
    (jetP a d J x m k n).eval (p:ℝ) = (jetZ a d J x m k p n : ℝ) := by
  induction n with
  | zero => simp [jetP,jetZ]
  | succ n ih =>
    simp only [jetP, jetZ, eval_add, ih, eval_mul, eval_C, coeffP_eval a d n p hp,
      eval_pow, eval_X]
    push_cast
    rfl

def budgetP (d J m : ℕ) : ℝ[X] :=
  cbP d (X+C (d:ℝ)) * X^(2*J) * C ((m:ℝ)^J)

def gapP (a d J x m E : ℕ) : ℝ[X] :=
  let v := jetP a d J x m 0 (J+1)
  let w := jetP a d J x m 1 (J+1)
  let u := jetP a d J x m 2 (J+1)
  let b := budgetP d J m
  C (E:ℝ)*(v*u-w*w)-(v*v+2*w*w+u*u+6*b*b)

lemma gapP_deg (a d J x m E : ℕ) :
    (gapP a d J x m E).natDegree ≤ 4*J+2*d := by
  have b : (budgetP d J m).natDegree ≤ 2*J+d := by
    apply (natDegree_mul_C_le _ _).trans
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    have := cbP_deg d (X+C (d:ℝ)) ((natDegree_add_le _ _).trans (by simp))
    omega
  have t (k : ℕ) := jetP_deg a d J x m k (J+1) le_rfl
  have aux {f g : ℝ[X]} (h : f.natDegree ≤ 2*J+d) (h' : g.natDegree ≤ 2*J+d) :
      (f*g).natDegree ≤ 4*J+2*d := natDegree_mul_le.trans (by omega)
  have hc (n : ℕ) (f : ℝ[X]) (h : f.natDegree ≤ 2*J+d) :
      ((n:ℝ[X])*f).natDegree ≤ 2*J+d := by
    rw [← map_natCast (C : ℝ →+* ℝ[X])]
    exact (natDegree_C_mul_le _ _).trans h
  unfold gapP
  dsimp only
  apply (natDegree_sub_le _ _).trans
  refine max_le ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
    (max_le (aux (t 0) (t 2)) (aux (t 1) (t 1))))) ?_
  have h2 := hc 2 _ (t 1)
  have h6 := hc 6 _ b
  norm_num only [Nat.cast_ofNat] at h2 h6
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le ((natDegree_add_le _ _).trans (max_le (aux (t 0) (t 0)) (aux h2 (t 1))))
      (aux (t 2) (t 2)))) (aux h6 b))

lemma gapP_eval (a d J x m E p : ℕ) (hp : a ≤ p) :
    (gapP a d J x m E).eval (p:ℝ) = (gapZ a d J x m E p : ℝ) := by
  have e : (budgetP d J m).eval (p:ℝ) =
      (binom (p+d) d : ℝ) * (p:ℝ)^(2*J) * (m:ℝ)^J := by
    rw [budgetP, eval_mul, eval_mul, cbP_eval d (p+d) _ _ (by simp), eval_pow, eval_X, eval_C]
  unfold gapP gapZ
  simp only [eval_sub, eval_add, eval_mul, eval_C, eval_ofNat, e,
    jetP_eval a d J x m _ _ p hp]
  push_cast
  rfl

theorem gap_pos (a d J x m E s p : ℕ) (ha : a ≤ s) (hp : s ≤ p)
    (h : gapOK a d J x m E s = true) : 0 < (gapZ a d J x m E p : ℝ) := by
  rw [← gapP_eval a d J x m E p (ha.trans hp)]
  exact diff_pos _ _ s _ (gapP_deg a d J x m E)
    (fun i ↦ by rw [← Nat.cast_add, gapP_eval _ _ _ _ _ _ _ (by omega)]) h p hp
end

/-! ## GapsZ -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem gap_6_6 : gapOK 6 0 22 43 1 8998795 55 = true := by
  decide +kernel
#print axioms gap_6_6

theorem gap_6_7 : gapOK 6 1 25 54 1 73785377 44 = true := by
  decide +kernel
#print axioms gap_6_7

theorem gap_6_8 : gapOK 6 2 29 65 1 14417483229 45 = true := by
  decide +kernel
#print axioms gap_6_8

theorem gap_7_7 : gapOK 7 0 25 68 1 184067 60 = true := by
  decide +kernel
#print axioms gap_7_7

theorem gap_5_6 : gapOK 5 1 22 32261 1000 6673733842 268 = true := by
  decide +kernel
#print axioms gap_5_6

theorem gap_4_8 : gapOK 4 4 27 37873 1000 297865242407049 964 = true := by
  decide +kernel
#print axioms gap_4_8

theorem gap_3_17 : gapOK 3 14 40 103853 1000 11875364459488592 805 = true := by
  decide +kernel
#print axioms gap_3_17

end

/-! ## Persist -/

/-- Rational tail estimates cleared of denominators, for the first three jets. -/
def tailTest (J x m E k : ℕ) : Prop :=
  2*x ≤ m*(J+2-k)*(J+2) ∧
  2*x^(J+1-k)*E ≤ m^(J+1-k)*(J+1-k).factorial*(J+1).factorial

lemma jet_approx (a d J x m k E p : ℕ) (ha : 0 < a) (hp : a < p) (hJ : J < p)
    (hk : k ≤ J) (hx : 0 < x) (hm : 0 < m) (hE : 0 < E) (ht : tailTest J x m E k) :
    let P := jN (a-1) (p-a) d
    let L := (p:ℝ)^(2*J)*(m:ℝ)^J
    |((derivative^[k]) P.reverse).eval ((-(x:ℝ)/m)/(p:ℝ)^2) / (p:ℝ)^(2*k) * L -
       (jetZ a d J x m k p (J+1):ℝ)| ≤ ((p+d).choose d : ℝ) * L / E := by
  intro P L
  have hd : P.natDegree = p := (jN_deg _ _ _ p (by omega)).1
  have hh : 0 < (p+d).choose d := Nat.choose_pos (by omega)
  have h1 : 2*((x:ℝ)/m) ≤ ((J+2-k:ℕ):ℝ)*(J+2) := by
    have h : 2*(x:ℝ) ≤ (m:ℝ)*((J+2-k:ℕ):ℝ)*(J+2) := by exact_mod_cast ht.1
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    convert h using 1
    ring
  have h2 : 2*((x:ℝ)/m)^(J+1-k) ≤ (1/(E:ℝ))*((J+1-k).factorial:ℝ)*(J+1).factorial := by
    have h : 2*(x:ℝ)^(J+1-k)*E ≤ (m:ℝ)^(J+1-k)*(J+1-k).factorial*(J+1).factorial :=
      by exact_mod_cast ht.2
    rw [div_pow]
    field_simp
    convert h using 1
  have h := jet_tail (fun j ↦ P.coeff (p-j)) p k J ((x:ℝ)/m)
    ((p+d).choose d) (1/(E:ℝ)) hJ hk (by positivity) (by positivity)
    (fun j hj ↦ ⟨(sym_bounds a d p j ha hp hj).1,
      (sym_bounds a d p j ha hp hj).2.trans (jet_major p d j hj)⟩) h1 h2
  rw [rev_jet P p k hd (by omega), jet_scale a d J x m k p ha hp hJ hm,
    neg_div, ← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ L by unfold L; positivity)]
  exact (mul_le_mul_of_nonneg_right h (by unfold L; positivity : 0 ≤ L)).trans_eq (by ring)

lemma rev_contra (P : ℝ[X]) (p : ℕ) (t L : ℝ) (hp : 0 < p) (hl : 0 < L)
    (hn : (P.reverse.derivative.eval t / (p:ℝ)^2 * L)^2 <
      (P.reverse.eval t * L) * (P.reverse.derivative.derivative.eval t / (p:ℝ)^4 * L)) :
    ¬ P.Splits := by
  intro hs
  have h := rev_turan P hs t
  unfold turan at h
  have h' := mul_nonneg h (show 0 ≤ L^2/(p:ℝ)^4 by positivity)
  apply (not_lt_of_ge h')
  convert sub_neg.mpr hn using 1
  ring

theorem persistent_not_real (a d J x m E s : ℕ)
    (ha : 0 < a) (has : a < s) (hJ : J < s) (hj : 2 ≤ J)
    (hx : 0 < x) (hm : 0 < m) (hE : 0 < E)
    (h0 : tailTest J x m E 0) (h1 : tailTest J x m E 1) (h2 : tailTest J x m E 2)
    (hg : gapOK a d J x m E s = true) (p : ℕ) (hp : s ≤ p) :
    ¬ RealRooted (N (skew2Row a (p-a) (a+d))) := by
  let L := (p:ℝ)^(2*J)*(m:ℝ)^J
  have hpp : 0 < p := by omega
  have hl : 0 < L := by unfold L; positivity
  have hb : 0 < (p+d).choose d := Nat.choose_pos (by omega)
  have hgap := gap_pos a d J x m E s p has.le hp hg
  unfold gapZ at hgap
  dsimp only at hgap
  push_cast at hgap
  rw [← choose_binom, mul_assoc ((p+d).choose d : ℝ)] at hgap
  have h := jet_approx a d J x m
  have hneg := turan_error _ _ _ _ _ _ _ (E:ℝ)
    (by positivity : 0 < ((p+d).choose d:ℝ)*L) (by exact_mod_cast hE)
    (h 0 E p ha (by omega) (by omega) (by omega) hx hm hE h0)
    (h 1 E p ha (by omega) (by omega) (by omega) hx hm hE h1)
    (h 2 E p ha (by omega) (by omega) (by omega) hx hm hE h2) hgap
  simp only [Nat.mul_zero, pow_zero, div_one, Function.iterate_zero_apply,
    Function.iterate_succ_apply] at hneg
  have hns := rev_contra (jN (a-1) (p-a) d) p ((-(x:ℝ)/m)/(p:ℝ)^2) L hpp hl hneg
  unfold jN at hns
  rw [Nat.sub_add_cancel ha] at hns
  exact hns

#print axioms persistent_not_real

/-! ## Persistence Witnesses -/
section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem jacobi_5_6_p268 : ¬ RealRooted (N (skew2Row 5 263 6)) := by
  simpa using persistent_not_real 5 1 22 32261 1000 6673733842 268
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold tailTest; decide +kernel) (by unfold tailTest; decide +kernel)
    (by unfold tailTest; decide +kernel) gap_5_6 268 le_rfl

theorem jacobi_4_8_p964 :
    nonrealCount ((N (skew2Row 4 960 8)).map (Int.castRingHom ℝ)) = 2 := by
  apply natural_one_pair 4 960 8 (by decide) (by decide) (by decide) (by decide)
  simpa using persistent_not_real 4 4 27 37873 1000 297865242407049 964
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold tailTest; decide +kernel) (by unfold tailTest; decide +kernel)
    (by unfold tailTest; decide +kernel) gap_4_8 964 le_rfl

theorem jacobi_3_17_p805 :
    nonrealCount ((N (skew2Row 3 802 17)).map (Int.castRingHom ℝ)) = 2 := by
  apply natural_one_pair 3 802 17 (by decide) (by decide) (by decide) (by decide)
  simpa using persistent_not_real 3 14 40 103853 1000 11875364459488592 805
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold tailTest; decide +kernel) (by unfold tailTest; decide +kernel)
    (by unfold tailTest; decide +kernel) gap_3_17 805 le_rfl

#print axioms jacobi_5_6_p268
#print axioms jacobi_4_8_p964
#print axioms jacobi_3_17_p805

end

end Open100.Natural012
