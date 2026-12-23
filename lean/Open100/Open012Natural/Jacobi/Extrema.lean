import Open100.Open012Natural.Formula
import Open100.Open012Natural.Jacobi.FiniteGrid
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Jacobi.Extrema (PILLAR) — Jacobi polynomials, recurrence, extrema chains, comparison, complex root partition
-/

namespace Open100.Natural012
open Polynomial Filter Open100.Open012

/-! ## Base -/

noncomputable section
def jb (p q r : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (q+1), C ((p.choose (k+r) : ℝ) * q.choose k) * X^k
lemma jb_coeff (p q r k : ℕ) :
    (jb p q r).coeff k = (p.choose (k+r) : ℝ) * q.choose k := by
  simp only [jb, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < q+1
  · simp [hk]
  · simp [hk, Nat.choose_eq_zero_of_lt (show q < k by omega)]

/-! ## Recurrence -/

private theorem choose_step (n k : ℕ) :
    ((n : ℝ) - k) * (n.choose k : ℝ) =
      ((k : ℝ) + 1) * (n.choose (k + 1) : ℝ) := by
  by_cases h : k ≤ n
  · have hc := congrArg (fun m : ℕ ↦ (m : ℝ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h] at hc
    linear_combination -hc
  · have hk : n < k := Nat.lt_of_not_ge h
    rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp

theorem jb_rec (p q i : ℕ) (x : ℝ) :
    ((q : ℝ) + i + 2) * x * (jb p q (i + 2)).eval x =
      ((p : ℝ) - i) * (jb p q i).eval x +
        (((p : ℝ) - q - i - 1) * x - i - 1) * (jb p q (i + 1)).eval x := by
  have hp :
      C ((q : ℝ) + i + 2) * (X * jb p q (i + 2)) =
        C ((p : ℝ) - i) * jb p q i +
          (C ((p : ℝ) - q - i - 1) * (X * jb p q (i + 1)) -
            C ((i : ℝ) + 1) * jb p q (i + 1)) := by
    ext k
    cases k with
    | zero =>
      have h := choose_step p i
      simp [jb_coeff]
      linear_combination -h
    | succ k =>
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, jb_coeff]
      have h₁ := choose_step p (k + i + 1)
      have h₂ := choose_step q k
      push_cast at h₁
      simp only [show k + (i + 2) = k + i + 1 + 1 by omega,
        show k + 1 + (i + 1) = k + i + 1 + 1 by omega,
        show k + 1 + i = k + i + 1 by omega,
        show k + (i + 1) = k + i + 1 by omega]
      linear_combination -((q.choose k : ℝ) + q.choose (k + 1)) * h₁ +
        ((p.choose (k + i + 1 + 1) : ℝ) + p.choose (k + i + 1)) * h₂
  have h := congrArg (Polynomial.eval x) hp
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X] at h
  linear_combination h

/-! ## Nodes -/

theorem jb_nodes (P : ℝ[X]) (n : ℕ) (u : ℕ → ℝ) (hu : StrictMono u)
    (hs : ∀ i < n, P.eval (u i) * P.eval (u (i + 1)) < 0)
    (a b : ℝ) (ha : a < u 0) (hb : u n ≤ b) :
    ∃ v : ℕ → ℝ, StrictMono v ∧ v 0 = a ∧ v (n + 1) = b ∧
      (∀ i < n, P.eval (v (i + 1)) = 0) ∧
      (∀ i ≤ n, v i < u i ∧ u i ≤ v (i + 1)) ∧ (∀ i < n, u i < v (i + 1)) := by
  classical
  have roots : ∀ i : ℕ, ∃ r : ℝ,
      i < n → u i < r ∧ r < u (i + 1) ∧ P.eval r = 0 := by
    intro i
    by_cases hi : i < n
    · have h := hs i hi
      have hab := (hu (Nat.lt_succ_self i)).le
      have hex : (0 : ℝ) ∈ (fun x ↦ P.eval x) '' Set.Icc (u i) (u (i + 1)) := by
        rcases mul_neg_iff.mp h with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · exact intermediate_value_Icc' hab P.continuous.continuousOn ⟨hr.le, hl.le⟩
        · exact intermediate_value_Icc hab P.continuous.continuousOn ⟨hl.le, hr.le⟩
      obtain ⟨r, hr, hz⟩ := hex
      change P.eval r = 0 at hz
      refine ⟨r, fun _ ↦ ⟨hr.1.lt_of_ne ?_, hr.2.lt_of_ne ?_, hz⟩⟩
      · intro heq
        rw [heq, hz, zero_mul] at h
        exact (lt_irrefl _) h
      · intro heq
        rw [← heq, hz, mul_zero] at h
        exact (lt_irrefl _) h
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose w hw using roots
  let v : ℕ → ℝ
    | 0 => a
    | k + 1 => if k < n then w k else b + (k : ℝ) - n
  have v_root (i : ℕ) (hi : i < n) : v (i + 1) = w i := ite_eq_left hi
  have v_tail (i : ℕ) (hi : n ≤ i) : v (i + 1) = b + (i : ℝ) - n :=
    ite_eq_right (not_lt.mpr hi)
  have vn : v (n + 1) = b := by rw [v_tail n le_rfl]; ring
  have v_left (i : ℕ) (hi : i ≤ n) : v i < u i := by
    cases i with
    | zero => exact ha
    | succ i =>
      have hin : i < n := by omega
      rw [v_root i hin]
      exact (hw i hin).2.1
  have v_right (i : ℕ) (hi : i < n) : u i < v (i + 1) := by
    rw [v_root i hi]
    exact (hw i hi).1
  have v_right_le (i : ℕ) (hi : i ≤ n) : u i ≤ v (i + 1) := by
    rcases hi.lt_or_eq with h | rfl
    · exact (v_right _ h).le
    · rw [vn]
      exact hb
  refine ⟨v, ?_, rfl, vn, ?_, fun i hi ↦ ⟨v_left i hi, v_right_le i hi⟩, v_right⟩
  · apply strictMono_nat_of_lt_succ
    intro i
    by_cases hi : i ≤ n
    · exact (v_left i hi).trans_le (v_right_le i hi)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      rw [v_tail j (by omega), v_tail (j+1) (by omega)]
      push_cast
      linarith
  · intro i hi
    rw [v_root i hi]
    exact (hw i hi).2.2

/-! ## Q -/

noncomputable section

/-- The two polynomials in the Jacobi recurrence. -/
def jr (p d : ℕ) : ℕ → ℝ[X] × ℝ[X]
  | 0 =>
    let r : ℝ := -(p : ℝ) / (p + d + 2)
    (C r, C r * (2 + C ((d : ℝ) + 2) * X))
  | i + 1 =>
    let j : ℝ := (i : ℝ) + 1
    let h : ℝ := d + 2 * j + 1
    let l : ℝ := ((p : ℝ) - j - 1) * (p + d + j + 2)
    let w : ℝ := ((p : ℝ) - j + 1) * (p + d + j + 2)
    let (R, S) := jr p d i
    let R' := C (1 / w) * (C l * R + C h * S)
    (R', C ((l + 2 * h) / w) * S + C (h + 1) * X * R')

private theorem jr_bounds_aux (p d i : ℕ) (hi : i + 2 ≤ p) :
    (jr p d i).1.natDegree = i ∧ (jr p d i).1.leadingCoeff < 0 ∧
    -1 < (jr p d i).1.eval 0 ∧
    (jr p d i).2.natDegree = i + 1 ∧ (jr p d i).2.leadingCoeff < 0 ∧
    -2 < (jr p d i).2.eval 0 := by
  induction i with
  | zero =>
    let r : ℝ := -(p : ℝ) / (p + d + 2)
    have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hden : 0 < (p : ℝ) + d + 2 := by positivity
    have hr : r < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hp) hden
    have hr0 : -1 < r := by
      change -1 < -(p : ℝ) / (p + d + 2)
      rw [lt_div_iff₀ hden]
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have hd : (0 : ℝ) < d + 2 := by positivity
    have hx : (C ((d : ℝ) + 2) * X).natDegree = 1 :=
      natDegree_C_mul_X _ hd.ne'
    have hlt : (2 : ℝ[X]).natDegree < (C ((d : ℝ) + 2) * X).natDegree := by
      rw [hx]
      simp
    let S := C r * (2 + C ((d : ℝ) + 2) * X)
    change (C r).natDegree = 0 ∧ (C r).leadingCoeff < 0 ∧ -1 < (C r).eval 0 ∧
      S.natDegree = 1 ∧ S.leadingCoeff < 0 ∧ -2 < S.eval 0
    refine ⟨natDegree_C _, by simpa using hr, by simpa using hr0, ?_, ?_, ?_⟩
    · dsimp [S]
      rw [natDegree_C_mul hr.ne, natDegree_add_eq_right_of_natDegree_lt hlt, hx]
    · dsimp [S]
      rw [leadingCoeff_mul, leadingCoeff_C,
        leadingCoeff_add_of_degree_lt (degree_lt_degree hlt), leadingCoeff_C_mul_X]
      exact mul_neg_of_neg_of_pos hr hd
    · simp only [S, eval_mul, eval_C, eval_add, eval_X, mul_zero, add_zero, eval_ofNat]
      linarith
  | succ i ih =>
    obtain ⟨hRd, hRl, hRe, hSd, hSl, hSe⟩ := ih (by omega)
    let j : ℝ := (i : ℝ) + 1
    let h : ℝ := d + 2 * j + 1
    let l : ℝ := ((p : ℝ) - j - 1) * (p + d + j + 2)
    let w : ℝ := ((p : ℝ) - j + 1) * (p + d + j + 2)
    let R := (jr p d i).1
    let S := (jr p d i).2
    let R' := C (1 / w) * (C l * R + C h * S)
    have hcast : (i : ℝ) + 3 ≤ p := by exact_mod_cast hi
    have hj : 0 < j := by dsimp [j]; positivity
    have hh : 0 < h := by dsimp [h]; positivity
    have hl : 0 < l := by
      exact mul_pos (by dsimp [j]; linarith) (by positivity)
    have hw : 0 < w := by
      exact mul_pos (by dsimp [j]; linarith) (by positivity)
    have hlhw : l + 2 * h < w := by
      dsimp [l, h, w]
      nlinarith
    have hq : 0 < (l + 2 * h) / w := div_pos (by positivity) hw
    have hRS : (C l * R).natDegree < (C h * S).natDegree := by
      rw [natDegree_C_mul hl.ne', natDegree_C_mul hh.ne', hRd, hSd]
      omega
    have hR'd : R'.natDegree = i + 1 := by
      dsimp [R']
      rw [natDegree_C_mul (one_div_pos.mpr hw).ne',
        natDegree_add_eq_right_of_natDegree_lt hRS, natDegree_C_mul hh.ne', hSd]
    have hR'l : R'.leadingCoeff < 0 := by
      dsimp [R']
      rw [leadingCoeff_mul, leadingCoeff_C,
        leadingCoeff_add_of_degree_lt (degree_lt_degree hRS), leadingCoeff_mul,
        leadingCoeff_C]
      exact mul_neg_of_pos_of_neg (one_div_pos.mpr hw) (mul_neg_of_pos_of_neg hh hSl)
    have hR'e : -1 < R'.eval 0 := by
      dsimp [R']
      simp only [eval_mul, eval_C, eval_add, one_div, inv_mul_eq_div]
      rw [lt_div_iff₀ hw]
      nlinarith [mul_pos hl (show 0 < R.eval 0 + 1 by linarith),
        mul_pos hh (show 0 < S.eval 0 + 2 by linarith)]
    have hR'ne : R' ≠ 0 := by
      intro hz
      simp [hz] at hR'l
    have hhp : 0 < h + 1 := by positivity
    have hXd : (C (h + 1) * X * R').natDegree = i + 1 + 1 := by
      rw [mul_assoc, natDegree_C_mul hhp.ne', natDegree_X_mul hR'ne, hR'd]
    have hSX : (C ((l + 2 * h) / w) * S).natDegree < (C (h + 1) * X * R').natDegree := by
      rw [natDegree_C_mul hq.ne', hSd, hXd]
      omega
    change R'.natDegree = i + 1 ∧ R'.leadingCoeff < 0 ∧ -1 < R'.eval 0 ∧
      (C ((l + 2 * h) / w) * S + C (h + 1) * X * R').natDegree = i + 1 + 1 ∧
      (C ((l + 2 * h) / w) * S + C (h + 1) * X * R').leadingCoeff < 0 ∧
      -2 < (C ((l + 2 * h) / w) * S + C (h + 1) * X * R').eval 0
    refine ⟨hR'd, hR'l, hR'e, ?_, ?_, ?_⟩
    · rw [natDegree_add_eq_right_of_natDegree_lt hSX, hXd]
    · rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hSX), leadingCoeff_mul,
        leadingCoeff_C_mul_X]
      exact mul_neg_of_pos_of_neg hhp hR'l
    · simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_mul, add_zero]
      have hq1 : (l + 2 * h) / w < 1 := by rwa [div_lt_iff₀ hw, one_mul]
      nlinarith [mul_pos hq (show 0 < S.eval 0 + 2 by linarith)]

theorem jr_bounds (p d i : ℕ) (hi : i + 2 ≤ p) :
    (jr p d i).1.natDegree = i ∧ (jr p d i).1.leadingCoeff < 0 ∧
    -1 < (jr p d i).1.eval 0 := by
  obtain ⟨hd, hl, he, _⟩ := jr_bounds_aux p d i hi
  exact ⟨hd, hl, he⟩

end

/-! ## Shift -/

private lemma choose_mul_succ_real (n k : ℕ) :
    (n.choose k : ℝ) * ((n : ℝ) + 1) = ((n + 1).choose k : ℝ) * (n + 1 - (k : ℝ)) := by
  by_cases hk : k ≤ n + 1
  · have h := congrArg (fun z : ℕ ↦ (z : ℝ)) (Nat.choose_mul_succ_eq n k)
    simpa [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_add] using h
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k), Nat.choose_eq_zero_of_lt (by omega : n + 1 < k)]
    simp

private lemma choose_succ_right_real (n k : ℕ) :
    (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (n.choose k : ℝ) * (n - (k : ℝ)) := by
  by_cases hk : k ≤ n
  · have h := congrArg (fun z : ℕ ↦ (z : ℝ)) (Nat.choose_succ_right_eq n k)
    simpa [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_add] using h
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k), Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp

theorem jb_shift (n m r : ℕ) (x : ℝ) :
    ((n : ℝ) + 1) * (jb n (m + 1) r).eval x =
      (n + 1 - (r : ℝ)) * (jb (n + 1) m r).eval x -
        ((m : ℝ) + r - n) * x * (jb (n + 1) m (r + 1)).eval x := by
  have h : C ((n : ℝ) + 1) * jb n (m + 1) r =
      C (n + 1 - (r : ℝ)) * jb (n + 1) m r -
        C ((m : ℝ) + r - n) * (X * jb (n + 1) m (r + 1)) := by
    ext k
    simp only [coeff_sub, coeff_C_mul]
    cases k with
    | zero =>
      simp only [coeff_X_mul_zero, jb_coeff, Nat.zero_add, Nat.choose_zero_right, Nat.cast_one,
        mul_one, mul_zero, sub_zero]
      simpa only [mul_comm] using choose_mul_succ_real n r
    | succ k =>
      rw [coeff_X_mul]
      simp only [jb_coeff]
      rw [show k + (r + 1) = k + 1 + r by omega, Nat.choose_succ_succ]
      push_cast
      have hn := choose_mul_succ_real n (k + 1 + r)
      push_cast at hn
      linear_combination ((m.choose k : ℝ) + m.choose (k + 1)) * hn -
        ((n + 1).choose (k + 1 + r) : ℝ) * choose_succ_right_real m k
  simpa only [eval_sub, eval_mul, eval_C, eval_X, mul_assoc] using congrArg (eval x) h

/-! ## Eval -/

theorem jr_eval (p d i : ℕ) (hi : i + 2 ≤ p) (x : ℝ)
    (hz : (jb p (p + d) 1).eval x = 0) :
    (jb p (p + d) 0).eval x * (jr p d i).1.eval x = -x * (jb (p - i) (p + d + i) 2).eval x ∧
    (jb p (p + d) 0).eval x * (jr p d i).2.eval x =
      x ^ 2 * ((p : ℝ) + d + i + 3) * (jb (p - i) (p + d + i) 3).eval x := by
  induction i with
  | zero =>
    have hden : (p : ℝ) + d + 2 ≠ 0 := by positivity
    have h0 := jb_rec p (p + d) 0 x
    have h1 := jb_rec p (p + d) 1 x
    simp only [hz, Nat.cast_add, Nat.cast_zero, Nat.cast_one, add_zero,
      sub_zero, mul_zero, zero_add] at h0 h1
    simp only [jr, Nat.sub_zero, Nat.cast_zero, add_zero, eval_C,
      eval_mul, eval_add, eval_X, eval_ofNat]
    constructor
    · field_simp
      linear_combination h0
    · field_simp
      linear_combination ((d : ℝ) * x + 2 + 2*x) * h0 - ((p : ℝ) + d + 2) * x * h1
  | succ i ih =>
    obtain ⟨hR, hS⟩ := ih (by omega)
    let n := p - (i + 1)
    let m := p + d + i
    have hn : n + 1 = p - i := by dsimp [n]; omega
    have hN : (n : ℝ) + 1 = (p : ℝ) - i := by
      have h := congrArg (fun z : ℕ ↦ (z : ℝ)) hn
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (show i ≤ p by omega)] using h
    have hN' : (n : ℝ) = (p : ℝ) - i - 1 := by linarith
    have hM : (m : ℝ) = (p : ℝ) + d + i := by dsimp [m]; push_cast; rfl
    have hs2 := jb_shift n m 2 x
    have hs3 := jb_shift n m 3 x
    have hr2 := jb_rec (n + 1) m 2 x
    norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hs2 hs3 hr2
    rw [hn] at hs2 hs3 hr2
    rw [hN, hM, hN'] at hs2 hs3
    rw [hM, hN] at hr2
    let j : ℝ := (i : ℝ) + 1
    let l : ℝ := ((p : ℝ) - j - 1) * (p + d + j + 2)
    let w : ℝ := ((p : ℝ) - j + 1) * (p + d + j + 2)
    let h : ℝ := d + 2 * j + 1
    have hw : w ≠ 0 := by
      have hcast : (i : ℝ) + 3 ≤ p := by exact_mod_cast hi
      exact (mul_pos (by dsimp [j]; linarith) (by positivity)).ne'
    let R := (jr p d i).1
    let S := (jr p d i).2
    let R' := C (1 / w) * (C l * R + C h * S)
    let S' := C ((l + 2 * h) / w) * S + C (h + 1) * X * R'
    change (jb p (p + d) 0).eval x * R'.eval x = -x * (jb n (m + 1) 2).eval x ∧
      (jb p (p + d) 0).eval x * S'.eval x =
        x ^ 2 * ((p : ℝ) + d + (i + 1 : ℕ) + 3) * (jb n (m + 1) 3).eval x
    have hR' : (jb p (p + d) 0).eval x * R'.eval x = -x * (jb n (m + 1) 2).eval x := by
      simp only [R', R, S, eval_mul, eval_C, eval_add]
      field_simp [hw]
      dsimp [l, w, h, j]
      linear_combination ((p : ℝ) - i - 2) * (p + d + i + 3) * hR +
        ((d : ℝ) + 2*i + 3) * hS + x * ((p : ℝ) + d + i + 3) * hs2
    refine ⟨hR', ?_⟩
    simp only [S', S, eval_mul, eval_C, eval_add, eval_X, Nat.cast_add, Nat.cast_one]
    rw [mul_add, mul_left_comm ((jb p (p + d) 0).eval x) ((l + 2 * h) / w),
      mul_left_comm ((jb p (p + d) 0).eval x) ((h + 1) * x), hS, hR']
    field_simp [hw]
    dsimp [l, w, h, j]
    linear_combination -x^2 * ((p : ℝ) + d + i + 3) *
      (((p : ℝ) + d + i + 4) * hs3 + ((d : ℝ) + 2*i + 4) * hs2 -
        ((d : ℝ) + 2*i + 4) * hr2)

/-! ## Link -/

noncomputable def jN (a b d : ℕ) : ℝ[X] :=
  (N (skew2Row (a + 1) b (a + 1 + d))).map (Int.castRingHom ℝ)

private lemma jN_coeff (a b d p k : ℕ) (hp : p = a + 1 + b) :
    (jN a b d).coeff k =
      (p.choose k : ℝ) * (p + d).choose k -
        if k = 0 then 0 else
          ((p + d + a).choose (k - 1) : ℝ) * (p - a).choose (k + 1) := by
  rw [jN, coeff_map, formula, ← hp, show b + (a + 1 + d) = p + d by omega]
  unfold count
  rw [show p + (p + d) - b - 1 = p + d + a by omega, show b + 1 = p - a by omega]
  split <;> simp [*]

theorem jN_eq (a b d p : ℕ) (hp : p = a + 1 + b) :
    jN a b d = jb p (p + d) 0 - X * jb (p - a) (p + d + a) 2 := by
  ext k
  rw [jN_coeff _ _ _ _ _ hp, coeff_sub, jb_coeff]
  cases k with
  | zero => simp
  | succ k => simp [coeff_X_mul, jb_coeff, mul_comm]

theorem jN_deg (a b d p : ℕ) (hp : p = a + 1 + b) :
    (jN a b d).natDegree = p ∧ 0 < (jN a b d).leadingCoeff ∧ (jN a b d).eval 0 = 1 := by
  have hreflect (k : ℕ) (hk : p ≤ k) : (p - a).choose (k + 1) = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  have htop : 0 < (jN a b d).coeff p := by
    rw [jN_coeff _ _ _ _ _ hp]
    have hpos : (0 : ℝ) < ((p + d).choose p : ℝ) := by
      exact_mod_cast Nat.choose_pos (show p ≤ p + d by omega)
    simpa [hreflect p le_rfl, show p ≠ 0 by omega] using hpos
  have hdeg : (jN a b d).natDegree = p := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ htop.ne'
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    simp [jN_coeff _ _ _ _ _ hp, Nat.choose_eq_zero_of_lt hk, hreflect k hk.le,
      show k ≠ 0 by omega]
  exact ⟨hdeg, by simpa only [leadingCoeff, hdeg] using htop,
    by rw [← coeff_zero_eq_eval_zero, jN_coeff _ _ _ _ _ hp]; simp⟩

/-! ## Ends -/

theorem far_left (P : ℝ[X]) (h : 0 < P.leadingCoeff) :
    ∀ᶠ x : ℝ in atBot, 0 < (-1 : ℝ)^P.natDegree * P.eval x := by
  let c : ℝ → ℝ := fun _ ↦ (-1 : ℝ)^P.natDegree
  have hc : Asymptotics.IsEquivalent atBot c c := Asymptotics.IsEquivalent.refl
  apply (hc.mul P.isEquivalent_atBot_lead).eventually_pos
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  change 0 < (-1 : ℝ)^P.natDegree * (P.leadingCoeff * x^P.natDegree)
  rw [mul_left_comm, ← mul_pow, neg_one_mul]
  exact mul_pos h (pow_pos (neg_pos.mpr hx) _)

theorem far_right (P : ℝ[X]) (h : P.leadingCoeff < 0) :
    ∀ᶠ x : ℝ in atTop, P.eval x < 0 := by
  apply P.isEquivalent_atTop_lead.eventually_neg
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact mul_neg_of_neg_of_pos h (pow_pos hx _)

/-! ## Count -/

private theorem root_between_of_eval_mul_neg (P : ℝ[X]) {a b : ℝ} (hab : a < b)
    (h : P.eval a * P.eval b < 0) : ∃ r, a < r ∧ r < b ∧ P.IsRoot r := by
  have hex : (0 : ℝ) ∈ (fun x ↦ P.eval x) '' Set.Icc a b := by
    rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc' hab.le P.continuous.continuousOn ⟨hb.le, ha.le⟩
    · exact intermediate_value_Icc hab.le P.continuous.continuousOn ⟨ha.le, hb.le⟩
  obtain ⟨r, hr, hz⟩ := hex
  change P.eval r = 0 at hz
  exact ⟨r, hr.1.lt_of_ne (by rintro rfl; rw [hz, zero_mul] at h; exact (lt_irrefl _) h),
    hr.2.lt_of_ne (by rintro rfl; rw [hz, mul_zero] at h; exact (lt_irrefl _) h), hz⟩

private theorem insert_root_right (P : ℝ[X]) (S : Finset ℝ) {a b c r : ℝ}
    (hS : ∀ s ∈ S, a ≤ s ∧ s ≤ b ∧ P.IsRoot s)
    (hab : a ≤ b) (hbr : b < r) (hrc : r ≤ c) (hr : P.IsRoot r) :
    (insert r S).card = S.card + 1 ∧
      ∀ s ∈ insert r S, a ≤ s ∧ s ≤ c ∧ P.IsRoot s := by
  refine ⟨Finset.card_insert_of_notMem (fun hm ↦ (not_le_of_gt hbr) (hS r hm).2.1), ?_⟩
  intro s hs
  rcases Finset.mem_insert.mp hs with rfl | hs
  · exact ⟨hab.trans hbr.le, hrc, hr⟩
  · exact ⟨(hS s hs).1, (hS s hs).2.1.trans (hbr.le.trans hrc), (hS s hs).2.2⟩

theorem count_intervals (H Q : ℝ[X]) (F : ℝ → ℝ) (n : ℕ) (u : ℕ → ℝ)
    (hu : StrictMono u) (hf : ∀ i < n, F (u i) * F (u (i+1)) < 0)
    (he : ∀ i ≤ n, H.eval (u i) = F (u i) * Q.eval (u i)) :
    ∃ A B : Finset ℝ, n ≤ A.card + B.card ∧
      (∀ r ∈ A, u 0 ≤ r ∧ r ≤ u n ∧ H.IsRoot r) ∧
      (∀ r ∈ B, u 0 ≤ r ∧ r ≤ u n ∧ Q.IsRoot r) := by
  -- Roots at the final node can also account for the next interval.
  suffices ∃ A B : Finset ℝ, n + (if Q.eval (u n) = 0 then 1 else 0) ≤ A.card + B.card ∧
      (∀ r ∈ A, u 0 ≤ r ∧ r ≤ u n ∧ H.IsRoot r) ∧
      (∀ r ∈ B, u 0 ≤ r ∧ r ≤ u n ∧ Q.IsRoot r) by
    obtain ⟨A, B, hc, hA, hB⟩ := this
    exact ⟨A, B, (Nat.le_add_right _ _).trans hc, hA, hB⟩
  induction n with
  | zero =>
    by_cases hz : Q.eval (u 0) = 0
    · refine ⟨∅, {u 0}, by simp [hz], by simp, ?_⟩
      simp [IsRoot.def, hz]
    · exact ⟨∅, ∅, by simp [hz], by simp, by simp⟩
  | succ n ih =>
    obtain ⟨A, B, hc, hA, hB⟩ := ih
      (fun i hi ↦ hf i (by omega)) (fun i hi ↦ he i (by omega))
    have h₀ : u 0 ≤ u n := hu.monotone (Nat.zero_le _)
    have h₁ : u n < u (n+1) := hu (Nat.lt_succ_self _)
    have lift {P : ℝ[X]} {S : Finset ℝ} (hS : ∀ r ∈ S, u 0 ≤ r ∧ r ≤ u n ∧ P.IsRoot r) :
        ∀ r ∈ S, u 0 ≤ r ∧ r ≤ u (n+1) ∧ P.IsRoot r :=
      fun r hr ↦ ⟨(hS r hr).1, (hS r hr).2.1.trans h₁.le, (hS r hr).2.2⟩
    by_cases hz : Q.eval (u (n+1)) = 0
    · have hHr : H.IsRoot (u (n+1)) := by
        rw [IsRoot.def, he _ (le_refl _), hz, mul_zero]
      obtain ⟨hAc, hAr⟩ := insert_root_right H A hA h₀ h₁ le_rfl hHr
      obtain ⟨hBc, hBr⟩ := insert_root_right Q B hB h₀ h₁ le_rfl (IsRoot.def.mpr hz)
      refine ⟨insert (u (n+1)) A, insert (u (n+1)) B, ?_, hAr, hBr⟩
      simp only [hz, ite_true, hAc, hBc]
      omega
    by_cases hp : Q.eval (u n) = 0
    · exact ⟨A, B, by simpa [hz, hp] using hc, lift hA, lift hB⟩
    have hF := hf n (Nat.lt_succ_self _)
    by_cases hQ : Q.eval (u n) * Q.eval (u (n+1)) < 0
    · obtain ⟨r, hnr, hrn, hr⟩ := root_between_of_eval_mul_neg Q h₁ hQ
      obtain ⟨hBc, hBr⟩ := insert_root_right Q B hB h₀ hnr hrn.le hr
      exact ⟨A, insert r B, by simp only [hz, ite_false, Nat.add_zero, hBc]; omega, lift hA, hBr⟩
    · have hpos : 0 < Q.eval (u n) * Q.eval (u (n+1)) :=
        lt_of_le_of_ne (le_of_not_gt hQ) (Ne.symm (mul_ne_zero hp hz))
      have hH : H.eval (u n) * H.eval (u (n+1)) < 0 := by
        rw [he n (Nat.le_succ _), he _ (le_refl _), mul_mul_mul_comm]
        exact mul_neg_of_neg_of_pos hF hpos
      obtain ⟨r, hnr, hrn, hr⟩ := root_between_of_eval_mul_neg H h₁ hH
      obtain ⟨hAc, hAr⟩ := insert_root_right H A hA h₀ hnr hrn.le hr
      exact ⟨insert r A, B, by simp only [hz, ite_false, Nat.add_zero, hAc]; omega, hAr, lift hB⟩

/-! ## Budget -/

theorem jb_budget (Q : ℝ[X]) (k : ℕ) (hd : Q.natDegree = k) (h0 : 0 < Q.eval 0)
    (hl : k ≠ 0 → Q.leadingCoeff < 0) (B : Finset ℝ)
    (hb : ∀ r ∈ B, r ≤ 0 ∧ Q.IsRoot r) : B.card ≤ k - 1 := by
  have hQ : Q ≠ 0 := by
    rintro rfl
    simp at h0
  have count {S : Finset ℝ} (hr : ∀ r ∈ S, Q.IsRoot r) : S.card ≤ k := by
    rw [← hd]
    apply card_le_degree_of_subset_roots
    intro r hm
    exact (mem_roots hQ).2 (hr r (Finset.mem_def.mpr hm))
  by_cases hk : k = 0
  · have hB := count fun r hm ↦ (hb r hm).2
    simpa [hk] using hB
  have hsign : ∀ᶠ x : ℝ in atTop, 0 < x ∧ Q.eval x < 0 :=
    (eventually_gt_atTop 0).and (far_right Q (hl hk))
  obtain ⟨x, hx, hneg⟩ := hsign.exists
  have hrimage : (0 : ℝ) ∈ (fun r ↦ Q.eval r) '' Set.Icc (0 : ℝ) x :=
    intermediate_value_Icc' hx.le Q.continuous.continuousOn ⟨hneg.le, h0.le⟩
  obtain ⟨r, hr, hroot⟩ := hrimage
  change Q.eval r = 0 at hroot
  have hrpos : 0 < r := hr.1.lt_of_ne (by rintro rfl; exact (ne_of_gt h0) hroot)
  have hrB : r ∉ B := fun hm ↦ (not_le_of_gt hrpos) (hb r hm).1
  have hcount : (insert r B).card ≤ k := count (by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hroot
    · exact (hb s hs).2)
  rw [Finset.card_insert_of_notMem hrB] at hcount
  omega

theorem jb_left (Q : ℝ[X]) (k : ℕ) (hd : Q.natDegree = k) (h0 : 0 < Q.eval 0)
    (hl : k ≠ 0 → Q.leadingCoeff < 0) (hk : k % 2 = 1 ∨ k = 0) :
    ∀ᶠ x in atBot, 0 < Q.eval x := by
  rcases hk with hk | rfl
  · have hlead : 0 < (-Q).leadingCoeff := by
      rw [leadingCoeff_neg]
      exact neg_pos.mpr (hl (by omega))
    have h := far_left (-Q) hlead
    simpa [natDegree_neg, hd, neg_one_pow_eq_pow_mod_two, hk] using h
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hd
    exact Eventually.of_forall fun x ↦ by simpa using h0

/-! ## Chain -/

lemma jb_size (p q r n : ℕ) (h : r+n=p) (hq : p ≤ q) :
    (jb p q r).natDegree = n ∧ 0 < (jb p q r).leadingCoeff ∧
    0 < (jb p q r).eval 0 := by
  have hc : 0 < (jb p q r).coeff n := by
    rw [jb_coeff, show n+r=p by omega, Nat.choose_self]
    have := Nat.choose_pos (show n ≤ q by omega)
    positivity
  have hd : (jb p q r).natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ hc.ne'
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [jb_coeff, Nat.choose_eq_zero_of_lt (show p < k+r by omega)]
    simp
  refine ⟨hd, by rwa [leadingCoeff, hd], ?_⟩
  rw [← coeff_zero_eq_eval_zero, jb_coeff, zero_add]
  have := Nat.choose_pos (show r ≤ p by omega)
  simp [this]

lemma alt_neg (n i : ℕ) (hi : i < n) (x y : ℝ)
    (hx : 0 < (-1:ℝ)^(n-i)*x) (hy : 0 < (-1:ℝ)^(n-(i+1))*y) : x*y < 0 := by
  rw [show n-i=n-(i+1)+1 by omega, pow_succ, mul_neg_one, neg_mul, neg_pos] at hx
  have hh := mul_neg_of_neg_of_pos hx hy
  rw [mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at hh
  exact hh

private lemma extend_gap (P : ℝ[X]) (n : ℕ) (v : ℕ → ℝ) (hv : StrictMono v)
    (hp : P ≠ 0) (hd : P.natDegree = n) (hz : ∀ i < n, P.eval (v (i+1)) = 0)
    (i : ℕ) (hi : i ≤ n) (x y : ℝ) (hx : v i < x) (hx' : x < v (i+1))
    (hy : v i < y) (hy' : y ≤ v (i+1)) (hstrict : i < n → y < v (i+1)) :
    0 < P.eval x * P.eval y := by
  let w := fun j ↦ v j + (if n < j then (1:ℝ) else 0)
  have hw : StrictMono w := by
    intro j k hj
    have := hv hj
    unfold w
    split_ifs <;> linarith
  have hz' : ∀ j < n, P.eval (w (j+1)) = 0 := by
    intro j hj
    simpa [w, show ¬ n < j+1 by omega] using hz j hj
  have wi : w i = v i := by simp [w, not_lt.mpr hi]
  have wx : x < w (i+1) := by unfold w; split <;> linarith
  have wy : y < w (i+1) := by
    unfold w
    split
    · linarith
    · simpa using hstrict (by omega)
  rcases le_total x y with h | h
  · exact gap_sign P n w hw hp hd hz' i hi x y (wi.symm ▸ hx) h wy
  · rw [mul_comm]
    exact gap_sign P n w hw hp hd hz' i hi y x (wi.symm ▸ hy) h wx

/-- The zeros of the next contiguous polynomial give alternating test points.
The leftmost point can be chosen in any prescribed left tail. -/
theorem jb_chain (p q n r : ℕ) (h : r+n=p) (hq : p ≤ q)
    (T : ℝ → Prop) (ht : ∀ᶠ x in atBot, T x) (ht0 : n = 0 → T 0) :
    ∃ u : ℕ → ℝ, StrictMono u ∧ T (u 0) ∧ u n = 0 ∧
      (∀ i ≤ n, 0 < (-1:ℝ)^(n-i)*(jb p q r).eval (u i)) ∧
      (∀ i, i+1 < n → (jb p q (r+1)).eval (u (i+1)) = 0) ∧
      ∀ i < n, ∀ x, u i < x → x < u (i+1) →
        0 < (-1:ℝ)^(n-(i+1))*(jb p q (r+1)).eval x := by
  induction n generalizing r T with
  | zero =>
    refine ⟨fun i ↦ i, Nat.strictMono_cast, by simpa using ht0 rfl, by simp, ?_,
      by intros; omega, by intros; omega⟩
    intro i hi
    simpa [show i = 0 by omega] using (jb_size p q r 0 h hq).2.2
  | succ n ih =>
    obtain ⟨u,hu,_,hu0,hs,_,hg⟩ := ih (r+1) (by omega) (fun _ ↦ True)
      (by simp) (by simp)
    obtain ⟨hd,hl,hz⟩ := jb_size p q r (n+1) h hq
    have hf := far_left _ hl
    rw [hd] at hf
    obtain ⟨a,ha,ha',hat⟩ := ((eventually_lt_atBot (u 0)).and (hf.and ht)).exists
    obtain ⟨v,hv,hv0,hvn,hr,hgap,hlt⟩ := jb_nodes (jb p q (r+1)) n u hu
      (fun i hi ↦ alt_neg n i hi _ _ (hs i hi.le) (hs _ hi)) a 0 ha hu0.le
    refine ⟨v,hv,hv0.symm ▸ hat,hvn,?_,fun i hi ↦ hr i (by omega),?_⟩
    · intro k hk
      by_cases he : k = n+1
      · simpa [he,hvn] using hz
      cases k with
      | zero => simpa [hv0] using ha'
      | succ i =>
        have hi : i < n := by omega
        have hx := hg i hi _ (hlt i hi) (hgap (i+1) hi).1
        have ht' : v (i+1) < 0 := hvn ▸ hv (show i+1 < n+1 by omega)
        have eq := jb_rec p q r (v (i+1))
        rw [hr i hi, mul_zero, add_zero] at eq
        have hpr : 0 < (p:ℝ)-r := by exact sub_pos.mpr (by exact_mod_cast (show r < p by omega))
        rw [show n+1-(i+1)=n-(i+1)+1 by omega, pow_succ, mul_neg_one, neg_mul, neg_pos]
        apply neg_of_mul_neg_right _ hpr.le
        rw [mul_left_comm, ← eq, mul_left_comm]
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) ht') hx
    · intro i hi x hx hx'
      obtain ⟨hd',hl',_⟩ := jb_size p q (r+1) n (by omega) hq
      have hp : jb p q (r+1) ≠ 0 := by intro e; simp [e] at hl'
      have hxy := extend_gap _ n v hv hp hd' hr i (by omega) x (u i) hx hx'
        (hgap i (by omega)).1 (hgap i (by omega)).2 (hlt i)
      rw [show n+1-(i+1)=n-i by omega]
      have ht' := hs i (by omega)
      rcases mul_pos_iff.mp hxy with ⟨a,b⟩ | ⟨a,b⟩
      · exact mul_pos (pos_of_mul_pos_left ht' b.le) a
      · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left ht' b.le) a

/-! ## Bound -/

private theorem comparison (H Q : ℝ[X]) (p q k : ℕ) (hp : 0 < p) (hq : p ≤ q)
    (hd : H.natDegree = p) (hl : 0 < H.leadingCoeff) (h0 : H.eval 0 = 1)
    (qd : Q.natDegree = k) (q0 : 0 < Q.eval 0) (ql : k ≠ 0 → Q.leadingCoeff < 0)
    (he : ∀ x : ℝ, (jb p q 1).eval x = 0 →
      H.eval x = (jb p q 0).eval x * Q.eval x) :
    ∃ S : Finset ℝ, p - 2*(k/2) ≤ S.card ∧ ∀ x ∈ S, x < 0 ∧ H.IsRoot x := by
  let e := if k % 2 = 1 ∨ k = 0 then 0 else 1
  have eb : e ≤ p ∧ (k-1)+e = 2*(k/2) := by unfold e; split <;> omega
  have t : ∀ᶠ x in atBot, 0 < (-1:ℝ)^p*H.eval x ∧ (e = 0 → 0 < Q.eval x) := by
    refine Filter.Eventually.and (hd ▸ far_left H hl) ?_
    by_cases h : k % 2 = 1 ∨ k = 0
    · exact (jb_left Q k qd q0 ql h).mono fun _ hx _ ↦ hx
    · simp [e,h]
  obtain ⟨u,hu,⟨hs,hq'⟩,hu0,hf,hr,_⟩ := jb_chain p q p 0 (by omega) hq _ t (by omega)
  let F := fun x ↦ if x = 0 ∨ x = u 0 then H.eval x / Q.eval x else (jb p q 0).eval x
  have aux (i : ℕ) (hi : e ≤ i) (hi' : i ≤ p) :
      0 < (-1:ℝ)^(p-i)*F (u i) ∧ H.eval (u i) = F (u i)*Q.eval (u i) := by
    unfold F
    split
    · rename_i h
      rcases h with h | h
      · have : i = p := hu.injective (h.trans hu0.symm)
        rw [h, this, h0, Nat.sub_self, pow_zero, one_mul]
        exact ⟨div_pos one_pos q0, (div_mul_cancel₀ _ q0.ne').symm⟩
      · have : i = 0 := hu.injective h
        have hpos := hq' (by omega)
        rw [h, this, Nat.sub_zero, ← mul_div_assoc]
        exact ⟨div_pos hs hpos, (div_mul_cancel₀ _ hpos.ne').symm⟩
    · rename_i h
      have hn : i ≠ p := fun e ↦ h (.inl (e ▸ hu0))
      cases i with
      | zero => exact (h (.inr rfl)).elim
      | succ i => exact ⟨hf _ hi', he _ (hr i (by omega))⟩
  let v := fun i ↦ u (e+i)
  have hv : StrictMono v := fun _ _ h ↦ hu (Nat.add_lt_add_left h e)
  have hneg : ∀ i < p-e, F (v i)*F (v (i+1)) < 0 := by
    intro i hi
    exact alt_neg p (e+i) (by omega) _ _ (aux (e+i) (by omega) (by omega)).1
      (aux (e+i+1) (by omega) (by omega)).1
  obtain ⟨A,B,hc,ha,hb⟩ := count_intervals H Q F (p-e) v hv hneg
    (fun i hi ↦ (aux (e+i) (by omega) (by omega)).2)
  have hv0 : v (p-e) = 0 := by simp [v, Nat.add_sub_of_le eb.1, hu0]
  have bc := jb_budget Q k qd q0 ql B fun x hx ↦ by
    simpa [hv0] using (hb x hx).2
  refine ⟨A, by omega, ?_⟩
  intro x hx
  obtain ⟨_,hle,hz⟩ := ha x hx
  rw [hv0] at hle
  exact ⟨hle.lt_of_ne (by rintro rfl; exact one_ne_zero (h0.symm.trans hz)),hz⟩

lemma jq_data (p d i : ℕ) (hi : i+2 ≤ p) :
    let Q := 1 + (jr p d i).1
    Q.natDegree = i ∧ 0 < Q.eval 0 ∧ (i ≠ 0 → Q.leadingCoeff < 0) := by
  obtain ⟨hd,hl,h0⟩ := jr_bounds p d i hi
  have hz : (1 + (jr p d i).1).eval 0 > 0 := by rw [eval_add, eval_one]; linarith
  refine ⟨?_, hz, ?_⟩
  · by_cases h : i = 0
    · apply Nat.le_antisymm ((natDegree_add_le _ _).trans (by rw [natDegree_one, hd, h]; simp)) (by omega)
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_one,hd]; omega),hd]
  · intro hn
    rw [leadingCoeff_add_of_degree_lt (degree_lt_degree (by rw [natDegree_one,hd]; omega))]
    exact hl

theorem jacobi_compare (a b d p : ℕ) (hp : p = a+1+b) (hb : 0 < b)
    (x : ℝ) (hz : (jb p (p+d) 1).eval x = 0) :
    (jN a b d).eval x = (jb p (p+d) 0).eval x * (1+(jr p d a).1).eval x := by
  rw [jN_eq a b d p hp, eval_sub, eval_mul, eval_X, eval_add, eval_one,
    mul_add, mul_one, (jr_eval p d a (by omega) x hz).1]
  ring

/-- Distinct strictly negative roots for the natural descent polynomial of a connected
two-row skew diagram. The smaller overhang is the left one. -/
theorem natural_jacobi_bound (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a ≤ c) :
    ∃ S : Finset ℝ, a+b - 2*((a-1)/2) ≤ S.card ∧
      ∀ x ∈ S, x < 0 ∧ ((N (skew2Row a b c)).map (Int.castRingHom ℝ)).IsRoot x := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hc
  let p := i+1+b
  obtain ⟨hd,hl,h0⟩ := jN_deg i b d p rfl
  obtain ⟨qd,q0,ql⟩ := jq_data p d i (by unfold p; omega)
  exact comparison _ _ p (p+d) i (by unfold p; omega) (by omega) hd hl h0 qd q0 ql
    (jacobi_compare i b d p rfl hb)

#print axioms natural_jacobi_bound

/-! ## Complex -/

noncomputable def nonrealCount (P : ℝ[X]) : ℕ := by
  classical
  exact ((P.map Complex.ofRealHom).roots.filter fun z ↦ z.im ≠ 0).card

theorem root_partition (P : ℝ[X]) :
    P.roots.card + nonrealCount P = P.natDegree := by
  classical
  let f := Complex.ofRealHom
  have hf : Function.Injective f := Complex.ofReal_injective
  have h : (fun z : ℂ ↦ z.im ≠ 0) = (fun z ↦ z ∉ f.range) := by
    funext z
    apply propext
    apply not_congr
    constructor
    · intro hz
      exact ⟨z.re, Complex.ext rfl ((Complex.ofReal_im _).trans hz.symm)⟩
    · rintro ⟨x,rfl⟩
      exact Complex.ofReal_im x
  have e := congrArg Multiset.card (Multiset.filter_add_not (· ∈ f.range) (P.map f).roots)
  rw [Multiset.card_add, filter_roots_map_range_eq_map_roots hf, Multiset.card_map,
    ← (IsAlgClosed.splits (P.map f)).natDegree_eq_card_roots, natDegree_map_eq_of_injective hf] at e
  unfold nonrealCount
  simp only [h]
  exact e

theorem natural_nonreal_bound (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a ≤ c) :
    nonrealCount ((N (skew2Row a b c)).map (Int.castRingHom ℝ)) ≤ 2*((a-1)/2) := by
  let P := (N (skew2Row a b c)).map (Int.castRingHom ℝ)
  have hd : P.natDegree = a+b := by
    unfold P
    rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)), (natural_strict a b c).1]
    simp [ha.ne', min_eq_left (show a+b ≤ b+c by omega)]
  have hp : P ≠ 0 := by intro e; rw [e,natDegree_zero] at hd; omega
  obtain ⟨S,hs,hr⟩ := natural_jacobi_bound a b c ha hb hc
  have hsub : S ⊆ P.roots.toFinset :=
    fun x hx ↦ Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hr x hx).2)
  have hle := (Finset.card_le_card hsub).trans P.roots.toFinset_card_le
  have eq := root_partition P
  change nonrealCount P ≤ _
  omega

theorem nonreal_of_count (a b c l : ℕ) (ha : 0 < a) (hc : a ≤ c)
    (h : realCount a b c l) :
    nonrealCount ((N (skew2Row a b c)).map (Int.castRingHom ℝ)) = a+b-l := by
  have e := root_partition ((N (skew2Row a b c)).map (Int.castRingHom ℝ))
  rw [h.1, natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)),
    (natural_strict a b c).1] at e
  simp only [ha.ne', false_and, ite_false, min_eq_left (show a+b ≤ b+c by omega)] at e
  omega

#print axioms natural_nonreal_bound

/-! ## Headline Bounds -/

theorem natural_rotate (a b c : ℕ) : N (skew2Row a b c) = N (skew2Row c b a) := by
  ext k
  rw [formula, formula, add_comm c b, add_comm b a]
  simp only [count, add_comm (b+c) (a+b), mul_comm]

/-- Root bound without a choice of orientation. -/
theorem natural_negative_roots (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ S : Finset ℝ, min a c + b - 2*((min a c-1)/2) ≤ S.card ∧
      ∀ x ∈ S, x < 0 ∧ ((N (skew2Row a b c)).map (Int.castRingHom ℝ)).IsRoot x := by
  rcases le_total a c with h | h
  · rw [min_eq_left h]
    exact natural_jacobi_bound a b c ha hb h
  · rw [min_eq_right h, natural_rotate]
    exact natural_jacobi_bound c b a hc hb h

theorem natural_nonreal_roots (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    nonrealCount ((N (skew2Row a b c)).map (Int.castRingHom ℝ)) ≤ 2*((min a c-1)/2) := by
  rcases le_total a c with h | h
  · rw [min_eq_left h]
    exact natural_nonreal_bound a b c ha hb h
  · rw [min_eq_right h, natural_rotate]
    exact natural_nonreal_bound c b a hc hb h

/-- At small overhang every failure costs exactly two degrees. -/
theorem natural_one_pair (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : min a c ≤ 4) (hn : ¬ RealRooted (N (skew2Row a b c))) :
    nonrealCount ((N (skew2Row a b c)).map (Int.castRingHom ℝ)) = 2 := by
  let P := (N (skew2Row a b c)).map (Int.castRingHom ℝ)
  have he := root_partition P
  have bound : nonrealCount P ≤ 2*((min a c-1)/2) := natural_nonreal_roots a b c ha hb hc
  change nonrealCount P = 2
  by_contra h
  obtain ⟨q, hq, hdeg, _⟩ := P.exists_prod_multiset_X_sub_C_mul
  apply hn
  change P.Splits
  rw [← hq]
  refine Splits.mul (Splits.multisetProd ?_) (Splits.of_natDegree_le_one (by omega))
  intro f hf
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hf
  exact Splits.X_sub_C x

theorem natural_small_overhang (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : min a c ≤ 2) : realCount a b c (min a c+b) := by
  let P := (N (skew2Row a b c)).map (Int.castRingHom ℝ)
  have hd : P.natDegree = min a c + b := by
    unfold P
    rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)), (natural_strict a b c).1]
    split <;> omega
  have hp : P ≠ 0 := by intro e; rw [e,natDegree_zero] at hd; omega
  obtain ⟨S,hs,hr⟩ := natural_negative_roots a b c ha hb hc
  have hsub : S ⊆ P.roots.toFinset :=
    fun x hx ↦ Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hr x hx).2)
  have hle := P.roots.toFinset_card_le
  have hu := card_roots' P
  have he := Finset.eq_of_subset_of_card_le hsub (by omega)
  change P.roots.card = _ ∧ P.roots.toFinset.card = _ ∧ ∀ x ∈ P.roots, x < 0
  have hl := Finset.card_le_card hsub
  exact ⟨by omega, by omega, fun x hx ↦ (hr x (he.symm ▸ Multiset.mem_toFinset.mpr hx)).1⟩

#print axioms natural_negative_roots
#print axioms natural_nonreal_roots
#print axioms natural_one_pair
#print axioms natural_small_overhang

/-! ## FullReal -/

theorem full_real (a b c : ℕ) (ha : 0 < a) (hc : a ≤ c)
    (h : realCount a b c (a+b)) : RealRooted (N (skew2Row a b c)) := by
  change ((N (skew2Row a b c)).map (Int.castRingHom ℝ)).Splits
  rw [splits_iff_card_roots, h.1, natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)),
    (natural_strict a b c).1]
  simp [ha.ne', min_eq_left (show a+b ≤ b+c by omega)]

theorem swap_real (a b c : ℕ) :
    RealRooted (N (skew2Row a b c)) ↔ RealRooted (N (skew2Row c b a)) := by
  rw [natural_rotate]

end

end Open100.Natural012
