import Open100.Open012

/-!
# OPEN-012 Extensions: Strict ULC, Ribbon Dichotomy, and 3-Row Families

Companion module to `Open100.Open012` (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only):
1. **Strict ultra-log-concavity (`thm:ulc`)**: for all `a c : ℕ`, `b ∈ ({1, 2} : Set ℕ)`,
   both `descentPoly (skew2Row a b c)` and any `P` with `descentPoly (skew2Row a b c) = X * P`.
2. **Small-`p` 2-row ribbon real-rootedness (`thm:ribbon-dichotomy` part a)**:
   `1 ≤ p ≤ 5` and all `q ≥ p`.
3. **Ribbon failure thresholds for `p = 6..10` (`thm:ribbon-dichotomy` part c)**:
   `q ≥ 36, 20, 15, 12, 11`.
4. **3-row algebraic core (`prop:3row-formula`, `thm:3row`)**: `W3Formula`, `n = 21`
   counterexample `(17,17,11)/(16,8)`, and tails `p=7, b=3, q ≥ 42` and `p=6, b=3, q ≥ 47`.
-/

namespace Open100.Open012Ext

open scoped BigOperators
open Polynomial Finset Open100.Open012

/-! ## 1. Strict ultra-log-concavity for `b ∈ {1, 2}` two-row skew shapes -/

/-- Strict ultra-log-concavity of `p : Polynomial ℤ` viewed as a polynomial of degree `d`. -/
def StrictULC (p : Polynomial ℤ) (d : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ d - 1 →
    (p.coeff k) ^ 2 * (k : ℤ) * ((d - k : ℕ) : ℤ) >
    p.coeff (k - 1) * p.coeff (k + 1) * ((k + 1 : ℕ) : ℤ) * ((d - k + 1 : ℕ) : ℤ)
/-- Reduced quotient `P` with `descentPoly (skew2Row a b c) = X * P`. -/
noncomputable def skew2RowQuot (a b c : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (b + c),
    C ((((Nat.choose (b + c) (j + 1) * Nat.choose (a + b) (j + 1) : ℕ) : ℤ) -
      ((Nat.choose (b - 1) (j + 1) * Nat.choose (a + b + c + 1) (j + 1) : ℕ) : ℤ))) * X ^ j
lemma descentPoly_skew2Row_eq_X_mul_quot (a b c : ℕ) (hb : 1 ≤ b) :
    descentPoly (skew2Row a b c) = X * skew2RowQuot a b c := by
  rw [descentPoly_skew2Row_eq a b c hb, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, mul_one, sub_self, map_zero, zero_mul, add_zero]
  unfold skew2RowQuot; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
lemma coeff_skew2RowQuot (a b c j : ℕ) (hb : 1 ≤ b) :
    (skew2RowQuot a b c).coeff j = (descentPoly (skew2Row a b c)).coeff (j + 1) := by
  rw [descentPoly_skew2Row_eq_X_mul_quot a b c hb, Polynomial.coeff_X_mul]
private lemma choose_sq_mul_eq (r k : ℕ) (hk1 : 1 ≤ k) (hkr : k ≤ r - 1) :
    (Nat.choose r k : ℤ) ^ 2 * (k : ℤ) * ((r - k : ℕ) : ℤ) =
    (Nat.choose r (k - 1) : ℤ) * (Nat.choose r (k + 1) : ℤ) *
      ((k + 1 : ℕ) : ℤ) * ((r - k + 1 : ℕ) : ℤ) := by
  have h1 : Nat.choose r k * k = Nat.choose r (k - 1) * (r - k + 1) := by
    simpa [show k - 1 + 1 = k by omega, show r - (k - 1) = r - k + 1 by omega]
      using Nat.choose_succ_right_eq r (k - 1)
  have h2 : Nat.choose r (k + 1) * (k + 1) = Nat.choose r k * (r - k) :=
    Nat.choose_succ_right_eq r k
  have hnat : Nat.choose r k * Nat.choose r k * k * (r - k) =
      Nat.choose r (k - 1) * Nat.choose r (k + 1) * (k + 1) * (r - k + 1) :=
    calc Nat.choose r k * Nat.choose r k * k * (r - k)
        = (Nat.choose r k * k) * (Nat.choose r k * (r - k)) := by ring
      _ = (Nat.choose r (k - 1) * (r - k + 1)) * (Nat.choose r (k + 1) * (k + 1)) := by rw [h1, h2]
      _ = Nat.choose r (k - 1) * Nat.choose r (k + 1) * (k + 1) * (r - k + 1) := by ring
  have hz : ((Nat.choose r k * Nat.choose r k * k * (r - k) : ℕ) : ℤ) =
      ((Nat.choose r (k - 1) * Nat.choose r (k + 1) * (k + 1) * (r - k + 1) : ℕ) : ℤ) :=
    congrArg Nat.cast hnat
  push_cast at hz; rw [sq]; exact hz
private lemma choose_sq_gt (q k : ℕ) (hk1 : 1 ≤ k) (hkq : k ≤ q - 1) :
    (Nat.choose q k : ℤ) ^ 2 > (Nat.choose q (k - 1) : ℤ) * (Nat.choose q (k + 1) : ℤ) := by
  have hq := choose_sq_mul_eq q k hk1 hkq
  have hpos : (0 : ℤ) < (Nat.choose q (k - 1) : ℤ) * (Nat.choose q (k + 1) : ℤ) :=
    mul_pos (by exact_mod_cast Nat.choose_pos (by omega)) (by exact_mod_cast Nat.choose_pos (by omega))
  have hlt : (k : ℤ) * ((q - k : ℕ) : ℤ) < ((k + 1 : ℕ) : ℤ) * ((q - k + 1 : ℕ) : ℤ) := by
    have : (0 : ℤ) ≤ ((q - k : ℕ) : ℤ) := by omega
    push_cast; nlinarith
  have hqk : (0 : ℤ) < (k : ℤ) * ((q - k : ℕ) : ℤ) := mul_pos (by omega) (by omega)
  nlinarith
private lemma choose_sq_mul_strict (p q k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (hpq : p ≤ q) :
    ((Nat.choose p k * Nat.choose q k : ℕ) : ℤ) ^ 2 * (k : ℤ) * ((p - k : ℕ) : ℤ) >
    ((Nat.choose p (k - 1) * Nat.choose q (k - 1) : ℕ) : ℤ) *
      ((Nat.choose p (k + 1) * Nat.choose q (k + 1) : ℕ) : ℤ) *
      ((k + 1 : ℕ) : ℤ) * ((p - k + 1 : ℕ) : ℤ) := by
  have hp_eq := choose_sq_mul_eq p k hk1 hkp
  have hq_ineq := choose_sq_gt q k hk1 (by omega)
  have hfac : (0 : ℤ) < (Nat.choose p (k - 1) : ℤ) * (Nat.choose p (k + 1) : ℤ) *
      ((k + 1 : ℕ) : ℤ) * ((p - k + 1 : ℕ) : ℤ) := by
    have := Nat.choose_pos (show k - 1 ≤ p by omega)
    have := Nat.choose_pos (show k + 1 ≤ p by omega)
    positivity
  calc ((Nat.choose p k * Nat.choose q k : ℕ) : ℤ) ^ 2 * (k : ℤ) * ((p - k : ℕ) : ℤ)
      = ((Nat.choose p k : ℤ) ^ 2 * (k : ℤ) * ((p - k : ℕ) : ℤ)) * (Nat.choose q k : ℤ) ^ 2 := by
        push_cast; ring
    _ = ((Nat.choose p (k - 1) : ℤ) * (Nat.choose p (k + 1) : ℤ) *
          ((k + 1 : ℕ) : ℤ) * ((p - k + 1 : ℕ) : ℤ)) * (Nat.choose q k : ℤ) ^ 2 := by rw [hp_eq]
    _ > ((Nat.choose p (k - 1) : ℤ) * (Nat.choose p (k + 1) : ℤ) *
          ((k + 1 : ℕ) : ℤ) * ((p - k + 1 : ℕ) : ℤ)) *
        ((Nat.choose q (k - 1) : ℤ) * (Nat.choose q (k + 1) : ℤ)) :=
        mul_lt_mul_of_pos_left hq_ineq hfac
    _ = _ := by push_cast; ring
private lemma choose_sq_mul_quot_strict (p q j : ℕ) (hj1 : 1 ≤ j) (hjp : j ≤ p - 2) (hpq : p ≤ q) :
    ((Nat.choose p (j + 1) * Nat.choose q (j + 1) : ℕ) : ℤ) ^ 2 * (j : ℤ) * ((p - 1 - j : ℕ) : ℤ) >
    ((Nat.choose p j * Nat.choose q j : ℕ) : ℤ) *
      ((Nat.choose p (j + 2) * Nat.choose q (j + 2) : ℕ) : ℤ) *
      ((j + 1 : ℕ) : ℤ) * ((p - 1 - j + 1 : ℕ) : ℤ) := by
  have hpeq : (Nat.choose p (j + 1) : ℤ) ^ 2 * ((j + 1 : ℕ) : ℤ) * ((p - (j + 1) : ℕ) : ℤ) =
      (Nat.choose p j : ℤ) * (Nat.choose p (j + 2) : ℤ) *
        ((j + 2 : ℕ) : ℤ) * ((p - (j + 1) + 1 : ℕ) : ℤ) :=
    choose_sq_mul_eq p (j + 1) (by omega) (by omega)
  have hqeq : (Nat.choose q (j + 1) : ℤ) ^ 2 * ((j + 1 : ℕ) : ℤ) * ((q - (j + 1) : ℕ) : ℤ) =
      (Nat.choose q j : ℤ) * (Nat.choose q (j + 2) : ℤ) *
        ((j + 2 : ℕ) : ℤ) * ((q - (j + 1) + 1 : ℕ) : ℤ) :=
    choose_sq_mul_eq q (j + 1) (by omega) (by omega)
  have hpos_m : (0 : ℤ) < ((j + 1 : ℕ) : ℤ) ^ 2 * ((q - (j + 1) : ℕ) : ℤ) := by
    apply mul_pos (by positivity) (by omega)
  have hR_pos : (0 : ℤ) < (Nat.choose p j : ℤ) * (Nat.choose p (j + 2) : ℤ) *
      (Nat.choose q j : ℤ) * (Nat.choose q (j + 2) : ℤ) * ((p - (j + 1) + 1 : ℕ) : ℤ) := by
    have := Nat.choose_pos (show j ≤ p by omega)
    have := Nat.choose_pos (show j + 2 ≤ p by omega)
    have := Nat.choose_pos (show j ≤ q by omega)
    have := Nat.choose_pos (show j + 2 ≤ q by omega)
    positivity
  have hsub : p - 1 - j = p - (j + 1) := by omega
  rw [hsub]
  have hLHS :
      ((Nat.choose p (j + 1) * Nat.choose q (j + 1) : ℕ) : ℤ) ^ 2 * (j : ℤ) * ((p - (j + 1) : ℕ) : ℤ) *
        (((j + 1 : ℕ) : ℤ) ^ 2 * ((q - (j + 1) : ℕ) : ℤ)) =
      ((Nat.choose p j : ℤ) * (Nat.choose p (j + 2) : ℤ) *
        (Nat.choose q j : ℤ) * (Nat.choose q (j + 2) : ℤ) * ((p - (j + 1) + 1 : ℕ) : ℤ)) *
        ((j : ℤ) * ((j + 2 : ℕ) : ℤ) ^ 2 * ((q - (j + 1) + 1 : ℕ) : ℤ)) := by
    calc _ = ((Nat.choose p (j + 1) : ℤ) ^ 2 * ((j + 1 : ℕ) : ℤ) * ((p - (j + 1) : ℕ) : ℤ)) *
             ((Nat.choose q (j + 1) : ℤ) ^ 2 * ((j + 1 : ℕ) : ℤ) * ((q - (j + 1) : ℕ) : ℤ)) *
             (j : ℤ) := by push_cast; ring
      _ = _ := by rw [hpeq, hqeq]; ring
  have hRHS :
      ((Nat.choose p j * Nat.choose q j : ℕ) : ℤ) *
        ((Nat.choose p (j + 2) * Nat.choose q (j + 2) : ℕ) : ℤ) *
        ((j + 1 : ℕ) : ℤ) * ((p - (j + 1) + 1 : ℕ) : ℤ) *
        (((j + 1 : ℕ) : ℤ) ^ 2 * ((q - (j + 1) : ℕ) : ℤ)) =
      ((Nat.choose p j : ℤ) * (Nat.choose p (j + 2) : ℤ) *
        (Nat.choose q j : ℤ) * (Nat.choose q (j + 2) : ℤ) * ((p - (j + 1) + 1 : ℕ) : ℤ)) *
        (((j + 1 : ℕ) : ℤ) ^ 3 * ((q - (j + 1) : ℕ) : ℤ)) := by push_cast; ring
  have hkey : (j : ℤ) * ((j + 2 : ℕ) : ℤ) ^ 2 * ((q - (j + 1) + 1 : ℕ) : ℤ) >
      ((j + 1 : ℕ) : ℤ) ^ 3 * ((q - (j + 1) : ℕ) : ℤ) := by
    have hjz : (1 : ℤ) ≤ (j : ℤ) := by omega
    have hqz : (1 : ℤ) ≤ ((q - (j + 1) : ℕ) : ℤ) := by omega
    have hj_ineq : (j : ℤ) * ((j : ℤ) + 2) ^ 2 > ((j : ℤ) + 1) ^ 3 := by nlinarith
    push_cast; nlinarith
  have hmul_gt := mul_lt_mul_of_pos_left hkey hR_pos
  rw [← hLHS, ← hRHS] at hmul_gt
  nlinarith
private lemma coeff_skew2Row_b12_eq (a b c k : ℕ) (hb : b ∈ ({1, 2} : Set ℕ)) :
    (descentPoly (skew2Row a b c)).coeff k =
      if k = 0 then 0
      else if b = 2 ∧ k = 1 then ((a + 1 : ℕ) : ℤ) * ((c + 1 : ℕ) : ℤ)
      else ((Nat.choose (b + c) k * Nat.choose (a + b) k : ℕ) : ℤ) := by
  have hb1 : 1 ≤ b := by rcases hb with rfl | rfl <;> omega
  rw [coeff_descentPoly_skew2Row a b c k hb1]
  rcases hb with rfl | rfl
  · cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (show 0 < k + 1 by omega)]
  · cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp [Nat.choose_one_right]; ring
      | succ k => simp [Nat.choose_eq_zero_of_lt (show 1 < k + 2 by omega)]
private lemma coeff_skew2Row_b12_pos_le (a b c k : ℕ) (hb : b ∈ ({1, 2} : Set ℕ))
    (hk1 : 1 ≤ k) (hkp : k ≤ min (a + b) (b + c)) :
    0 < (descentPoly (skew2Row a b c)).coeff k := by
  rw [coeff_skew2Row_b12_eq a b c k hb]
  split_ifs with h0 h1
  · omega
  · positivity
  · exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
private lemma coeff_skew2Row_b12_le_choose (a b c k : ℕ) (hb : b ∈ ({1, 2} : Set ℕ))
    (hk1 : 1 ≤ k) :
    (descentPoly (skew2Row a b c)).coeff k ≤
      ((Nat.choose (b + c) k * Nat.choose (a + b) k : ℕ) : ℤ) := by
  rw [coeff_skew2Row_b12_eq a b c k hb]
  split_ifs with h0 h1
  · omega
  · rcases h1 with ⟨rfl, rfl⟩; simp only [Nat.choose_one_right]; push_cast; nlinarith
  · exact le_rfl
private lemma coeff_skew2Row_b12_eq_choose_of_ge2 (a b c k : ℕ) (hb : b ∈ ({1, 2} : Set ℕ))
    (hk2 : 2 ≤ k) :
    (descentPoly (skew2Row a b c)).coeff k =
      ((Nat.choose (b + c) k * Nat.choose (a + b) k : ℕ) : ℤ) := by
  rw [coeff_skew2Row_b12_eq a b c k hb]; split_ifs <;> [omega; omega; rfl]
private lemma descentPoly_skew2Row_symm (a b c : ℕ) (hb : 1 ≤ b) :
    descentPoly (skew2Row a b c) = descentPoly (skew2Row c b a) := by
  ext k; rw [coeff_descentPoly_skew2Row a b c k hb, coeff_descentPoly_skew2Row c b a k hb]
  congr 1
  · simp [add_comm, mul_comm]
  · simp [show a + b + c = c + b + a by omega]
private lemma strictULC_b12_ordered {a b c : ℕ} (hb : b ∈ ({1, 2} : Set ℕ))
    (hle : a + b ≤ b + c) :
    StrictULC (descentPoly (skew2Row a b c)) (a + b) := by
  intro k hk1 hkd
  set p := a + b; set q := b + c
  by_cases hk_eq : k = 1
  · subst hk_eq
    have hw0 : (descentPoly (skew2Row a b c)).coeff 0 = 0 := by
      rw [coeff_skew2Row_b12_eq a b c 0 hb]; simp
    have hw1 : 0 < (descentPoly (skew2Row a b c)).coeff 1 :=
      coeff_skew2Row_b12_pos_le a b c 1 hb (by omega) (by omega)
    simp only [Nat.sub_self, hw0, zero_mul, gt_iff_lt]
    have : 0 < (p - 1 : ℕ) := by omega
    positivity
  · have hwk := coeff_skew2Row_b12_eq_choose_of_ge2 a b c k hb (by omega)
    have hwk_p1 := coeff_skew2Row_b12_eq_choose_of_ge2 a b c (k + 1) hb (by omega)
    have hwk_m1 := coeff_skew2Row_b12_le_choose a b c (k - 1) hb (by omega)
    have hstr := choose_sq_mul_strict p q k hk1 hkd hle
    rw [mul_comm (Nat.choose q (k - 1)) (Nat.choose p (k - 1))] at hwk_m1
    rw [show (descentPoly (skew2Row a b c)).coeff k = ((Nat.choose p k * Nat.choose q k : ℕ) : ℤ) by
          rw [hwk, mul_comm],
        show (descentPoly (skew2Row a b c)).coeff (k + 1) = ((Nat.choose p (k + 1) * Nat.choose q (k + 1) : ℕ) : ℤ) by
          rw [hwk_p1, mul_comm]]
    have hfac_pos : (0 : ℤ) ≤ ((Nat.choose p (k + 1) * Nat.choose q (k + 1) : ℕ) : ℤ) *
        ((k + 1 : ℕ) : ℤ) * ((p - k + 1 : ℕ) : ℤ) := by positivity
    nlinarith
private lemma strictULC_quot_b12_ordered {a b c : ℕ} (hb : b ∈ ({1, 2} : Set ℕ))
    (hle : a + b ≤ b + c) :
    StrictULC (skew2RowQuot a b c) (a + b - 1) := by
  have hb1 : 1 ≤ b := by rcases hb with rfl | rfl <;> omega
  intro j hj1 hjd
  set p := a + b; set q := b + c
  rw [coeff_skew2RowQuot a b c j hb1, coeff_skew2RowQuot a b c (j - 1) hb1,
    coeff_skew2RowQuot a b c (j + 1) hb1, show j - 1 + 1 = j by omega]
  have hwj1 := coeff_skew2Row_b12_eq_choose_of_ge2 a b c (j + 1) hb (by omega)
  have hwj2 := coeff_skew2Row_b12_eq_choose_of_ge2 a b c (j + 2) hb (by omega)
  have hwj_le := coeff_skew2Row_b12_le_choose a b c j hb (by omega)
  have hstr := choose_sq_mul_quot_strict p q j hj1 (by omega) hle
  rw [mul_comm (Nat.choose q j) (Nat.choose p j)] at hwj_le
  rw [show (descentPoly (skew2Row a b c)).coeff (j + 1) = ((Nat.choose p (j + 1) * Nat.choose q (j + 1) : ℕ) : ℤ) by
        rw [hwj1, mul_comm],
      show (descentPoly (skew2Row a b c)).coeff (j + 2) = ((Nat.choose p (j + 2) * Nat.choose q (j + 2) : ℕ) : ℤ) by
        rw [hwj2, mul_comm]]
  have hfac_pos : (0 : ℤ) ≤ ((Nat.choose p (j + 2) * Nat.choose q (j + 2) : ℕ) : ℤ) *
      ((j + 1 : ℕ) : ℤ) * ((p - 1 - j + 1 : ℕ) : ℤ) := by positivity
  nlinarith
/-- **Theorem (`thm:ulc`, part 1)**: `descentPoly (skew2Row a b c)` is strictly ULC for `b ∈ {1, 2}`. -/
theorem strictULC_descentPoly_skew2Row_b12 (a b c : ℕ) (hb : b ∈ ({1, 2} : Set ℕ)) :
    StrictULC (descentPoly (skew2Row a b c)) (min (a + b) (b + c)) := by
  have hb1 : 1 ≤ b := by rcases hb with rfl | rfl <;> omega
  rcases le_total (a + b) (b + c) with hle | hge
  · rw [min_eq_left hle]; exact strictULC_b12_ordered hb hle
  · rw [min_eq_right hge, descentPoly_skew2Row_symm a b c hb1, add_comm b c]
    exact strictULC_b12_ordered hb (by omega)
/-- **Theorem (`thm:ulc`, part 2)**: any `P` with `descentPoly (skew2Row a b c) = X * P`
is strictly ULC for `b ∈ {1, 2}`. -/
theorem strictULC_skew2RowQuot_b12 (a b c : ℕ) (hb : b ∈ ({1, 2} : Set ℕ))
    (P : Polynomial ℤ) (hP : descentPoly (skew2Row a b c) = X * P) :
    StrictULC P (min (a + b) (b + c) - 1) := by
  have hb1 : 1 ≤ b := by rcases hb with rfl | rfl <;> omega
  have heq : P = skew2RowQuot a b c :=
    mul_left_cancel₀ Polynomial.X_ne_zero (hP.symm.trans (descentPoly_skew2Row_eq_X_mul_quot a b c hb1))
  subst heq
  rcases le_total (a + b) (b + c) with hle | hge
  · rw [min_eq_left hle]; exact strictULC_quot_b12_ordered hb hle
  · rw [min_eq_right hge]
    have hqsym : skew2RowQuot a b c = skew2RowQuot c b a :=
      mul_left_cancel₀ Polynomial.X_ne_zero (by
        rw [← descentPoly_skew2Row_eq_X_mul_quot a b c hb1,
          ← descentPoly_skew2Row_eq_X_mul_quot c b a hb1,
          descentPoly_skew2Row_symm a b c hb1])
    rw [hqsym, add_comm b c]; exact strictULC_quot_b12_ordered hb (by omega)
/-! ## 2. Small-`p` 2-row ribbon real-rootedness (`thm:ribbon-dichotomy` part a) -/

/-- The reduced factor `P_{p,q}(t) = ∑_{k=1}^p C(p, k) C(q, k) t^{k-1}`. -/
noncomputable def P_ribbon_pq (p q : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range p, C ((Nat.choose p (k + 1) * Nat.choose q (k + 1) : ℕ) : ℤ) * X ^ k
theorem descentPoly_ribbon_pq (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    descentPoly (skew2Row (p - 1) 1 (q - 1)) = X * P_ribbon_pq p q := by
  rw [descentPoly_skew2Row_eq_X_mul_quot (p - 1) 1 (q - 1) le_rfl]
  congr 1; ext j
  rw [coeff_skew2RowQuot (p - 1) 1 (q - 1) j le_rfl,
    coeff_skew2Row_b12_eq (p - 1) 1 (q - 1) (j + 1) (Or.inl rfl)]
  simp only [Nat.succ_ne_zero, ↓reduceIte, show 1 + (q - 1) = q by omega, show (p - 1) + 1 = p by omega]
  unfold P_ribbon_pq
  change _ = (Polynomial.lcoeff ℤ j) (∑ k ∈ Finset.range p, _)
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hj : j < p
  · simp [hj, mul_comm]
  · rw [Finset.sum_eq_zero fun k hk => by rw [Finset.mem_range] at hk; simp [show j ≠ k by omega]]
    simp [Nat.choose_eq_zero_of_lt (show p < j + 1 by omega)]
private lemma realRooted_X_mul {P : Polynomial ℤ} (h : (P.map (Int.castRingHom ℝ)).Splits) :
    RealRooted (X * P) := by
  unfold RealRooted; rw [Polynomial.map_mul, Polynomial.map_X]; exact Splits.mul Splits.X h
private lemma splits_of_card_roots_eq_natDegree {p : Polynomial ℝ} (hp : p ≠ 0)
    (S : Finset ℝ) (hroots : ∀ x ∈ S, p.IsRoot x) (hcard : S.card = p.natDegree) :
    p.Splits := by
  rw [Polynomial.splits_iff_card_roots]
  have hsub : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    exact fun x hx => (Polynomial.mem_roots hp).mpr (hroots x hx)
  exact le_antisymm (Polynomial.card_roots' p) (by rw [← hcard]; exact Multiset.card_le_card hsub)
private lemma exists_isRoot_Ioo {p : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hsign : (p.eval a < 0 ∧ 0 < p.eval b) ∨ (0 < p.eval a ∧ p.eval b < 0)) :
    ∃ r ∈ Set.Ioo a b, p.IsRoot r := by
  have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc a b) := p.continuous.continuousOn
  obtain ⟨r, ⟨hra, hrb⟩, hr⟩ : ∃ r ∈ Set.Icc a b, p.eval r = 0 := by
    rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc hab.le hcont ⟨ha.le, hb.le⟩
    · exact intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
  refine ⟨r, ⟨?_, ?_⟩, hr⟩
  · rcases lt_or_eq_of_le hra with h | rfl
    · exact h
    · rcases hsign with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith
  · rcases lt_or_eq_of_le hrb with h | rfl
    · exact h
    · rcases hsign with ⟨_, hb⟩ | ⟨_, hb⟩ <;> linarith
private lemma splits_of_3_sign_changes {p : Polynomial ℝ} (hdeg : p.natDegree = 3)
    {x3 x2 x1 x0 : ℝ} (h32 : x3 < x2) (h21 : x2 < x1) (h10 : x1 < x0)
    (e3 : p.eval x3 < 0) (e2 : 0 < p.eval x2) (e1 : p.eval x1 < 0) (e0 : 0 < p.eval x0) :
    p.Splits := by
  have hp0 : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hdeg; omega
  obtain ⟨r1, hr1, hz1⟩ := exists_isRoot_Ioo h32 (Or.inl ⟨e3, e2⟩)
  obtain ⟨r2, hr2, hz2⟩ := exists_isRoot_Ioo h21 (Or.inr ⟨e2, e1⟩)
  obtain ⟨r3, hr3, hz3⟩ := exists_isRoot_Ioo h10 (Or.inl ⟨e1, e0⟩)
  refine splits_of_card_roots_eq_natDegree hp0 {r1, r2, r3} ?_ (by
    simp [show r1 ≠ r2 by linarith [hr1.2, hr2.1], show r1 ≠ r3 by linarith [hr1.2, hr3.1],
      show r2 ≠ r3 by linarith [hr2.2, hr3.1], hdeg])
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption
private lemma splits_of_4_sign_changes {p : Polynomial ℝ} (hdeg : p.natDegree = 4)
    {x4 x3 x2 x1 x0 : ℝ} (h43 : x4 < x3) (h32 : x3 < x2) (h21 : x2 < x1) (h10 : x1 < x0)
    (e4 : 0 < p.eval x4) (e3 : p.eval x3 < 0) (e2 : 0 < p.eval x2)
    (e1 : p.eval x1 < 0) (e0 : 0 < p.eval x0) :
    p.Splits := by
  have hp0 : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hdeg; omega
  obtain ⟨r1, hr1, hz1⟩ := exists_isRoot_Ioo h43 (Or.inr ⟨e4, e3⟩)
  obtain ⟨r2, hr2, hz2⟩ := exists_isRoot_Ioo h32 (Or.inl ⟨e3, e2⟩)
  obtain ⟨r3, hr3, hz3⟩ := exists_isRoot_Ioo h21 (Or.inr ⟨e2, e1⟩)
  obtain ⟨r4, hr4, hz4⟩ := exists_isRoot_Ioo h10 (Or.inl ⟨e1, e0⟩)
  refine splits_of_card_roots_eq_natDegree hp0 {r1, r2, r3, r4} ?_ (by
    simp [show r1 ≠ r2 by linarith [hr1.2, hr2.1], show r1 ≠ r3 by linarith [hr1.2, hr3.1],
      show r1 ≠ r4 by linarith [hr1.2, hr4.1], show r2 ≠ r3 by linarith [hr2.2, hr3.1],
      show r2 ≠ r4 by linarith [hr2.2, hr4.1], show r3 ≠ r4 by linarith [hr3.2, hr4.1], hdeg])
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption
private lemma descFactorial_cast_int (n k : ℕ) :
    (n.descFactorial k : ℤ) = ∏ i ∈ Finset.range k, ((n : ℤ) - (i : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
    by_cases hk : k ≤ n
    · rw [Nat.cast_sub hk, mul_comm]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul,
        Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : n < k)) (by simp), zero_mul]
private lemma choose_factorial_eq_prod_int (n k : ℕ) :
    ((Nat.choose n k * k.factorial : ℕ) : ℤ) = ∏ i ∈ Finset.range k, ((n : ℤ) - (i : ℤ)) := by
  have hnat : Nat.choose n k * k.factorial = n.descFactorial k := by
    rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  rw [hnat]; exact descFactorial_cast_int n k
private lemma choose_cast_real (q k : ℕ) :
    (Nat.choose q k : ℝ) = (∏ i ∈ Finset.range k, ((q : ℝ) - (i : ℝ))) / (k.factorial : ℝ) := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (choose_factorial_eq_prod_int q k)
  push_cast at h
  rw [eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero k : (k.factorial : ℝ) ≠ 0)]; exact h
private lemma natDegree_sum_eq_of_lead {d : ℕ} (c : ℕ → ℝ) (hc : c d ≠ 0) :
    (∑ k ∈ Finset.range (d + 1), C (c k) * X ^ k : Polynomial ℝ).natDegree = d := by
  apply le_antisymm
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, fun k hk => ?_⟩
    rw [Finset.mem_range] at hk
    exact (Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_C]; omega)
  · apply Polynomial.le_natDegree_of_ne_zero
    change (Polynomial.lcoeff ℝ d) (∑ k ∈ Finset.range (d + 1), C (c k) * X ^ k) ≠ 0
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single d (fun k _ hk => by simp [hk.symm])
      (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h)]
    simpa using hc
theorem realRooted_ribbon_1 (q : ℕ) (hq : 1 ≤ q) :
    RealRooted (descentPoly (skew2Row 0 1 (q - 1))) := by
  rw [descentPoly_ribbon_pq 1 q le_rfl hq]; apply realRooted_X_mul
  rw [show (P_ribbon_pq 1 q).map (Int.castRingHom ℝ) = C (q : ℝ) by simp [P_ribbon_pq]]
  exact Splits.C _
theorem realRooted_ribbon_2 (q : ℕ) (hq : 2 ≤ q) :
    RealRooted (descentPoly (skew2Row 1 1 (q - 1))) := by
  rw [descentPoly_ribbon_pq 2 q (by omega) (by omega)]; apply realRooted_X_mul
  apply Polynomial.Splits.of_natDegree_le_one
  rw [show (P_ribbon_pq 2 q).map (Int.castRingHom ℝ) =
      C ((2 * q : ℕ) : ℝ) + C ((Nat.choose q 2 : ℕ) : ℝ) * X by
    simp only [P_ribbon_pq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.choose_one_right, Nat.choose_self, pow_zero, pow_one, mul_one, one_mul,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Int.coe_castRingHom, Int.cast_natCast]]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le
    (by rw [Polynomial.natDegree_C]; omega)
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp [Polynomial.natDegree_X])))
theorem realRooted_ribbon_3 (q : ℕ) (hq : 3 ≤ q) :
    RealRooted (descentPoly (skew2Row 2 1 (q - 1))) := by
  rw [descentPoly_ribbon_pq 3 q (by omega) (by omega)]; apply realRooted_X_mul
  set a : ℝ := (Nat.choose q 3 : ℝ); set b : ℝ := 3 * (Nat.choose q 2 : ℝ); set c : ℝ := 3 * (q : ℝ)
  have hpeq : (P_ribbon_pq 3 q).map (Int.castRingHom ℝ) = C c + C b * X + C a * X ^ 2 := by
    simp only [P_ribbon_pq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.choose_one_right, Nat.choose_self, pow_zero, pow_one, mul_one, one_mul,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Int.coe_castRingHom, Int.cast_natCast]
    dsimp [a, b, c]; push_cast; simp
  have ha : 0 < a := by dsimp [a]; exact_mod_cast Nat.choose_pos hq
  have hΔ : 0 < b ^ 2 - 4 * a * c := by
    have hb_eq : b = 3 * (q : ℝ) * ((q : ℝ) - 1) / 2 := by
      dsimp [b]; rw [choose_cast_real q 2]; simp [Finset.prod_range_succ, Nat.factorial]; ring
    have ha_eq : a = (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) / 6 := by
      dsimp [a]; rw [choose_cast_real q 3]; simp [Finset.prod_range_succ, Nat.factorial]
    rw [hb_eq, ha_eq]; dsimp [c]
    have hshift : (3 * (q : ℝ) * ((q : ℝ) - 1) / 2) ^ 2 -
        4 * ((q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) / 6) * (3 * (q : ℝ)) =
      (q : ℝ) ^ 2 * ((q : ℝ) - 1) * ((q : ℝ) + 7) / 4 := by ring
    rw [hshift]; have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith [sq_nonneg (q : ℝ)]
  set r1 : ℝ := (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
  set r2 : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
  have hfac : C c + C b * X + C a * X ^ 2 = C a * (X - C r1) * (X - C r2) := by
    have hsum : r1 + r2 = -b / a := by dsimp [r1, r2]; field_simp [ha.ne']; ring
    have hprod : r1 * r2 = c / a := by
      dsimp [r1, r2]
      have hsq : Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hΔ.le
      field_simp [ha.ne']; nlinarith
    have hc_eq : c = a * (r1 * r2) := by rw [hprod]; field_simp [ha.ne']
    have hb_eq : b = -a * (r1 + r2) := by rw [hsum]; field_simp [ha.ne']
    rw [hc_eq, hb_eq]; simp only [map_mul, map_neg, map_add]; ring
  rw [hpeq, hfac]; exact ((Splits.C a).mul (Splits.X_sub_C r1)).mul (Splits.X_sub_C r2)
theorem realRooted_ribbon_4 (q : ℕ) (hq : 4 ≤ q) :
    RealRooted (descentPoly (skew2Row 3 1 (q - 1))) := by
  rw [descentPoly_ribbon_pq 4 q (by omega) (by omega)]; apply realRooted_X_mul
  set qr : ℝ := (q : ℝ); set s : ℝ := qr - 4
  have hqr4 : (4 : ℝ) ≤ qr := by dsimp [qr]; exact_mod_cast hq
  have hq_pos : 0 < qr := by linarith
  have hq3_pos : 0 < qr - 3 := by linarith
  have hs : 0 ≤ s := by linarith
  have hqr_eq : qr = s + 4 := by dsimp [s]; ring
  set p := (P_ribbon_pq 4 q).map (Int.castRingHom ℝ)
  have hpeval : ∀ t : ℝ, p.eval t =
      4 * qr + 3 * qr * (qr - 1) * t +
      2 * qr * (qr - 1) * (qr - 2) / 3 * t ^ 2 +
      qr * (qr - 1) * (qr - 2) * (qr - 3) / 24 * t ^ 3 := by
    intro t
    have hc2 := choose_cast_real q 2; have hc3 := choose_cast_real q 3; have hc4 := choose_cast_real q 4
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.factorial,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.cast_mul, sub_zero] at hc2 hc3 hc4
    have : p = ∑ k ∈ Finset.range 4, C ((Nat.choose 4 (k + 1) * Nat.choose q (k + 1) : ℕ) : ℝ) * X ^ k := by
      dsimp [p, P_ribbon_pq]; rw [Polynomial.map_sum]; exact Finset.sum_congr rfl fun k _ => by simp
    rw [this]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      eval_add, eval_mul, eval_pow, eval_C, eval_X, Nat.cast_mul, Nat.choose_one_right,
      Nat.choose_self, pow_zero, pow_one, mul_one]
    have h42 : (Nat.choose 4 (1 + 1) : ℝ) = 6 := by exact_mod_cast (by decide : Nat.choose 4 2 = 6)
    have h43 : (Nat.choose 4 (2 + 1) : ℝ) = 4 := by exact_mod_cast (by decide : Nat.choose 4 3 = 4)
    rw [h42, h43, hc2, hc3, hc4]; dsimp [qr]; norm_num; ring
  have hdeg : p.natDegree = 3 := by
    have hc4 : (Nat.choose q 4 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hq).ne'
    rw [show p = ∑ k ∈ Finset.range 4, C ((Nat.choose 4 (k + 1) * Nat.choose q (k + 1) : ℕ) : ℝ) * X ^ k by
      dsimp [p, P_ribbon_pq]; rw [Polynomial.map_sum]; exact Finset.sum_congr rfl fun k _ => by simp]
    exact natDegree_sum_eq_of_lead _ (by simpa [Nat.choose_self] using hc4)
  have e0 : 0 < p.eval 0 := by rw [hpeval 0]; ring_nf; linarith
  have e1 : p.eval (-3 / qr) < 0 := by
    have hid : 4 * qr + 3 * qr * (qr - 1) * (-3 / qr) +
        2 * qr * (qr - 1) * (qr - 2) / 3 * (-3 / qr) ^ 2 +
        qr * (qr - 1) * (qr - 2) * (qr - 3) / 24 * (-3 / qr) ^ 3 =
      -(310 + 195 * s + 30 * s ^ 2 + s ^ 3) / (8 * qr ^ 2) := by
      field_simp [hq_pos.ne']; rw [hqr_eq]; ring
    rw [hpeval (-3 / qr), hid]; exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg s]) (by positivity)
  have e2 : 0 < p.eval (-9 / qr) := by
    have hid : 4 * qr + 3 * qr * (qr - 1) * (-9 / qr) +
        2 * qr * (qr - 1) * (qr - 2) / 3 * (-9 / qr) ^ 2 +
        qr * (qr - 1) * (qr - 2) * (qr - 3) / 24 * (-9 / qr) ^ 3 =
      (590 + 1455 * s + 438 * s ^ 2 + 5 * s ^ 3) / (8 * qr ^ 2) := by
      field_simp [hq_pos.ne']; rw [hqr_eq]; ring
    rw [hpeval (-9 / qr), hid]; exact div_pos (by nlinarith [sq_nonneg s]) (by positivity)
  have e3 : p.eval (-15 / (qr - 3)) < 0 := by
    have hid : 4 * qr + 3 * qr * (qr - 1) * (-15 / (qr - 3)) +
        2 * qr * (qr - 1) * (qr - 2) / 3 * (-15 / (qr - 3)) ^ 2 +
        qr * (qr - 1) * (qr - 2) * (qr - 3) / 24 * (-15 / (qr - 3)) ^ 3 =
      -qr * (598 + 1599 * s + 1254 * s ^ 2 + 253 * s ^ 3) / (8 * (qr - 3) ^ 3) := by
      field_simp [hq3_pos.ne']; rw [hqr_eq]; ring
    rw [hpeval (-15 / (qr - 3)), hid]; exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg s]) (by positivity)
  exact splits_of_3_sign_changes hdeg
    (by rw [div_lt_div_iff₀ hq3_pos hq_pos]; nlinarith)
    (by rw [div_lt_div_iff₀ hq_pos hq_pos]; linarith)
    (div_neg_of_neg_of_pos (by norm_num) hq_pos) e3 e2 e1 e0
theorem realRooted_ribbon_5 (q : ℕ) (hq : 5 ≤ q) :
    RealRooted (descentPoly (skew2Row 4 1 (q - 1))) := by
  rw [descentPoly_ribbon_pq 5 q (by omega) (by omega)]; apply realRooted_X_mul
  set qr : ℝ := (q : ℝ); set s : ℝ := qr - 5
  have hqr5 : (5 : ℝ) ≤ qr := by dsimp [qr]; exact_mod_cast hq
  have hq_pos : 0 < qr := by linarith
  have hq3_pos : 0 < qr - 3 := by linarith
  have hq4_pos : 0 < qr - 4 := by linarith
  have hs : 0 ≤ s := by linarith
  have hqr_eq : qr = s + 5 := by dsimp [s]; ring
  set p := (P_ribbon_pq 5 q).map (Int.castRingHom ℝ)
  have hpeval : ∀ t : ℝ, p.eval t =
      5 * qr + 5 * qr * (qr - 1) * t +
      5 * qr * (qr - 1) * (qr - 2) / 3 * t ^ 2 +
      5 * qr * (qr - 1) * (qr - 2) * (qr - 3) / 24 * t ^ 3 +
      qr * (qr - 1) * (qr - 2) * (qr - 3) * (qr - 4) / 120 * t ^ 4 := by
    intro t
    have hc2 := choose_cast_real q 2; have hc3 := choose_cast_real q 3
    have hc4 := choose_cast_real q 4; have hc5 := choose_cast_real q 5
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.factorial,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.cast_mul, sub_zero] at hc2 hc3 hc4 hc5
    have : p = ∑ k ∈ Finset.range 5, C ((Nat.choose 5 (k + 1) * Nat.choose q (k + 1) : ℕ) : ℝ) * X ^ k := by
      dsimp [p, P_ribbon_pq]; rw [Polynomial.map_sum]; exact Finset.sum_congr rfl fun k _ => by simp
    rw [this]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      eval_add, eval_mul, eval_pow, eval_C, eval_X, Nat.cast_mul, Nat.choose_one_right,
      Nat.choose_self, pow_zero, pow_one, mul_one]
    have h52 : (Nat.choose 5 (1 + 1) : ℝ) = 10 := by exact_mod_cast (by decide : Nat.choose 5 2 = 10)
    have h53 : (Nat.choose 5 (2 + 1) : ℝ) = 10 := by exact_mod_cast (by decide : Nat.choose 5 3 = 10)
    have h54 : (Nat.choose 5 (3 + 1) : ℝ) = 5 := by exact_mod_cast (by decide : Nat.choose 5 4 = 5)
    rw [h52, h53, h54, hc2, hc3, hc4, hc5]; dsimp [qr]; norm_num; ring
  have hdeg : p.natDegree = 4 := by
    have hc5 : (Nat.choose q 5 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hq).ne'
    rw [show p = ∑ k ∈ Finset.range 5, C ((Nat.choose 5 (k + 1) * Nat.choose q (k + 1) : ℕ) : ℝ) * X ^ k by
      dsimp [p, P_ribbon_pq]; rw [Polynomial.map_sum]; exact Finset.sum_congr rfl fun k _ => by simp]
    exact natDegree_sum_eq_of_lead _ (by simpa [Nat.choose_self] using hc5)
  have e0 : 0 < p.eval 0 := by rw [hpeval 0]; ring_nf; linarith
  have e1 : p.eval (-5 / (2 * qr)) < 0 := by
    have hid : 5 * qr + 5 * qr * (qr - 1) * (-5 / (2 * qr)) +
        5 * qr * (qr - 1) * (qr - 2) / 3 * (-5 / (2 * qr)) ^ 2 +
        5 * qr * (qr - 1) * (qr - 2) * (qr - 3) / 24 * (-5 / (2 * qr)) ^ 3 +
        qr * (qr - 1) * (qr - 2) * (qr - 3) * (qr - 4) / 120 * (-5 / (2 * qr)) ^ 4 =
      -(147000 + 86250 * s + 16375 * s ^ 2 + 1050 * s ^ 3 + 5 * s ^ 4) / (384 * qr ^ 3) := by
      field_simp [hq_pos.ne']; rw [hqr_eq]; ring
    rw [hpeval (-5 / (2 * qr)), hid]
    exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]) (by positivity)
  have e2 : 0 < p.eval (-5 / qr) := by
    have hid : 5 * qr + 5 * qr * (qr - 1) * (-5 / qr) +
        5 * qr * (qr - 1) * (qr - 2) / 3 * (-5 / qr) ^ 2 +
        5 * qr * (qr - 1) * (qr - 2) * (qr - 3) / 24 * (-5 / qr) ^ 3 +
        qr * (qr - 1) * (qr - 2) * (qr - 3) * (qr - 4) / 120 * (-5 / qr) ^ 4 =
      (750 + 2500 * s + 1000 * s ^ 2 + 125 * s ^ 3 + 5 * s ^ 4) / (6 * qr ^ 3) := by
      field_simp [hq_pos.ne']; rw [hqr_eq]; ring
    rw [hpeval (-5 / qr), hid]
    exact div_pos (by nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]) (by positivity)
  have e3 : p.eval (-8 / (qr - 3)) < 0 := by
    have hid : 5 * qr + 5 * qr * (qr - 1) * (-8 / (qr - 3)) +
        5 * qr * (qr - 1) * (qr - 2) / 3 * (-8 / (qr - 3)) ^ 2 +
        5 * qr * (qr - 1) * (qr - 2) * (qr - 3) / 24 * (-8 / (qr - 3)) ^ 3 +
        qr * (qr - 1) * (qr - 2) * (qr - 3) * (qr - 4) / 120 * (-8 / (qr - 3)) ^ 4 =
      -qr * (5712 + 5600 * s + 1880 * s ^ 2 + 280 * s ^ 3 + 13 * s ^ 4) / (15 * (qr - 3) ^ 4) := by
      field_simp [hq3_pos.ne']; rw [hqr_eq]; ring
    rw [hpeval (-8 / (qr - 3)), hid]
    exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]) (by positivity)
  have e4 : 0 < p.eval (-25 / (qr - 4)) := by
    have hid : 5 * qr + 5 * qr * (qr - 1) * (-25 / (qr - 4)) +
        5 * qr * (qr - 1) * (qr - 2) / 3 * (-25 / (qr - 4)) ^ 2 +
        5 * qr * (qr - 1) * (qr - 2) * (qr - 3) / 24 * (-25 / (qr - 4)) ^ 3 +
        qr * (qr - 1) * (qr - 2) * (qr - 3) * (qr - 4) / 120 * (-25 / (qr - 4)) ^ 4 =
      qr * (36015 + 92060 * s + 78840 * s ^ 2 + 25560 * s ^ 3 + 2765 * s ^ 4) / (3 * (qr - 4) ^ 4) := by
      field_simp [hq4_pos.ne']; rw [hqr_eq]; ring
    rw [hpeval (-25 / (qr - 4)), hid]
    exact div_pos (by nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]) (by positivity)
  exact splits_of_4_sign_changes hdeg
    (by rw [div_lt_div_iff₀ hq4_pos hq3_pos]; nlinarith)
    (by rw [div_lt_div_iff₀ hq3_pos hq_pos]; nlinarith)
    (by rw [div_lt_div_iff₀ hq_pos (by positivity : (0 : ℝ) < 2 * qr)]; nlinarith)
    (div_neg_of_neg_of_pos (by norm_num) (by positivity)) e4 e3 e2 e1 e0
/-- **Theorem (`thm:ribbon-dichotomy` part a)**: every 2-row ribbon with `1 ≤ p ≤ 5` and `q ≥ p`
is real-rooted. -/
theorem realRooted_ribbon_le_5 (p q : ℕ) (hp1 : 1 ≤ p) (hp5 : p ≤ 5) (hq : p ≤ q) :
    RealRooted (descentPoly (skew2Row (p - 1) 1 (q - 1))) := by
  interval_cases p
  · exact realRooted_ribbon_1 q hq
  · exact realRooted_ribbon_2 q hq
  · exact realRooted_ribbon_3 q hq
  · exact realRooted_ribbon_4 q hq
  · exact realRooted_ribbon_5 q hq
/-! ## 3. Verified `List ℤ` shifted-Turán and rational-Turán helpers -/
private lemma eval_sum_C_mul_X_pow (n : ℕ) (c : ℕ → ℤ) (t : ℝ) :
    ((∑ k ∈ Finset.range n, C (c k) * X ^ k : Polynomial ℤ).map (Int.castRingHom ℝ)).eval t =
      ∑ k ∈ Finset.range n, (c k : ℝ) * t ^ k := by
  rw [Polynomial.map_sum]
  change (Polynomial.evalRingHom t) (∑ k ∈ Finset.range n, (C (c k) * X ^ k).map (Int.castRingHom ℝ)) = _
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by simp
private lemma eval_deriv_sum_C_mul_X_pow (n : ℕ) (c : ℕ → ℤ) (t : ℝ) :
    ((∑ k ∈ Finset.range n, C (c k) * X ^ k : Polynomial ℤ).map (Int.castRingHom ℝ)).derivative.eval t =
      ∑ k ∈ Finset.range n, (c k : ℝ) * ((k : ℝ) * t ^ (k - 1)) := by
  rw [Polynomial.map_sum, derivative_sum]
  change (Polynomial.evalRingHom t)
    (∑ k ∈ Finset.range n, ((C (c k) * X ^ k).map (Int.castRingHom ℝ)).derivative) = _
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by simp [derivative_mul, derivative_pow]
private lemma eval_deriv2_sum_C_mul_X_pow (n : ℕ) (c : ℕ → ℤ) (t : ℝ) :
    ((∑ k ∈ Finset.range n, C (c k) * X ^ k : Polynomial ℤ).map (Int.castRingHom ℝ)).derivative.derivative.eval t =
      ∑ k ∈ Finset.range n, (c k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * t ^ (k - 2)) := by
  rw [Polynomial.map_sum, derivative_sum, derivative_sum]
  change (Polynomial.evalRingHom t)
    (∑ k ∈ Finset.range n, ((C (c k) * X ^ k).map (Int.castRingHom ℝ)).derivative.derivative) = _
  rw [map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  match k with | 0 => simp | 1 => simp | k + 2 => simp [derivative_mul, derivative_pow, mul_assoc]
def listEvalZ (x : ℤ) : List ℤ → ℤ
  | [] => 0 | c :: cs => c + x * listEvalZ x cs
def listScaleZ (a : ℤ) : List ℤ → List ℤ
  | [] => [] | c :: cs => (a * c) :: listScaleZ a cs
def listAddZ : List ℤ → List ℤ → List ℤ
  | [], q => q | p, [] => p | a :: p, b :: q => (a + b) :: listAddZ p q
def listSubZ (p q : List ℤ) : List ℤ := listAddZ p (listScaleZ (-1) q)
def listMulZ : List ℤ → List ℤ → List ℤ
  | [], _ => [] | a :: p, q => listAddZ (listScaleZ a q) (0 :: listMulZ p q)
def listPowZ (p : List ℤ) : ℕ → List ℤ
  | 0 => [1] | n + 1 => listMulZ p (listPowZ p n)
def listFallZ (a : ℤ) : ℕ → List ℤ
  | 0 => [1] | k + 1 => listMulZ [a - (k : ℤ), 1] (listFallZ a k)
def listAllNeg : List ℤ → Bool
  | [] => true | c :: cs => decide (c < 0) && listAllNeg cs
private lemma listEvalZ_scale (a x : ℤ) (p : List ℤ) :
    listEvalZ x (listScaleZ a p) = a * listEvalZ x p := by
  induction p with | nil => simp [listScaleZ, listEvalZ] | cons c cs ih => simp [listScaleZ, listEvalZ, ih]; ring
private lemma listEvalZ_add (x : ℤ) (p q : List ℤ) :
    listEvalZ x (listAddZ p q) = listEvalZ x p + listEvalZ x q := by
  induction p generalizing q with
  | nil => simp [listAddZ, listEvalZ]
  | cons a p ih => cases q with | nil => simp [listAddZ, listEvalZ] | cons b q => simp [listAddZ, listEvalZ, ih]; ring
private lemma listEvalZ_sub (x : ℤ) (p q : List ℤ) :
    listEvalZ x (listSubZ p q) = listEvalZ x p - listEvalZ x q := by
  simp [listSubZ, listEvalZ_add, listEvalZ_scale]; ring
private lemma listEvalZ_mul (x : ℤ) (p q : List ℤ) :
    listEvalZ x (listMulZ p q) = listEvalZ x p * listEvalZ x q := by
  induction p with | nil => simp [listMulZ, listEvalZ] | cons a p ih => simp [listMulZ, listEvalZ_add, listEvalZ_scale, listEvalZ, ih]; ring
private lemma listEvalZ_pow (x : ℤ) (p : List ℤ) (n : ℕ) :
    listEvalZ x (listPowZ p n) = (listEvalZ x p) ^ n := by
  induction n with | zero => simp [listPowZ, listEvalZ] | succ n ih => simp [listPowZ, listEvalZ_mul, ih, pow_succ']
private lemma listEvalZ_fall (a x : ℤ) (k : ℕ) :
    listEvalZ x (listFallZ a k) = ∏ i ∈ Finset.range k, (a + x - (i : ℤ)) := by
  induction k with
  | zero => simp [listFallZ, listEvalZ]
  | succ k ih => rw [listFallZ, listEvalZ_mul, ih, Finset.prod_range_succ]; simp [listEvalZ]; ring
private lemma listEvalZ_neg_of_allNeg (s : ℤ) (hs : 0 ≤ s) (p : List ℤ)
    (hne : p ≠ []) (hall : listAllNeg p = true) : listEvalZ s p < 0 := by
  induction p with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    simp only [listAllNeg, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [listEvalZ]
    cases cs with
    | nil => simp [listEvalZ]; exact hall.1
    | cons c' cs' => have := ih (List.cons_ne_nil _ _) hall.2; nlinarith
def shiftedV0 (d : ℕ) (cs : ℕ → List ℤ) (u m q1 : ℤ) : ℕ → List ℤ
  | 0 => []
  | j + 1 => listAddZ (shiftedV0 d cs u m q1 j)
      (listScaleZ ((-u) ^ j * m ^ (d - j)) (listMulZ (cs j) (listPowZ [q1, 1] (d - j))))
def shiftedV1 (d : ℕ) (cs : ℕ → List ℤ) (u m q1 : ℤ) : ℕ → List ℤ
  | 0 => []
  | j + 1 => if j = 0 then shiftedV1 d cs u m q1 j
      else listAddZ (shiftedV1 d cs u m q1 j)
        (listScaleZ ((j : ℤ) * (-u) ^ (j - 1) * m ^ (d - j + 1))
          (listMulZ (cs j) (listPowZ [q1, 1] (d - j + 1))))
def shiftedV2 (d : ℕ) (cs : ℕ → List ℤ) (u m q1 : ℤ) : ℕ → List ℤ
  | 0 => []
  | j + 1 => if j < 2 then shiftedV2 d cs u m q1 j
      else listAddZ (shiftedV2 d cs u m q1 j)
        (listScaleZ ((j : ℤ) * ((j - 1 : ℕ) : ℤ) * (-u) ^ (j - 2) * m ^ (d - j + 2))
          (listMulZ (cs j) (listPowZ [q1, 1] (d - j + 2))))
def shiftedTuranOfCoeffs (d : ℕ) (cs : ℕ → List ℤ) (u m q1 : ℤ) : List ℤ :=
  let v0 := shiftedV0 d cs u m q1 (d + 1)
  let v1 := shiftedV1 d cs u m q1 (d + 1)
  let v2 := shiftedV2 d cs u m q1 (d + 1)
  listSubZ (listMulZ v1 v1) (listMulZ v0 v2)
private lemma eval_shiftedV0 (d : ℕ) (cs : ℕ → List ℤ) (u m q1 s : ℤ) (n : ℕ) :
    listEvalZ s (shiftedV0 d cs u m q1 n) =
      ∑ j ∈ Finset.range n, (-u) ^ j * m ^ (d - j) * listEvalZ s (cs j) * (q1 + s) ^ (d - j) := by
  induction n with
  | zero => simp [shiftedV0, listEvalZ]
  | succ j ih =>
    rw [shiftedV0, listEvalZ_add, ih, Finset.sum_range_succ, listEvalZ_scale, listEvalZ_mul, listEvalZ_pow]
    simp [listEvalZ]; ring
private lemma eval_shiftedV1 (d : ℕ) (cs : ℕ → List ℤ) (u m q1 s : ℤ) (n : ℕ) :
    listEvalZ s (shiftedV1 d cs u m q1 n) =
      ∑ j ∈ Finset.range n, (j : ℤ) * (-u) ^ (j - 1) * m ^ (d - j + 1) * listEvalZ s (cs j) * (q1 + s) ^ (d - j + 1) := by
  induction n with
  | zero => simp [shiftedV1, listEvalZ]
  | succ j ih =>
    rw [shiftedV1, Finset.sum_range_succ]
    cases j with
    | zero => simpa using ih
    | succ j => simp [listEvalZ_add, ih, listEvalZ_scale, listEvalZ_mul, listEvalZ_pow, listEvalZ]; ring
private lemma eval_shiftedV2 (d : ℕ) (cs : ℕ → List ℤ) (u m q1 s : ℤ) (n : ℕ) :
    listEvalZ s (shiftedV2 d cs u m q1 n) =
      ∑ j ∈ Finset.range n, (j : ℤ) * ((j - 1 : ℕ) : ℤ) * (-u) ^ (j - 2) * m ^ (d - j + 2) *
        listEvalZ s (cs j) * (q1 + s) ^ (d - j + 2) := by
  induction n with
  | zero => simp [shiftedV2, listEvalZ]
  | succ j ih =>
    rw [shiftedV2, Finset.sum_range_succ]
    match j with
    | 0 => simpa using ih
    | 1 => simpa using ih
    | j + 2 =>
      simp only [show ¬(j + 2 < 2) by omega, ↓reduceIte, listEvalZ_add, ih,
        listEvalZ_scale, listEvalZ_mul, listEvalZ_pow, listEvalZ, mul_zero, add_zero, mul_one]; ring
private lemma turan_neg_of_shiftedTuran {d : ℕ} {c : ℕ → ℤ} {K : ℤ} (hK : 0 < K)
    {cs : ℕ → List ℤ} {u m q1 s : ℕ} (hm : 0 < m) (hq1 : 1 ≤ q1)
    (hcs : ∀ j ≤ d, listEvalZ (s : ℤ) (cs j) = K * c j)
    (hne : shiftedTuranOfCoeffs d cs (u : ℤ) (m : ℤ) (q1 : ℤ) ≠ [])
    (hall : listAllNeg (shiftedTuranOfCoeffs d cs (u : ℤ) (m : ℤ) (q1 : ℤ)) = true) :
    let P : Polynomial ℤ := ∑ j ∈ Finset.range (d + 1), C (c j) * X ^ j
    turan (P.map (Int.castRingHom ℝ)) (-(u : ℝ) / ((m : ℝ) * ((q1 + s : ℕ) : ℝ))) < 0 := by
  intro P
  set q : ℕ := q1 + s; set t : ℝ := -(u : ℝ) / ((m : ℝ) * (q : ℝ)); set mq : ℝ := (m : ℝ) * (q : ℝ)
  have hmq_pos : 0 < mq := mul_pos (by exact_mod_cast hm) (by exact_mod_cast (by omega : 0 < q))
  have hD_neg : (listEvalZ (s : ℤ) (shiftedTuranOfCoeffs d cs (u : ℤ) (m : ℤ) (q1 : ℤ)) : ℝ) < 0 := by
    exact_mod_cast listEvalZ_neg_of_allNeg (s : ℤ) (by omega) _ hne hall
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_cast : (q1 : ℝ) + (s : ℝ) = (q : ℝ) := by dsimp [q]; push_cast; ring
  have hv0 : (listEvalZ (s : ℤ) (shiftedV0 d cs (u : ℤ) (m : ℤ) (q1 : ℤ) (d + 1)) : ℝ) =
      (K : ℝ) * mq ^ d * (P.map (Int.castRingHom ℝ)).eval t := by
    rw [eval_shiftedV0, Int.cast_sum, eval_sum_C_mul_X_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hmq_pow : mq ^ d = mq ^ j * mq ^ (d - j) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hcs j (by omega)]; push_cast; rw [hq_cast, hmq_pow]
    dsimp [t, mq]; rw [div_pow, mul_pow]; field_simp [hmq_pos.ne', hq_pos.ne']; ring
  have hv1 : (listEvalZ (s : ℤ) (shiftedV1 d cs (u : ℤ) (m : ℤ) (q1 : ℤ) (d + 1)) : ℝ) =
      (K : ℝ) * mq ^ d * (P.map (Int.castRingHom ℝ)).derivative.eval t := by
    rw [eval_shiftedV1, Int.cast_sum, eval_deriv_sum_C_mul_X_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    cases j with
    | zero => simp
    | succ j =>
      have hmq_pow : mq ^ d = mq ^ j * mq ^ (d - j) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hcs (j + 1) (by omega), show d - (j + 1) + 1 = d - j by omega, Nat.add_sub_cancel]
      push_cast; rw [hq_cast, hmq_pow]
      dsimp [t, mq]; rw [div_pow, mul_pow]; field_simp [hmq_pos.ne', hq_pos.ne']; ring
  have hv2 : (listEvalZ (s : ℤ) (shiftedV2 d cs (u : ℤ) (m : ℤ) (q1 : ℤ) (d + 1)) : ℝ) =
      (K : ℝ) * mq ^ d * (P.map (Int.castRingHom ℝ)).derivative.derivative.eval t := by
    rw [eval_shiftedV2, Int.cast_sum, eval_deriv2_sum_C_mul_X_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    match j with
    | 0 => simp | 1 => simp
    | j + 2 =>
      have hmq_pow : mq ^ d = mq ^ j * mq ^ (d - j) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hcs (j + 2) (by omega), show d - (j + 2) + 2 = d - j by omega,
        show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]
      push_cast; rw [hq_cast, hmq_pow]
      dsimp [t, mq]; rw [div_pow, mul_pow]; field_simp [hmq_pos.ne', hq_pos.ne']; ring
  unfold shiftedTuranOfCoeffs at hD_neg
  rw [listEvalZ_sub, listEvalZ_mul, listEvalZ_mul] at hD_neg
  push_cast at hD_neg
  rw [hv0, hv1, hv2] at hD_neg
  have hpos : 0 < ((K : ℝ) * mq ^ d) ^ 2 := by
    apply sq_pos_of_pos; exact mul_pos (by exact_mod_cast hK) (pow_pos hmq_pos d)
  have ht_eq : (K : ℝ) * mq ^ d * (P.map (Int.castRingHom ℝ)).derivative.eval t *
        ((K : ℝ) * mq ^ d * (P.map (Int.castRingHom ℝ)).derivative.eval t) -
      (K : ℝ) * mq ^ d * (P.map (Int.castRingHom ℝ)).eval t *
        ((K : ℝ) * mq ^ d * (P.map (Int.castRingHom ℝ)).derivative.derivative.eval t) =
      ((K : ℝ) * mq ^ d) ^ 2 * turan (P.map (Int.castRingHom ℝ)) t := by unfold turan; ring
  rw [ht_eq] at hD_neg; nlinarith
def turanV0 (d : ℕ) (c : ℕ → ℤ) (num den : ℤ) : ℕ → ℤ
  | 0 => 0 | k + 1 => turanV0 d c num den k + c k * num ^ k * den ^ (d - k)
def turanV1 (d : ℕ) (c : ℕ → ℤ) (num den : ℤ) : ℕ → ℤ
  | 0 => 0 | k + 1 => if k = 0 then turanV1 d c num den k
      else turanV1 d c num den k + (k : ℤ) * c k * num ^ (k - 1) * den ^ (d - k + 1)
def turanV2 (d : ℕ) (c : ℕ → ℤ) (num den : ℤ) : ℕ → ℤ
  | 0 => 0 | k + 1 => if k < 2 then turanV2 d c num den k
      else turanV2 d c num den k + (k : ℤ) * ((k - 1 : ℕ) : ℤ) * c k * num ^ (k - 2) * den ^ (d - k + 2)
def turanNegAt (d : ℕ) (c : ℕ → ℤ) (num den : ℤ) : Bool :=
  let v0 := turanV0 d c num den (d + 1)
  let v1 := turanV1 d c num den (d + 1)
  let v2 := turanV2 d c num den (d + 1)
  decide (v1 * v1 - v0 * v2 < 0)
private lemma turanNegAt_sound {d : ℕ} {c : ℕ → ℤ} {num den : ℤ} (hden : 0 < den)
    (h : turanNegAt d c num den = true) :
    let P : Polynomial ℤ := ∑ k ∈ Finset.range (d + 1), C (c k) * X ^ k
    turan (P.map (Int.castRingHom ℝ)) ((num : ℝ) / (den : ℝ)) < 0 := by
  intro P
  set t : ℝ := (num : ℝ) / (den : ℝ)
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  unfold turanNegAt at h; simp only [decide_eq_true_eq] at h
  have hv0 : (turanV0 d c num den (d + 1) : ℝ) = (den : ℝ) ^ d * (P.map (Int.castRingHom ℝ)).eval t := by
    rw [eval_sum_C_mul_X_pow, Finset.mul_sum]
    have hi : ∀ n ≤ d + 1, (turanV0 d c num den n : ℝ) =
        ∑ k ∈ Finset.range n, (den : ℝ) ^ d * ((c k : ℝ) * t ^ k) := by
      intro n hn; induction n with
      | zero => simp [turanV0]
      | succ k ih =>
        rw [turanV0, Int.cast_add, ih (by omega), Finset.sum_range_succ]; congr 1
        have hdpow : (den : ℝ) ^ d = (den : ℝ) ^ k * (den : ℝ) ^ (d - k) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        push_cast; rw [hdpow]; dsimp [t]; rw [div_pow]; field_simp [hdenR.ne']
    exact hi (d + 1) le_rfl
  have hv1 : (turanV1 d c num den (d + 1) : ℝ) = (den : ℝ) ^ d * (P.map (Int.castRingHom ℝ)).derivative.eval t := by
    rw [eval_deriv_sum_C_mul_X_pow, Finset.mul_sum]
    have hi : ∀ n ≤ d + 1, (turanV1 d c num den n : ℝ) =
        ∑ k ∈ Finset.range n, (den : ℝ) ^ d * ((c k : ℝ) * ((k : ℝ) * t ^ (k - 1))) := by
      intro n hn; induction n with
      | zero => simp [turanV1]
      | succ k ih =>
        rw [turanV1, Finset.sum_range_succ]
        cases k with
        | zero => simpa using ih (by omega)
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Int.cast_add, ih (by omega)]; congr 1
          have hdpow : (den : ℝ) ^ d = (den : ℝ) ^ k * (den : ℝ) ^ (d - k) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          rw [show d - (k + 1) + 1 = d - k by omega, Nat.add_sub_cancel]
          push_cast; rw [hdpow]; dsimp [t]; rw [div_pow]; field_simp [hdenR.ne']
    exact hi (d + 1) le_rfl
  have hv2 : (turanV2 d c num den (d + 1) : ℝ) =
      (den : ℝ) ^ d * (P.map (Int.castRingHom ℝ)).derivative.derivative.eval t := by
    rw [eval_deriv2_sum_C_mul_X_pow, Finset.mul_sum]
    have hi : ∀ n ≤ d + 1, (turanV2 d c num den n : ℝ) =
        ∑ k ∈ Finset.range n, (den : ℝ) ^ d * ((c k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * t ^ (k - 2))) := by
      intro n hn; induction n with
      | zero => simp [turanV2]
      | succ k ih =>
        rw [turanV2, Finset.sum_range_succ]
        match k with
        | 0 => simpa using ih (by omega) | 1 => simpa using ih (by omega)
        | k + 2 =>
          simp only [show ¬(k + 2 < 2) by omega, ↓reduceIte, Int.cast_add, ih (by omega)]; congr 1
          have hdpow : (den : ℝ) ^ d = (den : ℝ) ^ k * (den : ℝ) ^ (d - k) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          rw [show d - (k + 2) + 2 = d - k by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
          push_cast; rw [hdpow]; dsimp [t]; rw [div_pow]; field_simp [hdenR.ne']
    exact hi (d + 1) le_rfl
  have hnegR : (turanV1 d c num den (d + 1) : ℝ) ^ 2 -
      (turanV0 d c num den (d + 1) : ℝ) * (turanV2 d c num den (d + 1) : ℝ) < 0 := by
    have : ((turanV1 d c num den (d + 1) * turanV1 d c num den (d + 1) -
        turanV0 d c num den (d + 1) * turanV2 d c num den (d + 1) : ℤ) : ℝ) < 0 := by exact_mod_cast h
    push_cast at this; linarith
  rw [hv0, hv1, hv2] at hnegR
  have hfac : ((den : ℝ) ^ d * (P.map (Int.castRingHom ℝ)).derivative.eval t) ^ 2 -
      ((den : ℝ) ^ d * (P.map (Int.castRingHom ℝ)).eval t) *
        ((den : ℝ) ^ d * (P.map (Int.castRingHom ℝ)).derivative.derivative.eval t) =
      ((den : ℝ) ^ d) ^ 2 * turan (P.map (Int.castRingHom ℝ)) t := by unfold turan; ring
  rw [hfac] at hnegR; have : 0 < ((den : ℝ) ^ d) ^ 2 := by positivity
  nlinarith
/-! ## 4. Ribbon failure thresholds for `p = 6..10` (`thm:ribbon-dichotomy` part c) -/
def ribbonCoeffList (p q1 j : ℕ) : List ℤ :=
  listScaleZ ((Nat.choose p (j + 1) * (p.factorial / (j + 1).factorial) : ℕ) : ℤ)
    (listFallZ (q1 : ℤ) (j + 1))
private lemma ribbonCoeffList_eval (p q1 j s : ℕ) (hj : j + 1 ≤ p) :
    listEvalZ (s : ℤ) (ribbonCoeffList p q1 j) =
      (p.factorial : ℤ) * ((Nat.choose p (j + 1) * Nat.choose (q1 + s) (j + 1) : ℕ) : ℤ) := by
  unfold ribbonCoeffList; rw [listEvalZ_scale, listEvalZ_fall]
  have hprod : ∏ i ∈ Finset.range (j + 1), ((q1 : ℤ) + (s : ℤ) - (i : ℤ)) =
      ((Nat.choose (q1 + s) (j + 1) * (j + 1).factorial : ℕ) : ℤ) := by
    simpa [Nat.cast_add] using (choose_factorial_eq_prod_int (q1 + s) (j + 1)).symm
  have hfacZ : ((p.factorial / (j + 1).factorial : ℕ) : ℤ) * ((j + 1).factorial : ℤ) =
      (p.factorial : ℤ) := by exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hj)
  rw [hprod, ← hfacZ]; push_cast; ring
private lemma not_realRooted_ribbon_shifted (p u q1 : ℕ) (hp : 1 ≤ p) (hq1 : 1 ≤ q1)
    (hne : shiftedTuranOfCoeffs (p - 1) (ribbonCoeffList p q1) (u : ℤ) (p : ℤ) (q1 : ℤ) ≠ [])
    (hall : listAllNeg (shiftedTuranOfCoeffs (p - 1) (ribbonCoeffList p q1) (u : ℤ) (p : ℤ) (q1 : ℤ)) = true) :
    ∀ q : ℕ, q1 ≤ q → ¬ RealRooted (descentPoly (skew2Row (p - 1) 1 (q - 1))) := by
  intro q hq; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hq
  refine not_realRooted_of_X_mul_turan_neg (descentPoly_ribbon_pq p (q1 + s) hp (by omega))
    (-(u : ℝ) / ((p : ℝ) * ((q1 + s : ℕ) : ℝ))) ?_
  rw [show P_ribbon_pq p (q1 + s) = ∑ j ∈ Finset.range (p - 1 + 1),
      C ((Nat.choose p (j + 1) * Nat.choose (q1 + s) (j + 1) : ℕ) : ℤ) * X ^ j by
    unfold P_ribbon_pq; rw [show p - 1 + 1 = p by omega]]
  exact turan_neg_of_shiftedTuran (d := p - 1) (K := (p.factorial : ℤ))
    (by exact_mod_cast Nat.factorial_pos p) (by omega) hq1
    (fun j hj => ribbonCoeffList_eval p q1 j s (by omega)) hne hall
private lemma not_realRooted_ribbon_pt (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (num den : ℤ) (hden : 0 < den)
    (h : turanNegAt (p - 1) (fun k => ((Nat.choose p (k + 1) * Nat.choose q (k + 1) : ℕ) : ℤ)) num den = true) :
    ¬ RealRooted (descentPoly (skew2Row (p - 1) 1 (q - 1))) := by
  refine not_realRooted_of_X_mul_turan_neg (descentPoly_ribbon_pq p q hp hq) ((num : ℝ) / (den : ℝ)) ?_
  rw [show P_ribbon_pq p q = ∑ k ∈ Finset.range (p - 1 + 1),
      C ((Nat.choose p (k + 1) * Nat.choose q (k + 1) : ℕ) : ℤ) * X ^ k by
    unfold P_ribbon_pq; rw [show p - 1 + 1 = p by omega]]
  exact turanNegAt_sound hden h
theorem not_realRooted_ribbon_6 (q : ℕ) (hq : 36 ≤ q) :
    ¬ RealRooted (descentPoly (skew2Row 5 1 (q - 1))) :=
  not_realRooted_ribbon_shifted 6 13 36 (by omega) (by omega) (by decide) (by decide) q hq
theorem not_realRooted_ribbon_7 (q : ℕ) (hq : 20 ≤ q) :
    ¬ RealRooted (descentPoly (skew2Row 6 1 (q - 1))) := by
  by_cases h23 : 23 ≤ q
  · exact not_realRooted_ribbon_shifted 7 12 23 (by omega) (by omega) (by decide) (by decide) q h23
  · interval_cases q
    · exact not_realRooted_ribbon_pt 7 20 (by omega) (by omega) (-1) 11 (by omega) (by decide)
    · exact not_realRooted_ribbon_pt 7 21 (by omega) (by omega) (-1) 11 (by omega) (by decide)
    · exact not_realRooted_ribbon_pt 7 22 (by omega) (by omega) (-1) 11 (by omega) (by decide)
theorem not_realRooted_ribbon_8 (q : ℕ) (hq : 15 ≤ q) :
    ¬ RealRooted (descentPoly (skew2Row 7 1 (q - 1))) := by
  by_cases h17 : 17 ≤ q
  · exact not_realRooted_ribbon_shifted 8 12 17 (by omega) (by omega) (by decide) (by decide) q h17
  · interval_cases q
    · exact not_realRooted_ribbon_pt 8 15 (by omega) (by omega) (-1) 9 (by omega) (by decide)
    · exact not_realRooted_ribbon_pt 8 16 (by omega) (by omega) (-1) 9 (by omega) (by decide)
theorem not_realRooted_ribbon_9 (q : ℕ) (hq : 12 ≤ q) :
    ¬ RealRooted (descentPoly (skew2Row 8 1 (q - 1))) := by
  by_cases h14 : 14 ≤ q
  · exact not_realRooted_ribbon_shifted 9 12 14 (by omega) (by omega) (by decide) (by decide) q h14
  · interval_cases q
    · exact not_realRooted_ribbon_pt 9 12 (by omega) (by omega) (-1) 8 (by omega) (by decide)
    · exact not_realRooted_ribbon_pt 9 13 (by omega) (by omega) (-1) 9 (by omega) (by decide)
theorem not_realRooted_ribbon_10 (q : ℕ) (hq : 11 ≤ q) :
    ¬ RealRooted (descentPoly (skew2Row 9 1 (q - 1))) := by
  by_cases h12 : 12 ≤ q
  · exact not_realRooted_ribbon_shifted 10 12 12 (by omega) (by omega) (by decide) (by decide) q h12
  · have hq11 : q = 11 := by omega
    rw [hq11]
    exact not_realRooted_ribbon_pt 10 11 (by omega) (by omega) (-1) 8 (by omega) (by decide)
/-! ## 5. 3-row formula (`prop:3row-formula`), `n = 21` counterexample, and infinite families -/

/-- Exact 2-term 3-row descent polynomial from `prop:3row-formula` for
`(p + q - b, p + q - b, q) / (p + q - b - 1, q - b)`. -/
noncomputable def W3Formula (p q b : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.Icc 1 (p + 1),
    C ((((p * Nat.choose p (k - 1) * Nat.choose (q + 1) k : ℕ) : ℤ) -
      (((p + q - b + 1) * Nat.choose (p + q - b + 1) (k - 1) * Nat.choose b k : ℕ) : ℤ))) * X ^ k
/-- Reduced quotient `P` with `W3Formula p q b = X * P`. -/
noncomputable def W3FormulaQuot (p q b : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (p + 1),
    C ((((p * Nat.choose p j * Nat.choose (q + 1) (j + 1) : ℕ) : ℤ) -
      (((p + q - b + 1) * Nat.choose (p + q - b + 1) j * Nat.choose b (j + 1) : ℕ) : ℤ))) * X ^ j
lemma W3Formula_eq_X_mul_quot (p q b : ℕ) :
    W3Formula p q b = X * W3FormulaQuot p q b := by
  unfold W3Formula W3FormulaQuot; rw [Finset.mul_sum]
  refine Finset.sum_bij (fun k _ => k - 1)
    (fun k hk => by simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega))
    (fun k₁ hk₁ k₂ hk₂ h => by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
    (fun j hj => by rw [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun k hk => by
      simp only [Finset.mem_Icc] at hk
      have hk' : k - 1 + 1 = k := by omega
      rw [hk']
      calc C _ * X ^ k = C _ * X ^ (k - 1 + 1) := by rw [hk']
        _ = C _ * (X * X ^ (k - 1)) := by rw [pow_succ']
        _ = X * (C _ * X ^ (k - 1)) := by ring)
def w3CoeffList (p b q1 j : ℕ) : List ℤ :=
  let t1 := listScaleZ ((p * Nat.choose p j * ((p + 1).factorial / (j + 1).factorial) : ℕ) : ℤ)
    (listFallZ ((q1 + 1 : ℕ) : ℤ) (j + 1))
  let t2 := listScaleZ ((Nat.choose b (j + 1) * ((p + 1).factorial / j.factorial) : ℕ) : ℤ)
    (listMulZ [((p + q1 - b + 1 : ℕ) : ℤ), 1] (listFallZ ((p + q1 - b + 1 : ℕ) : ℤ) j))
  listSubZ t1 t2
private lemma w3CoeffList_eval (p b q1 j s : ℕ) (hb : b ≤ p) (hj : j ≤ p) :
    listEvalZ (s : ℤ) (w3CoeffList p b q1 j) =
      ((p + 1).factorial : ℤ) *
        ((((p * Nat.choose p j * Nat.choose (q1 + s + 1) (j + 1) : ℕ) : ℤ) -
          (((p + (q1 + s) - b + 1) * Nat.choose (p + (q1 + s) - b + 1) j *
            Nat.choose b (j + 1) : ℕ) : ℤ))) := by
  unfold w3CoeffList
  rw [listEvalZ_sub, listEvalZ_scale, listEvalZ_scale, listEvalZ_mul, listEvalZ_fall, listEvalZ_fall]
  have hp1 : ∏ i ∈ Finset.range (j + 1), (((q1 + 1 : ℕ) : ℤ) + (s : ℤ) - (i : ℤ)) =
      ((Nat.choose (q1 + s + 1) (j + 1) * (j + 1).factorial : ℕ) : ℤ) := by
    have hq_eq : ((q1 + 1 : ℕ) : ℤ) + (s : ℤ) = ((q1 + s + 1 : ℕ) : ℤ) := by omega
    rw [Finset.prod_congr rfl fun i _ => by rw [hq_eq]]
    exact (choose_factorial_eq_prod_int (q1 + s + 1) (j + 1)).symm
  have hp2 : listEvalZ (s : ℤ) [((p + q1 - b + 1 : ℕ) : ℤ), 1] *
        ∏ i ∈ Finset.range j, (((p + q1 - b + 1 : ℕ) : ℤ) + (s : ℤ) - (i : ℤ)) =
      (((p + (q1 + s) - b + 1) * Nat.choose (p + (q1 + s) - b + 1) j * j.factorial : ℕ) : ℤ) := by
    have hN : ((p + q1 - b + 1 : ℕ) : ℤ) + (s : ℤ) = ((p + (q1 + s) - b + 1 : ℕ) : ℤ) := by omega
    have hlin : listEvalZ (s : ℤ) [((p + q1 - b + 1 : ℕ) : ℤ), 1] =
        ((p + (q1 + s) - b + 1 : ℕ) : ℤ) := by simp [listEvalZ]; omega
    rw [hlin, Finset.prod_congr rfl fun i _ => by rw [hN],
      ← choose_factorial_eq_prod_int (p + (q1 + s) - b + 1) j]
    push_cast; ring
  have hfac1 : ((p + 1).factorial / (j + 1).factorial) * (j + 1).factorial = (p + 1).factorial :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
  have hfac2 : ((p + 1).factorial / j.factorial) * j.factorial = (p + 1).factorial :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
  rw [hp1, hp2]
  norm_cast
  have ht1 : p * Nat.choose p j * ((p + 1).factorial / (j + 1).factorial) *
        (Nat.choose (q1 + s + 1) (j + 1) * (j + 1).factorial) =
      (p + 1).factorial * (p * Nat.choose p j * Nat.choose (q1 + s + 1) (j + 1)) := by
    calc _ = p * Nat.choose p j * Nat.choose (q1 + s + 1) (j + 1) *
            (((p + 1).factorial / (j + 1).factorial) * (j + 1).factorial) := by ring
      _ = _ := by rw [hfac1]; ring
  have ht2 : Nat.choose b (j + 1) * ((p + 1).factorial / j.factorial) *
        ((p + (q1 + s) - b + 1) * Nat.choose (p + (q1 + s) - b + 1) j * j.factorial) =
      (p + 1).factorial * ((p + (q1 + s) - b + 1) * Nat.choose (p + (q1 + s) - b + 1) j *
        Nat.choose b (j + 1)) := by
    calc _ = (p + (q1 + s) - b + 1) * Nat.choose (p + (q1 + s) - b + 1) j *
            Nat.choose b (j + 1) * (((p + 1).factorial / j.factorial) * j.factorial) := by ring
      _ = _ := by rw [hfac2]; ring
  rw [ht1, ht2]
  simp only [Int.subNatNat_eq_coe, Nat.cast_mul]; ring
private lemma not_realRooted_W3_shifted (p b u m q1 : ℕ) (hb : b ≤ p) (hm : 0 < m) (hq1 : 1 ≤ q1)
    (hne : shiftedTuranOfCoeffs p (w3CoeffList p b q1) (u : ℤ) (m : ℤ) (q1 : ℤ) ≠ [])
    (hall : listAllNeg (shiftedTuranOfCoeffs p (w3CoeffList p b q1) (u : ℤ) (m : ℤ) (q1 : ℤ)) = true) :
    ∀ q : ℕ, q1 ≤ q → ¬ RealRooted (W3Formula p q b) := by
  intro q hq; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hq
  refine not_realRooted_of_X_mul_turan_neg (W3Formula_eq_X_mul_quot p (q1 + s) b)
    (-(u : ℝ) / ((m : ℝ) * ((q1 + s : ℕ) : ℝ))) ?_
  unfold W3FormulaQuot
  exact turan_neg_of_shiftedTuran (d := p) (K := ((p + 1).factorial : ℤ))
    (by exact_mod_cast Nat.factorial_pos (p + 1)) hm hq1
    (fun j hj => w3CoeffList_eval p b q1 j s hb hj) hne hall
/-- **Theorem (`thm:3row`, `p = 7, b = 3` tail)**: `¬ RealRooted (W3Formula 7 q 3)` for all `q ≥ 42`. -/
theorem not_realRooted_W3_7_3 (q : ℕ) (hq : 42 ≤ q) : ¬ RealRooted (W3Formula 7 q 3) :=
  not_realRooted_W3_shifted 7 3 15 2 42 (by omega) (by omega) (by omega) (by decide) (by decide) q hq
/-- **Theorem (`thm:3row`, `p = 6, b = 3` tail)**: `¬ RealRooted (W3Formula 6 q 3)` for all `q ≥ 47`. -/
theorem not_realRooted_W3_6_3 (q : ℕ) (hq : 47 ≤ q) : ¬ RealRooted (W3Formula 6 q 3) :=
  not_realRooted_W3_shifted 6 3 19 2 47 (by omega) (by omega) (by omega) (by decide) (by decide) q hq
/-- **Explicit `n = 21` 3-row counterexample** `(17, 17, 11) / (16, 8)` (`p = 9, q = 11, b = 3`). -/
theorem not_realRooted_W3_17_17_11 : ¬ RealRooted (W3Formula 9 11 3) := by
  refine not_realRooted_of_X_mul_turan_neg (W3Formula_eq_X_mul_quot 9 11 3) (-2 / 3 : ℝ) ?_
  unfold W3FormulaQuot
  exact turanNegAt_sound (d := 9) (num := -2) (den := 3) (by omega) (by decide)
end Open100.Open012Ext
