/-
Copyright (c) 2026. Released under the Apache License 2.0.
Written by an AI model (Claude Opus 5.5, claude-opus-5-5) and checked by the Lean kernel.

The descent polynomial of the skew shape (15,8)/(6) is not real-rooted.

  W(t) = 56 t + 1008 t^2 + 4704 t^3 + 8820 t^4 + 7056 t^5 + 2352 t^6 + 288 t^7 + 9 t^8
       = X * q,
  q    = 9 X^7 + 288 X^6 + 2352 X^5 + 7056 X^4 + 8820 X^3 + 4704 X^2 + 1008 X + 56.

What is formalized: q and W do not split over the reals (they are not real-rooted), and the
coefficients of W are C(9,k) C(8,k), minus 16 for k = 1. What is NOT formalized: that W is the
descent polynomial of standard Young tableaux of shape (15,8)/(6). That rests on the count in
the paper (see README.md) and on the scripts in its archive.

Method (Laguerre's inequality). If p = c * prod_{a in s} (X - a) with card s <= d and p(x0) /= 0,
then with S1 = sum 1/(x0 - a) and S2 = sum 1/(x0 - a)^2 we get p'(x0) = p(x0) S1 and
p''(x0) = p(x0) (S1^2 - S2), hence
  (d - 1) p'(x0)^2 - d p(x0) p''(x0) = p(x0)^2 (d S2 - S1^2) >= 0
by Cauchy-Schwarz. At x0 = -441/1000 the left side is negative for q (d = 7) and W (d = 8).
-/
import Mathlib

open Polynomial

namespace SkewDescent

/-- The product of the linear factors `X - a` over a multiset of real numbers. -/
noncomputable def P (s : Multiset ℝ) : ℝ[X] := (s.map (fun a => X - C a)).prod

/-- Cauchy-Schwarz for a multiset: `(sum f)^2 <= card * sum f^2`. -/
theorem ms_cauchy_schwarz (f : ℝ → ℝ) (s : Multiset ℝ) :
    (s.map f).sum ^ 2 ≤ (Multiset.card s : ℝ) * (s.map (fun a => f a ^ 2)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    push_cast
    set n : ℝ := (Multiset.card t : ℝ) with hn_def
    set A : ℝ := (t.map f).sum with hA
    set B : ℝ := (t.map (fun a => f a ^ 2)).sum with hB_def
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have hB : 0 ≤ B := Multiset.sum_nonneg (fun x hx => by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx
      exact sq_nonneg _)
    rcases eq_or_lt_of_le hn with h0 | hpos
    · rw [← h0] at ih ⊢
      have hA0 : A = 0 := by nlinarith [sq_nonneg A]
      rw [hA0]
      nlinarith [sq_nonneg (f a)]
    · have key : 0 ≤ n * (n * f a ^ 2 + B - 2 * f a * A) := by
        nlinarith [sq_nonneg (n * f a - A)]
      have key2 : 0 ≤ n * f a ^ 2 + B - 2 * f a * A := by
        by_contra hc
        linarith [mul_neg_of_pos_of_neg hpos (lt_of_not_ge hc), key]
      nlinarith [key2]

/-- First and second derivative of a product of linear factors, evaluated away from the roots. -/
theorem P_derivs (x0 : ℝ) (s : Multiset ℝ) (h : ∀ a ∈ s, a ≠ x0) :
    eval x0 (derivative (P s)) =
        eval x0 (P s) * (s.map (fun a => 1 / (x0 - a))).sum ∧
    eval x0 (derivative (derivative (P s))) =
        eval x0 (P s) * ((s.map (fun a => 1 / (x0 - a))).sum ^ 2 -
          (s.map (fun a => (1 / (x0 - a)) ^ 2)).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp [P]
  | cons a t ih =>
    have ha : a ≠ x0 := h a (Multiset.mem_cons_self a t)
    have ht : ∀ b ∈ t, b ≠ x0 := fun b hb => h b (Multiset.mem_cons_of_mem hb)
    obtain ⟨ih1, ih2⟩ := ih ht
    have hy : x0 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
    have hP : P (a ::ₘ t) = (X - C a) * P t := by simp [P]
    simp only [hP, derivative_mul, derivative_X_sub_C, derivative_add, one_mul, eval_add,
      eval_mul, eval_sub, eval_X, eval_C, Multiset.map_cons, Multiset.sum_cons]
    rw [ih1, ih2]
    constructor
    · field_simp
    · field_simp
      ring

/-- Laguerre's inequality for a polynomial `c * prod (X - a)` with at most `d` factors. -/
theorem laguerre (d : ℕ) (c x0 : ℝ) (s : Multiset ℝ) (hs : Multiset.card s ≤ d)
    (hne : eval x0 (C c * P s) ≠ 0) :
    0 ≤ ((d : ℝ) - 1) * (eval x0 (derivative (C c * P s))) ^ 2 -
      (d : ℝ) * eval x0 (C c * P s) * eval x0 (derivative (derivative (C c * P s))) := by
  have hroots : ∀ a ∈ s, a ≠ x0 := by
    intro a ha hax
    apply hne
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
    simp [P, hax]
  obtain ⟨h1, h2⟩ := P_derivs x0 s hroots
  simp only [derivative_C_mul, eval_mul, eval_C]
  rw [h1, h2]
  set S1 := (s.map (fun a => 1 / (x0 - a))).sum
  set S2 := (s.map (fun a => (1 / (x0 - a)) ^ 2)).sum
  have hcs : S1 ^ 2 ≤ (Multiset.card s : ℝ) * S2 := ms_cauchy_schwarz _ s
  have hS2 : 0 ≤ S2 := Multiset.sum_nonneg (fun x hx => by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx
      exact sq_nonneg _)
  have hcard : (Multiset.card s : ℝ) * S2 ≤ (d : ℝ) * S2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hS2
  have key : ((d : ℝ) - 1) * (c * (eval x0 (P s) * S1)) ^ 2 -
      (d : ℝ) * (c * eval x0 (P s)) * (c * (eval x0 (P s) * (S1 ^ 2 - S2))) =
      (c * eval x0 (P s)) ^ 2 * ((d : ℝ) * S2 - S1 ^ 2) := by ring
  rw [key]
  exact mul_nonneg (sq_nonneg _) (by linarith)

/-! ### The concrete polynomials -/

/-- `q = W / t`, of degree 7. -/
noncomputable def q : ℝ[X] :=
  C 9 * X ^ 7 + C 288 * X ^ 6 + C 2352 * X ^ 5 + C 7056 * X ^ 4 + C 8820 * X ^ 3 +
    C 4704 * X ^ 2 + C 1008 * X + C 56

/-- The descent polynomial of the skew shape (15,8)/(6) (the identification is not formalized). -/
noncomputable def W : ℝ[X] :=
  C 9 * X ^ 8 + C 288 * X ^ 7 + C 2352 * X ^ 6 + C 7056 * X ^ 5 + C 8820 * X ^ 4 +
    C 4704 * X ^ 3 + C 1008 * X ^ 2 + C 56 * X

theorem W_eq_X_mul_q : W = X * q := by
  unfold W q
  ring

/-- The certificate point. -/
noncomputable def x0 : ℝ := -441 / 1000

theorem q_eval : eval x0 q = -410264585626092970129 / 1000000000000000000000 := by
  simp [q, x0]
  norm_num

theorem q_eval1 : eval x0 (derivative q) = 813669784246030383 / 1000000000000000000 := by
  simp [q, x0]
  norm_num

theorem q_eval2 :
    eval x0 (derivative (derivative q)) = -588289294985359989 / 500000000000000 := by
  simp [q, x0]
  norm_num

theorem W_eval : eval x0 W = 180926682261106999826889 / 1000000000000000000000000 := by
  simp [W, x0]
  norm_num

theorem W_eval1 : eval x0 (derivative W) = -96136620059824046129 / 125000000000000000000 := by
  simp [W, x0]
  norm_num

theorem W_eval2 :
    eval x0 (derivative (derivative W)) = 65062312218197446383 / 125000000000000000 := by
  simp [W, x0]
  norm_num

/-- The Laguerre quantity of `q` (degree 7) at `x0` is the negative rational below. -/
theorem q_laguerre_value :
    (6 : ℝ) * (eval x0 (derivative q)) ^ 2 - 7 * eval x0 q * eval x0 (derivative (derivative q)) =
      -105468354455916292361652706632309 / 31250000000000000000000000000 := by
  rw [q_eval, q_eval1, q_eval2]
  norm_num

/-- The Laguerre quantity of `W` (degree 8) at `x0` is the negative rational below. -/
theorem W_laguerre_value :
    (7 : ℝ) * (eval x0 (derivative W)) ^ 2 - 8 * eval x0 W * eval x0 (derivative (derivative W)) =
      -585340627092953019888199573856744491 / 781250000000000000000000000000000 := by
  rw [W_eval, W_eval1, W_eval2]
  norm_num

/-! ### Main theorems -/

/-- No factorization of `q` into a constant times at most 7 real linear factors. -/
theorem q_ne_C_mul_P (c : ℝ) (s : Multiset ℝ) (hs : Multiset.card s ≤ 7) : q ≠ C c * P s := by
  intro h
  have hb := laguerre 7 c x0 s hs (by rw [← h, q_eval]; norm_num)
  rw [← h] at hb
  have hv := q_laguerre_value
  push_cast at hb
  norm_num at hb hv
  linarith

/-- No factorization of `W` into a constant times at most 8 real linear factors. -/
theorem W_ne_C_mul_P (c : ℝ) (s : Multiset ℝ) (hs : Multiset.card s ≤ 8) : W ≠ C c * P s := by
  intro h
  have hb := laguerre 8 c x0 s hs (by rw [← h, W_eval]; norm_num)
  rw [← h] at hb
  have hv := W_laguerre_value
  push_cast at hb
  norm_num at hb hv
  linarith

theorem prod_fin_eq_P {n : ℕ} (r : Fin n → ℝ) :
    ∏ i, (X - C (r i)) = P (Finset.univ.val.map r) := by
  rw [Finset.prod_eq_multiset_prod, P, Multiset.map_map]
  rfl

/-- (A) `q` is not `9` times a product of 7 real linear factors. -/
theorem q_not_real_rooted : ¬ ∃ r : Fin 7 → ℝ, q = C 9 * ∏ i, (X - C (r i)) := by
  rintro ⟨r, hr⟩
  rw [prod_fin_eq_P] at hr
  exact q_ne_C_mul_P 9 _ (by simp) hr

theorem q_natDegree : q.natDegree = 7 := by
  unfold q
  compute_degree!

theorem W_natDegree : W.natDegree = 8 := by
  unfold W
  compute_degree!

/-- (A), mathlib idiom: `q` does not split over `ℝ`. -/
theorem q_not_splits : ¬ q.Splits := by
  intro h
  exact q_ne_C_mul_P _ _ ((card_roots' q).trans q_natDegree.le) h.eq_prod_roots

/-- (A), root count: `q` has fewer real roots (with multiplicity) than its degree. -/
theorem q_card_roots_lt : Multiset.card q.roots < q.natDegree :=
  lt_of_le_of_ne (card_roots' q) (fun h => q_not_splits (splits_iff_card_roots.mpr h))

/-- (B) `W` is not `9` times a product of 8 real linear factors. -/
theorem W_not_real_rooted : ¬ ∃ r : Fin 8 → ℝ, W = C 9 * ∏ i, (X - C (r i)) := by
  rintro ⟨r, hr⟩
  rw [prod_fin_eq_P] at hr
  exact W_ne_C_mul_P 9 _ (by simp) hr

/-- (B), mathlib idiom: `W` does not split over `ℝ`. -/
theorem W_not_splits : ¬ W.Splits := by
  intro h
  exact W_ne_C_mul_P _ _ ((card_roots' W).trans W_natDegree.le) h.eq_prod_roots

theorem W_card_roots_lt : Multiset.card W.roots < W.natDegree :=
  lt_of_le_of_ne (card_roots' W) (fun h => W_not_splits (splits_iff_card_roots.mpr h))

/-! ### (C) The arithmetic link -/

/-- The coefficients of `W` as natural numbers, for `k = 1, ..., 8`. -/
def Wcoeffs : List ℕ := [56, 1008, 4704, 8820, 7056, 2352, 288, 9]

/-- `C(9,k) C(8,k)`, minus 16 for `k = 1`, for `k = 1, ..., 8`. -/
theorem binomial_link :
    (List.range' 1 8).map (fun k => Nat.choose 9 k * Nat.choose 8 k - if k = 1 then 16 else 0) =
      Wcoeffs := by
  decide

/-- The real coefficients of `W` match the binomial formula. -/
theorem W_coeff (k : ℕ) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    W.coeff k = ((Nat.choose 9 k * Nat.choose 8 k - if k = 1 then 16 else 0 : ℕ) : ℝ) := by
  interval_cases k <;> simp [W, coeff_C, coeff_X_pow, Nat.choose]

theorem W_coeff_zero : W.coeff 0 = 0 := by
  simp [W, coeff_X, coeff_C, coeff_X_pow]

end SkewDescent

#print axioms SkewDescent.q_not_real_rooted
#print axioms SkewDescent.q_not_splits
#print axioms SkewDescent.q_card_roots_lt
#print axioms SkewDescent.W_not_real_rooted
#print axioms SkewDescent.W_not_splits
#print axioms SkewDescent.W_card_roots_lt
#print axioms SkewDescent.binomial_link
#print axioms SkewDescent.q_ne_C_mul_P
#print axioms SkewDescent.W_ne_C_mul_P
#print axioms SkewDescent.laguerre
#print axioms SkewDescent.W_eq_X_mul_q
#print axioms SkewDescent.W_coeff
