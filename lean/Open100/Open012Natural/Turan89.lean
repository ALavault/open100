import Open100.Open012Natural

/-! Natural descents on (51,44)/(6). The Laguerre witness at -36 from
problems/OPEN-012/natural89/verify_finite.py is checked by kernel reduction. -/

namespace Open100.Natural012
open Polynomial Open100.Open012 Open100.Open012Ext

def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

lemma choose_binom (n k : ℕ) : n.choose k = binom n k := by
  unfold binom
  split
  · exact Nat.choose_eq_factorial_div_factorial ‹_›
  · exact Nat.choose_eq_zero_of_lt (by omega)

private def series (f : ℕ → ℤ) (x : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => series f x n + f n * x ^ n

private lemma eval_series (p : ℤ[X]) (x : ℤ) (n : ℕ) (h : p.natDegree < n) :
    p.eval x = series p.coeff x n := by
  rw [eval_eq_sum_range' h]
  clear h
  induction n with
  | zero => simp [series]
  | succ n ih => rw [Finset.sum_range_succ, ih, series]

/-- An integer certificate for the failure of real-rootedness, using a coefficient oracle. -/
def laguerreValue (f : ℕ → ℤ) (x : ℤ) (n : ℕ) : ℤ :=
  let d := fun k : ℕ => f (k+1) * ((k : ℤ) + 1)
  let dd := fun k : ℕ => d (k+1) * ((k : ℤ) + 1)
  series d x n ^ 2 - series f x n * series dd x n

theorem not_realRooted_of_laguerre {p : ℤ[X]} {n : ℕ} (h : p.natDegree < n)
    (x : ℤ) (neg : laguerreValue p.coeff x n < 0) : ¬ RealRooted p := by
  intro hr
  have hd := natDegree_derivative_le p
  have hdd := natDegree_derivative_le (derivative p)
  have hn := turan_nonneg_of_splits hr ((Int.castRingHom ℝ) x)
  unfold turan at hn
  rw [derivative_map, derivative_map, eval_map_apply, eval_map_apply, eval_map_apply] at hn
  rw [eval_series p x n h, eval_series (derivative p) x n (by omega),
    eval_series (derivative (derivative p)) x n (by omega)] at hn
  have he (q : ℤ[X]) :
      (derivative q).coeff = fun k => q.coeff (k+1) * ((k : ℤ) + 1) :=
    funext (coeff_derivative q)
  rw [he (derivative p), he p] at hn
  unfold laguerreValue at neg
  simp only [Int.coe_castRingHom] at hn
  exact (not_lt_of_ge hn) (by exact_mod_cast neg)

def coeff89 (k : ℕ) : ℤ :=
  (binom 44 k : ℤ) * binom 45 k -
    if k = 0 then 0 else (binom 50 (k-1) : ℤ) * binom 39 (k+1)

lemma coeff89_eq : (N (skew2Row 6 38 7)).coeff = coeff89 := by
  funext k
  rw [formula]
  simp only [count, choose_binom, coeff89]

set_option maxHeartbeats 2000000 in
private theorem negative89 : laguerreValue coeff89 (-36) 45 < 0 := by
  decide +kernel

theorem natural89_not_realRooted : ¬ RealRooted (N (skew2Row 6 38 7)) := by
  have hd : (N (skew2Row 6 38 7)).natDegree = 44 := alexandersson89.2.2.2.1
  apply not_realRooted_of_laguerre (n := 45) (by omega) (-36)
  rw [coeff89_eq]
  exact negative89

/-- A natural descent polynomial of a skew tableau can be strictly ultra-log-concave
in its actual degree without being real-rooted. -/
theorem natural89_separation :
    ∃ s : SkewShape, s.size = 89 ∧ (N s).natDegree = 44 ∧
      StrictULC (N s) (N s).natDegree ∧ ¬ RealRooted (N s) := by
  exact ⟨skew2Row 6 38 7, alexandersson89.2.2.1, alexandersson89.2.2.2.1,
    (natural_strict 6 38 7).2, natural89_not_realRooted⟩

#print axioms natural89_not_realRooted
#print axioms natural89_separation
end Open100.Natural012
