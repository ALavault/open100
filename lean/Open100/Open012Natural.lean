import Open100.Open012Natural.Degree
import Open100.Open012Natural.Formula
import Open100.Open012Natural.Interior
import Open100.Open012Natural.Small
import Open100.Open012Natural.Straight

/-! Strict ultra-log-concavity of natural descents on two-row skew tableaux.
All parameters are unrestricted, including the disjoint and rectangular boundaries. -/
namespace Open100.Natural012
open Open100.Open012 Open100.Open012Ext

private theorem ordered (p q b k d : ℕ) (hb : b ≤ p) (hp : p ≤ q)
    (hd : d = if p = b ∧ q = b then b-1 else p) (hk : 1 ≤ k) (hle : k < d) :
    count p q b k ^ 2 * (k : ℤ) * ((d-k : ℕ) : ℤ) >
      count p q b (k-1) * count p q b (k+1) * ((k+1 : ℕ) : ℤ) * ((d-k+1 : ℕ) : ℤ) := by
  rcases hb.eq_or_lt with rfl | h
  · have e : d = if b = q then b-1 else b := by simpa [eq_comm] using hd
    subst d
    simpa [eq_comm] using straightGap b q k hp hk (by simpa [eq_comm] using hle)
  · have he : d = p := by simp [h.ne'] at hd; exact hd
    rw [he] at hle ⊢
    by_cases hkb : k ≤ b
    · by_cases h3 : 3 ≤ k
      · exact liftGap p q b k h hp hle hk (vgap p q b k h hp hle h3 hkb)
      · exact smallGap p q b k h hp hle (by omega) hkb
    · exact liftGap p q b k h hp hle hk (outside p q b k h hp hle (by omega))

private lemma swap (p q b k : ℕ) : count p q b k = count q p b k := by
  unfold count
  rw [add_comm p q, mul_comm (p.choose k : ℤ)]

/-- The frozen proposition, with both the degree and the strict inequalities. -/
theorem natural_strict : Target := by
  intro a b c
  dsimp only
  refine ⟨degreeN formula a b c, ?_⟩
  rw [degreeN formula]
  intro k hk hle
  rw [formula, formula, formula]
  rcases le_total (a+b) (b+c) with ho | ho <;> split_ifs at * <;> first
    | exact ordered (a+b) (b+c) b k _ (by omega) (by omega) (by split <;> omega) hk (by omega)
    | rw [swap (a+b) (b+c) b k, swap (a+b) (b+c) b (k-1), swap (a+b) (b+c) b (k+1)]
      exact ordered (b+c) (a+b) b k _ (by omega) (by omega) (by split <;> omega) hk (by omega)

#print axioms formula
#print axioms natural_strict
end Open100.Natural012

namespace Open100.Natural012
open Open100.Open012 Open100.Open012Ext

/-- Natural part of the ULC observation in Alexandersson §3, strengthened to strict ULC.
This does not assert a real-root count. -/
theorem alexandersson89 :
    let s := skew2Row 6 38 7
    s.lam = [51,44] ∧ s.mu = [6,0] ∧ s.size = 89 ∧
    (N s).natDegree = 44 ∧ (N s).coeff 1 = 1239 ∧ StrictULC (N s) 44 := by
  have h := natural_strict 6 38 7
  have hd : (N (skew2Row 6 38 7)).natDegree = 44 := h.1
  refine ⟨rfl, rfl, size_skew2Row 6 38 7, hd, ?_, hd ▸ h.2⟩
  rw [formula]
  decide

#print axioms alexandersson89
end Open100.Natural012
