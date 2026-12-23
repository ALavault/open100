import Open100.Open012Natural.Jacobi.CutCriterion

/-!
# Certs.Cones.Cert311 — Heavy cone certificate Cert311
-/

namespace Open100.Natural012

/-! ## Cert311 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs311 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1] : List ℤ)[n]?.getD 0

theorem hom311 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (90+t) 11 (70+z) 2 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr311_0 (n : ℕ) (hn : n ≤ 25) : trOK 11 70 0 90 n (signs311 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr311_9 (n : ℕ) (hn : n ≤ 25) : trOK 11 70 9 90 n (signs311 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample311_1 : sampleOK 3 11 25 69 125930 1 90 = true := by
  decide +kernel

end

end Open100.Natural012
