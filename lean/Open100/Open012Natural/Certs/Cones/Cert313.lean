import Open100.Open012Natural.Jacobi.CutCriterion

/-!
# Certs.Cones.Cert313 — Heavy cone certificate Cert313
-/

namespace Open100.Natural012

/-! ## Cert313 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs313 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1] : List ℤ)[n]?.getD 0

theorem hom313 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (145+t) 13 (100+z) 2 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr313_0 (n : ℕ) (hn : n ≤ 25) : trOK 13 100 0 145 n (signs313 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr313_9 (n : ℕ) (hn : n ≤ 25) : trOK 13 100 9 145 n (signs313 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample313_1 : sampleOK 3 13 31 93 35306864 1 145 = true := by
  decide +kernel

end

end Open100.Natural012
