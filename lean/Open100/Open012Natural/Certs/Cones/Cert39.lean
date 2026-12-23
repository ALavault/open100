import Open100.Open012Natural.Jacobi.CutCriterion

/-!
# Certs.Cones.Cert39 — Heavy cone certificate Cert39
-/

namespace Open100.Natural012

/-! ## Cert39 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs39 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1] : List ℤ)[n]?.getD 0

theorem hom39 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (70+t) 9 (53+z) 2 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr39_0 (n : ℕ) (hn : n ≤ 25) : trOK 9 53 0 70 n (signs39 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr39_9 (n : ℕ) (hn : n ≤ 25) : trOK 9 53 9 70 n (signs39 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample39_1 : sampleOK 3 9 21 50 26494 1 70 = true := by
  decide +kernel

end

end Open100.Natural012
