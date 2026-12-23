import Open100.Open012Natural.Jacobi.CutCriterion

/-!
# Certs.Cones.Cert310 — Heavy cone certificate Cert310
-/

namespace Open100.Natural012

/-! ## Cert310 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs310 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1] : List ℤ)[n]?.getD 0

theorem hom310 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (80+t) 10 (61+z) 2 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr310_0 (n : ℕ) (hn : n ≤ 25) : trOK 10 61 0 80 n (signs310 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr310_9 (n : ℕ) (hn : n ≤ 25) : trOK 10 61 9 80 n (signs310 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample310_1 : sampleOK 3 10 23 59 60804 1 80 = true := by
  decide +kernel

end

end Open100.Natural012
