import Open100.Open012Natural.Jacobi.CutCriterion

/-!
# Certs.Cones.Cert312 — Heavy cone certificate Cert312
-/

namespace Open100.Natural012

/-! ## Cert312 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs312 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1] : List ℤ)[n]?.getD 0

theorem hom312 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (110+t) 12 (80+z) 2 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr312_0 (n : ℕ) (hn : n ≤ 25) : trOK 12 80 0 110 n (signs312 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr312_9 (n : ℕ) (hn : n ≤ 25) : trOK 12 80 9 110 n (signs312 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample312_1 : sampleOK 3 12 28 80 2526027 1 110 = true := by
  decide +kernel

end

end Open100.Natural012
