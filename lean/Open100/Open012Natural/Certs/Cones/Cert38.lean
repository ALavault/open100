import Open100.Open012Natural.Jacobi.CutCriterion

/-!
# Certs.Cones.Cert38 — Heavy cone certificate Cert38
-/

namespace Open100.Natural012

/-! ## Cert38 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs38 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1] : List ℤ)[n]?.getD 0

theorem hom38 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (55+t) 8 (45+z) 2 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr38_0 (n : ℕ) (hn : n ≤ 25) : trOK 8 45 0 55 n (signs38 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr38_9 (n : ℕ) (hn : n ≤ 25) : trOK 8 45 9 55 n (signs38 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample38_1 : sampleOK 3 8 20 41 176683 1 55 = true := by
  decide +kernel

end

end Open100.Natural012
