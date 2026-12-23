import Open100.Open012Natural.Jacobi.CutCriterion

/-!
# Certs.Cones.Box — Cone certificates for a = 4, c = 4..7 and (5, 5)
-/

namespace Open100.Natural012

/-! ## Cert40 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs40 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1] : List ℤ)[n]?.getD 0

theorem hom40 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (50+t) 0 (15+z) 3 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr40_0 (n : ℕ) (hn : n ≤ 25) : trOK 0 15 0 50 n (signs40 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr40_9 (n : ℕ) (hn : n ≤ 25) : trOK 0 15 9 50 n (signs40 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample40_1 : sampleOK 4 0 10 4 189942231 1 50 = true := by
  decide +kernel

theorem sample40_2 : sampleOK 4 0 10 12 1072 2 50 = true := by
  decide +kernel

end

/-! ## Cert41 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs41 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1] : List ℤ)[n]?.getD 0

theorem hom41 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (50+t) 1 (20+z) 3 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr41_0 (n : ℕ) (hn : n ≤ 25) : trOK 1 20 0 50 n (signs41 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr41_9 (n : ℕ) (hn : n ≤ 25) : trOK 1 20 9 50 n (signs41 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample41_1 : sampleOK 4 1 10 6 2195925 1 50 = true := by
  decide +kernel

theorem sample41_2 : sampleOK 4 1 11 17 196 2 50 = true := by
  decide +kernel

end

/-! ## Cert42 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs42 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1] : List ℤ)[n]?.getD 0

theorem hom42 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (50+t) 2 (28+z) 3 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr42_0 (n : ℕ) (hn : n ≤ 25) : trOK 2 28 0 50 n (signs42 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr42_9 (n : ℕ) (hn : n ≤ 25) : trOK 2 28 9 50 n (signs42 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample42_1 : sampleOK 4 2 10 10 7966 1 50 = true := by
  decide +kernel

theorem sample42_2 : sampleOK 4 2 13 23 327 2 50 = true := by
  decide +kernel

end

/-! ## Cert43 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs43 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1] : List ℤ)[n]?.getD 0

theorem hom43 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (50+t) 3 (35+z) 3 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr43_0 (n : ℕ) (hn : n ≤ 25) : trOK 3 35 0 50 n (signs43 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr43_9 (n : ℕ) (hn : n ≤ 25) : trOK 3 35 9 50 n (signs43 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample43_1 : sampleOK 4 3 10 14 196 1 50 = true := by
  decide +kernel

theorem sample43_2 : sampleOK 4 3 16 30 4898 2 50 = true := by
  decide +kernel

end

/-! ## Cert50 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs50 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1] : List ℤ)[n]?.getD 0

theorem hom50 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (50+t) 0 (32+z) 4 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr50_0 (n : ℕ) (hn : n ≤ 25) : trOK 0 32 0 50 n (signs50 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr50_9 (n : ℕ) (hn : n ≤ 25) : trOK 0 32 9 50 n (signs50 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample50_1 : sampleOK 5 0 10 4 189942231 1 50 = true := by
  decide +kernel

theorem sample50_2 : sampleOK 5 0 10 12 1072 2 50 = true := by
  decide +kernel

theorem sample50_3 : sampleOK 5 0 13 24 180 3 50 = true := by
  decide +kernel

end

end Open100.Natural012
