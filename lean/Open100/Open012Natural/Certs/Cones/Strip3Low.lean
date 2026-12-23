import Open100.Open012Natural.Jacobi.CutCriterion

/-!
# Certs.Cones.Strip3Low — Cone certificates for a = 3, c = 3..10 (d = 0..7)
-/

namespace Open100.Natural012

/-! ## Cert30 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs30 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1] : List ℤ)[n]?.getD 0

theorem hom30 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (50+t) 0 (5+z) 2 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr30_0 (n : ℕ) (hn : n ≤ 25) : trOK 0 5 0 50 n (signs30 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr30_9 (n : ℕ) (hn : n ≤ 25) : trOK 0 5 9 50 n (signs30 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample30_1 : sampleOK 3 0 10 3 4497256296 1 50 = true := by
  decide +kernel

end

/-! ## Cert31 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs31 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1] : List ℤ)[n]?.getD 0

theorem hom31 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (50+t) 1 (8+z) 2 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr31_0 (n : ℕ) (hn : n ≤ 25) : trOK 1 8 0 50 n (signs31 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr31_9 (n : ℕ) (hn : n ≤ 25) : trOK 1 8 9 50 n (signs31 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample31_1 : sampleOK 3 1 10 5 16315913 1 50 = true := by
  decide +kernel

end

/-! ## Cert32 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs32 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1] : List ℤ)[n]?.getD 0

theorem hom32 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (50+t) 2 (12+z) 2 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr32_0 (n : ℕ) (hn : n ≤ 25) : trOK 2 12 0 50 n (signs32 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr32_9 (n : ℕ) (hn : n ≤ 25) : trOK 2 12 9 50 n (signs32 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample32_1 : sampleOK 3 2 10 8 92745 1 50 = true := by
  decide +kernel

end

/-! ## Cert33 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs33 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1] : List ℤ)[n]?.getD 0

theorem hom33 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (50+t) 3 (16+z) 2 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr33_0 (n : ℕ) (hn : n ≤ 25) : trOK 3 16 0 50 n (signs33 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr33_9 (n : ℕ) (hn : n ≤ 25) : trOK 3 16 9 50 n (signs33 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample33_1 : sampleOK 3 3 10 12 1072 1 50 = true := by
  decide +kernel

end

/-! ## Cert34 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs34 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1] : List ℤ)[n]?.getD 0

theorem hom34 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (50+t) 4 (21+z) 2 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr34_0 (n : ℕ) (hn : n ≤ 25) : trOK 4 21 0 50 n (signs34 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr34_9 (n : ℕ) (hn : n ≤ 25) : trOK 4 21 9 50 n (signs34 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample34_1 : sampleOK 3 4 11 17 196 1 50 = true := by
  decide +kernel

end

/-! ## Cert35 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs35 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1] : List ℤ)[n]?.getD 0

theorem hom35 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (50+t) 5 (26+z) 2 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr35_0 (n : ℕ) (hn : n ≤ 25) : trOK 5 26 0 50 n (signs35 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr35_9 (n : ℕ) (hn : n ≤ 25) : trOK 5 26 9 50 n (signs35 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample35_1 : sampleOK 3 5 13 22 610 1 50 = true := by
  decide +kernel

end

/-! ## Cert36 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs36 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1] : List ℤ)[n]?.getD 0

theorem hom36 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (50+t) 6 (32+z) 2 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr36_0 (n : ℕ) (hn : n ≤ 25) : trOK 6 32 0 50 n (signs36 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr36_9 (n : ℕ) (hn : n ≤ 25) : trOK 6 32 9 50 n (signs36 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample36_1 : sampleOK 3 6 15 28 1533 1 50 = true := by
  decide +kernel

end

/-! ## Cert37 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs37 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1] : List ℤ)[n]?.getD 0

theorem hom37 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (50+t) 7 (38+z) 2 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem tr37_0 (n : ℕ) (hn : n ≤ 25) : trOK 7 38 0 50 n (signs37 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr37_9 (n : ℕ) (hn : n ≤ 25) : trOK 7 38 9 50 n (signs37 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample37_1 : sampleOK 3 7 17 34 5559 1 50 = true := by
  decide +kernel

end

end Open100.Natural012
