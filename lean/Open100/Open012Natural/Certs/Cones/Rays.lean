import Open100.Open012Natural.Jacobi.CutCriterion

/-!
# Certs.Cones.Rays — Cone certificates for sharp rays (5,6), (6,6), (6,7), (6,8), (7,7)
-/

namespace Open100.Natural012

/-! ## Cert51 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs51 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1] : List ℤ)[n]?.getD 0

theorem tr51_0 (n : ℕ) (hn : n ≤ 25) : trOK 1 40 0 268 n (signs51 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr51_9 (n : ℕ) (hn : n ≤ 25) : trOK 1 40 9 268 n (signs51 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample51_1 : sampleOK 5 1 10 7 402905 1 268 = true := by
  decide +kernel

end

/-! ## Cert60 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs60 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1] : List ℤ)[n]?.getD 0

theorem tr60_0 (n : ℕ) (hn : n ≤ 25) : trOK 0 50 0 55 n (signs60 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr60_9 (n : ℕ) (hn : n ≤ 25) : trOK 0 50 9 55 n (signs60 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample60_1 : sampleOK 6 0 10 4 189942231 1 55 = true := by
  decide +kernel

theorem sample60_2 : sampleOK 6 0 10 12 1072 2 55 = true := by
  decide +kernel

end

/-! ## Cert61 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs61 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, 1] : List ℤ)[n]?.getD 0

theorem tr61_0 (n : ℕ) (hn : n ≤ 25) : trOK 1 68 0 44 n (signs61 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr61_9 (n : ℕ) (hn : n ≤ 25) : trOK 1 68 9 44 n (signs61 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample61_1 : sampleOK 6 1 10 7 402905 1 44 = true := by
  decide +kernel

theorem sample61_2 : sampleOK 6 1 10 17 23 2 44 = true := by
  decide +kernel

end

/-! ## Cert62 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs62 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, -1, 1, 1] : List ℤ)[n]?.getD 0

theorem tr62_0 (n : ℕ) (hn : n ≤ 25) : trOK 2 80 0 45 n (signs62 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr62_9 (n : ℕ) (hn : n ≤ 25) : trOK 2 80 9 45 n (signs62 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample62_1 : sampleOK 6 2 10 10 7966 1 45 = true := by
  decide +kernel

theorem sample62_2 : sampleOK 6 2 13 24 180 2 45 = true := by
  decide +kernel

end

/-! ## Cert70 -/
section

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def signs70 (n : ℕ) : ℤ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, -1] : List ℤ)[n]?.getD 0

theorem tr70_0 (n : ℕ) (hn : n ≤ 25) : trOK 0 88 0 60 n (signs70 n) = true := by
  interval_cases n <;> decide +kernel

theorem tr70_9 (n : ℕ) (hn : n ≤ 25) : trOK 0 88 9 60 n (signs70 n) = true := by
  interval_cases n <;> decide +kernel

theorem sample70_1 : sampleOK 7 0 10 4 189942231 1 60 = true := by
  decide +kernel

theorem sample70_2 : sampleOK 7 0 10 12 1072 2 60 = true := by
  decide +kernel

theorem sample70_3 : sampleOK 7 0 12 24 22 3 60 = true := by
  decide +kernel

end

end Open100.Natural012
