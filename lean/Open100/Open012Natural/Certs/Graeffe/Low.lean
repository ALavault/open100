import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Low — Graeffe–Kurtz certificates for (4,4..7), (5,5), (6,6..8), (7,7)
-/

namespace Open100.Natural012
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

private lemma range_4_4 : ∀ p, 5 ≤ p → p ≤ 49 → realCount 4 (p - 4) 4 p :=
  graeffe_kurtz_range 4 4 5 49 4 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_4_5 : ∀ p, 5 ≤ p → p ≤ 49 → realCount 4 (p - 4) 5 p :=
  graeffe_kurtz_range 4 5 5 49 4 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_4_6 : ∀ p, 5 ≤ p → p ≤ 49 → realCount 4 (p - 4) 6 p :=
  graeffe_kurtz_range 4 6 5 49 4 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_4_7 : ∀ p, 5 ≤ p → p ≤ 49 → realCount 4 (p - 4) 7 p :=
  graeffe_kurtz_range 4 7 5 49 4 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_5_5 : ∀ p, 6 ≤ p → p ≤ 49 → realCount 5 (p - 5) 5 p :=
  graeffe_kurtz_range 5 5 6 49 4 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_6_6 : ∀ p, 7 ≤ p → p ≤ 54 → realCount 6 (p - 6) 6 p :=
  graeffe_kurtz_range 6 6 7 54 4 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_6_7 : ∀ p, 7 ≤ p → p ≤ 43 → realCount 6 (p - 6) 7 p :=
  graeffe_kurtz_range 6 7 7 43 4 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_6_8 : ∀ p, 7 ≤ p → p ≤ 44 → realCount 6 (p - 6) 8 p :=
  graeffe_kurtz_range 6 8 7 44 4 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_7_7 : ∀ p, 8 ≤ p → p ≤ 47 → realCount 7 (p - 7) 7 p :=
  graeffe_kurtz_range 7 7 8 47 4 (by decide) (by decide) (by decide) (by decide +kernel)

theorem finite_4_4 (p : ℕ) (h : 5 ≤ p) (h' : p < 50) : realCount 4 (p - 4) 4 p :=
  range_4_4 p h (by omega)

theorem finite_4_5 (p : ℕ) (h : 5 ≤ p) (h' : p < 50) : realCount 4 (p - 4) 5 p :=
  range_4_5 p h (by omega)

theorem finite_4_6 (p : ℕ) (h : 5 ≤ p) (h' : p < 50) : realCount 4 (p - 4) 6 p :=
  range_4_6 p h (by omega)

theorem finite_4_7 (p : ℕ) (h : 5 ≤ p) (h' : p < 50) : realCount 4 (p - 4) 7 p :=
  range_4_7 p h (by omega)

theorem finite_5_5 (p : ℕ) (h : 6 ≤ p) (h' : p < 50) : realCount 5 (p - 5) 5 p :=
  range_5_5 p h (by omega)

theorem finite_6_6_lt (p : ℕ) (h : 7 ≤ p) (h' : p < 55) : realCount 6 (p - 6) 6 p :=
  range_6_6 p h (by omega)

theorem finite_6_7 (p : ℕ) (h : 7 ≤ p) (h' : p < 44) : realCount 6 (p - 6) 7 p :=
  range_6_7 p h (by omega)

theorem finite_6_8 (p : ℕ) (h : 7 ≤ p) (h' : p < 45) : realCount 6 (p - 6) 8 p :=
  range_6_8 p h (by omega)

theorem finite_7_7_lt (p : ℕ) (h : 8 ≤ p) (h' : p < 48) : realCount 7 (p - 7) 7 p :=
  range_7_7 p h (by omega)

#print axioms finite_4_4
#print axioms finite_4_5
#print axioms finite_4_6
#print axioms finite_4_7
#print axioms finite_5_5

end Open100.Natural012
