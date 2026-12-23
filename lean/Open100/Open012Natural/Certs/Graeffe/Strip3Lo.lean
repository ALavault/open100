import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Strip3Lo — Graeffe–Kurtz certificates for (3,3..11)
-/

namespace Open100.Natural012
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

private lemma range_3_3 : ∀ p, 4 ≤ p → p ≤ 49 → realCount 3 (p - 3) 3 p :=
  graeffe_kurtz_range 3 3 4 49 4 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_3_4 : ∀ p, 4 ≤ p → p ≤ 49 → realCount 3 (p - 3) 4 p :=
  graeffe_kurtz_range 3 4 4 49 4 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_3_5 : ∀ p, 4 ≤ p → p ≤ 49 → realCount 3 (p - 3) 5 p :=
  graeffe_kurtz_range 3 5 4 49 4 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_3_6 : ∀ p, 4 ≤ p → p ≤ 49 → realCount 3 (p - 3) 6 p :=
  graeffe_kurtz_range 3 6 4 49 4 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_3_7 : ∀ p, 4 ≤ p → p ≤ 49 → realCount 3 (p - 3) 7 p :=
  graeffe_kurtz_range 3 7 4 49 4 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_3_8 : ∀ p, 4 ≤ p → p ≤ 49 → realCount 3 (p - 3) 8 p :=
  graeffe_kurtz_range 3 8 4 49 4 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_3_9 : ∀ p, 4 ≤ p → p ≤ 49 → realCount 3 (p - 3) 9 p :=
  graeffe_kurtz_range 3 9 4 49 4 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_3_10 : ∀ p, 4 ≤ p → p ≤ 49 → realCount 3 (p - 3) 10 p :=
  graeffe_kurtz_range 3 10 4 49 4 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_3_11 : ∀ p, 4 ≤ p → p ≤ 54 → realCount 3 (p - 3) 11 p :=
  graeffe_kurtz_range 3 11 4 54 4 (by decide) (by decide) (by decide) (by decide +kernel)

theorem finite_3_3 (p : ℕ) (h : 4 ≤ p) (h' : p < 50) : realCount 3 (p - 3) 3 p :=
  range_3_3 p h (by omega)

theorem finite_3_4 (p : ℕ) (h : 4 ≤ p) (h' : p < 50) : realCount 3 (p - 3) 4 p :=
  range_3_4 p h (by omega)

theorem finite_3_5 (p : ℕ) (h : 4 ≤ p) (h' : p < 50) : realCount 3 (p - 3) 5 p :=
  range_3_5 p h (by omega)

theorem finite_3_6 (p : ℕ) (h : 4 ≤ p) (h' : p < 50) : realCount 3 (p - 3) 6 p :=
  range_3_6 p h (by omega)

theorem finite_3_7 (p : ℕ) (h : 4 ≤ p) (h' : p < 50) : realCount 3 (p - 3) 7 p :=
  range_3_7 p h (by omega)

theorem finite_3_8 (p : ℕ) (h : 4 ≤ p) (h' : p < 50) : realCount 3 (p - 3) 8 p :=
  range_3_8 p h (by omega)

theorem finite_3_9 (p : ℕ) (h : 4 ≤ p) (h' : p < 50) : realCount 3 (p - 3) 9 p :=
  range_3_9 p h (by omega)

theorem finite_3_10 (p : ℕ) (h : 4 ≤ p) (h' : p < 50) : realCount 3 (p - 3) 10 p :=
  range_3_10 p h (by omega)

theorem finite_3_11 (p : ℕ) (h : 4 ≤ p) (h' : p < 55) : realCount 3 (p - 3) 11 p :=
  range_3_11 p h (by omega)

end Open100.Natural012
