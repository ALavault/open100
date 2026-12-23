import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Strip3MidA — Graeffe–Kurtz certificates for (3,12) and (3,13)
-/

namespace Open100.Natural012
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

private lemma range_3_12 : ∀ p, 4 ≤ p → p ≤ 69 → realCount 3 (p - 3) 12 p :=
  graeffe_kurtz_range 3 12 4 69 5 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_3_13 : ∀ p, 4 ≤ p → p ≤ 79 → realCount 3 (p - 3) 13 p :=
  graeffe_kurtz_range 3 13 4 79 5 (by decide) (by decide) (by decide) (by decide +kernel)

theorem finite_3_12 (p : ℕ) (h : 4 ≤ p) (h' : p < 70) : realCount 3 (p - 3) 12 p :=
  range_3_12 p h (by omega)

theorem finite_3_13 (p : ℕ) (h : 4 ≤ p) (h' : p < 80) : realCount 3 (p - 3) 13 p :=
  range_3_13 p h (by omega)

end Open100.Natural012
