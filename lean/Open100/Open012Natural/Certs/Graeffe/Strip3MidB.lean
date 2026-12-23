import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Strip3MidB — Graeffe–Kurtz certificates for (3,14) and (3,15)
-/

namespace Open100.Natural012
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

private lemma range_3_14 : ∀ p, 4 ≤ p → p ≤ 89 → realCount 3 (p - 3) 14 p :=
  graeffe_kurtz_range 3 14 4 89 5 (by decide) (by decide) (by decide) (by decide +kernel)

private lemma range_3_15 : ∀ p, 4 ≤ p → p ≤ 109 → realCount 3 (p - 3) 15 p :=
  graeffe_kurtz_range 3 15 4 109 5 (by decide) (by decide) (by decide) (by decide +kernel)

theorem finite_3_14 (p : ℕ) (h : 4 ≤ p) (h' : p < 90) : realCount 3 (p - 3) 14 p :=
  range_3_14 p h (by omega)

theorem finite_3_15 (p : ℕ) (h : 4 ≤ p) (h' : p < 110) : realCount 3 (p - 3) 15 p :=
  range_3_15 p h (by omega)

end Open100.Natural012
