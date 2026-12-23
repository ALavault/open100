import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Strip3_16b — Graeffe–Kurtz certificate for (3,16), 126 ≤ p ≤ 138
-/

namespace Open100.Natural012
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

private lemma range_3_16_b : ∀ p, 126 ≤ p → p ≤ 138 → realCount 3 (p - 3) 16 p :=
  graeffe_kurtz_range 3 16 126 138 5 (by decide) (by decide) (by decide) (by decide +kernel)

theorem finite_3_16_b (p : ℕ) (h : 126 ≤ p) (h' : p ≤ 138) : realCount 3 (p - 3) 16 p :=
  range_3_16_b p h h'

end Open100.Natural012
