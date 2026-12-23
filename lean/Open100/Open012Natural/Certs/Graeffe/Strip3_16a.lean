import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Strip3_16a — Graeffe–Kurtz certificate for (3,16), 4 ≤ p ≤ 125
-/

namespace Open100.Natural012
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

private lemma range_3_16_a : ∀ p, 4 ≤ p → p ≤ 125 → realCount 3 (p - 3) 16 p :=
  graeffe_kurtz_range 3 16 4 125 5 (by decide) (by decide) (by decide) (by decide +kernel)

theorem finite_3_16_a (p : ℕ) (h : 4 ≤ p) (h' : p ≤ 125) : realCount 3 (p - 3) 16 p :=
  range_3_16_a p h h'

end Open100.Natural012
