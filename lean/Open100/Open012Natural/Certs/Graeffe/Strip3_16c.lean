import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Strip3_16c — Graeffe–Kurtz certificate for (3,16), 139 ≤ p ≤ 144
-/

namespace Open100.Natural012
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

private lemma range_3_16_c : ∀ p, 139 ≤ p → p ≤ 144 → realCount 3 (p - 3) 16 p :=
  graeffe_kurtz_range 3 16 139 144 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem finite_3_16_c (p : ℕ) (h : 139 ≤ p) (h' : p ≤ 144) : realCount 3 (p - 3) 16 p :=
  range_3_16_c p h h'

end Open100.Natural012
