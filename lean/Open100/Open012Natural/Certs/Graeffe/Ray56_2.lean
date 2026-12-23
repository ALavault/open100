import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Ray56_2 — Graeffe–Kurtz certificate for (5,6), 126 ≤ p ≤ 140
-/

namespace Open100.Natural012
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

private lemma ray56_2_range : ∀ p, 126 ≤ p → p ≤ 140 → realCount 5 (p - 5) 6 p :=
  graeffe_kurtz_range 5 6 126 140 5 (by decide) (by decide) (by decide) (by decide +kernel)

theorem ray56_2 (p : ℕ) (h1 : 126 ≤ p) (h2 : p ≤ 140) : realCount 5 (p - 5) 6 p :=
  ray56_2_range p h1 h2

end Open100.Natural012
