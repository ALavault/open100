import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Ray56_15 — Graeffe–Kurtz certificate for (5,6), p = 267
-/

namespace Open100.Natural012
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem ray56_15 (p : ℕ) (h1 : 267 ≤ p) (h2 : p ≤ 267) : realCount 5 (p - 5) 6 p := by
  have hp : p = 267 := by omega
  subst hp
  exact graeffe_kurtz_realCount 5 6 267 6 (by decide) (by decide) (by decide) (by decide +kernel)

end Open100.Natural012
