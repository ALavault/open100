import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Ray56_14 — Graeffe–Kurtz certificate for (5,6), 263 ≤ p ≤ 266
-/

namespace Open100.Natural012
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

private lemma c_263 : realCount 5 258 6 263 := graeffe_kurtz_realCount 5 6 263 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_264 : realCount 5 259 6 264 := graeffe_kurtz_realCount 5 6 264 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_265 : realCount 5 260 6 265 := graeffe_kurtz_realCount 5 6 265 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_266 : realCount 5 261 6 266 := graeffe_kurtz_realCount 5 6 266 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem ray56_14 (p : ℕ) (h1 : 263 ≤ p) (h2 : p ≤ 266) : realCount 5 (p - 5) 6 p := by
  interval_cases p
  · exact c_263
  · exact c_264
  · exact c_265
  · exact c_266

end Open100.Natural012
