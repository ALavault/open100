import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Ray56_11 — Graeffe–Kurtz certificate for (5,6), 248 ≤ p ≤ 252
-/

namespace Open100.Natural012
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

private lemma c_248 : realCount 5 243 6 248 := graeffe_kurtz_realCount 5 6 248 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_249 : realCount 5 244 6 249 := graeffe_kurtz_realCount 5 6 249 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_250 : realCount 5 245 6 250 := graeffe_kurtz_realCount 5 6 250 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_251 : realCount 5 246 6 251 := graeffe_kurtz_realCount 5 6 251 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_252 : realCount 5 247 6 252 := graeffe_kurtz_realCount 5 6 252 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem ray56_11 (p : ℕ) (h1 : 248 ≤ p) (h2 : p ≤ 252) : realCount 5 (p - 5) 6 p := by
  interval_cases p
  · exact c_248
  · exact c_249
  · exact c_250
  · exact c_251
  · exact c_252

end Open100.Natural012
