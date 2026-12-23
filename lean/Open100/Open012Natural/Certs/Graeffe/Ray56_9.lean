import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Ray56_9 — Graeffe–Kurtz certificate for (5,6), 235 ≤ p ≤ 241
-/

namespace Open100.Natural012
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

private lemma c_235 : realCount 5 230 6 235 := graeffe_kurtz_realCount 5 6 235 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_236 : realCount 5 231 6 236 := graeffe_kurtz_realCount 5 6 236 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_237 : realCount 5 232 6 237 := graeffe_kurtz_realCount 5 6 237 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_238 : realCount 5 233 6 238 := graeffe_kurtz_realCount 5 6 238 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_239 : realCount 5 234 6 239 := graeffe_kurtz_realCount 5 6 239 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_240 : realCount 5 235 6 240 := graeffe_kurtz_realCount 5 6 240 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_241 : realCount 5 236 6 241 := graeffe_kurtz_realCount 5 6 241 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem ray56_9 (p : ℕ) (h1 : 235 ≤ p) (h2 : p ≤ 241) : realCount 5 (p - 5) 6 p := by
  interval_cases p
  · exact c_235
  · exact c_236
  · exact c_237
  · exact c_238
  · exact c_239
  · exact c_240
  · exact c_241

end Open100.Natural012
