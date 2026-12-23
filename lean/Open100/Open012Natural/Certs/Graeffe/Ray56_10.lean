import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Ray56_10 — Graeffe–Kurtz certificate for (5,6), 242 ≤ p ≤ 247
-/

namespace Open100.Natural012
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

private lemma c_242 : realCount 5 237 6 242 := graeffe_kurtz_realCount 5 6 242 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_243 : realCount 5 238 6 243 := graeffe_kurtz_realCount 5 6 243 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_244 : realCount 5 239 6 244 := graeffe_kurtz_realCount 5 6 244 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_245 : realCount 5 240 6 245 := graeffe_kurtz_realCount 5 6 245 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_246 : realCount 5 241 6 246 := graeffe_kurtz_realCount 5 6 246 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_247 : realCount 5 242 6 247 := graeffe_kurtz_realCount 5 6 247 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem ray56_10 (p : ℕ) (h1 : 242 ≤ p) (h2 : p ≤ 247) : realCount 5 (p - 5) 6 p := by
  interval_cases p
  · exact c_242
  · exact c_243
  · exact c_244
  · exact c_245
  · exact c_246
  · exact c_247

end Open100.Natural012
