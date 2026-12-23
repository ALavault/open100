import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Ray56_8 — Graeffe–Kurtz certificate for (5,6), 227 ≤ p ≤ 234
-/

namespace Open100.Natural012
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

private lemma c_227 : realCount 5 222 6 227 := graeffe_kurtz_realCount 5 6 227 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_228 : realCount 5 223 6 228 := graeffe_kurtz_realCount 5 6 228 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_229 : realCount 5 224 6 229 := graeffe_kurtz_realCount 5 6 229 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_230 : realCount 5 225 6 230 := graeffe_kurtz_realCount 5 6 230 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_231 : realCount 5 226 6 231 := graeffe_kurtz_realCount 5 6 231 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_232 : realCount 5 227 6 232 := graeffe_kurtz_realCount 5 6 232 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_233 : realCount 5 228 6 233 := graeffe_kurtz_realCount 5 6 233 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_234 : realCount 5 229 6 234 := graeffe_kurtz_realCount 5 6 234 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem ray56_8 (p : ℕ) (h1 : 227 ≤ p) (h2 : p ≤ 234) : realCount 5 (p - 5) 6 p := by
  interval_cases p
  · exact c_227
  · exact c_228
  · exact c_229
  · exact c_230
  · exact c_231
  · exact c_232
  · exact c_233
  · exact c_234

end Open100.Natural012
