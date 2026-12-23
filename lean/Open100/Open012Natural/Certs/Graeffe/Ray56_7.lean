import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Ray56_7 — Graeffe–Kurtz certificate for (5,6), 218 ≤ p ≤ 226
-/

namespace Open100.Natural012
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

private lemma c_218 : realCount 5 213 6 218 := graeffe_kurtz_realCount 5 6 218 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_219 : realCount 5 214 6 219 := graeffe_kurtz_realCount 5 6 219 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_220 : realCount 5 215 6 220 := graeffe_kurtz_realCount 5 6 220 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_221 : realCount 5 216 6 221 := graeffe_kurtz_realCount 5 6 221 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_222 : realCount 5 217 6 222 := graeffe_kurtz_realCount 5 6 222 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_223 : realCount 5 218 6 223 := graeffe_kurtz_realCount 5 6 223 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_224 : realCount 5 219 6 224 := graeffe_kurtz_realCount 5 6 224 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_225 : realCount 5 220 6 225 := graeffe_kurtz_realCount 5 6 225 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_226 : realCount 5 221 6 226 := graeffe_kurtz_realCount 5 6 226 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem ray56_7 (p : ℕ) (h1 : 218 ≤ p) (h2 : p ≤ 226) : realCount 5 (p - 5) 6 p := by
  interval_cases p
  · exact c_218
  · exact c_219
  · exact c_220
  · exact c_221
  · exact c_222
  · exact c_223
  · exact c_224
  · exact c_225
  · exact c_226

end Open100.Natural012
