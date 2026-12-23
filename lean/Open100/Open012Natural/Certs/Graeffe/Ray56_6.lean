import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Ray56_6 — Graeffe–Kurtz certificate for (5,6), 207 ≤ p ≤ 217
-/

namespace Open100.Natural012
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

private lemma c_207 : realCount 5 202 6 207 := graeffe_kurtz_realCount 5 6 207 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_208 : realCount 5 203 6 208 := graeffe_kurtz_realCount 5 6 208 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_209 : realCount 5 204 6 209 := graeffe_kurtz_realCount 5 6 209 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_210 : realCount 5 205 6 210 := graeffe_kurtz_realCount 5 6 210 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_211 : realCount 5 206 6 211 := graeffe_kurtz_realCount 5 6 211 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_212 : realCount 5 207 6 212 := graeffe_kurtz_realCount 5 6 212 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_213 : realCount 5 208 6 213 := graeffe_kurtz_realCount 5 6 213 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_214 : realCount 5 209 6 214 := graeffe_kurtz_realCount 5 6 214 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_215 : realCount 5 210 6 215 := graeffe_kurtz_realCount 5 6 215 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_216 : realCount 5 211 6 216 := graeffe_kurtz_realCount 5 6 216 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_217 : realCount 5 212 6 217 := graeffe_kurtz_realCount 5 6 217 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem ray56_6 (p : ℕ) (h1 : 207 ≤ p) (h2 : p ≤ 217) : realCount 5 (p - 5) 6 p := by
  interval_cases p
  · exact c_207
  · exact c_208
  · exact c_209
  · exact c_210
  · exact c_211
  · exact c_212
  · exact c_213
  · exact c_214
  · exact c_215
  · exact c_216
  · exact c_217

end Open100.Natural012
