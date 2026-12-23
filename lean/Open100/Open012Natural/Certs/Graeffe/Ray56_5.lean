import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Ray56_5 — Graeffe–Kurtz certificate for (5,6), 193 ≤ p ≤ 206
-/

namespace Open100.Natural012
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

private lemma c_193 : realCount 5 188 6 193 := graeffe_kurtz_realCount 5 6 193 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_194 : realCount 5 189 6 194 := graeffe_kurtz_realCount 5 6 194 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_195 : realCount 5 190 6 195 := graeffe_kurtz_realCount 5 6 195 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_196 : realCount 5 191 6 196 := graeffe_kurtz_realCount 5 6 196 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_197 : realCount 5 192 6 197 := graeffe_kurtz_realCount 5 6 197 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_198 : realCount 5 193 6 198 := graeffe_kurtz_realCount 5 6 198 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_199 : realCount 5 194 6 199 := graeffe_kurtz_realCount 5 6 199 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_200 : realCount 5 195 6 200 := graeffe_kurtz_realCount 5 6 200 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_201 : realCount 5 196 6 201 := graeffe_kurtz_realCount 5 6 201 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_202 : realCount 5 197 6 202 := graeffe_kurtz_realCount 5 6 202 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_203 : realCount 5 198 6 203 := graeffe_kurtz_realCount 5 6 203 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_204 : realCount 5 199 6 204 := graeffe_kurtz_realCount 5 6 204 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_205 : realCount 5 200 6 205 := graeffe_kurtz_realCount 5 6 205 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_206 : realCount 5 201 6 206 := graeffe_kurtz_realCount 5 6 206 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem ray56_5 (p : ℕ) (h1 : 193 ≤ p) (h2 : p ≤ 206) : realCount 5 (p - 5) 6 p := by
  interval_cases p
  · exact c_193
  · exact c_194
  · exact c_195
  · exact c_196
  · exact c_197
  · exact c_198
  · exact c_199
  · exact c_200
  · exact c_201
  · exact c_202
  · exact c_203
  · exact c_204
  · exact c_205
  · exact c_206

end Open100.Natural012
