import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Ray56_12 — Graeffe–Kurtz certificate for (5,6), 253 ≤ p ≤ 257
-/

namespace Open100.Natural012
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

private lemma c_253 : realCount 5 248 6 253 := graeffe_kurtz_realCount 5 6 253 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_254 : realCount 5 249 6 254 := graeffe_kurtz_realCount 5 6 254 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_255 : realCount 5 250 6 255 := graeffe_kurtz_realCount 5 6 255 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_256 : realCount 5 251 6 256 := graeffe_kurtz_realCount 5 6 256 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_257 : realCount 5 252 6 257 := graeffe_kurtz_realCount 5 6 257 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem ray56_12 (p : ℕ) (h1 : 253 ≤ p) (h2 : p ≤ 257) : realCount 5 (p - 5) 6 p := by
  interval_cases p
  · exact c_253
  · exact c_254
  · exact c_255
  · exact c_256
  · exact c_257

end Open100.Natural012
