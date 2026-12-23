import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Ray56_13 — Graeffe–Kurtz certificate for (5,6), 258 ≤ p ≤ 262
-/

namespace Open100.Natural012
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

private lemma c_258 : realCount 5 253 6 258 := graeffe_kurtz_realCount 5 6 258 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_259 : realCount 5 254 6 259 := graeffe_kurtz_realCount 5 6 259 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_260 : realCount 5 255 6 260 := graeffe_kurtz_realCount 5 6 260 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_261 : realCount 5 256 6 261 := graeffe_kurtz_realCount 5 6 261 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_262 : realCount 5 257 6 262 := graeffe_kurtz_realCount 5 6 262 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem ray56_13 (p : ℕ) (h1 : 258 ≤ p) (h2 : p ≤ 262) : realCount 5 (p - 5) 6 p := by
  interval_cases p
  · exact c_258
  · exact c_259
  · exact c_260
  · exact c_261
  · exact c_262

end Open100.Natural012
