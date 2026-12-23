import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Ray56_4 — Graeffe–Kurtz certificate for (5,6), 174 ≤ p ≤ 192
-/

namespace Open100.Natural012
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

private lemma c_174 : realCount 5 169 6 174 := graeffe_kurtz_realCount 5 6 174 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_175 : realCount 5 170 6 175 := graeffe_kurtz_realCount 5 6 175 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_176 : realCount 5 171 6 176 := graeffe_kurtz_realCount 5 6 176 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_177 : realCount 5 172 6 177 := graeffe_kurtz_realCount 5 6 177 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_178 : realCount 5 173 6 178 := graeffe_kurtz_realCount 5 6 178 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_179 : realCount 5 174 6 179 := graeffe_kurtz_realCount 5 6 179 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_180 : realCount 5 175 6 180 := graeffe_kurtz_realCount 5 6 180 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_181 : realCount 5 176 6 181 := graeffe_kurtz_realCount 5 6 181 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_182 : realCount 5 177 6 182 := graeffe_kurtz_realCount 5 6 182 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_183 : realCount 5 178 6 183 := graeffe_kurtz_realCount 5 6 183 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_184 : realCount 5 179 6 184 := graeffe_kurtz_realCount 5 6 184 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_185 : realCount 5 180 6 185 := graeffe_kurtz_realCount 5 6 185 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_186 : realCount 5 181 6 186 := graeffe_kurtz_realCount 5 6 186 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_187 : realCount 5 182 6 187 := graeffe_kurtz_realCount 5 6 187 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_188 : realCount 5 183 6 188 := graeffe_kurtz_realCount 5 6 188 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_189 : realCount 5 184 6 189 := graeffe_kurtz_realCount 5 6 189 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_190 : realCount 5 185 6 190 := graeffe_kurtz_realCount 5 6 190 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_191 : realCount 5 186 6 191 := graeffe_kurtz_realCount 5 6 191 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_192 : realCount 5 187 6 192 := graeffe_kurtz_realCount 5 6 192 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem ray56_4 (p : ℕ) (h1 : 174 ≤ p) (h2 : p ≤ 192) : realCount 5 (p - 5) 6 p := by
  interval_cases p
  · exact c_174
  · exact c_175
  · exact c_176
  · exact c_177
  · exact c_178
  · exact c_179
  · exact c_180
  · exact c_181
  · exact c_182
  · exact c_183
  · exact c_184
  · exact c_185
  · exact c_186
  · exact c_187
  · exact c_188
  · exact c_189
  · exact c_190
  · exact c_191
  · exact c_192

end Open100.Natural012
