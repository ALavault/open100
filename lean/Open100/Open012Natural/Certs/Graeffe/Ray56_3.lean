import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Ray56_3 — Graeffe–Kurtz certificate for (5,6), 141 ≤ p ≤ 173
-/

namespace Open100.Natural012
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

private lemma c_141 : realCount 5 136 6 141 := graeffe_kurtz_realCount 5 6 141 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_142 : realCount 5 137 6 142 := graeffe_kurtz_realCount 5 6 142 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_143 : realCount 5 138 6 143 := graeffe_kurtz_realCount 5 6 143 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_144 : realCount 5 139 6 144 := graeffe_kurtz_realCount 5 6 144 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_145 : realCount 5 140 6 145 := graeffe_kurtz_realCount 5 6 145 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_146 : realCount 5 141 6 146 := graeffe_kurtz_realCount 5 6 146 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_147 : realCount 5 142 6 147 := graeffe_kurtz_realCount 5 6 147 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_148 : realCount 5 143 6 148 := graeffe_kurtz_realCount 5 6 148 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_149 : realCount 5 144 6 149 := graeffe_kurtz_realCount 5 6 149 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_150 : realCount 5 145 6 150 := graeffe_kurtz_realCount 5 6 150 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_151 : realCount 5 146 6 151 := graeffe_kurtz_realCount 5 6 151 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_152 : realCount 5 147 6 152 := graeffe_kurtz_realCount 5 6 152 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_153 : realCount 5 148 6 153 := graeffe_kurtz_realCount 5 6 153 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_154 : realCount 5 149 6 154 := graeffe_kurtz_realCount 5 6 154 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_155 : realCount 5 150 6 155 := graeffe_kurtz_realCount 5 6 155 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_156 : realCount 5 151 6 156 := graeffe_kurtz_realCount 5 6 156 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_157 : realCount 5 152 6 157 := graeffe_kurtz_realCount 5 6 157 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_158 : realCount 5 153 6 158 := graeffe_kurtz_realCount 5 6 158 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_159 : realCount 5 154 6 159 := graeffe_kurtz_realCount 5 6 159 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_160 : realCount 5 155 6 160 := graeffe_kurtz_realCount 5 6 160 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_161 : realCount 5 156 6 161 := graeffe_kurtz_realCount 5 6 161 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_162 : realCount 5 157 6 162 := graeffe_kurtz_realCount 5 6 162 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_163 : realCount 5 158 6 163 := graeffe_kurtz_realCount 5 6 163 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_164 : realCount 5 159 6 164 := graeffe_kurtz_realCount 5 6 164 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_165 : realCount 5 160 6 165 := graeffe_kurtz_realCount 5 6 165 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_166 : realCount 5 161 6 166 := graeffe_kurtz_realCount 5 6 166 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_167 : realCount 5 162 6 167 := graeffe_kurtz_realCount 5 6 167 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_168 : realCount 5 163 6 168 := graeffe_kurtz_realCount 5 6 168 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_169 : realCount 5 164 6 169 := graeffe_kurtz_realCount 5 6 169 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_170 : realCount 5 165 6 170 := graeffe_kurtz_realCount 5 6 170 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_171 : realCount 5 166 6 171 := graeffe_kurtz_realCount 5 6 171 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_172 : realCount 5 167 6 172 := graeffe_kurtz_realCount 5 6 172 6 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma c_173 : realCount 5 168 6 173 := graeffe_kurtz_realCount 5 6 173 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem ray56_3 (p : ℕ) (h1 : 141 ≤ p) (h2 : p ≤ 173) : realCount 5 (p - 5) 6 p := by
  interval_cases p
  · exact c_141
  · exact c_142
  · exact c_143
  · exact c_144
  · exact c_145
  · exact c_146
  · exact c_147
  · exact c_148
  · exact c_149
  · exact c_150
  · exact c_151
  · exact c_152
  · exact c_153
  · exact c_154
  · exact c_155
  · exact c_156
  · exact c_157
  · exact c_158
  · exact c_159
  · exact c_160
  · exact c_161
  · exact c_162
  · exact c_163
  · exact c_164
  · exact c_165
  · exact c_166
  · exact c_167
  · exact c_168
  · exact c_169
  · exact c_170
  · exact c_171
  · exact c_172
  · exact c_173

end Open100.Natural012
