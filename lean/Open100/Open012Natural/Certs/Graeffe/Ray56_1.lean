import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Ray56_1 — Graeffe–Kurtz certificate for (5,6), 101 ≤ p ≤ 125
-/

namespace Open100.Natural012
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

private lemma r_101_105 : ∀ p, 101 ≤ p → p ≤ 105 → realCount 5 (p - 5) 6 p := graeffe_kurtz_range 5 6 101 105 5 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma r_106_110 : ∀ p, 106 ≤ p → p ≤ 110 → realCount 5 (p - 5) 6 p := graeffe_kurtz_range 5 6 106 110 5 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma r_111_115 : ∀ p, 111 ≤ p → p ≤ 115 → realCount 5 (p - 5) 6 p := graeffe_kurtz_range 5 6 111 115 5 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma r_116_120 : ∀ p, 116 ≤ p → p ≤ 120 → realCount 5 (p - 5) 6 p := graeffe_kurtz_range 5 6 116 120 5 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma r_121_125 : ∀ p, 121 ≤ p → p ≤ 125 → realCount 5 (p - 5) 6 p := graeffe_kurtz_range 5 6 121 125 5 (by decide) (by decide) (by decide) (by decide +kernel)

theorem ray56_1 (p : ℕ) (hlo : 101 ≤ p) (hhi : p ≤ 125) : realCount 5 (p - 5) 6 p := by
  by_cases h0 : p ≤ 105; · exact r_101_105 p hlo h0
  by_cases h1 : p ≤ 110; · exact r_106_110 p (by omega) h1
  by_cases h2 : p ≤ 115; · exact r_111_115 p (by omega) h2
  by_cases h3 : p ≤ 120; · exact r_116_120 p (by omega) h3
  exact r_121_125 p (by omega) hhi

end Open100.Natural012
