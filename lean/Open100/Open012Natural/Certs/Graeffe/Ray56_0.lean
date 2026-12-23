import Open100.Open012Natural.Jacobi.GraeffeKurtz

/-!
# Certs.Graeffe.Ray56_0 — Graeffe–Kurtz certificate for (5,6), 6 ≤ p ≤ 100
-/

namespace Open100.Natural012
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

private lemma r_6_15 : ∀ p, 6 ≤ p → p ≤ 15 → realCount 5 (p - 5) 6 p := graeffe_kurtz_range 5 6 6 15 5 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma r_16_25 : ∀ p, 16 ≤ p → p ≤ 25 → realCount 5 (p - 5) 6 p := graeffe_kurtz_range 5 6 16 25 5 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma r_26_35 : ∀ p, 26 ≤ p → p ≤ 35 → realCount 5 (p - 5) 6 p := graeffe_kurtz_range 5 6 26 35 5 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma r_36_45 : ∀ p, 36 ≤ p → p ≤ 45 → realCount 5 (p - 5) 6 p := graeffe_kurtz_range 5 6 36 45 5 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma r_46_55 : ∀ p, 46 ≤ p → p ≤ 55 → realCount 5 (p - 5) 6 p := graeffe_kurtz_range 5 6 46 55 5 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma r_56_65 : ∀ p, 56 ≤ p → p ≤ 65 → realCount 5 (p - 5) 6 p := graeffe_kurtz_range 5 6 56 65 5 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma r_66_75 : ∀ p, 66 ≤ p → p ≤ 75 → realCount 5 (p - 5) 6 p := graeffe_kurtz_range 5 6 66 75 5 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma r_76_85 : ∀ p, 76 ≤ p → p ≤ 85 → realCount 5 (p - 5) 6 p := graeffe_kurtz_range 5 6 76 85 5 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma r_86_95 : ∀ p, 86 ≤ p → p ≤ 95 → realCount 5 (p - 5) 6 p := graeffe_kurtz_range 5 6 86 95 5 (by decide) (by decide) (by decide) (by decide +kernel)
private lemma r_96_100 : ∀ p, 96 ≤ p → p ≤ 100 → realCount 5 (p - 5) 6 p := graeffe_kurtz_range 5 6 96 100 5 (by decide) (by decide) (by decide) (by decide +kernel)

theorem ray56_0 (p : ℕ) (hlo : 6 ≤ p) (hhi : p ≤ 100) : realCount 5 (p - 5) 6 p := by
  by_cases h0 : p ≤ 15; · exact r_6_15 p hlo h0
  by_cases h1 : p ≤ 25; · exact r_16_25 p (by omega) h1
  by_cases h2 : p ≤ 35; · exact r_26_35 p (by omega) h2
  by_cases h3 : p ≤ 45; · exact r_36_45 p (by omega) h3
  by_cases h4 : p ≤ 55; · exact r_46_55 p (by omega) h4
  by_cases h5 : p ≤ 65; · exact r_56_65 p (by omega) h5
  by_cases h6 : p ≤ 75; · exact r_66_75 p (by omega) h6
  by_cases h7 : p ≤ 85; · exact r_76_85 p (by omega) h7
  by_cases h8 : p ≤ 95; · exact r_86_95 p (by omega) h8
  exact r_96_100 p (by omega) hhi

end Open100.Natural012
