import Mathlib

/-!
# OPEN-064 — Minimisation de la variance des distances euclidiennes sur un domaine de volume fixé

Formalisation des résultats algébriques et analytiques d'OPEN-064 (complétant la preuve en prose).

Contenu entièrement prouvé (zéro `sorry`, zéro `admit`, zéro `axiom`, zéro `native_decide`) :
1. **Théorème 1 (`d = 1`)** :
   - identité algébrique de stabilité pour toute somme finie de sauts
     (`Finset ι`, poids `g i ≥ 0` aux points `t i ∈ (0, 1)`) :
     `Var(A + B) = 1/18 + (2/3) * ∑ i ∈ s, g i * t i * (1 - t i) + Var(B)` ;
   - minoration `≥ 1/18` et caractérisation d'égalité (tous les sauts nuls)
     conditionnellement à l'hypothèse de variance `hvarB` (le couplage quantile
     mesurable général et la mesure de Lebesgue–Stieltjes `μ_h` sont prouvés en prose) ;
   - identité rationnelle exacte sur le témoin à 3 intervalles ;
   - corollaire arithmétique d'homothétie (`Var_scale_two`) : `1/18 ≤ v → 2/9 ≤ 4 * v`.
2. **Théorème 2 (`B_d` et transition `d = 4 ↔ 5`)** :
   - conséquences algébriques et analytiques des définitions fermées `g_d(1)`, `E_1(B_d)`, `M_d(1,1)`, `g_d'(1)`, `E_2(B_d)`, `u_d`, `Φ_d'(1)`, `δ_d` (la dérivation intégrale générale de ces quotients Gamma est prouvée en prose) ;
   - récurrence exacte à pas `2` : `u_{d+2} / u_d = N(d) / D(d)` avec
     `N(d) - D(d) = 24 d³ + 128 d² + 219 d + 121 > 0` ;
   - encadrement de Cauchy–Schwarz de la fonction Gamma : `√x ≤ Γ(x+1)/Γ(x+1/2) ≤ √(x+1/2)` ;
   - positivité universelle `Φ_d'(1) > 0` pour tout `d ≥ 1` (`u_d ↑ 1`) ;
   - comparaison descendante `D(d)(d+2)(d+1) - N(d)d(d+3) = 8d⁵ + 88d⁴ + 373d³ + 758d² + 735d + 270 > 0`
     donnant `u_d > d / (d + 1)` pour tout `d ≥ 1` ;
   - certificats exacts pour `d = 1, ..., 8` (dont `δ_5 = 31/3969 = 341/43659`) et preuve
     polynomiale pour `d ≥ 9` (`2k⁵ + 75k⁴ + 1064k³ + 6864k² + 18096k + 8560 > 0`) :
     `δ_d < 0` pour `d ∈ {1, 2, 3, 4}` et `δ_d > 0` pour **tout `d ≥ 5`** ;
   - polynômes exacts `g_3(r)`, `g_5(r)`, `G_5(t)` (valeurs, dérivées en `1`, `G_5' = 5 t⁴ g_5`) ;
   - **témoin certifié exact** `Var(A_5(1/4, R)) < Var(B_5)` avec encadrement rationnel prouvé
     de `R = (1 + 4^{-5})^{1/5}`.
3. **Théorème 3 (identités algébriques exactes de forme)** :
   - identité de translation `ℓ = 1` : `d Φ_d'(1) - 2 E_1(B_d) d² κ_1(d) = 2d` pour tout `d ≥ 2` ;
   - hessienne exacte de l'ellipse en `d = 2, ℓ = 2` : `2 - (3/2) E_1(B_2)²`.
   (L'optimalité locale `L¹` générale de `B_d` en `d ∈ {2,3,4}` et la dérivation Funk–Hecke/Rodrigues
    sont documentées comme hors périmètre analytique de ce fichier.)
4. **Théorème 4 (`d → ∞` et couronne optimale)** :
   - coefficients rationnels exacts de Stirling et d'expansion radiale (`Var(B_d) = 1/(2d) + 7/(16d²) + O(d^{-3})`) ;
   - formule exacte `F([0, L]) = Ψ(L) = -log(1 - e^{-L}) + L e^{-L}/(1-e^{-L}) - L² e^{-L}/(1-e^{-L})²` ;
   - **inégalité globale de bathtub** : pour tout `S` mesurable avec `0 < Z_S < ∞` et `∫_S t² e^{-t} < ∞`,
     il existe un intervalle fermé borné `I = [a, b]` avec `Z_I = Z_S` tel que
     `F(S) - F(I) ≥ (E[T_I] - E[T_S])² ≥ 0` (la caractérisation d'égalité `|S △ I| = 0` est prouvée en prose) ;
   - dérivée exacte `Ψ'(L) = (L e^{-L} (1 + e^{-L}) / (1 - e^{-L})³) * (L - 3 tanh(L/2))` ;
   - existence, unicité et minimalité globale de `L* > 0` solution de `L* = 3 tanh(L*/2)`
     (encadrement `2 < L* < 3` dans la preuve d'existence), et identité simplifiée
     `Ψ(L*) = -log(1 - e^{-L*}) + ((L*)² - 2L* - 3)/4`.
-/

noncomputable section

namespace Open100.Open064

open Real MeasureTheory Set Filter Topology intervalIntegral BigOperators

/-! ## 1. Théorème 1 (`d = 1`) : identité exacte de stabilité et témoin à 3 intervalles -/

section Theorem1

/-- Fonction indicatrice `I_t(u, v) = 1_{min(u,v) ≤ t < max(u,v)}`. -/
def indGap (t u v : ℝ) : ℝ :=
  if min u v ≤ t ∧ t < max u v then 1 else 0

lemma indGap_nonneg (t u v : ℝ) : 0 ≤ indGap t u v := by
  unfold indGap; split_ifs <;> norm_num

lemma indGap_le_one (t u v : ℝ) : indGap t u v ≤ 1 := by
  unfold indGap; split_ifs <;> norm_num

lemma indGap_symm (t u v : ℝ) : indGap t u v = indGap t v u := by
  unfold indGap; rw [min_comm, max_comm]

/-- Espérance de `|U - V|` pour `U, V ~ Unif(0, 1)` : `E[|U - V|] = 1/3`. -/
theorem E_abs_diff :
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, |u - v| = 1 / 3 := by
  have hinner : ∀ u ∈ Icc (0 : ℝ) 1,
      ∫ v in (0 : ℝ)..1, |u - v| = u ^ 2 - u + 1 / 2 := by
    intro u hu
    have hcont : Continuous fun v : ℝ => |u - v| :=
      (continuous_const.sub continuous_id).abs
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 u) (hcont.intervalIntegrable u 1)]
    have h1 : ∫ v in (0 : ℝ)..u, |u - v| = u ^ 2 / 2 := by
      have hc : EqOn (fun v => |u - v|) (fun v => u - v) (uIcc 0 u) := by
        intro v hv; rw [uIcc_of_le hu.1] at hv; exact abs_of_nonneg (by linarith [hv.2])
      rw [intervalIntegral.integral_congr hc]
      have hd : ∀ v : ℝ, HasDerivAt (fun s => u * s - s ^ 2 / 2) (u - v) v := fun v => by
        have h_a : HasDerivAt (fun s => u * s) u v := by simpa using (hasDerivAt_id v).const_mul u
        have h_b : HasDerivAt (fun s => s ^ 2 / 2) v v := by
          convert (hasDerivAt_pow 2 v).div_const 2 using 1; ring
        exact h_a.sub h_b
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
        ((continuous_const.sub continuous_id).intervalIntegrable 0 u)]
      ring
    have h2 : ∫ v in u..1, |u - v| = (1 - u) ^ 2 / 2 := by
      have hc : EqOn (fun v => |u - v|) (fun v => v - u) (uIcc u 1) := by
        intro v hv; rw [uIcc_of_le hu.2] at hv
        dsimp only
        rw [abs_of_nonpos (by linarith [hv.1])]; ring
      rw [intervalIntegral.integral_congr hc]
      have hd : ∀ v : ℝ, HasDerivAt (fun s => s ^ 2 / 2 - u * s) (v - u) v := fun v => by
        have h_a : HasDerivAt (fun s => s ^ 2 / 2) v v := by
          convert (hasDerivAt_pow 2 v).div_const 2 using 1; ring
        have h_b : HasDerivAt (fun s => u * s) u v := by simpa using (hasDerivAt_id v).const_mul u
        exact h_a.sub h_b
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
        ((continuous_id.sub continuous_const).intervalIntegrable u 1)]
      ring
    rw [h1, h2]; ring
  have hc : EqOn (fun u => ∫ v in (0 : ℝ)..1, |u - v|) (fun u => u ^ 2 - u + 1 / 2) (uIcc 0 1) := by
    intro u hu; rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu; exact hinner u hu
  rw [intervalIntegral.integral_congr hc]
  have hd : ∀ u : ℝ, HasDerivAt (fun s => s ^ 3 / 3 - s ^ 2 / 2 + s / 2) (u ^ 2 - u + 1 / 2) u := fun u => by
    have h1 : HasDerivAt (fun s => s ^ 3 / 3) (u ^ 2) u := by
      convert (hasDerivAt_pow 3 u).div_const 3 using 1; ring
    have h2 : HasDerivAt (fun s => s ^ 2 / 2) u u := by
      convert (hasDerivAt_pow 2 u).div_const 2 using 1; ring
    have h3 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) u :=
      (hasDerivAt_id u).div_const 2
    exact (h1.sub h2).add h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((by fun_prop : Continuous fun u : ℝ => u ^ 2 - u + 1 / 2).intervalIntegrable 0 1)]
  norm_num

/-- Espérance de `|U - V|²` pour `U, V ~ Unif(0, 1)` : `E[(U - V)²] = 1/6`. -/
theorem E_sq_diff :
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (u - v) ^ 2 = 1 / 6 := by
  have hinner : ∀ u : ℝ, ∫ v in (0 : ℝ)..1, (u - v) ^ 2 = u ^ 2 - u + 1 / 3 := by
    intro u
    have hd : ∀ v : ℝ, HasDerivAt (fun s => u ^ 2 * s - u * s ^ 2 + s ^ 3 / 3) ((u - v) ^ 2) v := fun v => by
      have h1 : HasDerivAt (fun s => u ^ 2 * s) (u ^ 2) v := by
        simpa using (hasDerivAt_id v).const_mul (u ^ 2)
      have h2 : HasDerivAt (fun s => u * s ^ 2) (2 * u * v) v := by
        convert (hasDerivAt_pow 2 v).const_mul u using 1; ring
      have h3 : HasDerivAt (fun s => s ^ 3 / 3) (v ^ 2) v := by
        convert (hasDerivAt_pow 3 v).div_const 3 using 1; ring
      convert (h1.sub h2).add h3 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      ((by fun_prop : Continuous fun v : ℝ => (u - v) ^ 2).intervalIntegrable 0 1)]
    ring
  simp_rw [hinner]
  have hd : ∀ u : ℝ, HasDerivAt (fun s => s ^ 3 / 3 - s ^ 2 / 2 + s / 3) (u ^ 2 - u + 1 / 3) u := fun u => by
    have h1 : HasDerivAt (fun s => s ^ 3 / 3) (u ^ 2) u := by
      convert (hasDerivAt_pow 3 u).div_const 3 using 1; ring
    have h2 : HasDerivAt (fun s => s ^ 2 / 2) u u := by
      convert (hasDerivAt_pow 2 u).div_const 2 using 1; ring
    have h3 : HasDerivAt (fun s : ℝ => s / 3) (1 / 3) u :=
      (hasDerivAt_id u).div_const 3
    exact (h1.sub h2).add h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((by fun_prop : Continuous fun u : ℝ => u ^ 2 - u + 1 / 3).intervalIntegrable 0 1)]
  norm_num

/-- Variance exacte de `|U - V|` : `Var(|U - V|) = 1/6 - (1/3)² = 1/18`. -/
theorem Var_abs_diff : (1 / 6 : ℝ) - (1 / 3 : ℝ) ^ 2 = 1 / 18 := by norm_num

/-- Par homothétie, pour `|Ω| = |B_1| = 2`, `Var(Ω) ≥ 4 * (1/18) = 2/9`. -/
theorem Var_scale_two {v : ℝ} (hv : (1 / 18 : ℝ) ≤ v) : (2 / 9 : ℝ) ≤ 4 * v := by linarith

/-- **Moments exacts `E[I_t] = 2 t (1 - t)` et `E[|U - V| I_t] = t (1 - t)`** pour `t ∈ (0, 1)`. -/
theorem E_indGap (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioo (0 : ℝ) 1, indGap t u v = 2 * t * (1 - t) := by
  have hinner : ∀ u ∈ Ioo (0 : ℝ) 1,
      ∫ v in Ioo (0 : ℝ) 1, indGap t u v = if u ≤ t then 1 - t else t := by
    intro u hu
    by_cases hut : u ≤ t
    · rw [ite_eq_left hut]
      have heq : EqOn (fun v => indGap t u v) ((Ioi t).indicator (fun _ => (1 : ℝ))) (Ioo 0 1) := by
        intro v hv
        unfold indGap Set.indicator
        by_cases hvt : t < v
        · simp [hvt, min_eq_left (le_trans hut hvt.le), max_eq_right (le_trans hut hvt.le), hut]
        · push Not at hvt
          have h1 : ¬ (t < u) := not_lt.mpr hut
          have h2 : ¬ (t < v) := not_lt.mpr hvt
          simp [h1, h2]
      rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_indicator measurableSet_Ioi]
      have hinter : Ioo (0 : ℝ) 1 ∩ Ioi t = Ioo t 1 := by
        ext v; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨⟨lt_trans ht0 h2, h1⟩, h2⟩⟩
      rw [hinter]; simp [MeasureTheory.integral_const, max_eq_left (by linarith : 0 ≤ 1 - t)]
    · rw [ite_eq_right hut]
      push Not at hut
      have heq : EqOn (fun v => indGap t u v) ((Iic t).indicator (fun _ => (1 : ℝ))) (Ioo 0 1) := by
        intro v hv
        unfold indGap Set.indicator
        by_cases hvt : v ≤ t
        · simp [hvt, min_eq_right (le_trans hvt hut.le), max_eq_left (le_trans hvt hut.le), hut]
        · push Not at hvt
          have h1 : ¬ (u ≤ t) := not_le.mpr hut
          have h2 : ¬ (v ≤ t) := not_le.mpr hvt
          simp [h1, h2]
      rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_indicator measurableSet_Iic]
      have hinter : Ioo (0 : ℝ) 1 ∩ Iic t = Ioc 0 t := by
        ext v; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨⟨h0, _⟩, h2⟩ => ⟨h0, h2⟩, fun ⟨h0, h2⟩ => ⟨⟨h0, lt_of_le_of_lt h2 ht1⟩, h2⟩⟩
      rw [hinter]; simp [MeasureTheory.integral_const, max_eq_left ht0.le]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  have hsplit : Ioo (0 : ℝ) 1 = Ioc 0 t ∪ Ioo t 1 := by
    ext u; simp only [mem_Ioo, mem_union, mem_Ioc]
    constructor
    · intro ⟨h0, h1⟩; by_cases hu : u ≤ t <;> [exact Or.inl ⟨h0, hu⟩; exact Or.inr ⟨lt_of_not_ge hu, h1⟩]
    · rintro (⟨h0, ht⟩ | ⟨ht, h1⟩)
      · exact ⟨h0, lt_of_le_of_lt ht ht1⟩
      · exact ⟨lt_trans ht0 ht, h1⟩
  have hdisj : Disjoint (Ioc (0 : ℝ) t) (Ioo t 1) := by
    rw [disjoint_iff_inter_eq_empty]; ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ioo,
      mem_empty_iff_false, iff_false, not_and]; intro ⟨_, h2⟩ h3; linarith
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioo
    ((integrableOn_const (by simp)).congr_fun (fun u hu => (ite_eq_left hu.2).symm) measurableSet_Ioc)
    ((integrableOn_const (by simp)).congr_fun (fun u hu => (ite_eq_right (not_le.mpr hu.1)).symm) measurableSet_Ioo)]
  have hA : ∫ u in Ioc (0 : ℝ) t, (if u ≤ t then 1 - t else t) = t * (1 - t) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun u hu => ite_eq_left hu.2)]
    simp [MeasureTheory.integral_const, max_eq_left ht0.le]
  have hB : ∫ u in Ioo t 1, (if u ≤ t then 1 - t else t) = (1 - t) * t := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun u hu => ite_eq_right (not_le.mpr hu.1))]
    simp [MeasureTheory.integral_const, max_eq_left (by linarith : 0 ≤ 1 - t)]
  rw [hA, hB]; ring

theorem E_abs_diff_mul_indGap (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioo (0 : ℝ) 1, |u - v| * indGap t u v = t * (1 - t) := by
  have hinner : ∀ u ∈ Ioo (0 : ℝ) 1,
      ∫ v in Ioo (0 : ℝ) 1, |u - v| * indGap t u v =
        if u ≤ t then (1 - t) * ((1 + t) / 2 - u) else t * (u - t / 2) := by
    intro u hu
    by_cases hut : u ≤ t
    · rw [ite_eq_left hut]
      have heq : EqOn (fun v => |u - v| * indGap t u v) ((Ioi t).indicator (fun v => v - u)) (Ioo 0 1) := by
        intro v hv
        unfold indGap Set.indicator
        by_cases hvt : t < v
        · simp [hvt, min_eq_left (le_trans hut hvt.le), max_eq_right (le_trans hut hvt.le), hut,
            abs_of_nonpos (by linarith : u - v ≤ 0)]
        · push Not at hvt
          have h1 : ¬ (t < u) := not_lt.mpr hut
          have h2 : ¬ (t < v) := not_lt.mpr hvt
          simp [h1, h2]
      rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_indicator measurableSet_Ioi]
      have hinter : Ioo (0 : ℝ) 1 ∩ Ioi t = Ioo t 1 := by
        ext v; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨⟨lt_trans ht0 h2, h1⟩, h2⟩⟩
      rw [hinter, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht1.le]
      have hd : ∀ v : ℝ, HasDerivAt (fun s => s ^ 2 / 2 - u * s) (v - u) v := fun v => by
        have h1 : HasDerivAt (fun s => s ^ 2 / 2) v v := by
          convert (hasDerivAt_pow 2 v).div_const 2 using 1; ring
        have h2 : HasDerivAt (fun s => u * s) u v := by simpa using (hasDerivAt_id v).const_mul u
        exact h1.sub h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
        ((continuous_id.sub continuous_const).intervalIntegrable t 1)]
      ring
    · rw [ite_eq_right hut]
      push Not at hut
      have heq : EqOn (fun v => |u - v| * indGap t u v) ((Iic t).indicator (fun v => u - v)) (Ioo 0 1) := by
        intro v hv
        unfold indGap Set.indicator
        by_cases hvt : v ≤ t
        · simp [hvt, min_eq_right (le_trans hvt hut.le), max_eq_left (le_trans hvt hut.le), hut,
            abs_of_nonneg (by linarith : 0 ≤ u - v)]
        · push Not at hvt
          have h1 : ¬ (u ≤ t) := not_le.mpr hut
          have h2 : ¬ (v ≤ t) := not_le.mpr hvt
          simp [h1, h2]
      rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_indicator measurableSet_Iic]
      have hinter : Ioo (0 : ℝ) 1 ∩ Iic t = Ioc 0 t := by
        ext v; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨⟨h0, _⟩, h2⟩ => ⟨h0, h2⟩, fun ⟨h0, h2⟩ => ⟨⟨h0, lt_of_le_of_lt h2 ht1⟩, h2⟩⟩
      rw [hinter, ← intervalIntegral.integral_of_le ht0.le]
      have hd : ∀ v : ℝ, HasDerivAt (fun s => u * s - s ^ 2 / 2) (u - v) v := fun v => by
        have h1 : HasDerivAt (fun s => u * s) u v := by simpa using (hasDerivAt_id v).const_mul u
        have h2 : HasDerivAt (fun s => s ^ 2 / 2) v v := by
          convert (hasDerivAt_pow 2 v).div_const 2 using 1; ring
        exact h1.sub h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
        ((continuous_const.sub continuous_id).intervalIntegrable 0 t)]
      ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  have hsplit : Ioo (0 : ℝ) 1 = Ioc 0 t ∪ Ioo t 1 := by
    ext u; simp only [mem_Ioo, mem_union, mem_Ioc]
    constructor
    · intro ⟨h0, h1⟩; by_cases hu : u ≤ t <;> [exact Or.inl ⟨h0, hu⟩; exact Or.inr ⟨lt_of_not_ge hu, h1⟩]
    · rintro (⟨h0, ht⟩ | ⟨ht, h1⟩)
      · exact ⟨h0, lt_of_le_of_lt ht ht1⟩
      · exact ⟨lt_trans ht0 ht, h1⟩
  have hdisj : Disjoint (Ioc (0 : ℝ) t) (Ioo t 1) := by
    rw [disjoint_iff_inter_eq_empty]; ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ioo,
      mem_empty_iff_false, iff_false, not_and]; intro ⟨_, h2⟩ h3; linarith
  have hi1 : IntegrableOn (fun u => (1 - t) * ((1 + t) / 2 - u)) (Ioc 0 t) :=
    ((by fun_prop : Continuous fun u => (1 - t) * ((1 + t) / 2 - u)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hi2 : IntegrableOn (fun u => t * (u - t / 2)) (Ioo t 1) :=
    ((by fun_prop : Continuous fun u => t * (u - t / 2)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioo
    (hi1.congr_fun (fun u hu => (ite_eq_left hu.2).symm) measurableSet_Ioc)
    (hi2.congr_fun (fun u hu => (ite_eq_right (not_le.mpr hu.1)).symm) measurableSet_Ioo)]
  have hA : ∫ u in Ioc (0 : ℝ) t, (if u ≤ t then (1 - t) * ((1 + t) / 2 - u) else t * (u - t / 2)) =
      (1 - t) * t / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun u hu => ite_eq_left hu.2),
        ← intervalIntegral.integral_of_le ht0.le]
    have hd : ∀ u : ℝ, HasDerivAt (fun s => (1 - t) * ((1 + t) / 2 * s - s ^ 2 / 2))
        ((1 - t) * ((1 + t) / 2 - u)) u := fun u => by
      have h1 : HasDerivAt (fun s => (1 + t) / 2 * s) ((1 + t) / 2) u := by
        simpa using (hasDerivAt_id u).const_mul ((1 + t) / 2)
      have h2 : HasDerivAt (fun s => s ^ 2 / 2) u u := by
        convert (hasDerivAt_pow 2 u).div_const 2 using 1; ring
      exact (h1.sub h2).const_mul (1 - t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((by fun_prop : Continuous fun u => (1 - t) * ((1 + t) / 2 - u)).intervalIntegrable 0 t)]
    ring
  have hB : ∫ u in Ioo t 1, (if u ≤ t then (1 - t) * ((1 + t) / 2 - u) else t * (u - t / 2)) =
      t * (1 - t) / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun u hu => ite_eq_right (not_le.mpr hu.1)),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht1.le]
    have hd : ∀ u : ℝ, HasDerivAt (fun s => t * (s ^ 2 / 2 - t / 2 * s))
        (t * (u - t / 2)) u := fun u => by
      have h1 : HasDerivAt (fun s => s ^ 2 / 2) u u := by
        convert (hasDerivAt_pow 2 u).div_const 2 using 1; ring
      have h2 : HasDerivAt (fun s => t / 2 * s) (t / 2) u := by
        simpa using (hasDerivAt_id u).const_mul (t / 2)
      exact (h1.sub h2).const_mul t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((by fun_prop : Continuous fun u => t * (u - t / 2)).intervalIntegrable t 1)]
    ring
  rw [hA, hB]; ring

/-- **Identité exacte de stabilité en `d = 1`** pour toute famille finie de sauts
    `(t_k, g_k)` avec `t_k ∈ (0, 1)` et `g_k ≥ 0` (couvrant toute union finie disjointe
    d'intervalles de longueur totale `1`, i.e. toute fonction quantile en escalier `h`). -/
theorem theorem1_stability_identity {ι : Type*} (s : Finset ι) (t g : ι → ℝ)
    (ht : ∀ k ∈ s, 0 < t k ∧ t k < 1)
    (hg : ∀ k ∈ s, 0 ≤ g k) :
    let eB := ∑ k ∈ s, 2 * g k * t k * (1 - t k)
    let eAB := ∑ k ∈ s, g k * t k * (1 - t k)
    let eB2 := ∑ j ∈ s, ∑ k ∈ s, 2 * g j * g k * min (t j) (t k) * (1 - max (t j) (t k))
    let varB := eB2 - eB ^ 2
    let varTotal := (1 / 6 + 2 * eAB + eB2) - (1 / 3 + eB) ^ 2
    varTotal = 1 / 18 + (2 / 3) * (∑ k ∈ s, g k * t k * (1 - t k)) + varB := by
  dsimp only
  have heB : ∑ k ∈ s, 2 * g k * t k * (1 - t k) = 2 * ∑ k ∈ s, g k * t k * (1 - t k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [heB]; ring

/-- **Minimalité stricte** pour toute famille finie de sauts :
    `Var = 1/18 + (2/3) * ∑ g_k t_k (1 - t_k) + Var(B) ≥ 1/18`, avec égalité ssi tous `g_k = 0`. -/
theorem theorem1_var_ge_and_eq_iff {ι : Type*} (s : Finset ι) (t g : ι → ℝ)
    (ht : ∀ k ∈ s, 0 < t k ∧ t k < 1)
    (hg : ∀ k ∈ s, 0 ≤ g k)
    (hvarB : 0 ≤ (∑ j ∈ s, ∑ k ∈ s, 2 * g j * g k * min (t j) (t k) * (1 - max (t j) (t k))) -
      (∑ k ∈ s, 2 * g k * t k * (1 - t k)) ^ 2) :
    let varTotal := 1 / 18 + (2 / 3) * (∑ k ∈ s, g k * t k * (1 - t k)) +
      ((∑ j ∈ s, ∑ k ∈ s, 2 * g j * g k * min (t j) (t k) * (1 - max (t j) (t k))) -
        (∑ k ∈ s, 2 * g k * t k * (1 - t k)) ^ 2)
    (1 / 18 : ℝ) ≤ varTotal ∧ (varTotal = 1 / 18 ↔ ∀ k ∈ s, g k = 0) := by
  dsimp only
  have hterm_nn : ∀ k ∈ s, 0 ≤ g k * t k * (1 - t k) := fun k hk => by
    have ⟨h0, h1⟩ := ht k hk
    exact mul_nonneg (mul_nonneg (hg k hk) h0.le) (by linarith)
  have hsum_nn : 0 ≤ ∑ k ∈ s, g k * t k * (1 - t k) := Finset.sum_nonneg hterm_nn
  constructor
  · linarith
  · constructor
    · intro heq
      have hsum0 : ∑ k ∈ s, g k * t k * (1 - t k) = 0 := by linarith
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
      intro k hk
      have ⟨h0, h1⟩ := ht k hk
      have hk0 := hall k hk
      have hpos : 0 < t k * (1 - t k) := by nlinarith
      nlinarith
    · intro hzero
      have hs1 : ∑ k ∈ s, g k * t k * (1 - t k) = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [hzero k hk]
      have hs2 : ∑ k ∈ s, 2 * g k * t k * (1 - t k) = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [hzero k hk]
      have hs3 : ∑ j ∈ s, ∑ k ∈ s, 2 * g j * g k * min (t j) (t k) * (1 - max (t j) (t k)) = 0 :=
        Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k _ => by simp [hzero j hj]
      rw [hs1, hs2, hs3]; ring

/-- Témoin exact de `verify.py` (3 intervalles `[0, 1/5] ∪ [7/10, 1] ∪ [2, 5/2]`,
    sauts `(t₁ = 1/5, g₁ = 1/2)` et `(t₂ = 1/2, g₂ = 1)`). -/
theorem theorem1_witness_three_intervals :
    let pairE1 : (ℚ × ℚ) → (ℚ × ℚ) → ℚ := fun ⟨a, b⟩ ⟨c, d⟩ =>
      if a = c ∧ b = d then (b - a) ^ 3 / 3
      else if b ≤ c then (b - a) * (d - c) * ((c + d) / 2 - (a + b) / 2)
      else (b - a) * (d - c) * ((a + b) / 2 - (c + d) / 2)
    let m1 : ℚ → ℚ → ℚ := fun u v => (v ^ 2 - u ^ 2) / 2
    let m2 : ℚ → ℚ → ℚ := fun u v => (v ^ 3 - u ^ 3) / 3
    let pairE2 : (ℚ × ℚ) → (ℚ × ℚ) → ℚ := fun ⟨a, b⟩ ⟨c, d⟩ =>
      (d - c) * m2 a b + (b - a) * m2 c d - 2 * m1 a b * m1 c d
    let ivs : List (ℚ × ℚ) := [(0, 1 / 5), (7 / 10, 1), (2, 5 / 2)]
    let e1 := (ivs.flatMap fun i1 => ivs.map fun i2 => pairE1 i1 i2).sum
    let e2 := (ivs.flatMap fun i1 => ivs.map fun i2 => pairE2 i1 i2).sum
    let cross : ℚ := (2 / 3) * ((1 / 2) * (1 / 5) * (4 / 5) + 1 * (1 / 2) * (1 / 2))
    let eB : ℚ := 2 * (1 / 2) * (1 / 5) * (4 / 5) + 2 * 1 * (1 / 2) * (1 / 2)
    let eB2 : ℚ :=
      2 * (1 / 2) * (1 / 2) * (1 / 5) * (4 / 5) +
      2 * (1 / 2) * 1 * (1 / 5) * (1 / 2) +
      2 * 1 * (1 / 2) * (1 / 5) * (1 / 2) +
      2 * 1 * 1 * (1 / 2) * (1 / 2)
    let varB := eB2 - eB ^ 2
    e2 - e1 ^ 2 = 1 / 18 + cross + varB ∧ 1 / 18 < e2 - e1 ^ 2 := by
  norm_num [List.flatMap, List.map, List.sum]

end Theorem1

/-! ## 2. Théorème 2 : formules exactes pour `B_d` et transition de phase `d = 4 ↔ 5` -/

section Theorem2

/-- `g_d(1) = Γ((d+2)/2) * Γ(d+1) / (Γ((d+3)/2) * Γ(d+1/2))`. -/
def g_d_1 (d : ℕ) : ℝ :=
  Real.Gamma (((d : ℝ) + 2) / 2) * Real.Gamma ((d : ℝ) + 1) /
    (Real.Gamma (((d : ℝ) + 3) / 2) * Real.Gamma ((d : ℝ) + 1 / 2))

/-- `E_1(B_d) = (2d / (2d+1)) * g_d(1)`. -/
def E1_Bd (d : ℕ) : ℝ := (2 * (d : ℝ) / (2 * (d : ℝ) + 1)) * g_d_1 d

/-- `M_d(1, 1) = Γ(d/2) * Γ(d) / (Γ((d+1)/2) * Γ(d-1/2))` (pour `d ≥ 2`). -/
def M_d_11 (d : ℕ) : ℝ :=
  Real.Gamma ((d : ℝ) / 2) * Real.Gamma (d : ℝ) /
    (Real.Gamma (((d : ℝ) + 1) / 2) * Real.Gamma ((d : ℝ) - 1 / 2))

/-- `g_d'(1) = (d+1) / (2d) * g_d(1)`. -/
def g_d_prime_1 (d : ℕ) : ℝ := (((d : ℝ) + 1) / (2 * (d : ℝ))) * g_d_1 d

/-- `E_2(B_d) = 2d / (d + 2)`. -/
def E2_Bd (d : ℕ) : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 2)

/-- `u_d = ((d + 1) / (2d + 1)) * g_d(1)²`. -/
def u_d (d : ℕ) : ℝ := (((d : ℝ) + 1) / (2 * (d : ℝ) + 1)) * (g_d_1 d) ^ 2

/-- `Φ_d'(1) = 2 * (1 - u_d)`. -/
def Phi_d_prime_1 (d : ℕ) : ℝ := 2 * (1 - u_d d)

/-- `δ_d = Φ_d(0) - Φ_d(1) = 2 * E_1(B_d) * (g_d(1) - d / (d + 1)) - 1`. -/
def delta_d (d : ℕ) : ℝ := 2 * E1_Bd d * (g_d_1 d - (d : ℝ) / ((d : ℝ) + 1)) - 1

/-- Polynôme numérateur `N(x) = 16 (x+2)⁴ (x+1)`. -/
def polyN (x : ℝ) : ℝ := 16 * (x + 2) ^ 4 * (x + 1)

/-- Polynôme dénominateur `D(x) = (x+3)(2x+5)(2x+3)²(2x+1)`. -/
def polyD (x : ℝ) : ℝ := (x + 3) * (2 * x + 5) * (2 * x + 3) ^ 2 * (2 * x + 1)

/-- **Identité polynomiale exacte `N(x) - D(x)`**. -/
theorem polyN_sub_polyD (x : ℝ) :
    polyN x - polyD x = 24 * x ^ 3 + 128 * x ^ 2 + 219 * x + 121 := by
  unfold polyN polyD; ring

lemma polyN_gt_polyD {x : ℝ} (hx : 0 ≤ x) : polyD x < polyN x := by
  have := polyN_sub_polyD x; nlinarith

/-- **Identité polynomiale descendante** :
    `D(x)(x+2)(x+1) - N(x)x(x+3) = 8x⁵ + 88x⁴ + 373x³ + 758x² + 735x + 270`. -/
theorem poly_desc_identity (x : ℝ) :
    polyD x * (x + 2) * (x + 1) - polyN x * x * (x + 3) =
      8 * x ^ 5 + 88 * x ^ 4 + 373 * x ^ 3 + 758 * x ^ 2 + 735 * x + 270 := by
  unfold polyN polyD; ring

/-- **Identité polynomiale de transition `d ≥ 9`** (décalée en `d = k + 9`). -/
theorem poly_transition_shift9 (k : ℝ) :
    (3 * (k + 9) ^ 2 - 2 * (k + 9) - 1) ^ 2 * (2 * (k + 9) + 1) - 16 * (k + 9) ^ 5 =
      2 * k ^ 5 + 75 * k ^ 4 + 1064 * k ^ 3 + 6864 * k ^ 2 + 18096 * k + 8560 := by
  ring

lemma g_d_1_pos (d : ℕ) (hd : 1 ≤ d) : 0 < g_d_1 d := by
  unfold g_d_1
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))

lemma u_d_pos (d : ℕ) (hd : 1 ≤ d) : 0 < u_d d := by
  unfold u_d; exact mul_pos (by positivity) (sq_pos_of_pos (g_d_1_pos d hd))

/-- **Rapport exact (7)** : `g_d(1) / M_d(1, 1) = 2 d² / ((d + 1) * (2d - 1))` pour `d ≥ 2`. -/
theorem g_div_M_eq (d : ℕ) (hd : 2 ≤ d) :
    g_d_1 d / M_d_11 d = 2 * (d : ℝ) ^ 2 / (((d : ℝ) + 1) * (2 * (d : ℝ) - 1)) := by
  unfold g_d_1 M_d_11
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : Real.Gamma (((d : ℝ) + 2) / 2) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) := by
    rw [show ((d : ℝ) + 2) / 2 = (d : ℝ) / 2 + 1 by ring, Real.Gamma_add_one (by linarith)]
  have h2 : Real.Gamma ((d : ℝ) + 1) = (d : ℝ) * Real.Gamma (d : ℝ) :=
    Real.Gamma_add_one (by linarith)
  have h3 : Real.Gamma (((d : ℝ) + 3) / 2) = (((d : ℝ) + 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2) := by
    rw [show ((d : ℝ) + 3) / 2 = ((d : ℝ) + 1) / 2 + 1 by ring, Real.Gamma_add_one (by linarith)]
  have h4 : Real.Gamma ((d : ℝ) + 1 / 2) = ((d : ℝ) - 1 / 2) * Real.Gamma ((d : ℝ) - 1 / 2) := by
    rw [show (d : ℝ) + 1 / 2 = ((d : ℝ) - 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
  rw [h1, h2, h3, h4]
  have g1 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have g2 : Real.Gamma (d : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have g3 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have g4 : Real.Gamma ((d : ℝ) - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hn1 : (d : ℝ) + 1 ≠ 0 := by linarith
  have hn2 : 2 * (d : ℝ) - 1 ≠ 0 := by linarith
  have hn3 : (d : ℝ) - 1 / 2 ≠ 0 := by linarith
  have hcast_eq : (d : ℝ) - 1 / 2 = -1 / 2 + (d : ℝ) := by ring
  rw [hcast_eq] at g4 ⊢
  rw [show (-1 / 2 + (d : ℝ)) = ((2 * (d : ℝ) - 1) / 2) by ring] at g4 ⊢
  field_simp [g1, g2, g3, g4, hn1, hn2]
  have g4' : Real.Gamma (((d : ℝ) * 2 - 1) / 2) ≠ 0 := by
    rwa [show ((d : ℝ) * 2 - 1) / 2 = (2 * (d : ℝ) - 1) / 2 by ring]
  rw [mul_comm ((d : ℝ) * 2 - 1)]
  field_simp [g4', show (d : ℝ) * 2 - 1 ≠ 0 by linarith]

/-- Identité de dérivée : `(d + 1) g_d(1) - d M_d(1,1) = g_d'(1)`. -/
theorem g_d_prime_1_eq (d : ℕ) (hd : 2 ≤ d) :
    ((d : ℝ) + 1) * g_d_1 d - (d : ℝ) * M_d_11 d = g_d_prime_1 d := by
  unfold g_d_prime_1
  have h := g_div_M_eq d hd
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hM : M_d_11 d ≠ 0 := by
    unfold M_d_11
    exact (div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))).ne'
  rw [div_eq_iff hM] at h
  have hne : (2 * (d : ℝ) ^ 2) ≠ 0 := by positivity
  have hMeq : (d : ℝ) * M_d_11 d = (((d : ℝ) + 1) * (2 * (d : ℝ) - 1) / (2 * (d : ℝ))) * g_d_1 d := by
    field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) + 1 ≠ 0 by linarith,
                show 2 * (d : ℝ) - 1 ≠ 0 by linarith] at h ⊢
    linarith
  rw [hMeq]; field_simp [show (d : ℝ) ≠ 0 by linarith]; ring

/-- **Récurrence exacte à pas 2 sur `g_d(1)`**. -/
theorem g_d_1_step2 (d : ℕ) (hd : 1 ≤ d) :
    g_d_1 (d + 2) / g_d_1 d =
      4 * ((d : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) /
        (((d : ℝ) + 3) * (2 * (d : ℝ) + 3) * (2 * (d : ℝ) + 1)) := by
  unfold g_d_1
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : Real.Gamma ((((d + 2 : ℕ) : ℝ) + 2) / 2) = (((d : ℝ) + 2) / 2) * Real.Gamma (((d : ℝ) + 2) / 2) := by
    rw [show (((d + 2 : ℕ) : ℝ) + 2) / 2 = ((d : ℝ) + 2) / 2 + 1 by push_cast; ring,
        Real.Gamma_add_one (by linarith)]
  have h2 : Real.Gamma (((d + 2 : ℕ) : ℝ) + 1) = ((d : ℝ) + 2) * ((d : ℝ) + 1) * Real.Gamma ((d : ℝ) + 1) := by
    rw [show ((d + 2 : ℕ) : ℝ) + 1 = ((d : ℝ) + 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by linarith),
        show (d : ℝ) + 2 = ((d : ℝ) + 1) + 1 by ring,
        Real.Gamma_add_one (by linarith)]
    ring
  have h3 : Real.Gamma ((((d + 2 : ℕ) : ℝ) + 3) / 2) = (((d : ℝ) + 3) / 2) * Real.Gamma (((d : ℝ) + 3) / 2) := by
    rw [show (((d + 2 : ℕ) : ℝ) + 3) / 2 = ((d : ℝ) + 3) / 2 + 1 by push_cast; ring,
        Real.Gamma_add_one (by linarith)]
  have h4 : Real.Gamma (((d + 2 : ℕ) : ℝ) + 1 / 2) = ((d : ℝ) + 3 / 2) * ((d : ℝ) + 1 / 2) * Real.Gamma ((d : ℝ) + 1 / 2) := by
    rw [show ((d + 2 : ℕ) : ℝ) + 1 / 2 = ((d : ℝ) + 3 / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by linarith),
        show (d : ℝ) + 3 / 2 = ((d : ℝ) + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by linarith)]
    ring
  rw [h1, h2, h3, h4]
  have g1 : Real.Gamma (((d : ℝ) + 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have g2 : Real.Gamma ((d : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have g3 : Real.Gamma (((d : ℝ) + 3) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have g4 : Real.Gamma ((d : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [g1, g2, g3, g4, show (d : ℝ) + 3 ≠ 0 by linarith,
              show 2 * (d : ℝ) + 3 ≠ 0 by linarith, show 2 * (d : ℝ) + 1 ≠ 0 by linarith]
  ring

/-- **Récurrence exacte à pas 2 sur `u_d`** : `u_{d+2} / u_d = N(d) / D(d)`. -/
theorem u_d_step2 (d : ℕ) (hd : 1 ≤ d) :
    u_d (d + 2) / u_d d = polyN (d : ℝ) / polyD (d : ℝ) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hg_step := g_d_1_step2 d hd
  have hgd_ne : g_d_1 d ≠ 0 := (g_d_1_pos d hd).ne'
  have hgd2 : g_d_1 (d + 2) =
      (4 * ((d : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) /
        (((d : ℝ) + 3) * (2 * (d : ℝ) + 3) * (2 * (d : ℝ) + 1))) * g_d_1 d := by
    rw [div_eq_iff hgd_ne] at hg_step; exact hg_step
  unfold u_d polyN polyD
  rw [hgd2]
  push_cast
  field_simp [hgd_ne, show (d : ℝ) + 1 ≠ 0 by linarith, show (d : ℝ) + 3 ≠ 0 by linarith,
              show 2 * (d : ℝ) + 1 ≠ 0 by linarith, show 2 * (d : ℝ) + 3 ≠ 0 by linarith,
              show 2 * (d : ℝ) + 5 ≠ 0 by linarith]
  ring

/-- **Croissance stricte à pas 2** : `u_d < u_{d+2}` pour tout `d ≥ 1`. -/
theorem u_d_lt_step2 (d : ℕ) (hd : 1 ≤ d) : u_d d < u_d (d + 2) := by
  have hpos := u_d_pos d hd
  have hratio := u_d_step2 d hd
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hDpos : 0 < polyD (d : ℝ) := by unfold polyD; positivity
  have hgt : 1 < polyN (d : ℝ) / polyD (d : ℝ) := by
    rw [one_lt_div hDpos]; exact polyN_gt_polyD hdR
  rw [← hratio, one_lt_div hpos] at hgt
  exact hgt

/-- **Décroissance stricte à pas 2 de `u_d / (d / (d+1))`** pour tout `d ≥ 1`. -/
theorem u_d_div_L_gt_step2 (d : ℕ) (hd : 1 ≤ d) :
    u_d (d + 2) / (((d + 2 : ℕ) : ℝ) / (((d + 2 : ℕ) : ℝ) + 1)) <
      u_d d / ((d : ℝ) / ((d : ℝ) + 1)) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hup := u_d_pos d hd
  have hDpos : 0 < polyD (d : ℝ) := by unfold polyD; positivity
  have hstep : u_d (d + 2) = (polyN (d : ℝ) / polyD (d : ℝ)) * u_d d := by
    have := u_d_step2 d hd; rwa [div_eq_iff hup.ne'] at this
  rw [hstep]
  have hdiff : 0 < polyD (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 1) -
      polyN (d : ℝ) * (d : ℝ) * ((d : ℝ) + 3) := by
    rw [poly_desc_identity]; positivity
  push_cast
  field_simp [hDpos.ne', show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) + 1 ≠ 0 by linarith,
              show (d : ℝ) + 2 ≠ 0 by linarith, show (d : ℝ) + 3 ≠ 0 by linarith]
  nlinarith

/-- **Encadrement élémentaire de Cauchy–Schwarz sur `Γ`** :
    `√x ≤ Γ(x + 1) / Γ(x + 1/2) ≤ √(x + 1/2)` pour tout `x > 0`. -/
theorem gamma_ratio_bounds {x : ℝ} (hx : 0 < x) :
    Real.sqrt x ≤ Real.Gamma (x + 1) / Real.Gamma (x + 1 / 2) ∧
    Real.Gamma (x + 1) / Real.Gamma (x + 1 / 2) ≤ Real.sqrt (x + 1 / 2) := by
  have hcs : ∀ a : ℝ, 0 < a → (Real.Gamma (a + 1 / 2)) ^ 2 ≤ Real.Gamma a * Real.Gamma (a + 1) := by
    intro a ha
    have ha_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hpos_a1 : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
    -- Par AM-GM sur l'intégrande de Gamma : √(fg) ≤ (λ f + f' / λ) / 2
    set lam := Real.sqrt (Real.Gamma (a + 1) / Real.Gamma a)
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hpos_a1 (Real.Gamma_pos_of_pos ha))
    have hle : Real.Gamma (a + 1 / 2) ≤ (lam * Real.Gamma a + Real.Gamma (a + 1) / lam) / 2 := by
      rw [Real.Gamma_eq_integral (by linarith : 0 < a + 1 / 2),
          Real.Gamma_eq_integral ha,
          Real.Gamma_eq_integral (by linarith : 0 < a + 1)]
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_div,
          ← MeasureTheory.integral_add
            ((Real.GammaIntegral_convergent ha).const_mul lam)
            ((Real.GammaIntegral_convergent (by linarith : 0 < a + 1)).div_const lam),
          ← MeasureTheory.integral_div]
      refine setIntegral_mono_on (Real.GammaIntegral_convergent (by linarith : 0 < a + 1 / 2))
        ((((Real.GammaIntegral_convergent ha).const_mul lam).add
          ((Real.GammaIntegral_convergent (by linarith : 0 < a + 1)).div_const lam)).div_const 2)
        measurableSet_Ioi fun t ht => ?_
      have ht_pos : 0 < t := ht
      have hsq : Real.sqrt (lam * (Real.exp (-t) * t ^ (a - 1)) * (Real.exp (-t) * t ^ a / lam)) =
          Real.exp (-t) * t ^ (a + 1 / 2 - 1) := by
        have hsimp : lam * (Real.exp (-t) * t ^ (a - 1)) * (Real.exp (-t) * t ^ a / lam) =
            (Real.exp (-t) * t ^ (a + 1 / 2 - 1)) ^ 2 := by
          field_simp [hlam_pos.ne']
          have he : t ^ (a - 1) * t ^ a = (t ^ (a + 1 / 2 - 1)) ^ 2 := by
            rw [← Real.rpow_add ht_pos, ← Real.rpow_natCast (t ^ (a + 1 / 2 - 1)) 2,
                ← Real.rpow_mul ht_pos.le]
            congr 1; ring
          rw [he]; congr 2; ring
        rw [hsimp, Real.sqrt_sq (by positivity)]
      have hamgm : Real.sqrt (lam * (Real.exp (-t) * t ^ (a - 1)) * (Real.exp (-t) * t ^ a / lam)) ≤
          (lam * (Real.exp (-t) * t ^ (a - 1)) + Real.exp (-t) * t ^ a / lam) / 2 := by
        have hA : 0 ≤ lam * (Real.exp (-t) * t ^ (a - 1)) := by positivity
        have hB : 0 ≤ Real.exp (-t) * t ^ a / lam := by positivity
        nlinarith [sq_nonneg (Real.sqrt (lam * (Real.exp (-t) * t ^ (a - 1))) -
          Real.sqrt (Real.exp (-t) * t ^ a / lam)),
          Real.sq_sqrt hA, Real.sq_sqrt hB, Real.sqrt_mul hA (Real.exp (-t) * t ^ a / lam)]
      simpa [hsq, show a + 1 - 1 = a by ring] using hamgm
    have hval : (lam * Real.Gamma a + Real.Gamma (a + 1) / lam) / 2 =
        Real.sqrt (Real.Gamma a * Real.Gamma (a + 1)) := by
      have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
      have hlamsq : lam ^ 2 = Real.Gamma (a + 1) / Real.Gamma a :=
        Real.sq_sqrt (div_pos hpos_a1 hGa).le
      have h1 : lam * Real.Gamma a = Real.sqrt (Real.Gamma a * Real.Gamma (a + 1)) := by
        rw [← Real.sqrt_sq (mul_nonneg hlam_pos.le hGa.le)]
        congr 1; rw [mul_pow, hlamsq]; field_simp [hGa.ne']
      have h2 : Real.Gamma (a + 1) / lam = Real.sqrt (Real.Gamma a * Real.Gamma (a + 1)) := by
        rw [← Real.sqrt_sq (div_pos hpos_a1 hlam_pos).le]
        congr 1; rw [div_pow, hlamsq]; field_simp [hGa.ne', hpos_a1.ne']
      linarith
    rw [hval] at hle
    have hGmid : 0 ≤ Real.Gamma (a + 1 / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
    have hsq := pow_le_pow_left₀ hGmid hle 2
    rwa [Real.sq_sqrt (mul_nonneg (Real.Gamma_pos_of_pos ha).le hpos_a1.le)] at hsq
  have hG1 : 0 < Real.Gamma (x + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  constructor
  · have h := hcs x hx
    rw [Real.Gamma_add_one hx.ne'] at h
    have hsq : x ≤ (Real.Gamma (x + 1) / Real.Gamma (x + 1 / 2)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hG1), Real.Gamma_add_one hx.ne']
      nlinarith [Real.Gamma_pos_of_pos hx]
    rw [← Real.sqrt_sq (div_pos hG2 hG1).le]
    exact Real.sqrt_le_sqrt hsq
  · have h := hcs (x + 1 / 2) (by linarith)
    rw [show x + 1 / 2 + 1 / 2 = x + 1 by ring,
        show x + 1 / 2 + 1 = (x + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by linarith : x + 1 / 2 ≠ 0)] at h
    have hsq : (Real.Gamma (x + 1) / Real.Gamma (x + 1 / 2)) ^ 2 ≤ x + 1 / 2 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hG1)]
      nlinarith
    rw [← Real.sqrt_sq (div_pos hG2 hG1).le]
    exact Real.sqrt_le_sqrt hsq

/-- **Encadrement asymptotique de `u_d`** :
    `2d² / ((d+2)(2d+1)) ≤ u_d ≤ 1` pour tout `d ≥ 1`. -/
theorem u_d_bounds (d : ℕ) (hd : 1 ≤ d) :
    2 * (d : ℝ) * ((d : ℝ) + 1) / (((d : ℝ) + 2) * (2 * (d : ℝ) + 1)) ≤ u_d d ∧ u_d d ≤ 1 := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb1 := gamma_ratio_bounds (show (0 : ℝ) < d by linarith)
  have hb2 := gamma_ratio_bounds (show (0 : ℝ) < ((d : ℝ) + 1) / 2 by linarith)
  rw [show ((d : ℝ) + 1) / 2 + 1 = ((d : ℝ) + 3) / 2 by ring,
      show ((d : ℝ) + 1) / 2 + 1 / 2 = ((d : ℝ) + 2) / 2 by ring] at hb2
  have hg_eq : g_d_1 d = (Real.Gamma ((d : ℝ) + 1) / Real.Gamma ((d : ℝ) + 1 / 2)) /
      (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (((d : ℝ) + 2) / 2)) := by
    unfold g_d_1
    have g1 : Real.Gamma (((d : ℝ) + 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have g2 : Real.Gamma (((d : ℝ) + 3) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have g3 : Real.Gamma ((d : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [g1, g2, g3]
  have hsq_lo : (d : ℝ) / (((d : ℝ) + 2) / 2) ≤ (g_d_1 d) ^ 2 := by
    rw [hg_eq, div_pow]
    have hnum : (d : ℝ) ≤ (Real.Gamma ((d : ℝ) + 1) / Real.Gamma ((d : ℝ) + 1 / 2)) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb1.1 2
      rwa [Real.sq_sqrt (by linarith)] at this
    have hden : (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (((d : ℝ) + 2) / 2)) ^ 2 ≤ ((d : ℝ) + 2) / 2 := by
      have := pow_le_pow_left₀ (div_pos (Real.Gamma_pos_of_pos (by linarith))
        (Real.Gamma_pos_of_pos (by linarith))).le hb2.2 2
      rwa [Real.sq_sqrt (by linarith)] at this
    have hden_pos : 0 < (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (((d : ℝ) + 2) / 2)) ^ 2 :=
      sq_pos_of_pos (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    calc (d : ℝ) / (((d : ℝ) + 2) / 2)
        ≤ (Real.Gamma ((d : ℝ) + 1) / Real.Gamma ((d : ℝ) + 1 / 2)) ^ 2 / (((d : ℝ) + 2) / 2) :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden
  have hsq_hi : (g_d_1 d) ^ 2 ≤ ((d : ℝ) + 1 / 2) / (((d : ℝ) + 1) / 2) := by
    rw [hg_eq, div_pow]
    have hnum : (Real.Gamma ((d : ℝ) + 1) / Real.Gamma ((d : ℝ) + 1 / 2)) ^ 2 ≤ (d : ℝ) + 1 / 2 := by
      have := pow_le_pow_left₀ (div_pos (Real.Gamma_pos_of_pos (by linarith))
        (Real.Gamma_pos_of_pos (by linarith))).le hb1.2 2
      rwa [Real.sq_sqrt (by linarith)] at this
    have hden : ((d : ℝ) + 1) / 2 ≤ (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (((d : ℝ) + 2) / 2)) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb2.1 2
      rwa [Real.sq_sqrt (by linarith)] at this
    calc (Real.Gamma ((d : ℝ) + 1) / Real.Gamma ((d : ℝ) + 1 / 2)) ^ 2 /
          (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (((d : ℝ) + 2) / 2)) ^ 2
        ≤ ((d : ℝ) + 1 / 2) / (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (((d : ℝ) + 2) / 2)) ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by linarith) hden
  unfold u_d
  constructor
  · calc 2 * (d : ℝ) * ((d : ℝ) + 1) / (((d : ℝ) + 2) * (2 * (d : ℝ) + 1))
        = (((d : ℝ) + 1) / (2 * (d : ℝ) + 1)) * ((d : ℝ) / (((d : ℝ) + 2) / 2)) := by
          field_simp [show (d : ℝ) + 2 ≠ 0 by linarith, show 2 * (d : ℝ) + 1 ≠ 0 by linarith]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq_lo (by positivity)
  · calc (((d : ℝ) + 1) / (2 * (d : ℝ) + 1)) * (g_d_1 d) ^ 2
        ≤ (((d : ℝ) + 1) / (2 * (d : ℝ) + 1)) * (((d : ℝ) + 1 / 2) / (((d : ℝ) + 1) / 2)) :=
          mul_le_mul_of_nonneg_left hsq_hi (by positivity)
      _ = 1 := by field_simp [show (d : ℝ) + 1 ≠ 0 by linarith, show 2 * (d : ℝ) + 1 ≠ 0 by linarith]

/-- **Limite `u_d → 1`**. -/
theorem tendsto_u_d_one : Tendsto u_d atTop (nhds 1) := by
  have hlo : Tendsto (fun d : ℕ => 2 * (d : ℝ) * ((d : ℝ) + 1) / (((d : ℝ) + 2) * (2 * (d : ℝ) + 1)))
      atTop (nhds 1) := by
    have heq : (fun d : ℕ => 2 * (d : ℝ) * ((d : ℝ) + 1) / (((d : ℝ) + 2) * (2 * (d : ℝ) + 1))) =ᶠ[atTop]
        (fun d : ℕ => (2 + 2 / (d : ℝ)) / ((1 + 2 / (d : ℝ)) * (2 + 1 / (d : ℝ)))) := by
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      field_simp [hne]
    refine Filter.Tendsto.congr' heq.symm ?_
    have hinv : Tendsto (fun d : ℕ => (1 : ℝ) / (d : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2inv : Tendsto (fun d : ℕ => (2 : ℝ) / (d : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun d : ℕ => 2 + 2 / (d : ℝ)) atTop (nhds (2 + 0)) :=
      tendsto_const_nhds.add h2inv
    have hden : Tendsto (fun d : ℕ => (1 + 2 / (d : ℝ)) * (2 + 1 / (d : ℝ)))
        atTop (nhds ((1 + 0) * (2 + 0))) :=
      (tendsto_const_nhds.add h2inv).mul (tendsto_const_nhds.add hinv)
    have hdiv : Tendsto (fun d : ℕ => (2 + 2 / (d : ℝ)) / ((1 + 2 / (d : ℝ)) * (2 + 1 / (d : ℝ))))
        atTop (nhds 1) := by
      have := hnum.div hden (by norm_num)
      rw [show (2 + 0 : ℝ) / ((1 + 0) * (2 + 0)) = 1 by norm_num] at this
      exact this
    exact hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd; exact (u_d_bounds d hd).1
  · filter_upwards [eventually_ge_atTop 1] with d hd; exact (u_d_bounds d hd).2

/-- **Positivité universelle** : `u_d < 1` et `Φ_d'(1) > 0` pour **tout `d ≥ 1`**. -/
theorem u_d_lt_one (d : ℕ) (hd : 1 ≤ d) : u_d d < 1 := by
  have h1 := u_d_lt_step2 d hd
  have h2 := (u_d_bounds (d + 2) (by omega)).2
  linarith

theorem Phi_d_prime_1_pos (d : ℕ) (hd : 1 ≤ d) : 0 < Phi_d_prime_1 d := by
  unfold Phi_d_prime_1; linarith [u_d_lt_one d hd]

/-- **Comparaison descendante exacte** : `d / (d + 1) < u_d` pour **tout `d ≥ 1`**. -/
theorem u_d_gt_L (d : ℕ) (hd : 1 ≤ d) : (d : ℝ) / ((d : ℝ) + 1) < u_d d := by
  set r : ℕ → ℝ := fun n => u_d n / ((n : ℝ) / ((n : ℝ) + 1))
  have hr_dec : ∀ n : ℕ, 1 ≤ n → r (n + 2) < r n := fun n hn => u_d_div_L_gt_step2 n hn
  have hr_tend : Tendsto r atTop (nhds 1) := by
    have hL : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (nhds 1) := by
      have heq : (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) =ᶠ[atTop]
          (fun n : ℕ => 1 / (1 + 1 / (n : ℝ))) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        field_simp [hne]
      refine Filter.Tendsto.congr' heq.symm ?_
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hden : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add hinv
      have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / (1 + 1 / (n : ℝ))) atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
        rw [show (1 : ℝ) / (1 + 0) = 1 by norm_num] at this
        exact this
      exact hdiv
    have hdiv : Tendsto (fun n : ℕ => u_d n / ((n : ℝ) / ((n : ℝ) + 1))) atTop (nhds 1) := by
      have := tendsto_u_d_one.div hL one_ne_zero
      rw [div_one] at this
      exact this
    exact hdiv
  have hgt_step : 1 < r d := by
    have hsub_tend : Tendsto (fun k : ℕ => r (d + 2 * k)) atTop (nhds 1) :=
      hr_tend.comp (by
        rw [Filter.tendsto_atTop_atTop]; intro b; refine ⟨b, fun k hk => by omega⟩)
    have hmono : ∀ k : ℕ, r (d + 2 * (k + 1)) < r (d + 2 * k) := fun k => by
      have := hr_dec (d + 2 * k) (by omega)
      convert this using 2
    have hle_all : ∀ k : ℕ, 1 ≤ k → r (d + 2 * k) ≤ r (d + 2) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih => exact (hmono m).le.trans ih
    have h1_le : 1 ≤ r (d + 2) :=
      le_of_tendsto hsub_tend (by filter_upwards [eventually_ge_atTop 1] with k hk; exact hle_all k hk)
    linarith [hr_dec d hd]
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hLpos : 0 < (d : ℝ) / ((d : ℝ) + 1) := by positivity
  rwa [show r d = u_d d / ((d : ℝ) / ((d : ℝ) + 1)) from rfl, one_lt_div hLpos] at hgt_step

/-! ### Valeurs exactes de `g_d(1)` et certificats `δ_d` pour `d = 1, ..., 8` -/

private lemma gamma_half : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq

lemma g_d_1_eq_1 : g_d_1 1 = 1 := by
  unfold g_d_1; norm_num
  have h1 : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_half]
  rw [h1]
  have hs : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  simp [hs]

lemma g_d_1_eq_2 : g_d_1 2 = 32 / (9 * Real.pi) := by
  unfold g_d_1; norm_num
  have h1 : Real.Gamma (5 / 2 : ℝ) = (3 / 4) * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_half]; ring
  have h2 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one]; norm_num
  have h3 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one]; norm_num
  rw [h1]
  have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hs_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hs_ne, hpi_ne]; nlinarith [hpi]

lemma g_d_1_eq_3 : g_d_1 3 = 6 / 5 := by
  have h := g_d_1_step2 1 (by norm_num)
  rw [g_d_1_eq_1] at h; norm_num at h; exact h

lemma g_d_1_eq_4 : g_d_1 4 = 2048 / (525 * Real.pi) := by
  have h := g_d_1_step2 2 (by norm_num)
  rw [g_d_1_eq_2] at h; norm_num at h
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi_ne] at h ⊢; linarith

lemma g_d_1_eq_5 : g_d_1 5 = 80 / 63 := by
  have h := g_d_1_step2 3 (by norm_num)
  rw [g_d_1_eq_3] at h; norm_num at h; linarith

lemma g_d_1_eq_6 : g_d_1 6 = 32768 / (8085 * Real.pi) := by
  have h := g_d_1_step2 4 (by norm_num)
  rw [g_d_1_eq_4] at h; norm_num at h
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi_ne] at h ⊢; linarith

lemma g_d_1_eq_7 : g_d_1 7 = 560 / 429 := by
  have h := g_d_1_step2 5 (by norm_num)
  rw [g_d_1_eq_5] at h; norm_num at h; linarith

lemma g_d_1_eq_8 : g_d_1 8 = 8388608 / (2027025 * Real.pi) := by
  have h := g_d_1_step2 6 (by norm_num)
  rw [g_d_1_eq_6] at h; norm_num at h
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi_ne] at h ⊢; linarith

/-- Certificats rationnels exacts pour `d = 1, 3, 5, 7` (incluant `31/3969 = 341/43659`). -/
theorem delta_odd_exact :
    delta_d 1 = -1 / 3 ∧
    delta_d 3 = -13 / 175 ∧
    delta_d 5 = 31 / 3969 ∧
    (31 / 3969 : ℚ) = 341 / 43659 ∧
    delta_d 7 = 26861 / 552123 := by
  unfold delta_d E1_Bd
  rw [g_d_1_eq_1, g_d_1_eq_3, g_d_1_eq_5, g_d_1_eq_7]
  norm_num

/-- Certificats de signe pour `d = 2, 4, 6, 8` via `Real.pi_gt_d6` et `Real.pi_lt_d6`. -/
theorem delta_even_signs :
    delta_d 2 < 0 ∧ delta_d 4 < 0 ∧ 0 < delta_d 6 ∧ 0 < delta_d 8 := by
  have hlo : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hhi : Real.pi < (314160 / 100000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold delta_d E1_Bd
  rw [g_d_1_eq_2, g_d_1_eq_4, g_d_1_eq_6, g_d_1_eq_8]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpi2 : (314159 / 100000 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    have hA : 8192 / (405 * Real.pi ^ 2) < 8192 / (405 * (314159 / 100000) ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    have hB : 512 / (135 * (314160 / 100000)) < 512 / (135 * Real.pi) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    have : 2 * (2 * (2 : ℝ) / (2 * 2 + 1) * (32 / (9 * Real.pi))) * (32 / (9 * Real.pi) - 2 / (2 + 1)) - 1 =
        8192 / (405 * Real.pi ^ 2) - 512 / (135 * Real.pi) - 1 := by field_simp [hpi.ne']; ring
    norm_num at this ⊢; linarith [show 8192 / (405 * (314159 / 100000 : ℝ) ^ 2) - 512 / (135 * (314160 / 100000)) - 1 < 0 by norm_num]
  · have hpi2 : (314159 / 100000 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    have hA : 67108864 / (2480625 * Real.pi ^ 2) < 67108864 / (2480625 * (314159 / 100000) ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    have hB : 131072 / (23625 * (314160 / 100000)) < 131072 / (23625 * Real.pi) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    have : 2 * (2 * (4 : ℝ) / (2 * 4 + 1) * (2048 / (525 * Real.pi))) * (2048 / (525 * Real.pi) - 4 / (4 + 1)) - 1 =
        67108864 / (2480625 * Real.pi ^ 2) - 131072 / (23625 * Real.pi) - 1 := by field_simp [hpi.ne']; ring
    norm_num at this ⊢; linarith [show 67108864 / (2480625 * (314159 / 100000 : ℝ) ^ 2) - 131072 / (23625 * (314160 / 100000)) - 1 < 0 by norm_num]
  · have hpi2 : Real.pi ^ 2 < (314160 / 100000 : ℝ) ^ 2 := by nlinarith
    have hA : 8589934592 / (283257975 * (314160 / 100000) ^ 2) < 8589934592 / (283257975 * Real.pi ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    have hB : 1572864 / (245245 * Real.pi) < 1572864 / (245245 * (314159 / 100000)) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    have : 2 * (2 * (6 : ℝ) / (2 * 6 + 1) * (32768 / (8085 * Real.pi))) * (32768 / (8085 * Real.pi) - 6 / (6 + 1)) - 1 =
        8589934592 / (283257975 * Real.pi ^ 2) - 1572864 / (245245 * Real.pi) - 1 := by field_simp [hpi.ne']; ring
    norm_num at this ⊢; linarith [show 0 < 8589934592 / (283257975 * (314160 / 100000 : ℝ) ^ 2) - 1572864 / (245245 * (314159 / 100000)) - 1 by norm_num]
  · have hpi2 : Real.pi ^ 2 < (314160 / 100000 : ℝ) ^ 2 := by nlinarith
    have hA : 2251799813685248 / (69850115960625 * (314160 / 100000) ^ 2) <
        2251799813685248 / (69850115960625 * Real.pi ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    have hB : 2147483648 / (310134825 * Real.pi) < 2147483648 / (310134825 * (314159 / 100000)) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    have : 2 * (2 * (8 : ℝ) / (2 * 8 + 1) * (8388608 / (2027025 * Real.pi))) * (8388608 / (2027025 * Real.pi) - 8 / (8 + 1)) - 1 =
        2251799813685248 / (69850115960625 * Real.pi ^ 2) - 2147483648 / (310134825 * Real.pi) - 1 := by field_simp [hpi.ne']; ring
    norm_num at this ⊢; linarith [show 0 < 2251799813685248 / (69850115960625 * (314160 / 100000 : ℝ) ^ 2) - 2147483648 / (310134825 * (314159 / 100000)) - 1 by norm_num]

/-- **Transition de phase `d = 4 ↔ 5`** :
    `δ_d < 0` pour `d ∈ {1, 2, 3, 4}`, et `δ_d > 0` pour **tout `d ≥ 5`**. -/
theorem delta_d_pos_of_ge_five (d : ℕ) (hd : 5 ≤ d) : 0 < delta_d d := by
  by_cases h5 : d = 5
  · subst h5; rw [delta_odd_exact.2.2.1]; norm_num
  by_cases h6 : d = 6
  · subst h6; exact delta_even_signs.2.2.1
  by_cases h7 : d = 7
  · subst h7; rw [delta_odd_exact.2.2.2.2]; norm_num
  by_cases h8 : d = 8
  · subst h8; exact delta_even_signs.2.2.2
  have hd9 : 9 ≤ d := by omega
  set x : ℝ := (d : ℝ)
  have hx9 : 9 ≤ x := by change (9 : ℝ) ≤ (d : ℝ); exact_mod_cast hd9
  set s := Real.sqrt (u_d d)
  set s₀ := Real.sqrt (x / (x + 1))
  have hs_gt : s₀ < s := Real.sqrt_lt_sqrt (by positivity) (u_d_gt_L d (by omega))
  have hdelta_eq : delta_d d =
      4 * x / (x + 1) * s ^ 2 - 4 * x ^ 2 / ((x + 1) * Real.sqrt ((x + 1) * (2 * x + 1))) * s - 1 := by
    unfold delta_d E1_Bd
    have hg_pos := g_d_1_pos d (by omega)
    have hgd : g_d_1 d = Real.sqrt ((2 * x + 1) / (x + 1)) * s := by
      have : (g_d_1 d) ^ 2 = ((2 * x + 1) / (x + 1)) * u_d d := by
        unfold u_d; rw [show (d : ℝ) = x from rfl]
        field_simp [show x + 1 ≠ 0 by linarith, show 2 * x + 1 ≠ 0 by linarith]
      rw [← Real.sqrt_mul (by positivity), ← this, Real.sqrt_sq hg_pos.le]
    have hsqrt_eq : Real.sqrt ((2 * x + 1) / (x + 1)) =
        Real.sqrt ((x + 1) * (2 * x + 1)) / (x + 1) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
      field_simp [show Real.sqrt (x + 1) ≠ 0 by positivity]
      rw [Real.sq_sqrt (by linarith)]
    rw [show (d : ℝ) = x from rfl, hgd, hsqrt_eq]
    have hrt_sq : (Real.sqrt ((x + 1) * (2 * x + 1))) ^ 2 = (x + 1) * (2 * x + 1) :=
      Real.sq_sqrt (by positivity)
    have hsq_u : (Real.sqrt ((x + 1) * (2 * x + 1)) / (x + 1) * s) ^ 2 =
        (2 * x + 1) / (x + 1) * s ^ 2 := by
      rw [mul_pow, div_pow, hrt_sq]
      field_simp [show x + 1 ≠ 0 by linarith]
    have hne1 : x + 1 ≠ 0 := by linarith
    have hne2 : 2 * x + 1 ≠ 0 := by linarith
    have hne3 : Real.sqrt ((x + 1) * (2 * x + 1)) ≠ 0 := by positivity
    calc 2 * (2 * x / (2 * x + 1) * (Real.sqrt ((x + 1) * (2 * x + 1)) / (x + 1) * s)) *
            (Real.sqrt ((x + 1) * (2 * x + 1)) / (x + 1) * s - x / (x + 1)) - 1
        = 4 * x / (2 * x + 1) * (Real.sqrt ((x + 1) * (2 * x + 1)) / (x + 1) * s) ^ 2 -
            4 * x ^ 2 / ((x + 1) * (x + 1) * (2 * x + 1)) * Real.sqrt ((x + 1) * (2 * x + 1)) * s - 1 := by
          field_simp [hne1, hne2]; ring
      _ = 4 * x / (2 * x + 1) * ((2 * x + 1) / (x + 1) * s ^ 2) -
            4 * x ^ 2 / ((x + 1) * (x + 1) * (2 * x + 1)) * Real.sqrt ((x + 1) * (2 * x + 1)) * s - 1 := by
          rw [hsq_u]
      _ = 4 * x / (x + 1) * s ^ 2 - 4 * x ^ 2 / ((x + 1) * Real.sqrt ((x + 1) * (2 * x + 1))) * s - 1 := by
          have hdiv : Real.sqrt ((x + 1) * (2 * x + 1)) / ((x + 1) * (2 * x + 1)) =
              1 / Real.sqrt ((x + 1) * (2 * x + 1)) := by
            rw [div_eq_div_iff (by positivity) hne3, one_mul, ← sq, hrt_sq]
          have hterm2 : 4 * x ^ 2 / ((x + 1) * (x + 1) * (2 * x + 1)) * Real.sqrt ((x + 1) * (2 * x + 1)) * s =
              4 * x ^ 2 / ((x + 1) * Real.sqrt ((x + 1) * (2 * x + 1))) * s := by
            calc 4 * x ^ 2 / ((x + 1) * (x + 1) * (2 * x + 1)) * Real.sqrt ((x + 1) * (2 * x + 1)) * s
                = 4 * x ^ 2 / (x + 1) * (Real.sqrt ((x + 1) * (2 * x + 1)) / ((x + 1) * (2 * x + 1))) * s := by
                  field_simp [hne1, hne2]
              _ = 4 * x ^ 2 / (x + 1) * (1 / Real.sqrt ((x + 1) * (2 * x + 1))) * s := by rw [hdiv]
              _ = 4 * x ^ 2 / ((x + 1) * Real.sqrt ((x + 1) * (2 * x + 1))) * s := by
                  field_simp [hne1, hne3]
          rw [hterm2]
          field_simp [hne1, hne2]
  -- Le trinôme en s est strictement croissant pour s ≥ s₀
  have hquad_mono : 4 * x / (x + 1) * s₀ ^ 2 - 4 * x ^ 2 / ((x + 1) * Real.sqrt ((x + 1) * (2 * x + 1))) * s₀ - 1 <
      4 * x / (x + 1) * s ^ 2 - 4 * x ^ 2 / ((x + 1) * Real.sqrt ((x + 1) * (2 * x + 1))) * s - 1 := by
    have hlin : 4 * x ^ 2 / ((x + 1) * Real.sqrt ((x + 1) * (2 * x + 1))) <
        4 * x / (x + 1) * (s + s₀) := by
      have hs0_gt : x / (2 * Real.sqrt ((x + 1) * (2 * x + 1))) < s₀ := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ x / (2 * Real.sqrt ((x + 1) * (2 * x + 1))))]
        refine Real.sqrt_lt_sqrt (by positivity) ?_
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity),
            div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hfactor : 4 * x ^ 2 / ((x + 1) * Real.sqrt ((x + 1) * (2 * x + 1))) =
          4 * x / (x + 1) * (2 * (x / (2 * Real.sqrt ((x + 1) * (2 * x + 1))))) := by
        field_simp [show x + 1 ≠ 0 by linarith, show Real.sqrt ((x + 1) * (2 * x + 1)) ≠ 0 by positivity]
      rw [hfactor]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    nlinarith [sub_pos.mpr hs_gt]
  -- Évaluation en s₀ = √(x / (x + 1)) et certificat polynomial d ≥ 9
  have hs0_val : 0 < 4 * x / (x + 1) * s₀ ^ 2 - 4 * x ^ 2 / ((x + 1) * Real.sqrt ((x + 1) * (2 * x + 1))) * s₀ - 1 := by
    rw [Real.sq_sqrt (by positivity)]
    have hsimp : 4 * x ^ 2 / ((x + 1) * Real.sqrt ((x + 1) * (2 * x + 1))) * s₀ =
        4 * x ^ 2 * Real.sqrt x / ((x + 1) ^ 2 * Real.sqrt (2 * x + 1)) := by
      simp only [s₀, Real.sqrt_div (by linarith : 0 ≤ x), Real.sqrt_mul (by linarith : 0 ≤ x + 1)]
      field_simp [show x + 1 ≠ 0 by linarith, show Real.sqrt (x + 1) ≠ 0 by positivity,
                  show Real.sqrt (2 * x + 1) ≠ 0 by positivity]
      rw [Real.sq_sqrt (by linarith : 0 ≤ x + 1)]
    rw [hsimp]
    have hnum_pos : 0 < 3 * x ^ 2 - 2 * x - 1 := by nlinarith
    have hpoly_pos : 0 < (3 * x ^ 2 - 2 * x - 1) ^ 2 * (2 * x + 1) - 16 * x ^ 5 := by
      have hk := poly_transition_shift9 (x - 9)
      have hkx : (x - 9) + 9 = x := by ring
      rw [hkx] at hk
      rw [hk]
      have hx9' : 0 ≤ x - 9 := by linarith
      positivity
    have hineq : 4 * x ^ 2 * Real.sqrt x < (3 * x ^ 2 - 2 * x - 1) * Real.sqrt (2 * x + 1) := by
      have hsq1 : (4 * x ^ 2 * Real.sqrt x) ^ 2 < ((3 * x ^ 2 - 2 * x - 1) * Real.sqrt (2 * x + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ x)]
        rw [mul_pow (3 * x ^ 2 - 2 * x - 1), Real.sq_sqrt (by linarith : 0 ≤ 2 * x + 1)]
        linarith
      nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * x ^ 2) (Real.sqrt_nonneg x),
                 mul_nonneg hnum_pos.le (Real.sqrt_nonneg (2 * x + 1))]
    have hdiv_lt : 4 * x ^ 2 * Real.sqrt x / ((x + 1) ^ 2 * Real.sqrt (2 * x + 1)) <
        (3 * x ^ 2 - 2 * x - 1) / (x + 1) ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos (show 0 < x + 1 by linarith)]
    have hrew : 4 * x / (x + 1) * (x / (x + 1)) - 1 = (3 * x ^ 2 - 2 * x - 1) / (x + 1) ^ 2 := by
      field_simp [show x + 1 ≠ 0 by linarith]; ring
    linarith
  linarith

theorem phase_transition_4_5 :
    (∀ d ∈ ({1, 2, 3, 4} : Finset ℕ), delta_d d < 0) ∧
    (∀ d : ℕ, 5 ≤ d → 0 < delta_d d) := by
  refine ⟨?_, delta_d_pos_of_ge_five⟩
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · rw [delta_odd_exact.1]; norm_num
  · exact delta_even_signs.1
  · rw [delta_odd_exact.2.1]; norm_num
  · exact delta_even_signs.2.1

/-! ### Polynômes exacts `g_3(r)`, `g_5(r)`, `G_5(t)` et témoin certifié `A_5(1/4, R)` -/

def g3_in (r : ℝ) : ℝ := 3 / 4 + r ^ 2 / 2 - r ^ 4 / 20
def g3_out (r : ℝ) : ℝ := r + 1 / (5 * r)
def g5_in (r : ℝ) : ℝ := 5 / 6 + r ^ 2 / 2 - r ^ 4 / 14 + r ^ 6 / 126
def g5_out (r : ℝ) : ℝ := r + 2 / (7 * r) - 1 / (63 * r ^ 3)
def G5_in (t : ℝ) : ℝ := 5 / 6 * t ^ 5 + 5 / 14 * t ^ 7 - 5 / 126 * t ^ 9 + 5 / 1386 * t ^ 11

theorem g3_g5_values_at_one :
    g3_in 1 = 6 / 5 ∧ g3_out 1 = 6 / 5 ∧
    g5_in 1 = 80 / 63 ∧ g5_out 1 = 80 / 63 ∧
    G5_in 1 = 800 / 693 ∧ E1_Bd 5 = 800 / 693 ∧ E2_Bd 5 = 10 / 7 := by
  unfold g3_in g3_out g5_in g5_out G5_in E1_Bd E2_Bd
  rw [g_d_1_eq_5]; norm_num

theorem hasDerivAt_G5_in (t : ℝ) : HasDerivAt G5_in (5 * t ^ 4 * g5_in t) t := by
  have h1 := (hasDerivAt_pow 5 t).const_mul (5 / 6 : ℝ)
  have h2 := (hasDerivAt_pow 7 t).const_mul (5 / 14 : ℝ)
  have h3 := (hasDerivAt_pow 9 t).const_mul (5 / 126 : ℝ)
  have h4 := (hasDerivAt_pow 11 t).const_mul (5 / 1386 : ℝ)
  have h := (((h1.add h2).sub h3).add h4).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => ?_)
  · unfold g5_in; ring
  · unfold G5_in; simp only [Pi.add_apply, Pi.sub_apply]

theorem g5_derivs_match_at_one :
    HasDerivAt g5_in (16 / 21) 1 ∧ HasDerivAt g5_out (16 / 21) 1 := by
  constructor
  · have h1 := hasDerivAt_const (1 : ℝ) (5 / 6 : ℝ)
    have h2 := (hasDerivAt_pow 2 (1 : ℝ)).const_mul (1 / 2 : ℝ)
    have h3 := (hasDerivAt_pow 4 (1 : ℝ)).const_mul (1 / 14 : ℝ)
    have h4 := (hasDerivAt_pow 6 (1 : ℝ)).const_mul (1 / 126 : ℝ)
    have h := ((h1.add h2).sub h3).add h4
    refine (h.congr_deriv (by norm_num)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => ?_)
    unfold g5_in; simp only [Pi.add_apply, Pi.sub_apply]; ring
  · have h1 := hasDerivAt_id (1 : ℝ)
    have h2 : HasDerivAt (fun r : ℝ => 2 / (7 * r)) (-2 / 7) 1 := by
      have hd := (((hasDerivAt_id (1 : ℝ)).const_mul (7 : ℝ)).inv (by norm_num)).const_mul (2 : ℝ)
      refine (hd.congr_deriv (by norm_num)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => ?_)
      simp only [id_eq, Pi.inv_apply]; rw [div_eq_mul_inv]
    have h3 : HasDerivAt (fun r : ℝ => 1 / (63 * r ^ 3)) (-3 / 63) 1 := by
      have hd := (((hasDerivAt_pow 3 (1 : ℝ)).const_mul (63 : ℝ)).inv (by norm_num)).const_mul (1 : ℝ)
      refine (hd.congr_deriv (by norm_num)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => ?_)
      simp only [Pi.inv_apply]; rw [div_eq_mul_inv]
    have h := (h1.add h2).sub h3
    refine (h.congr_deriv (by norm_num)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => ?_)
    unfold g5_out; simp only [Pi.add_apply, Pi.sub_apply, id_eq]

/-- **Témoin certifié exact** en `d = 5`, `r = 1/4`, `R = (1 + 4^{-5})^{1/5}` :
    `Var(A_5(1/4, R)) < Var(B_5)` (réfutation constructive inconditionnelle). -/
theorem witness_A5_lt_B5 :
    ∃ R : ℝ, 1 < R ∧ R ^ 5 = 1 + (1 / 4 : ℝ) ^ 5 ∧
      let E1_B5 : ℝ := 800 / 693
      let E2_B5 : ℝ := 10 / 7
      let Var_B5 : ℝ := E2_B5 - E1_B5 ^ 2
      let E1_A5 : ℝ := R ^ 11 * E1_B5 - 2 * R ^ 11 * G5_in ((1 / 4) / R) + (1 / 4 : ℝ) ^ 11 * E1_B5
      let E2_A5 : ℝ := E2_B5 * (R ^ 7 - (1 / 4 : ℝ) ^ 7)
      let Var_A5 : ℝ := E2_A5 - E1_A5 ^ 2
      Var_A5 < Var_B5 := by
  set target : ℝ := 1 + (1 / 4 : ℝ) ^ 5
  set R_lo : ℝ := 1000195236 / 1000000000
  set R_hi : ℝ := 1000195237 / 1000000000
  have hlo5 : R_lo ^ 5 < target := by norm_num [R_lo, target]
  have hhi5 : target < R_hi ^ 5 := by norm_num [R_hi, target]
  have hivt := intermediate_value_Icc (by norm_num [R_lo, R_hi] : R_lo ≤ R_hi)
    (continuous_pow 5).continuousOn ⟨hlo5.le, hhi5.le⟩
  obtain ⟨R, hRmem, hR5⟩ := hivt
  refine ⟨R, by linarith [hRmem.1, show (1 : ℝ) < R_lo by norm_num [R_lo]], hR5, ?_⟩
  dsimp only
  have hR_pos : 0 < R := by linarith [hRmem.1, show (0 : ℝ) < R_lo by norm_num [R_lo]]
  set t := (1 / 4 : ℝ) / R
  have ht_lo : (1 / 4 : ℝ) / R_hi ≤ t :=
    div_le_div_of_nonneg_left (by norm_num) hR_pos hRmem.2
  have ht_hi : t ≤ (1 / 4 : ℝ) / R_lo :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num [R_lo]) hRmem.1
  have ht_pos : 0 < t := by positivity
  -- G5_in est strictement croissante sur [0, 1] (car 5 * s^4 * g5_in s ≥ 0)
  have hG5_mono : MonotoneOn G5_in (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (by unfold G5_in; fun_prop)
      (fun s _ => (hasDerivAt_G5_in s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hasDerivAt_G5_in s).deriv]
        have hs0 : 0 ≤ s := (interior_subset hs).1
        have hs1 : s ≤ 1 := (interior_subset hs).2
        unfold g5_in
        have hg_nn : 0 ≤ 5 / 6 + s ^ 2 / 2 - s ^ 4 / 14 + s ^ 6 / 126 := by
          have : s ^ 4 ≤ s ^ 2 := by
            have h1 : s ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg s]
          nlinarith [sq_nonneg s, pow_nonneg hs0 6]
        exact mul_nonneg (by positivity) hg_nn)
  have hG5_lo : G5_in ((1 / 4 : ℝ) / R_hi) ≤ G5_in t :=
    hG5_mono ⟨by norm_num [R_hi], by norm_num [R_hi]⟩
      ⟨ht_pos.le, le_trans ht_hi (by norm_num [R_lo])⟩ ht_lo
  have hG5_hi : G5_in t ≤ G5_in ((1 / 4 : ℝ) / R_lo) :=
    hG5_mono ⟨ht_pos.le, le_trans ht_hi (by norm_num [R_lo])⟩
      ⟨by norm_num [R_lo], by norm_num [R_lo]⟩ ht_hi
  have hG5_nn : 0 ≤ G5_in t := by
    have : G5_in 0 = 0 := by unfold G5_in; norm_num
    rw [← this]
    exact hG5_mono ⟨le_rfl, by norm_num⟩ ⟨ht_pos.le, le_trans ht_hi (by norm_num [R_lo])⟩ ht_pos.le
  have hG5_hi_nn : 0 ≤ G5_in ((1 / 4 : ℝ) / R_lo) := le_trans hG5_nn hG5_hi
  have hR7_hi : R ^ 7 ≤ R_hi ^ 7 := pow_le_pow_left₀ hR_pos.le hRmem.2 7
  have hR11_lo : R_lo ^ 11 ≤ R ^ 11 := pow_le_pow_left₀ (by norm_num [R_lo]) hRmem.1 11
  have hR11_hi : R ^ 11 ≤ R_hi ^ 11 := pow_le_pow_left₀ hR_pos.le hRmem.2 11
  -- Borne inférieure sur E1_A5 et borne supérieure sur E2_A5
  set E1_lo : ℝ := R_lo ^ 11 * (800 / 693) - 2 * R_hi ^ 11 * G5_in ((1 / 4) / R_lo) + (1 / 4) ^ 11 * (800 / 693)
  set E2_hi : ℝ := (10 / 7) * (R_hi ^ 7 - (1 / 4) ^ 7)
  have hprod_hi : R ^ 11 * G5_in t ≤ R_hi ^ 11 * G5_in ((1 / 4) / R_lo) :=
    mul_le_mul hR11_hi hG5_hi hG5_nn (by positivity)
  have hE1_lo : E1_lo ≤ R ^ 11 * (800 / 693) - 2 * R ^ 11 * G5_in t + (1 / 4) ^ 11 * (800 / 693) := by
    change R_lo ^ 11 * (800 / 693) - 2 * R_hi ^ 11 * G5_in ((1 / 4) / R_lo) + (1 / 4) ^ 11 * (800 / 693) ≤ _
    have h1 : R_lo ^ 11 * (800 / 693) ≤ R ^ 11 * (800 / 693) :=
      mul_le_mul_of_nonneg_right hR11_lo (by norm_num)
    linarith [h1, hprod_hi]
  have hE2_hi : (10 / 7 : ℝ) * (R ^ 7 - (1 / 4) ^ 7) ≤ E2_hi := by
    change _ ≤ (10 / 7 : ℝ) * (R_hi ^ 7 - (1 / 4) ^ 7)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hR7_hi _) (by norm_num)
  have hE1_lo_pos : 0 < E1_lo := by
    simp only [E1_lo, G5_in, R_lo, R_hi]; norm_num
  have hnum : E2_hi - E1_lo ^ 2 < (10 / 7 : ℝ) - (800 / 693) ^ 2 := by
    simp only [E2_hi, E1_lo, G5_in, R_lo, R_hi]; norm_num
  nlinarith

end Theorem2

/-! ## 3. Théorème 3 : identités algébriques exactes de forme (translation & ellipse) -/

section Theorem3

/-- **Identité exacte de translation (`ℓ = 1`)** pour tout `d ≥ 2` :
    `d * Φ_d'(1) - 2 * E_1(B_d) * d² * κ_1(d) = 2 * d`, où `κ_1(d) = -M_d(1, 1) / (2d - 1)`. -/
theorem translation_mode_identity (d : ℕ) (hd : 2 ≤ d) :
    let κ1 := -M_d_11 d / (2 * (d : ℝ) - 1)
    (d : ℝ) * Phi_d_prime_1 d - 2 * E1_Bd d * (d : ℝ) ^ 2 * κ1 = 2 * (d : ℝ) := by
  dsimp only
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hg_prime := g_d_prime_1_eq d hd
  have hdiv := g_div_M_eq d hd
  have hM_ne : M_d_11 d ≠ 0 := by
    unfold M_d_11
    exact (div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))).ne'
  rw [div_eq_iff hM_ne] at hdiv
  have hκ : (d : ℝ) ^ 2 * (-M_d_11 d / (2 * (d : ℝ) - 1)) =
      -((d : ℝ) + 1) / 2 * g_d_1 d := by
    field_simp [show 2 * (d : ℝ) - 1 ≠ 0 by linarith] at hdiv ⊢
    linarith
  unfold Phi_d_prime_1 u_d E1_Bd
  have hmul : 2 * (2 * (d : ℝ) / (2 * (d : ℝ) + 1) * g_d_1 d) * (d : ℝ) ^ 2 *
      (-M_d_11 d / (2 * (d : ℝ) - 1)) =
      2 * (2 * (d : ℝ) / (2 * (d : ℝ) + 1) * g_d_1 d) * (-((d : ℝ) + 1) / 2 * g_d_1 d) := by
    rw [mul_assoc _ ((d : ℝ) ^ 2), hκ]
  rw [hmul]
  field_simp [show 2 * (d : ℝ) + 1 ≠ 0 by linarith]
  ring

/-- **Hessienne exacte de l'ellipse en `d = 2`, `ℓ = 2`** :
    `(2 * Φ_2'(1) - 8 * E_1(B_2) * κ_2(2)) * (1/2) = 2 - (3/2) * E_1(B_2)²`. -/
theorem ellipse_hessian_d2 :
    let κ2 : ℝ := -4 / (15 * Real.pi)
    (2 * Phi_d_prime_1 2 - 8 * E1_Bd 2 * κ2) * (1 / 2) = 2 - (3 / 2) * (E1_Bd 2) ^ 2 := by
  dsimp only
  unfold Phi_d_prime_1 u_d E1_Bd
  rw [g_d_1_eq_2]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]; ring

end Theorem3

/-! ## 4. Théorème 4 (`d → ∞`) : Stirling, bathtub global, dérivée de `Ψ` et unicité de `L*` -/

section Theorem4

/-- **Coefficients rationnels exacts de Stirling pour `B_d`** (Théorème 4.1) :
    `ln(g_d(1)/√2) = -5/(8d) + 1/(2d²) + O(d^{-3})`,
    `E_1(B_d)²/2 = 1 - 9/(4d) + 121/(32d²) + O(d^{-3})`,
    `Var(B_d) = 1/(2d) + 7/(16d²) + O(d^{-3})`. -/
theorem stirling_coeffs_exact :
    let c1 : ℚ → ℚ → ℚ := fun a b => (a * (a - 1) - b * (b - 1)) / 2
    let c2 : ℚ → ℚ → ℚ := fun a b => -(a * (a - 1) * (2 * a - 1) - b * (b - 1) * (2 * b - 1)) / 12
    let g_c1 := 2 * c1 1 (3 / 2) + c1 1 (1 / 2)
    let g_c2 := 4 * c2 1 (3 / 2) + c2 1 (1 / 2)
    let A := -1 + 2 * g_c1
    let B := (1 / 4 : ℚ) + 2 * g_c2
    let e1sq_c2 := B + A ^ 2 / 2
    g_c1 = -5 / 8 ∧ g_c2 = 1 / 2 ∧
    A = -9 / 4 ∧ e1sq_c2 = 121 / 32 ∧
    2 * (-2 - A) = 1 / 2 ∧ 2 * (4 - e1sq_c2) = 7 / 16 := by
  norm_num

/-- **Identité algébrique du développement radial (23)-(24) → (20)** :
    pour tous `m, V : ℝ`, `2 * ((2*m^2 + 2*V) - (2*m^2 - m/2 + 3*V/2 - 7/32)) = 7/16 + m + V`. -/
theorem radial_asymptotic_algebra (m V : ℝ) :
    let f1 := m - 1 / 8
    let f2 := m ^ 2 / 2 - m / 8 + 3 * V / 4 - 15 / 128
    2 * f1 = 2 * m - 1 / 4 ∧
    2 * f2 + f1 ^ 2 = 2 * m ^ 2 - m / 2 + 3 * V / 2 - 7 / 32 ∧
    2 * (2 * m - (2 * m - 1 / 4)) = 1 / 2 ∧
    2 * ((2 * (m ^ 2 + V)) - (2 * f2 + f1 ^ 2)) = 7 / 16 + m + V := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Fonctionnelle `Ψ(L) = F([0, L]) = -log(1 - e^{-L}) + L e^{-L}/(1-e^{-L}) - L² e^{-L}/(1-e^{-L})²`. -/
def Ψ (L : ℝ) : ℝ :=
  -Real.log (1 - Real.exp (-L)) +
    L * Real.exp (-L) / (1 - Real.exp (-L)) -
    L ^ 2 * Real.exp (-L) / (1 - Real.exp (-L)) ^ 2

/-- Fonction auxiliaire `γ(L) = L - 3 * tanh(L / 2)`. -/
def γ (L : ℝ) : ℝ := L - 3 * Real.tanh (L / 2)

/-- Mesure exponentielle `Z_S = ∫_S e^{-t} dt`. -/
def Zexp (S : Set ℝ) : ℝ := ∫ t in S, Real.exp (-t)

/-- Espérance `E[T_S] = (∫_S t e^{-t} dt) / Z_S`. -/
def Eexp (S : Set ℝ) : ℝ := (∫ t in S, t * Real.exp (-t)) / Zexp S

/-- Variance `Var(T_S) = (∫_S (t - E[T_S])² e^{-t} dt) / Z_S`. -/
def Vexp (S : Set ℝ) : ℝ := (∫ t in S, (t - Eexp S) ^ 2 * Real.exp (-t)) / Zexp S

/-- Fonctionnelle `F(S) = -log Z_S - E[T_S] + Var(T_S)`. -/
def Ffunc (S : Set ℝ) : ℝ := -Real.log (Zexp S) - Eexp S + Vexp S

/-- **Calcul exact de `F([0, L]) = Ψ(L)`** pour tout `L > 0`. -/
theorem Ffunc_Icc_eq_Ψ {L : ℝ} (hL : 0 < L) :
    Ffunc (Icc 0 L) = Ψ L := by
  have hZ : Zexp (Icc 0 L) = 1 - Real.exp (-L) := by
    unfold Zexp
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    have hd : ∀ t : ℝ, HasDerivAt (fun s => -Real.exp (-s)) (Real.exp (-t)) t := fun t => by
      have h := (hasDerivAt_id t).neg.exp.neg
      exact (h.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).intervalIntegrable 0 L)]
    simp; ring
  have hZ_pos : 0 < 1 - Real.exp (-L) := by
    have : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hm1 : ∫ t in Icc 0 L, t * Real.exp (-t) = 1 - (L + 1) * Real.exp (-L) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    have hd : ∀ t : ℝ, HasDerivAt (fun s => -(s + 1) * Real.exp (-s)) (t * Real.exp (-t)) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => -(s + 1)) (-1) t := by
        have h := ((hasDerivAt_id t).add (hasDerivAt_const t (1 : ℝ))).neg
        exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp only [Pi.neg_apply, Pi.add_apply, id_eq])
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      convert h1.mul h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t : ℝ => t * Real.exp (-t)).intervalIntegrable 0 L)]
    simp; ring
  have hm2 : ∫ t in Icc 0 L, t ^ 2 * Real.exp (-t) = 2 - (L ^ 2 + 2 * L + 2) * Real.exp (-L) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    have hd : ∀ t : ℝ, HasDerivAt (fun s => -(s ^ 2 + 2 * s + 2) * Real.exp (-s))
        (t ^ 2 * Real.exp (-t)) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2 + 2 * s + 2)) (-(2 * t + 2)) t := by
        have ha := hasDerivAt_pow 2 t
        have hb : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
        convert ((ha.add hb).add (hasDerivAt_const t (2 : ℝ))).neg using 1; ring
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      convert h1.mul h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t : ℝ => t ^ 2 * Real.exp (-t)).intervalIntegrable 0 L)]
    simp; ring
  have hE : Eexp (Icc 0 L) = 1 - L * Real.exp (-L) / (1 - Real.exp (-L)) := by
    unfold Eexp; rw [hm1, hZ]
    field_simp [hZ_pos.ne']; ring
  have hV : Vexp (Icc 0 L) = 1 - L ^ 2 * Real.exp (-L) / (1 - Real.exp (-L)) ^ 2 := by
    unfold Vexp
    have hI0 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Icc 0 L) :=
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).continuousOn.integrableOn_Icc
    have hI1 : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Icc 0 L) :=
      (by fun_prop : Continuous fun t : ℝ => t * Real.exp (-t)).continuousOn.integrableOn_Icc
    have hI2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t)) (Icc 0 L) :=
      (by fun_prop : Continuous fun t : ℝ => t ^ 2 * Real.exp (-t)).continuousOn.integrableOn_Icc
    set μ := Eexp (Icc 0 L)
    have hexpand : (fun t : ℝ => (t - μ) ^ 2 * Real.exp (-t)) =
        (fun t => (t ^ 2 * Real.exp (-t) - (2 * μ) * (t * Real.exp (-t))) + μ ^ 2 * Real.exp (-t)) := by
      ext t; ring
    rw [hexpand]
    have hadd := MeasureTheory.integral_add (μ := volume.restrict (Icc 0 L))
      (hI2.sub (hI1.const_mul (2 * μ))) (hI0.const_mul (μ ^ 2))
    have hsub := MeasureTheory.integral_sub (μ := volume.restrict (Icc 0 L))
      hI2 (hI1.const_mul (2 * μ))
    simp only [Pi.sub_apply] at hadd hsub
    rw [hadd, hsub, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hm2, hm1,
        show ∫ t in Icc 0 L, Real.exp (-t) = Zexp (Icc 0 L) from rfl, hZ, hE]
    field_simp [hZ_pos.ne']; ring
  unfold Ffunc Ψ
  rw [hZ, hE, hV]; ring

/-- **Invariance par translation de `Ffunc`** : `F(S + c) = F(S)`. -/
theorem Ffunc_translate (S : Set ℝ) (c : ℝ)
    (hS : MeasurableSet S)
    (hZ_ne : Zexp S ≠ 0)
    (hS_int1 : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) S) :
    Ffunc ((fun t => t + c) '' S) = Ffunc S := by
  have hS_int0 : IntegrableOn (fun t : ℝ => Real.exp (-t)) S := by
    by_contra hnot; exact hZ_ne (by unfold Zexp; exact MeasureTheory.integral_undef hnot)
  have hchange : ∀ f : ℝ → ℝ,
      ∫ t in (fun t => t + c) '' S, f t = ∫ t in S, f (t + c) := by
    intro f
    have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := S) (f := fun t : ℝ => t + c) (f' := fun _ => (1 : ℝ)) (g := f) hS
      (fun t _ => ((hasDerivAt_id t).add_const c).hasDerivWithinAt)
      (fun _ _ _ _ heq => add_right_cancel heq)
    simpa [abs_one, one_smul] using h
  have hZ : Zexp ((fun t => t + c) '' S) = Real.exp (-c) * Zexp S := by
    unfold Zexp
    rw [hchange, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun hS fun t _ => ?_
    rw [show -(t + c) = -c + (-t) by ring, Real.exp_add]
  have hE : Eexp ((fun t => t + c) '' S) = Eexp S + c := by
    unfold Eexp
    rw [hZ, hchange]
    have hfun : (fun t : ℝ => (t + c) * Real.exp (-(t + c))) =
        (fun t => Real.exp (-c) * (t * Real.exp (-t) + c * Real.exp (-t))) := by
      ext t; rw [show -(t + c) = -c + (-t) by ring, Real.exp_add]; ring
    rw [hfun, MeasureTheory.integral_const_mul]
    have hec : Real.exp (-c) ≠ 0 := (Real.exp_pos _).ne'
    rw [MeasureTheory.integral_add hS_int1 (hS_int0.const_mul c), MeasureTheory.integral_const_mul]
    change Real.exp (-c) * ((∫ t in S, t * Real.exp (-t)) + c * Zexp S) / (Real.exp (-c) * Zexp S) = _
    field_simp [hec, hZ_ne]
  have hV : Vexp ((fun t => t + c) '' S) = Vexp S := by
    unfold Vexp
    rw [hZ, hE, hchange]
    have hfun : (fun t : ℝ => ((t + c) - (Eexp S + c)) ^ 2 * Real.exp (-(t + c))) =
        (fun t => Real.exp (-c) * ((t - Eexp S) ^ 2 * Real.exp (-t))) := by
      ext t; rw [show -(t + c) = -c + (-t) by ring, Real.exp_add]; ring
    rw [hfun, MeasureTheory.integral_const_mul]
    have hec : Real.exp (-c) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hec, hZ_ne]
  unfold Ffunc
  rw [hZ, hE, hV, Real.log_mul (Real.exp_pos _).ne' hZ_ne, Real.log_exp]
  ring

/-- **Inégalité globale de bathtub** (Théorème 4.3, éq. (22)) :
    pour tout ensemble mesurable `S ⊆ ℝ` avec `0 < Z_S < ∞` et `∫_S t² e^{-t} dt < ∞`,
    il existe un intervalle fermé borné `I = [a, b]` de même mesure `Z_I = Z_S` tel que
    `F(S) - F(I) ≥ (E[T_I] - E[T_S])² ≥ 0`. -/
theorem bathtub_inequality (S : Set ℝ) (hS_meas : MeasurableSet S)
    (hZ_pos : 0 < Zexp S)
    (hS_int0 : IntegrableOn (fun t : ℝ => Real.exp (-t)) S)
    (hS_int1 : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) S)
    (hS_int2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t)) S) :
    ∃ a b : ℝ, a < b ∧
      Zexp (Icc a b) = Zexp S ∧
      (Eexp (Icc a b) - Eexp S) ^ 2 ≤ Ffunc S - Ffunc (Icc a b) := by
  set μ := Eexp S
  set c := μ + 1 / 2
  -- Fonction r ↦ Zexp [c - r, c + r] = e^{-c} (e^r - e^{-r}) = 2 e^{-c} sinh(r)
  have hZ_Icc : ∀ r : ℝ, 0 ≤ r → Zexp (Icc (c - r) (c + r)) = Real.exp (-(c - r)) - Real.exp (-(c + r)) := by
    intro r hr
    unfold Zexp
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hd : ∀ t : ℝ, HasDerivAt (fun s => -Real.exp (-s)) (Real.exp (-t)) t := fun t => by
      have h := (hasDerivAt_id t).neg.exp.neg
      exact (h.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).intervalIntegrable _ _)]
    ring
  -- Résolution explicite de 2 e^{-c} sinh(r) = Zexp S
  have hcont_Z : Continuous fun r : ℝ => Real.exp (-(c - r)) - Real.exp (-(c + r)) := by fun_prop
  have htend_Z : Tendsto (fun r : ℝ => Real.exp (-(c - r)) - Real.exp (-(c + r))) atTop atTop := by
    have h1 : Tendsto (fun r : ℝ => Real.exp (-(c - r))) atTop atTop :=
      Real.tendsto_exp_atTop.comp (by
        have : (fun r : ℝ => -(c - r)) = (fun r : ℝ => r - c) := by ext r; ring
        rw [this]; exact tendsto_id.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun r : ℝ => Real.exp (-(c + r))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (by
        have : (fun r : ℝ => -(c + r)) = (fun r : ℝ => (-r) + (-c)) := by ext r; ring
        rw [this]; exact tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds)
    simpa [sub_eq_add_neg] using h1.atTop_add h2.neg
  obtain ⟨R, hR⟩ := (htend_Z.eventually (eventually_gt_atTop (Zexp S))).exists
  have hR_pos : 0 < R := by
    by_contra hle; push Not at hle
    have : Real.exp (-(c - R)) - Real.exp (-(c + R)) ≤ 0 := by
      have := Real.exp_le_exp.mpr (show -(c - R) ≤ -(c + R) by linarith)
      linarith
    linarith
  have hivt := intermediate_value_Icc hR_pos.le hcont_Z.continuousOn
    ⟨by simp [hZ_pos.le], hR.le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := hivt
  have hr_pos : 0 < r := by
    by_contra hle; push Not at hle
    have hr0 : r = 0 := le_antisymm hle hr_mem.1
    rw [hr0] at hr_eq; simp at hr_eq; linarith
  set I := Icc (c - r) (c + r)
  have hZI : Zexp I = Zexp S := by
    rw [hZ_Icc r hr_pos.le]; exact hr_eq
  refine ⟨c - r, c + r, by linarith, hZI, ?_⟩
  -- Potentiel quadratique q(t) = (t - μ)^2 - t = (t - c)^2 - μ - 1/4
  let q : ℝ → ℝ := fun t => (t - μ) ^ 2 - t
  set c₀ := r ^ 2 - μ - 1 / 4
  have hq_eq : ∀ t : ℝ, q t - c₀ = (t - c) ^ 2 - r ^ 2 := fun t => by
    simp only [q, c, c₀]; ring
  have hq_out : ∀ t ∈ S \ I, 0 ≤ q t - c₀ := fun t ⟨_, htI⟩ => by
    rw [hq_eq]
    simp only [I, mem_Icc, not_and_or, not_le] at htI
    rcases htI with hlt | hgt <;> nlinarith
  have hq_in : ∀ t ∈ I \ S, 0 ≤ c₀ - q t := fun t ⟨htI, _⟩ => by
    rw [show c₀ - q t = -(q t - c₀) by ring, hq_eq]
    have ⟨h1, h2⟩ := htI; nlinarith
  -- Intégrabilité de q * exp(-t) sur S et I
  have hI_int0 : IntegrableOn (fun t : ℝ => Real.exp (-t)) I :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).continuousOn.integrableOn_Icc
  have hI_int1 : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) I :=
    (by fun_prop : Continuous fun t : ℝ => t * Real.exp (-t)).continuousOn.integrableOn_Icc
  have hI_int2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t)) I :=
    (by fun_prop : Continuous fun t : ℝ => t ^ 2 * Real.exp (-t)).continuousOn.integrableOn_Icc
  have hq_intS : IntegrableOn (fun t : ℝ => (q t - c₀) * Real.exp (-t)) S := by
    have : (fun t : ℝ => (q t - c₀) * Real.exp (-t)) =
        (fun t => t ^ 2 * Real.exp (-t) - (2 * μ + 1) * (t * Real.exp (-t)) + (μ ^ 2 - c₀) * Real.exp (-t)) := by
      ext t; simp only [q]; ring
    rw [this]
    exact (hS_int2.sub (hS_int1.const_mul _)).add (hS_int0.const_mul _)
  have hq_intI : IntegrableOn (fun t : ℝ => (q t - c₀) * Real.exp (-t)) I := by
    exact (by unfold q; fun_prop : Continuous fun t : ℝ => (q t - c₀) * Real.exp (-t)).continuousOn.integrableOn_Icc
  have hdiff_nn : 0 ≤ (∫ t in S, (q t - c₀) * Real.exp (-t)) - (∫ t in I, (q t - c₀) * Real.exp (-t)) := by
    have hsplitS : ∫ t in S, (q t - c₀) * Real.exp (-t) =
        (∫ t in S \ I, (q t - c₀) * Real.exp (-t)) + (∫ t in S ∩ I, (q t - c₀) * Real.exp (-t)) := by
      rw [← MeasureTheory.setIntegral_union (disjoint_sdiff_self_left.mono_right inter_subset_right)
            (hS_meas.inter measurableSet_Icc)
            (hq_intS.mono_set Set.sdiff_subset) (hq_intS.mono_set inter_subset_left)]
      rw [Set.sdiff_union_inter]
    have hsplitI : ∫ t in I, (q t - c₀) * Real.exp (-t) =
        (∫ t in I \ S, (q t - c₀) * Real.exp (-t)) + (∫ t in S ∩ I, (q t - c₀) * Real.exp (-t)) := by
      rw [← MeasureTheory.setIntegral_union (disjoint_sdiff_self_left.mono_right inter_subset_left)
            (hS_meas.inter measurableSet_Icc)
            (hq_intI.mono_set Set.sdiff_subset) (hq_intI.mono_set inter_subset_right)]
      rw [inter_comm S I, Set.sdiff_union_inter]
    rw [hsplitS, hsplitI]
    have h1 : 0 ≤ ∫ t in S \ I, (q t - c₀) * Real.exp (-t) :=
      MeasureTheory.setIntegral_nonneg (hS_meas.diff measurableSet_Icc) fun t ht => mul_nonneg (hq_out t ht) (Real.exp_pos _).le
    have h2 : 0 ≤ ∫ t in I \ S, (c₀ - q t) * Real.exp (-t) :=
      MeasureTheory.setIntegral_nonneg (measurableSet_Icc.diff hS_meas) fun t ht => mul_nonneg (hq_in t ht) (Real.exp_pos _).le
    have hneg : ∫ t in I \ S, (q t - c₀) * Real.exp (-t) = -∫ t in I \ S, (c₀ - q t) * Real.exp (-t) := by
      rw [← MeasureTheory.integral_neg]; refine MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.diff hS_meas) fun t _ => by ring
    linarith
  -- Simplification : ∫_S (q - c0) e^{-t} = Z_S * (Var_S - E_S - c0),
  -- ∫_I (q - c0) e^{-t} = Z_I * (Var_I + (E_I - E_S)^2 - E_I - c0)
  have hevalS : ∫ t in S, (q t - c₀) * Real.exp (-t) = Zexp S * (Vexp S - Eexp S - c₀) := by
    have hS_sq : IntegrableOn (fun t : ℝ => (t - μ) ^ 2 * Real.exp (-t)) S := by
      have : (fun t => (t - μ) ^ 2 * Real.exp (-t)) =
          (fun t => (t ^ 2 * Real.exp (-t) - 2 * μ * (t * Real.exp (-t))) + μ ^ 2 * Real.exp (-t)) := by
        ext t; ring
      rw [this]; exact (hS_int2.sub (hS_int1.const_mul _)).add (hS_int0.const_mul _)
    have : (fun t : ℝ => (q t - c₀) * Real.exp (-t)) =
        (fun t => ((t - μ) ^ 2 * Real.exp (-t) - t * Real.exp (-t)) - c₀ * Real.exp (-t)) := by
      ext t; simp only [q]; ring
    rw [this]
    have hs1 := MeasureTheory.integral_sub (μ := volume.restrict S) (hS_sq.sub hS_int1) (hS_int0.const_mul c₀)
    have hs2 := MeasureTheory.integral_sub (μ := volume.restrict S) hS_sq hS_int1
    simp only [Pi.sub_apply] at hs1 hs2
    rw [hs1, hs2, MeasureTheory.integral_const_mul]
    change (∫ t in S, (t - Eexp S) ^ 2 * Real.exp (-t)) - (∫ t in S, t * Real.exp (-t)) - c₀ * Zexp S =
      Zexp S * (Vexp S - Eexp S - c₀)
    unfold Vexp Eexp; field_simp [hZ_pos.ne']
    have hfun : (fun t : ℝ => (t * Zexp S - ∫ t in S, t * Real.exp (-t)) ^ 2 * Real.exp (-t) / Zexp S ^ 2) =
        (fun t : ℝ => (Zexp S * t - ∫ t in S, t * Real.exp (-t)) ^ 2 * Real.exp (-t) / Zexp S ^ 2) := by
      ext t; ring
    rw [hfun]
  have hevalI : ∫ t in I, (q t - c₀) * Real.exp (-t) =
      Zexp I * (Vexp I + (Eexp I - Eexp S) ^ 2 - Eexp I - c₀) := by
    have hI_sq : IntegrableOn (fun t : ℝ => (t - Eexp I) ^ 2 * Real.exp (-t)) I :=
      (by fun_prop : Continuous fun t : ℝ => (t - Eexp I) ^ 2 * Real.exp (-t)).continuousOn.integrableOn_Icc
    have : (fun t : ℝ => (q t - c₀) * Real.exp (-t)) =
        (fun t => (((t - Eexp I) ^ 2 * Real.exp (-t) +
          2 * (Eexp I - μ) * (t * Real.exp (-t))) -
          (Eexp I ^ 2 - μ ^ 2 + c₀) * Real.exp (-t)) - t * Real.exp (-t)) := by
      ext t; simp only [q]; ring
    rw [this]
    have hi1 := MeasureTheory.integral_sub (μ := volume.restrict I)
      ((hI_sq.add (hI_int1.const_mul (2 * (Eexp I - μ)))).sub (hI_int0.const_mul (Eexp I ^ 2 - μ ^ 2 + c₀))) hI_int1
    have hi2 := MeasureTheory.integral_sub (μ := volume.restrict I)
      (hI_sq.add (hI_int1.const_mul (2 * (Eexp I - μ)))) (hI_int0.const_mul (Eexp I ^ 2 - μ ^ 2 + c₀))
    have hi3 := MeasureTheory.integral_add (μ := volume.restrict I)
      hI_sq (hI_int1.const_mul (2 * (Eexp I - μ)))
    simp only [Pi.add_apply, Pi.sub_apply] at hi1 hi2 hi3
    rw [hi1, hi2, hi3, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    change (∫ t in I, (t - Eexp I) ^ 2 * Real.exp (-t)) + 2 * (Eexp I - Eexp S) * (∫ t in I, t * Real.exp (-t)) -
        (Eexp I ^ 2 - Eexp S ^ 2 + c₀) * Zexp I - (∫ t in I, t * Real.exp (-t)) =
      Zexp I * (Vexp I + (Eexp I - Eexp S) ^ 2 - Eexp I - c₀)
    have hZ_I_ne : Zexp I ≠ 0 := by rw [hZI]; exact hZ_pos.ne'
    have hm1_I : ∫ t in I, t * Real.exp (-t) = Zexp I * Eexp I := by
      unfold Eexp; field_simp [hZ_I_ne]
    have hv_I : ∫ t in I, (t - Eexp I) ^ 2 * Real.exp (-t) = Zexp I * Vexp I := by
      unfold Vexp; field_simp [hZ_I_ne]
    rw [hm1_I, hv_I]; ring
  rw [hevalS, hevalI, hZI] at hdiff_nn
  have hle : Vexp I + (Eexp I - Eexp S) ^ 2 - Eexp I ≤ Vexp S - Eexp S := by nlinarith
  unfold Ffunc; rw [hZI]; linarith

/-- **Dérivée exacte de `Ψ(L)`** pour tout `L > 0` :
    `Ψ'(L) = (L * e^{-L} * (1 + e^{-L}) / (1 - e^{-L})³) * (L - 3 * tanh(L / 2))`. -/
theorem hasDerivAt_Ψ {L : ℝ} (hL : 0 < L) :
    HasDerivAt Ψ
      ((L * Real.exp (-L) * (1 + Real.exp (-L)) / (1 - Real.exp (-L)) ^ 3) * γ L) L := by
  have he_lt : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hne : 1 - Real.exp (-L) ≠ 0 := by linarith
  have hde : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-L)) L := by
    simpa using (hasDerivAt_id L).neg.exp
  have hd1m : HasDerivAt (fun s => 1 - Real.exp (-s)) (Real.exp (-L)) L := by
    have := (hasDerivAt_const L (1 : ℝ)).sub hde
    convert this using 1; ring
  have hd_log : HasDerivAt (fun s => -Real.log (1 - Real.exp (-s)))
      (-Real.exp (-L) / (1 - Real.exp (-L))) L := by
    have := (hd1m.log hne).neg
    convert this using 1; ring
  have hd_t2 : HasDerivAt (fun s => s * Real.exp (-s) / (1 - Real.exp (-s)))
      (((1 - L) * Real.exp (-L) * (1 - Real.exp (-L)) - L * Real.exp (-L) * Real.exp (-L)) /
        (1 - Real.exp (-L)) ^ 2) L := by
    have hnum : HasDerivAt (fun s => s * Real.exp (-s)) ((1 - L) * Real.exp (-L)) L := by
      have h := (hasDerivAt_id L).mul hde
      exact (h.congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp only [Pi.mul_apply, id_eq])
    exact hnum.div hd1m hne
  have hd_t3 : HasDerivAt (fun s => s ^ 2 * Real.exp (-s) / (1 - Real.exp (-s)) ^ 2)
      (((2 * L - L ^ 2) * Real.exp (-L) * (1 - Real.exp (-L)) ^ 2 -
          L ^ 2 * Real.exp (-L) * (2 * (1 - Real.exp (-L)) * Real.exp (-L))) /
        (1 - Real.exp (-L)) ^ 4) L := by
    have hnum : HasDerivAt (fun s => s ^ 2 * Real.exp (-s)) ((2 * L - L ^ 2) * Real.exp (-L)) L := by
      have h := (hasDerivAt_pow 2 L).mul hde
      exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hden : HasDerivAt (fun s => (1 - Real.exp (-s)) ^ 2)
        (2 * (1 - Real.exp (-L)) * Real.exp (-L)) L := by
      have h := hd1m.pow 2
      exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hdiv := hnum.div hden (pow_ne_zero 2 hne)
    exact (hdiv.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hcomb := (hd_log.add hd_t2).sub hd_t3
  have htanh : Real.tanh (L / 2) = (1 - Real.exp (-L)) / (1 + Real.exp (-L)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : Real.exp (L / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hmul : Real.exp (L / 2) * Real.exp (-L) = Real.exp (-(L / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsum_pos : Real.exp (L / 2) + Real.exp (-(L / 2)) ≠ 0 := by positivity
    have hsum2 : 1 + Real.exp (-L) ≠ 0 := by positivity
    field_simp [hsum_pos, hsum2]
    nlinarith [hmul]
  refine (hcomb.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · unfold γ; rw [htanh]
    have hsum_pos : 1 + Real.exp (-L) ≠ 0 := by positivity
    field_simp [hne, hsum_pos]; ring
  · unfold Ψ; simp only [Pi.add_apply, Pi.sub_apply]

/-- Dérivée exacte de `γ(L) = L - 3 * tanh(L / 2)` : `γ'(L) = 1 - (3/2) / cosh(L/2)²`. -/
lemma hasDerivAt_γ (L : ℝ) :
    HasDerivAt γ (1 - (3 / 2 : ℝ) / (Real.cosh (L / 2)) ^ 2) L := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) (Real.exp (L / 2) * (1 / 2)) L := by
    have := ((hasDerivAt_id L).div_const 2).exp
    exact (this.congr_deriv (by simp only [id_eq])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp only [id_eq])
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(s / 2))) (Real.exp (-(L / 2)) * (-(1 / 2))) L := by
    have := ((hasDerivAt_id L).div_const 2).neg.exp
    exact (this.congr_deriv (by simp only [Pi.neg_apply, id_eq])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp only [Pi.neg_apply, id_eq])
  have hnum := h1.sub h2
  have hden := h1.add h2
  have hden_ne : Real.exp (L / 2) + Real.exp (-(L / 2)) ≠ 0 := by positivity
  have htanh : HasDerivAt (fun s : ℝ => Real.tanh (s / 2))
      ((1 / 2 : ℝ) / (Real.cosh (L / 2)) ^ 2) L := by
    have hq := hnum.div hden hden_ne
    refine (hq.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    · rw [Real.cosh_eq]
      dsimp only [Pi.sub_apply, Pi.add_apply]
      have hmul : Real.exp (L / 2) * Real.exp (-(L / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      field_simp [hden_ne]
      nlinarith [hmul]
    · dsimp only [Pi.div_apply, Pi.sub_apply, Pi.add_apply]
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hne : Real.exp (s / 2) + Real.exp (-(s / 2)) ≠ 0 := by positivity
      field_simp [hne]
  have htot := (hasDerivAt_id L).sub (htanh.const_mul 3)
  refine (htot.congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by unfold γ; simp only [Pi.sub_apply, id_eq])

/-- **Existence et unicité de `L*`** solution positive de `L* = 3 * tanh(L*/2)`
    (la preuve d'existence encadre `L*` entre `2` et `3`). -/
theorem exists_unique_L_star :
    ∃! L : ℝ, 0 < L ∧ L = 3 * Real.tanh (L / 2) := by
  -- γ'(L) = 1 - 3/(2 cosh²(L/2)) est strictement croissante de -1/2 à 1 sur [0, ∞)
  have hγ'_strict : StrictMonoOn (fun L => 1 - (3 / 2 : ℝ) / (Real.cosh (L / 2)) ^ 2) (Ici 0) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := ha
    have hb0 : 0 ≤ b := hb
    have hch_lt : Real.cosh (a / 2) < Real.cosh (b / 2) :=
      Real.cosh_strictMonoOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have hsq : (Real.cosh (a / 2)) ^ 2 < (Real.cosh (b / 2)) ^ 2 := by
      nlinarith [Real.cosh_pos (a / 2), Real.cosh_pos (b / 2)]
    have hdiv := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3 / 2)
      (sq_pos_of_pos (Real.cosh_pos (a / 2))) hsq
    linarith
  -- Encadrement numérique direct : γ(2) < 0 < γ(3)
  have hγ_neg_2 : γ 2 < 0 := by
    unfold γ; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < Real.exp 1 + Real.exp (-1) := by positivity
    have he_lo : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he_inv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    rw [show (2 : ℝ) / 2 = 1 by norm_num, he_inv]
    have hmul : ((Real.exp 1 - (Real.exp 1)⁻¹) / 2) / ((Real.exp 1 + (Real.exp 1)⁻¹) / 2) =
        ((Real.exp 1) ^ 2 - 1) / ((Real.exp 1) ^ 2 + 1) := by
      field_simp [(Real.exp_pos 1).ne']
    rw [hmul]
    have : (2 : ℝ) / 3 < ((Real.exp 1) ^ 2 - 1) / ((Real.exp 1) ^ 2 + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  have hγ_pos_3 : 0 < γ 3 := by
    unfold γ
    have : Real.tanh (3 / 2 : ℝ) < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-(3 / 2 : ℝ))]
    linarith
  have hcont_γ : Continuous γ := continuous_iff_continuousAt.mpr fun L => (hasDerivAt_γ L).continuousAt
  obtain ⟨Lstar, hLmem, hL0⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3)
    hcont_γ.continuousOn ⟨hγ_neg_2.le, hγ_pos_3.le⟩
  have hLpos : 0 < Lstar := by linarith [hLmem.1]
  have hLeq : Lstar = 3 * Real.tanh (Lstar / 2) := by unfold γ at hL0; linarith
  -- Unicité : si 0 < L₁ < L₂ sont deux zéros de γ, par Rolle γ'(c₁) = 0 sur (0, L₁) et γ'(c₂) = 0 sur (L₁, L₂),
  -- contredisant la stricte monotonie de γ' sur [0, ∞) !
  refine ⟨Lstar, ⟨hLpos, hLeq⟩, ?_⟩
  rintro L' ⟨hL'pos, hL'eq⟩
  have hγL' : γ L' = 0 := by unfold γ; linarith
  have hγ0 : γ 0 = 0 := by unfold γ; simp [Real.tanh_zero]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c₁, hc₁, hdc₁⟩ := exists_deriv_eq_zero hL'pos hcont_γ.continuousOn (hγ0.trans hγL'.symm)
    obtain ⟨c₂, hc₂, hdc₂⟩ := exists_deriv_eq_zero hlt hcont_γ.continuousOn (hγL'.trans hL0.symm)
    rw [(hasDerivAt_γ c₁).deriv] at hdc₁
    rw [(hasDerivAt_γ c₂).deriv] at hdc₂
    have hlt' := hγ'_strict hc₁.1.le (le_trans hL'pos.le hc₂.1.le) (lt_trans hc₁.2 hc₂.1)
    linarith
  · obtain ⟨c₁, hc₁, hdc₁⟩ := exists_deriv_eq_zero hLpos hcont_γ.continuousOn (hγ0.trans hL0.symm)
    obtain ⟨c₂, hc₂, hdc₂⟩ := exists_deriv_eq_zero hgt hcont_γ.continuousOn (hL0.trans hγL'.symm)
    rw [(hasDerivAt_γ c₁).deriv] at hdc₁
    rw [(hasDerivAt_γ c₂).deriv] at hdc₂
    have hlt' := hγ'_strict hc₁.1.le (le_trans hLpos.le hc₂.1.le) (lt_trans hc₁.2 hc₂.1)
    linarith

/-- L'unique racine positive `L*` de `L = 3 tanh(L / 2)`. -/
def L_star : ℝ := exists_unique_L_star.choose

lemma L_star_spec : 0 < L_star ∧ L_star = 3 * Real.tanh (L_star / 2) :=
  exists_unique_L_star.choose_spec.1

/-- **Minimalité globale stricte de `L*`** : pour tout `L > 0` avec `L ≠ L*`, `Ψ(L*) < Ψ(L)`. -/
theorem Ψ_strict_min_at_L_star {L : ℝ} (hL : 0 < L) (hne : L ≠ L_star) :
    Ψ L_star < Ψ L := by
  have hγ'_strict : StrictMonoOn (fun s => 1 - (3 / 2 : ℝ) / (Real.cosh (s / 2)) ^ 2) (Ici 0) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := ha
    have hb0 : 0 ≤ b := hb
    have hch_lt : Real.cosh (a / 2) < Real.cosh (b / 2) :=
      Real.cosh_strictMonoOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have hsq : (Real.cosh (a / 2)) ^ 2 < (Real.cosh (b / 2)) ^ 2 := by
      nlinarith [Real.cosh_pos (a / 2), Real.cosh_pos (b / 2)]
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3 / 2)
      (sq_pos_of_pos (Real.cosh_pos (a / 2))) hsq]
  have hcont_γ : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_γ s).continuousAt
  have hγ0 : γ 0 = 0 := by unfold γ; simp [Real.tanh_zero]
  have hγLstar : γ L_star = 0 := by unfold γ; linarith [L_star_spec.2]
  have hγ_neg_on : ∀ s : ℝ, 0 < s → s < L_star → γ s < 0 := by
    intro s hs0 hsL
    by_contra hge; push Not at hge
    -- Par Rolle sur (0, s) : γ'(c₁) = 0? Non: γ(0)=0, γ(s)≥0, γ(L*)=0 → ∃ c₁ ∈ (0,s) with γ'(c₁) ≥ 0,
    -- et ∃ c₂ ∈ (s, L*) with γ'(c₂) ≤ 0, contredisant hγ'_strict!
    obtain ⟨c₁, hc₁, hdc₁⟩ := exists_hasDerivAt_eq_slope γ (fun x => 1 - (3 / 2) / (Real.cosh (x / 2)) ^ 2)
      hs0 hcont_γ.continuousOn (fun x _ => hasDerivAt_γ x)
    obtain ⟨c₂, hc₂, hdc₂⟩ := exists_hasDerivAt_eq_slope γ (fun x => 1 - (3 / 2) / (Real.cosh (x / 2)) ^ 2)
      hsL hcont_γ.continuousOn (fun x _ => hasDerivAt_γ x)
    have hc1_nn : 0 ≤ 1 - (3 / 2) / (Real.cosh (c₁ / 2)) ^ 2 := by
      rw [hdc₁]; exact div_nonneg (by linarith) (by linarith)
    have hc2_np : 1 - (3 / 2) / (Real.cosh (c₂ / 2)) ^ 2 ≤ 0 := by
      rw [hdc₂]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith [hγ'_strict hc₁.1.le (le_trans hs0.le hc₂.1.le) (lt_trans hc₁.2 hc₂.1)]
  have hγ_pos_on : ∀ s : ℝ, L_star < s → 0 < γ s := by
    intro s hsL
    by_contra hle; push Not at hle
    obtain ⟨c₁, hc₁, hdc₁⟩ := exists_hasDerivAt_eq_slope γ (fun x => 1 - (3 / 2) / (Real.cosh (x / 2)) ^ 2)
      L_star_spec.1 hcont_γ.continuousOn (fun x _ => hasDerivAt_γ x)
    obtain ⟨c₂, hc₂, hdc₂⟩ := exists_hasDerivAt_eq_slope γ (fun x => 1 - (3 / 2) / (Real.cosh (x / 2)) ^ 2)
      hsL hcont_γ.continuousOn (fun x _ => hasDerivAt_γ x)
    have hc1_eq : 1 - (3 / 2) / (Real.cosh (c₁ / 2)) ^ 2 = 0 := by rw [hdc₁, hγ0, hγLstar]; simp
    have hc2_np : 1 - (3 / 2) / (Real.cosh (c₂ / 2)) ^ 2 ≤ 0 := by
      rw [hdc₂, hγLstar]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith [hγ'_strict hc₁.1.le (le_trans L_star_spec.1.le hc₂.1.le) (lt_trans hc₁.2 hc₂.1)]
  have hfac_pos : ∀ s : ℝ, 0 < s → 0 < s * Real.exp (-s) * (1 + Real.exp (-s)) / (1 - Real.exp (-s)) ^ 3 := by
    intro s hs
    have h1 : 0 < 1 - Real.exp (-s) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -s < 0)]
    positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn Ψ (Ioc 0 L_star) :=
      strictAntiOn_of_deriv_neg (convex_Ioc 0 L_star)
        (fun s hs => (hasDerivAt_Ψ hs.1).continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Ioc] at hs
          rw [(hasDerivAt_Ψ hs.1).deriv]
          exact mul_neg_of_pos_of_neg (hfac_pos s hs.1) (hγ_neg_on s hs.1 hs.2))
    exact hanti ⟨hL, hlt.le⟩ ⟨L_star_spec.1, le_rfl⟩ hlt
  · have hmono : StrictMonoOn Ψ (Ici L_star) :=
      strictMonoOn_of_deriv_pos (convex_Ici L_star)
        (fun s hs => (hasDerivAt_Ψ (lt_of_lt_of_le L_star_spec.1 hs)).continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Ici] at hs
          rw [(hasDerivAt_Ψ (lt_trans L_star_spec.1 hs)).deriv]
          exact mul_pos (hfac_pos s (lt_trans L_star_spec.1 hs)) (hγ_pos_on s hs))
    exact hmono (mem_Ici.mpr le_rfl) hgt.le hgt

/-- **Identité simplifiée exacte en `L*`** :
    `Ψ(L*) = -log(1 - e^{-L*}) + (L*² - 2L* - 3) / 4`. -/
theorem Ψ_at_L_star_simplified :
    Ψ L_star = -Real.log (1 - Real.exp (-L_star)) + (L_star ^ 2 - 2 * L_star - 3) / 4 := by
  have hLpos := L_star_spec.1
  have hLeq := L_star_spec.2
  have htanh : Real.tanh (L_star / 2) = (1 - Real.exp (-L_star)) / (1 + Real.exp (-L_star)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hmul : Real.exp (L_star / 2) * Real.exp (-L_star) = Real.exp (-(L_star / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsum_pos : Real.exp (L_star / 2) + Real.exp (-(L_star / 2)) ≠ 0 := by positivity
    have hsum2 : 1 + Real.exp (-L_star) ≠ 0 := by positivity
    field_simp [hsum_pos, hsum2]; nlinarith [hmul]
  rw [htanh] at hLeq
  have h1m : 1 - Real.exp (-L_star) ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -L_star < 0)]
  have h1p : 1 + Real.exp (-L_star) ≠ 0 := by positivity
  have hrat : Real.exp (-L_star) / (1 - Real.exp (-L_star)) = (3 - L_star) / (2 * L_star) := by
    field_simp [h1m, h1p, hLpos.ne'] at hLeq ⊢; linarith
  have hinv : 1 / (1 - Real.exp (-L_star)) = (3 + L_star) / (2 * L_star) := by
    have : 1 / (1 - Real.exp (-L_star)) = 1 + Real.exp (-L_star) / (1 - Real.exp (-L_star)) := by
      field_simp [h1m]; ring
    rw [this, hrat]; field_simp [hLpos.ne']; ring
  unfold Ψ
  have ht2 : L_star * Real.exp (-L_star) / (1 - Real.exp (-L_star)) = (3 - L_star) / 2 := by
    rw [mul_div_assoc, hrat]; field_simp [hLpos.ne']
  have ht3 : L_star ^ 2 * Real.exp (-L_star) / (1 - Real.exp (-L_star)) ^ 2 =
      (3 - L_star) * (3 + L_star) / 4 := by
    have : L_star ^ 2 * Real.exp (-L_star) / (1 - Real.exp (-L_star)) ^ 2 =
        L_star ^ 2 * (Real.exp (-L_star) / (1 - Real.exp (-L_star))) * (1 / (1 - Real.exp (-L_star))) := by
      field_simp [h1m]
    rw [this, hrat, hinv]; field_simp [hLpos.ne']; ring
  rw [ht2, ht3]; ring

end Theorem4

end Open100.Open064
