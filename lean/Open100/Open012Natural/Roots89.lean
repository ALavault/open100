import Open100.Open012Natural.Turan89

/-! Exact real-root count by sign changes on a grid of mesh 1/1000.
The grid points were suggested by problems/OPEN-012/natural89/points.txt. -/

namespace Open100.Natural012
open Polynomial Open100.Open012

def scaled (f : ℕ → ℤ) (z : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => (scaled f z n + f n * z ^ n) * 1000

lemma scaled_sum (f : ℕ → ℤ) (z : ℤ) (n : ℕ) :
    (scaled f z n : ℝ) =
    (∑ i ∈ Finset.range n, (f i : ℝ) * ((z : ℝ) / 1000) ^ i) * 1000 ^ n := by
  induction n with
  | zero => simp [scaled]
  | succ n ih =>
    rw [scaled, Finset.sum_range_succ, pow_succ (1000 : ℝ), div_pow]
    push_cast
    rw [ih]
    have hn : (1000 : ℝ)^n ≠ 0 := by positivity
    field_simp

def changes (g : ℤ → ℤ) (a : ℤ) : List ℤ → Bool
  | [] => decide (a ≤ 0)
  | b :: bs => decide (a < b) && decide (g a * g b < 0) && changes g b bs

theorem brackets (p : ℝ[X]) (g : ℤ → ℤ) (c : ℝ) (hc : 0 < c)
    (he : ∀ a : ℤ, (g a : ℝ) = p.eval ((a : ℝ) / 1000) * c)
    (a : ℤ) (bs : List ℤ) (h : changes g a bs = true) :
    ∃ S : Finset ℝ, S.card = bs.length ∧
      ∀ r ∈ S, (a : ℝ) / 1000 < r ∧ r < 0 ∧ p.IsRoot r := by
  induction bs generalizing a with
  | nil => exact ⟨∅, rfl, by simp⟩
  | cons b bs ih =>
    simp only [changes, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hab, hs⟩, ht⟩ := h
    obtain ⟨S, hS, hmem⟩ := ih b ht
    have hab' : (a : ℝ)/1000 < (b : ℝ)/1000 := by gcongr
    have hb : (b : ℝ)/1000 ≤ 0 := by
      by_cases hemp : bs = []
      · subst bs
        simp only [changes, decide_eq_true_eq] at ht
        exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ht) (by norm_num)
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (hS.symm ▸ List.length_pos_iff.mpr hemp)
        exact ((hmem x hx).1.trans (hmem x hx).2.1).le
    have hs' : (g a : ℝ) * (g b : ℝ) < 0 := by exact_mod_cast hs
    rw [he, he, mul_mul_mul_comm] at hs'
    have hsign := neg_of_mul_neg_left hs' (mul_pos hc hc).le
    have cont : ContinuousOn (fun x => p.eval x) (Set.Icc (a/1000 : ℝ) (b/1000 : ℝ)) :=
      p.continuous.continuousOn
    obtain ⟨r, hr, hz⟩ : ∃ r ∈ Set.Ioo (a/1000 : ℝ) (b/1000 : ℝ), p.eval r = 0 := by
      rcases mul_neg_iff.mp hsign with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
      · exact intermediate_value_Ioo' hab'.le cont ⟨hb', ha⟩
      · exact intermediate_value_Ioo hab'.le cont ⟨ha, hb'⟩
    have hnot : r ∉ S := fun hrS => (not_lt_of_ge hr.2.le) (hmem r hrS).1
    refine ⟨insert r S, by rw [Finset.card_insert_of_notMem hnot, hS, List.length_cons], ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨hr.1, hr.2.trans_le hb, hz⟩
    · exact ⟨hab'.trans (hmem x hx).1, (hmem x hx).2⟩

private def grid : List ℤ :=
  [-357424, -121408, -50436, -18626, -13414, -10150, -7939, -6360, -5190, -4296,
   -3596, -3038, -2586, -2214, -1904, -1644, -1424, -1235, -1073, -933, -810,
   -704, -610, -528, -455, -391, -334, -283, -239, -199, -165, -134, -108, -85,
   -65, -48, -34, -23, -14, -7, -3, 0]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem signs89 :
    changes (fun z => scaled coeff89 z 45) (-10000000) grid = true := by
  decide +kernel

theorem natural89_roots :
    let p := (N (skew2Row 6 38 7)).map (Int.castRingHom ℝ)
    p.roots.card = 42 ∧ p.roots.toFinset.card = 42 ∧ ∀ x ∈ p.roots, x < 0 := by
  let p := (N (skew2Row 6 38 7)).map (Int.castRingHom ℝ)
  have hd : p.natDegree = 44 := by
    unfold p
    rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ))]
    exact alexandersson89.2.2.2.1
  have he (z : ℤ) : (scaled coeff89 z 45 : ℝ) = p.eval ((z : ℝ)/1000) * 1000^45 := by
    rw [scaled_sum, eval_eq_sum_range' (show p.natDegree < 45 by omega)]
    simp only [p, coeff_map, coeff89_eq, Int.coe_castRingHom]
  obtain ⟨S, hcard, hS⟩ := brackets p _ _ (by positivity) he _ _ signs89
  have hc : S.card = 42 := hcard
  have hp : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hd; omega
  have hsub : S ⊆ p.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hS x hx).2.2)
  have hu : p.roots.card ≤ 42 := by
    by_contra! h
    obtain ⟨q, hq, hdeg, _⟩ := p.exists_prod_multiset_X_sub_C_mul
    apply natural89_not_realRooted
    change p.Splits
    rw [← hq]
    refine Splits.mul (Splits.multisetProd ?_) (Splits.of_natDegree_le_one (by omega))
    intro f hf
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C x
  have hle := p.roots.toFinset_card_le
  have hlo := Finset.card_le_card hsub
  have eq := Finset.eq_of_subset_of_card_le hsub (by omega)
  change p.roots.card = 42 ∧ p.roots.toFinset.card = 42 ∧ ∀ x ∈ p.roots, x < 0
  rw [← eq]
  exact ⟨by omega, hc, fun x hx => (hS x (eq.symm ▸ Multiset.mem_toFinset.mpr hx)).2.1⟩

#print axioms natural89_roots
end Open100.Natural012
