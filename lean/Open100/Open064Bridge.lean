import Mathlib
import Open100.Open064

/-!
# OPEN-064 — Pont intégral Lebesgue 5D

Ce fichier relie directement la réfutation algébrique `Open100.Open064.witness_A5_lt_B5`
aux véritables intégrales doubles de Lebesgue sur `EuclideanSpace ℝ (Fin 5)` muni de
`MeasureTheory.volume`.

Contenu (zéro `sorry`, zéro `admit`, zéro `axiom`, zéro `native_decide`) :
1. Volume exact des boules et couronnes 5D (`volume_annulus5_witness`).
2. Lemme général d'intégration radiale sur `closedBall 0 R ⊂ ℝ^n` (par Tonelli + IPP 1D).
3. Tranchage de Fubini `ℝ^5 ≃ᵐ ℝ × ℝ^4` et volume `vol(B_5(1)) = (16/15) * vol(B_4(1))`.
4. Invariance rotationnelle via réflexion de Householder.
5. Potentiel exact `∫_{B_5(R)} ‖x - y‖ dy = vol(B_5(1)) * R^6 * g5_in (‖x‖ / R)`.
6. Intégrales doubles exactes de `‖x - y‖` sur `B_5(R) × B_5(R)` et `B_5(r) × B_5(R)`.
7. Moment d'ordre 2 exact par symétrie `x ↦ -x` sur `B_5(R)` et `A_5(r, R)`.
8. Théorème final `annulus5_beats_unit_ball`.
-/

noncomputable section

namespace Open100.Open064Bridge

open Real MeasureTheory Set Filter Topology intervalIntegral
open scoped RealInnerProductSpace Pointwise

/-- Espace euclidien de dimension `5`. -/
abbrev E5 := EuclideanSpace ℝ (Fin 5)

/-- Espace euclidien de dimension `4`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Boule euclidienne fermée de rayon `R` en dimension `5`. -/
def ball5 (R : ℝ) : Set E5 := {x | ‖x‖ ≤ R}

/-- Couronne euclidienne fermée de rayons `r` et `R` en dimension `5`. -/
def annulus5 (r R : ℝ) : Set E5 := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ R}

/-- Variance des distances euclidiennes sur un domaine `Ω ⊂ ℝ^5`. -/
noncomputable def distVar5 (Ω : Set E5) : ℝ :=
  let vol := (volume Ω).toReal
  (vol ^ 2)⁻¹ * (∫ x in Ω, ∫ y in Ω, ‖x - y‖ ^ 2) -
    ((vol ^ 2)⁻¹ * (∫ x in Ω, ∫ y in Ω, ‖x - y‖)) ^ 2

private abbrev ball4 (R : ℝ) : Set E4 := {u | ‖u‖ ≤ R}

private lemma ball5_eq_closedBall (R : ℝ) : ball5 R = Metric.closedBall (0 : E5) R := by
  ext x; simp [ball5, dist_zero_right]

private lemma ball4_eq_closedBall (R : ℝ) : ball4 R = Metric.closedBall (0 : E4) R := by
  ext x; simp [ball4, dist_zero_right]

private lemma measurableSet_ball5 (R : ℝ) : MeasurableSet (ball5 R) := by
  rw [ball5_eq_closedBall]; exact measurableSet_closedBall

private lemma measurableSet_ball4 (R : ℝ) : MeasurableSet (ball4 R) := by
  rw [ball4_eq_closedBall]; exact measurableSet_closedBall

private lemma measurableSet_annulus5 (r R : ℝ) : MeasurableSet (annulus5 r R) := by
  have : annulus5 r R = {x : E5 | r ≤ ‖x‖} ∩ {x : E5 | ‖x‖ ≤ R} := rfl
  rw [this]
  exact (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

private lemma neg_mem_ball5 {R : ℝ} {x : E5} : -x ∈ ball5 R ↔ x ∈ ball5 R := by
  simp [ball5]

private lemma neg_mem_annulus5 {r R : ℝ} {x : E5} : -x ∈ annulus5 r R ↔ x ∈ annulus5 r R := by
  simp [annulus5]

/-! ## 1. Volumes des boules, sphères et couronnes -/

lemma volume_closedBall_euclidean (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) =
      ENNReal.ofReal (R ^ n) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  by_cases hR0 : R = 0
  · subst hR0
    cases n with
    | zero =>
      have h0 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 0 = {0} := Metric.closedBall_zero
      have h1 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 = {0} := by
        ext x; simp [Subsingleton.elim x 0]
      rw [h0, h1, pow_zero, ENNReal.ofReal_one, one_mul]
    | succ m =>
      have h0 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 = {0} :=
        Metric.closedBall_zero
      rw [h0, zero_pow (Nat.succ_ne_zero m), ENNReal.ofReal_zero, zero_mul]
      exact measure_singleton 0
  · have hpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have hset : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R =
        R • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      ext x
      simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne',
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      rw [inv_mul_le_iff₀ hpos, mul_one]
    rw [hset, Measure.addHaar_smul, finrank_euclideanSpace_fin,
        abs_of_nonneg (pow_nonneg hpos.le n)]

lemma volume_closedBall_toReal (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).toReal =
      R ^ n * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  rw [volume_closedBall_euclidean n hR, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR n)]

lemma volume_closedBall_lt_top (n : ℕ) (R : ℝ) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) < ⊤ :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).measure_lt_top

lemma volume_closedBall_pos (n : ℕ) {R : ℝ} (hR : 0 < R) :
    0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
  lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hR⟩)
    (measure_mono Metric.ball_subset_closedBall)

lemma volume_ball5_eq (R : ℝ) (hR : 0 ≤ R) :
    volume (ball5 R) = ENNReal.ofReal (R ^ 5) * volume (ball5 1) := by
  simpa [ball5_eq_closedBall] using volume_closedBall_euclidean 5 hR

lemma volume_ball5_pos : 0 < (volume (ball5 1)).toReal := by
  rw [ball5_eq_closedBall]
  exact ENNReal.toReal_pos (volume_closedBall_pos 5 one_pos).ne'
    (volume_closedBall_lt_top 5 1).ne

lemma volume_ball4_pos : 0 < (volume (ball4 1)).toReal := by
  rw [ball4_eq_closedBall]
  exact ENNReal.toReal_pos (volume_closedBall_pos 4 one_pos).ne'
    (volume_closedBall_lt_top 4 1).ne

lemma volume_ball5_lt_top (R : ℝ) : volume (ball5 R) < ⊤ := by
  rw [ball5_eq_closedBall]; exact volume_closedBall_lt_top 5 R

lemma volume_ball4_lt_top (R : ℝ) : volume (ball4 R) < ⊤ := by
  rw [ball4_eq_closedBall]; exact volume_closedBall_lt_top 4 R

lemma volume_sphere_zero (n : ℕ) (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    volume {x : EuclideanSpace ℝ (Fin n) | ‖x‖ = R} = 0 := by
  set S : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖x‖ = R}
  by_cases hR0 : R = 0
  · subst hR0
    have : S = {0} := by ext x; simp [S]
    rw [this]
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      infer_instance
    exact measure_singleton 0
  · have hpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have hfin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) < ⊤ :=
      volume_closedBall_lt_top n 1
    have hle : ∀ k : ℕ, volume S ≤
        ENNReal.ofReal (R ^ n - (R * (1 - 1 / ((k : ℝ) + 2))) ^ n) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      intro k
      set ρ := R * (1 - 1 / ((k : ℝ) + 2))
      have hρ0 : 0 ≤ ρ := by
        refine mul_nonneg hpos.le ?_
        have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      have hρR : ρ < R := by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        nlinarith
      have hsub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ := by
        intro x hx
        simp only [S, mem_ofPred_eq] at hx
        simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, hx, not_le]
        exact ⟨le_rfl, hρR⟩
      calc volume S
          ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
              Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) := measure_mono hsub
        _ = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) -
              volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) :=
            measure_sdiff (Metric.closedBall_subset_closedBall hρR.le)
              measurableSet_closedBall.nullMeasurableSet (volume_closedBall_lt_top n ρ).ne
        _ = ENNReal.ofReal (R ^ n) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) -
              ENNReal.ofReal (ρ ^ n) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
            rw [volume_closedBall_euclidean n hpos.le, volume_closedBall_euclidean n hρ0]
        _ = (ENNReal.ofReal (R ^ n) - ENNReal.ofReal (ρ ^ n)) *
              volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
            rw [ENNReal.sub_mul (fun _ _ => hfin.ne)]
        _ = ENNReal.ofReal (R ^ n - ρ ^ n) *
              volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
            rw [← ENNReal.ofReal_sub (R ^ n) (pow_nonneg hρ0 n)]
    have htend : Tendsto (fun k : ℕ =>
        ENNReal.ofReal (R ^ n - (R * (1 - 1 / ((k : ℝ) + 2))) ^ n) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun k : ℕ => R ^ n - (R * (1 - 1 / ((k : ℝ) + 2))) ^ n) atTop (nhds 0) := by
        have h := (tendsto_const_nhds (x := R ^ n)).sub
          (((tendsto_const_nhds (x := R)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)).pow n)
        simpa using h
      have h3 : Tendsto (fun k : ℕ => ENNReal.ofReal (R ^ n - (R * (1 - 1 / ((k : ℝ) + 2))) ^ n))
          atTop (nhds (ENNReal.ofReal 0)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
      rw [ENNReal.ofReal_zero] at h3
      have h4 := ENNReal.Tendsto.mul_const h3 (Or.inr hfin.ne)
      simpa using h4
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) bot_le

lemma volume_annulus5_eq {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    volume (annulus5 r R) = ENNReal.ofReal (R ^ 5 - r ^ 5) * volume (ball5 1) := by
  have hdiff_eq : annulus5 r R = (ball5 R \ ball5 r) ∪ {x : E5 | ‖x‖ = r} := by
    ext x
    simp only [annulus5, ball5, mem_ofPred_eq, mem_union, Set.mem_sdiff, not_le]
    constructor
    · intro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with heq | hlt
      · exact Or.inr heq.symm
      · exact Or.inl ⟨h2, hlt⟩
    · rintro (⟨h2, hlt⟩ | heq)
      · exact ⟨hlt.le, h2⟩
      · exact ⟨heq.ge, heq.le.trans hrR⟩
  have hvol_sph : volume {x : E5 | ‖x‖ = r} = 0 := volume_sphere_zero 5 (by norm_num) hr
  have hdisj : Disjoint (ball5 R \ ball5 r) {x : E5 | ‖x‖ = r} := by
    rw [disjoint_iff_inter_eq_empty]
    ext x
    simp only [mem_inter_iff, Set.mem_sdiff, ball5, mem_ofPred_eq, not_le, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hlt⟩, heq⟩; linarith
  rw [hdiff_eq, measure_union hdisj (measurableSet_eq_fun measurable_norm measurable_const),
      hvol_sph, add_zero]
  rw [measure_sdiff (show ball5 r ⊆ ball5 R from fun x hx => hx.trans hrR)
        (measurableSet_ball5 r).nullMeasurableSet (volume_ball5_lt_top r).ne]
  rw [volume_ball5_eq R (hr.trans hrR), volume_ball5_eq r hr,
      ← ENNReal.sub_mul (fun _ _ => (volume_ball5_lt_top 1).ne),
      ← ENNReal.ofReal_sub (R ^ 5) (pow_nonneg hr 5)]

/-- **Théorème 1** : la couronne `A_5(1/4, (1 + (1/4)^5)^(1/5))` a le même volume que `B_5(1)`. -/
theorem volume_annulus5_witness :
    let r : ℝ := 1 / 4
    let R : ℝ := (1 + r ^ 5) ^ ((1 : ℝ) / 5)
    volume (annulus5 r R) = volume (ball5 1) := by
  dsimp only
  set r : ℝ := 1 / 4
  set R : ℝ := (1 + r ^ 5) ^ ((1 : ℝ) / 5)
  have hR5 : R ^ 5 = 1 + r ^ 5 := by
    rw [← Real.rpow_natCast R 5, ← Real.rpow_mul (by positivity : 0 ≤ 1 + r ^ 5)]
    norm_num
  have hR_pos : 0 < R := by positivity
  have hrR : r ≤ R := by
    by_contra hlt; push Not at hlt
    have : R ^ 5 < r ^ 5 := pow_lt_pow_left₀ hlt hR_pos.le (by norm_num)
    linarith
  rw [volume_annulus5_eq (by norm_num : 0 ≤ r) hrR, hR5]
  norm_num

/-! ## 2. Lemme général d'intégration radiale sur `closedBall 0 R ⊂ ℝ^n` -/

lemma integral_radial_closedBall (n : ℕ) (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    (φ φ' : ℝ → ℝ)
    (hφ_cont : ContinuousOn φ (Icc 0 R))
    (hφ'_cont : ContinuousOn φ' (Icc 0 R))
    (hderiv : ∀ ρ ∈ Ioo 0 R, HasDerivAt φ (φ' ρ) ρ)
    (hφ'_nn : ∀ ρ ∈ Icc 0 R, 0 ≤ φ' ρ) :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, φ ‖x‖ =
      (n : ℝ) * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        ∫ ρ in (0 : ℝ)..R, ρ ^ (n - 1) * φ ρ := by
  by_cases hR0 : R = 0
  · subst hR0
    have hvol0 : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 0) = 0 := by
      have := volume_closedBall_euclidean n le_rfl
      rwa [zero_pow (by omega), ENNReal.ofReal_zero, zero_mul] at this
    rw [Measure.restrict_eq_zero.mpr hvol0]; simp
  have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  set B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
  set ω : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hB_fin : volume B < ⊤ := volume_closedBall_lt_top n R
  -- Représentation par théorème fondamental de l'analyse :
  -- φ ‖x‖ = φ 0 + ∫ ρ in Ioo 0 R, (Iio ‖x‖).indicator φ' ρ
  have hftc : ∀ x ∈ B, φ ‖x‖ = φ 0 + ∫ ρ in Ioo 0 R, (Iio ‖x‖).indicator φ' ρ := by
    intro x hx
    have hxR : ‖x‖ ≤ R := by simpa [B, dist_zero_right] using hx
    have h1 : ∫ ρ in (0 : ℝ)..‖x‖, φ' ρ = φ ‖x‖ - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (norm_nonneg x)
        (hφ_cont.mono (Icc_subset_Icc_right hxR))
        (fun ρ hρ => hderiv ρ ⟨hρ.1, lt_of_lt_of_le hρ.2 hxR⟩)
        ((hφ'_cont.mono (Icc_subset_Icc_right hxR)).intervalIntegrable_of_Icc (norm_nonneg x))
    have h2 : ∫ ρ in Ioo 0 R, (Iio ‖x‖).indicator φ' ρ = ∫ ρ in (0 : ℝ)..‖x‖, φ' ρ := by
      rw [setIntegral_indicator measurableSet_Iio]
      have hinter : Ioo 0 R ∩ Iio ‖x‖ = Ioo 0 ‖x‖ := by
        ext ρ; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
        exact ⟨fun ⟨⟨h0, _⟩, hlt⟩ => ⟨h0, hlt⟩,
               fun ⟨h0, hlt⟩ => ⟨⟨h0, lt_of_lt_of_le hlt hxR⟩, hlt⟩⟩
      rw [hinter, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (norm_nonneg x)]
    linarith
  -- Borne uniforme sur φ' sur [0, R] pour la mesurabilité / intégrabilité produit
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hφ'_cont).isBounded.subset_closedBall 0
  have hφ'_bdd : ∀ ρ ∈ Ioo 0 R, ‖φ' ρ‖ ≤ M := fun ρ hρ => by
    have := hM ⟨ρ, Ioo_subset_Icc_self hρ, rfl⟩
    simpa [dist_zero_right] using this
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hφ'_bdd (R / 2) ⟨by linarith, by linarith⟩)
  -- Intégrabilité sur le produit B × Ioo 0 R
  set μB : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict B
  set μI : Measure ℝ := volume.restrict (Ioo 0 R)
  have : IsFiniteMeasure μB := ⟨by simp [μB, hB_fin]⟩
  have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Ioo]⟩
  let g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => if p.2 < ‖p.1‖ then φ' p.2 else 0
  have hg_aesm : AEStronglyMeasurable g (μB.prod μI) := by
    have hmeas_set : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 < ‖p.1‖} :=
      measurableSet_lt measurable_snd (measurable_norm.comp measurable_fst)
    have hφ'_aem : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ => φ' p.2) (μB.prod μI) :=
      (hφ'_cont.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioo_subset_Icc_self).comp_snd
    exact hφ'_aem.indicator hmeas_set |>.congr (Eventually.of_forall fun p => by
      simp [g, Set.indicator])
  have hg_int : Integrable g (μB.prod μI) := by
    refine Integrable.mono' (integrable_const M) hg_aesm ?_
    have hmem : ∀ᵐ p ∂(μB.prod μI), p.2 ∈ Ioo 0 R := by
      have : ∀ᵐ ρ ∂μI, ρ ∈ Ioo 0 R := ae_restrict_mem measurableSet_Ioo
      exact Measure.quasiMeasurePreserving_snd.ae this
    filter_upwards [hmem] with p hp
    dsimp only [g]
    split_ifs
    · exact hφ'_bdd p.2 hp
    · simpa using hM_nn
  -- Fubini : échange de l'ordre d'intégration
  have hswap : ∫ x in B, (∫ ρ in Ioo 0 R, (Iio ‖x‖).indicator φ' ρ) =
      ∫ ρ in Ioo 0 R, (∫ x in B, (if ρ < ‖x‖ then φ' ρ else 0)) := by
    have h1 : (fun x => ∫ ρ in Ioo 0 R, (Iio ‖x‖).indicator φ' ρ) =
        (fun x => ∫ ρ in Ioo 0 R, g (x, ρ)) := by
      ext x; refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ => ?_
      simp [g, Set.indicator]
    rw [h1]
    exact MeasureTheory.integral_integral_swap hg_int
  -- Calcul de l'intégrale intérieure : φ' ρ * (R^n - ρ^n) * ω
  have hinner : ∀ ρ ∈ Ioo 0 R,
      ∫ x in B, (if ρ < ‖x‖ then φ' ρ else 0) = φ' ρ * (ω * (R ^ n - ρ ^ n)) := by
    intro ρ hρ
    have hset : B ∩ {x : EuclideanSpace ℝ (Fin n) | ρ < ‖x‖} =
        B \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ := by
      ext x; simp [B, dist_zero_right, not_le]
    have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ρ < ‖x‖} :=
      measurableSet_lt measurable_const measurable_norm
    have hrew : (fun x : EuclideanSpace ℝ (Fin n) => if ρ < ‖x‖ then φ' ρ else 0) =
        {x : EuclideanSpace ℝ (Fin n) | ρ < ‖x‖}.indicator (fun _ => φ' ρ) := by
      ext x; simp [Set.indicator]
    rw [hrew, setIntegral_indicator hmeas, hset, MeasureTheory.integral_const, smul_eq_mul]
    have hvol : (volume.real (B \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)) =
        ω * (R ^ n - ρ ^ n) := by
      rw [Measure.real_def,
          measure_sdiff (Metric.closedBall_subset_closedBall hρ.2.le)
            measurableSet_closedBall.nullMeasurableSet (volume_closedBall_lt_top n ρ).ne,
          ENNReal.toReal_sub_of_le (measure_mono (Metric.closedBall_subset_closedBall hρ.2.le))
            hB_fin.ne,
          volume_closedBall_toReal n hR_pos.le,
          volume_closedBall_toReal n hρ.1.le]
      ring
    rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def, hvol]; ring
  -- Assemblage avant IPP
  have hstep1 : ∫ x in B, φ ‖x‖ =
      φ 0 * (ω * R ^ n) + ω * ∫ ρ in (0 : ℝ)..R, φ' ρ * (R ^ n - ρ ^ n) := by
    rw [setIntegral_congr_fun measurableSet_closedBall hftc]
    have hi_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => φ 0) B :=
      integrableOn_const hB_fin.ne
    have hi_int : IntegrableOn (fun x => ∫ ρ in Ioo 0 R, (Iio ‖x‖).indicator φ' ρ) B := by
      have h := hg_int.integral_prod_left
      refine h.congr (Eventually.of_forall fun x => ?_)
      refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ => ?_
      simp [g, Set.indicator]
    rw [MeasureTheory.integral_add hi_const hi_int,
        MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
        volume_closedBall_toReal n hR_pos.le, hswap,
        setIntegral_congr_fun measurableSet_Ioo hinner]
    have hmul : ∫ ρ in Ioo 0 R, φ' ρ * (ω * (R ^ n - ρ ^ n)) =
        ω * ∫ ρ in Ioo 0 R, φ' ρ * (R ^ n - ρ ^ n) := by
      rw [← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun ρ _ => by ring
    rw [hmul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_pos.le]
    ring
  -- Intégration par parties 1D : d/dρ [φ ρ * (R^n - ρ^n)] = φ' ρ * (R^n - ρ^n) - n * ρ^(n-1) * φ ρ
  have hcont_ibp : ContinuousOn (fun ρ : ℝ => φ ρ * (R ^ n - ρ ^ n)) (Icc 0 R) :=
    hφ_cont.mul (continuousOn_const.sub (continuous_pow n).continuousOn)
  have hderiv_ibp : ∀ ρ ∈ Ioo 0 R,
      HasDerivAt (fun s : ℝ => φ s * (R ^ n - s ^ n))
        (φ' ρ * (R ^ n - ρ ^ n) - (n : ℝ) * ρ ^ (n - 1) * φ ρ) ρ := by
    intro ρ hρ
    have h2 : HasDerivAt (fun s : ℝ => R ^ n - s ^ n) (-((n : ℝ) * ρ ^ (n - 1))) ρ := by
      have := (hasDerivAt_const ρ (R ^ n)).sub (hasDerivAt_pow n ρ)
      convert this using 1; ring
    have h := (hderiv ρ hρ).mul h2
    convert h using 1; ring
  have hi1 : IntervalIntegrable (fun ρ : ℝ => φ' ρ * (R ^ n - ρ ^ n)) volume 0 R :=
    (hφ'_cont.mul (continuousOn_const.sub (continuous_pow n).continuousOn)).intervalIntegrable_of_Icc hR_pos.le
  have hi2 : IntervalIntegrable (fun ρ : ℝ => (n : ℝ) * ρ ^ (n - 1) * φ ρ) volume 0 R :=
    ((continuousOn_const.mul (continuous_pow (n - 1)).continuousOn).mul hφ_cont).intervalIntegrable_of_Icc hR_pos.le
  have hibp : ∫ ρ in (0 : ℝ)..R, (φ' ρ * (R ^ n - ρ ^ n) - (n : ℝ) * ρ ^ (n - 1) * φ ρ) =
      -(φ 0 * R ^ n) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR_pos.le hcont_ibp hderiv_ibp (hi1.sub hi2)
    simpa [zero_pow (by omega : n ≠ 0)] using h
  rw [intervalIntegral.integral_sub hi1 hi2] at hibp
  have hfactor : ∫ ρ in (0 : ℝ)..R, (n : ℝ) * ρ ^ (n - 1) * φ ρ =
      (n : ℝ) * ∫ ρ in (0 : ℝ)..R, ρ ^ (n - 1) * φ ρ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun ρ _ => by ring
  rw [hfactor] at hibp
  have hsub_eq : (∫ ρ in (0 : ℝ)..R, φ' ρ * (R ^ n - ρ ^ n)) =
      (n : ℝ) * (∫ ρ in (0 : ℝ)..R, ρ ^ (n - 1) * φ ρ) - φ 0 * R ^ n := by
    linarith [hibp]
  rw [hstep1, hsub_eq]; ring

/-! ## 3. Tranchage de Fubini `E5 ≃ᵐ ℝ × E4` et volume `vol(B_5(1)) = (16/15) * vol(B_4(1))` -/

/-- Équivalence mesurable préservant le volume `E5 ≃ᵐ ℝ × E4`. -/
def e54 : E5 ≃ᵐ ℝ × E4 :=
  (MeasurableEquiv.toLp 2 (Fin 5 → ℝ)).symm.trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) 0).trans <|
      (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 4 → ℝ))

lemma measurePreserving_e54 : MeasurePreserving e54 volume volume := by
  unfold e54
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 5)).trans ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) 0).trans ?_
  exact (MeasurePreserving.id volume).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).symm

lemma e54_symm_norm_sq (t : ℝ) (u : E4) :
    ‖e54.symm (t, u)‖ ^ 2 = t ^ 2 + ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  have h0 : (e54.symm (t, u)) 0 = t := by
    change Fin.cons (α := fun _ : Fin 5 => ℝ) t u.ofLp 0 = t; simp
  have hs : ∀ i : Fin 4, (e54.symm (t, u)) i.succ = u i := fun i => by
    change Fin.cons (α := fun _ : Fin 5 => ℝ) t u.ofLp i.succ = u i; simp
  simp only [h0, hs, Real.norm_eq_abs, sq_abs]

lemma e54_symm_sub_e0_norm_sq (r t : ℝ) (u : E4) :
    ‖r • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) - e54.symm (t, u)‖ ^ 2 =
      (r - t) ^ 2 + ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  have h0 : (r • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) - e54.symm (t, u)) 0 = r - t := by
    change r * (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) 0 -
      Fin.cons (α := fun _ : Fin 5 => ℝ) t u.ofLp 0 = r - t
    simp
  have hs : ∀ i : Fin 4,
      (r • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) - e54.symm (t, u)) i.succ = -u i := fun i => by
    change r * (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) i.succ -
      Fin.cons (α := fun _ : Fin 5 => ℝ) t u.ofLp i.succ = -u i
    simp [Fin.succ_ne_zero]
  simp only [h0, hs, Real.norm_eq_abs, sq_abs, neg_sq]

lemma integral_ball5_slice {R : ℝ} (hR : 0 ≤ R) {f : E5 → ℝ}
    (hf : IntegrableOn f (ball5 R)) :
    ∫ x in ball5 R, f x =
      ∫ t in Icc (-R) R, ∫ u in ball4 (Real.sqrt (R ^ 2 - t ^ 2)), f (e54.symm (t, u)) := by
  have hmp : MeasurePreserving e54.symm (volume.prod volume) volume :=
    measurePreserving_e54.symm
  have hpre : e54.symm ⁻¹' ball5 R =
      {p : ℝ × E4 | p.1 ∈ Icc (-R) R ∧ p.2 ∈ ball4 (Real.sqrt (R ^ 2 - p.1 ^ 2))} := by
    ext ⟨t, u⟩
    simp only [mem_preimage, ball5, ball4, mem_ofPred_eq, mem_Icc]
    constructor
    · intro h
      have hsq : t ^ 2 + ‖u‖ ^ 2 ≤ R ^ 2 := by
        rw [← e54_symm_norm_sq]; nlinarith [norm_nonneg (e54.symm (t, u))]
      have ht : |t| ≤ R := by nlinarith [sq_abs t, sq_nonneg ‖u‖]
      refine ⟨abs_le.mp ht, ?_⟩
      rw [← Real.sqrt_sq (norm_nonneg u)]
      exact Real.sqrt_le_sqrt (by linarith)
    · rintro ⟨⟨ht1, ht2⟩, hu⟩
      have ht_sq : t ^ 2 ≤ R ^ 2 := by nlinarith
      have hu_sq : ‖u‖ ^ 2 ≤ R ^ 2 - t ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg u) hu 2
        rwa [Real.sq_sqrt (by linarith)] at this
      have hsq : ‖e54.symm (t, u)‖ ^ 2 ≤ R ^ 2 := by
        rw [e54_symm_norm_sq]; linarith
      nlinarith [norm_nonneg (e54.symm (t, u))]
  set g : ℝ × E4 → ℝ := (e54.symm ⁻¹' ball5 R).indicator (fun p => f (e54.symm p))
  have h1 : ∫ x in ball5 R, f x = ∫ p : ℝ × E4, g p := by
    rw [← MeasureTheory.integral_indicator (measurableSet_ball5 R)]
    have := hmp.integral_comp' (g := (ball5 R).indicator f)
    rw [← this]
    rfl
  have hg_int : Integrable g (volume.prod volume) := by
    have hf_ind : Integrable ((ball5 R).indicator f) volume :=
      (integrable_indicator_iff (measurableSet_ball5 R)).mpr hf
    have := (hmp.integrable_comp_of_integrable hf_ind)
    exact this.congr (Eventually.of_forall fun p => by
      simp only [Function.comp_apply, g, Set.indicator, Set.mem_preimage]; rfl)
  rw [h1]
  change ∫ p : ℝ × E4, g p ∂(volume.prod volume) = _
  rw [MeasureTheory.integral_prod g hg_int]
  have heq : (fun t : ℝ => ∫ u : E4, g (t, u)) =
      (Icc (-R) R).indicator (fun t => ∫ u in ball4 (Real.sqrt (R ^ 2 - t ^ 2)), f (e54.symm (t, u))) := by
    ext t
    by_cases ht : t ∈ Icc (-R) R
    · rw [Set.indicator_of_mem ht]
      rw [← MeasureTheory.integral_indicator (measurableSet_ball4 (Real.sqrt (R ^ 2 - t ^ 2)))]
      congr 1; ext u
      simp [g, hpre, Set.indicator, ht.1, ht.2]
    · rw [Set.indicator_of_notMem ht]
      simp only [g, hpre, Set.indicator, mem_ofPred_eq, ht, false_and, ↓reduceIte,
        MeasureTheory.integral_zero]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Icc]

/-- Relation exacte entre les volumes des boules unités 4D et 5D :
    `vol(B_5(1)) = (16 / 15) * vol(B_4(1))`. -/
lemma volume_ball5_eq_vol_ball4 :
    (volume (ball5 1)).toReal = (16 / 15) * (volume (ball4 1)).toReal := by
  have h := integral_ball5_slice (R := 1) (by norm_num)
    (integrableOn_const (C := (1 : ℝ)) (hs := (volume_ball5_lt_top 1).ne))
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at h
  simp only [one_pow] at h
  have hinner : ∀ t ∈ Icc (-1 : ℝ) 1,
      ∫ _ in ball4 (Real.sqrt (1 - t ^ 2)), (1 : ℝ) =
        (1 - t ^ 2) ^ 2 * (volume (ball4 1)).toReal := by
    intro t ht
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        ball4_eq_closedBall, volume_closedBall_toReal 4 (Real.sqrt_nonneg _)]
    have hsq : (Real.sqrt (1 - t ^ 2)) ^ 4 = (1 - t ^ 2) ^ 2 := by
      have : (Real.sqrt (1 - t ^ 2)) ^ 4 = ((Real.sqrt (1 - t ^ 2)) ^ 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt (by nlinarith [ht.1, ht.2])]
    rw [hsq, ← ball4_eq_closedBall]
  rw [setIntegral_congr_fun measurableSet_Icc hinner,
      MeasureTheory.integral_mul_const,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at h
  have hint : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ 2 = 16 / 15 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s - 2 / 3 * s ^ 3 + 1 / 5 * s ^ 5)
        ((1 - t ^ 2) ^ 2) t := fun t => by
      have h1 := hasDerivAt_id t
      have h2 := (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
      have h3 := (hasDerivAt_pow 5 t).const_mul (1 / 5 : ℝ)
      have hc := (h1.sub h2).add h3
      exact hc.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t : ℝ => (1 - t ^ 2) ^ 2).intervalIntegrable (-1) 1)]
    norm_num
  rw [hint] at h
  exact h

/-! ## 4. Invariance rotationnelle (réflexion de Householder) -/

private lemma exists_isometry_to_e0 (x : E5) :
    ∃ L : E5 ≃ₗᵢ[ℝ] E5, L x = ‖x‖ • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) := by
  set y : E5 := ‖x‖ • EuclideanSpace.single (0 : Fin 5) (1 : ℝ)
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 5) (1 : ℝ)‖ = 1 := by
    have hsq : ‖EuclideanSpace.single (0 : Fin 5) (1 : ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [PiLp.single_apply]
    nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))]
  have hy_norm : ‖y‖ = ‖x‖ := by
    simp [y, norm_smul, he0_norm]
  by_cases hxy : x = y
  · exact ⟨LinearIsometryEquiv.refl ℝ E5, by simpa using hxy⟩
  set v : E5 := x - y
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hxy
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  -- Réflexion de Householder : H(z) = z - (2 * ⟪v, z⟫ / ‖v‖²) • v
  let f : E5 →ₗ[ℝ] E5 :=
    { toFun := fun z => z - (2 * ⟪v, z⟫ / ‖v‖ ^ 2) • v
      map_add' := fun z₁ z₂ => by
        rw [inner_add_right, mul_add, add_div, add_smul]; abel
      map_smul' := fun c z => by
        simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
        congr 2; ring }
  have hf_norm : ∀ z : E5, ‖f z‖ = ‖z‖ := fun z => by
    set c : ℝ := 2 * ⟪v, z⟫ / ‖v‖ ^ 2
    have hsq : ‖z - c • v‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, real_inner_comm v z,
          mul_pow, sq_abs]
      have hdiv : c * ‖v‖ ^ 2 = 2 * ⟪v, z⟫ := div_mul_cancel₀ _ hv_sq_pos.ne'
      have hc2 : c ^ 2 * ‖v‖ ^ 2 = 2 * (c * ⟪v, z⟫) := by linear_combination c * hdiv
      linarith
    change ‖z - c • v‖ = ‖z‖
    nlinarith [norm_nonneg (z - c • v), norm_nonneg z]
  have hf_invol : ∀ z : E5, f (f z) = z := fun z => by
    change (z - (2 * ⟪v, z⟫ / ‖v‖ ^ 2) • v) -
      (2 * ⟪v, z - (2 * ⟪v, z⟫ / ‖v‖ ^ 2) • v⟫ / ‖v‖ ^ 2) • v = z
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have : 2 * (⟪v, z⟫ - 2 * ⟪v, z⟫ / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
        -(2 * ⟪v, z⟫ / ‖v‖ ^ 2) := by
      field_simp [hv_sq_pos.ne']; ring
    rw [this, neg_smul, sub_neg_eq_add, sub_add_cancel]
  let L : E5 ≃ₗᵢ[ℝ] E5 :=
    { toLinearEquiv := LinearEquiv.ofInvolutive f hf_invol
      norm_map' := hf_norm }
  refine ⟨L, ?_⟩
  change x - (2 * ⟪v, x⟫ / ‖v‖ ^ 2) • v = y
  have hinner : 2 * ⟪v, x⟫ = ‖v‖ ^ 2 := by
    have h1 : ‖v‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
      simpa [v] using norm_sub_sq_real x y
    have h2 : ⟪v, x⟫ = ‖x‖ ^ 2 - ⟪x, y⟫ := by
      simp only [v, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm y x]
    rw [hy_norm] at h1
    linarith
  rw [hinner, div_self hv_sq_pos.ne', one_smul]
  simp [v]

lemma integral_ball5_norm_sub_eq_e0 (R : ℝ) (x : E5) :
    ∫ y in ball5 R, ‖x - y‖ =
      ∫ y in ball5 R, ‖‖x‖ • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) - y‖ := by
  obtain ⟨L, hL⟩ := exists_isometry_to_e0 x
  let eL : E5 ≃ᵐ E5 := L.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving eL volume volume := L.measurePreserving
  have hpre : L ⁻¹' ball5 R = ball5 R := by
    ext y; simp [ball5, L.norm_map]
  have h1 := hmp.integral_comp' (g := (ball5 R).indicator (fun z => ‖‖x‖ • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) - z‖))
  rw [← MeasureTheory.integral_indicator (measurableSet_ball5 R),
      ← MeasureTheory.integral_indicator (measurableSet_ball5 R), ← h1]
  congr 1; ext y
  have heL : eL y = L y := rfl
  have hmem : L y ∈ ball5 R ↔ y ∈ ball5 R := by
    change y ∈ L ⁻¹' ball5 R ↔ y ∈ ball5 R; rw [hpre]
  rw [heL]
  by_cases hy : y ∈ ball5 R
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.mpr hy), ← hL, ← map_sub, L.norm_map]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.mp hy)]

/-! ## 5. Intégrale radiale 4D exacte et potentiel 5D exact -/

private lemma integral_ball4_sqrt (a : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ u in ball4 s, Real.sqrt (a ^ 2 + ‖u‖ ^ 2) =
      (volume (ball4 1)).toReal *
        ((4 / 5) * (a ^ 2 + s ^ 2) ^ 2 * Real.sqrt (a ^ 2 + s ^ 2) -
         (4 / 3) * a ^ 2 * (a ^ 2 + s ^ 2) * Real.sqrt (a ^ 2 + s ^ 2) +
         (8 / 15) * |a| ^ 5) := by
  rw [ball4_eq_closedBall]
  by_cases ha : a = 0
  · subst ha
    have hrew : (fun u : E4 => Real.sqrt (0 ^ 2 + ‖u‖ ^ 2)) = (fun u => ‖u‖) := by
      ext u; simp [Real.sqrt_sq (norm_nonneg u)]
    rw [hrew]
    have hrad := integral_radial_closedBall 4 (by norm_num) hs id (fun _ => 1)
      continuousOn_id continuousOn_const (fun ρ _ => hasDerivAt_id ρ) (fun _ _ => zero_le_one)
    simp only [id_eq] at hrad
    rw [hrad]
    have hint : ∫ ρ in (0 : ℝ)..s, ρ ^ 3 * ρ = s ^ 5 / 5 := by
      have hd : ∀ ρ : ℝ, HasDerivAt (fun r : ℝ => r ^ 5 / 5) (ρ ^ 3 * ρ) ρ := fun ρ => by
        convert (hasDerivAt_pow 5 ρ).div_const 5 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ => hd ρ)
        ((by fun_prop : Continuous fun ρ : ℝ => ρ ^ 3 * ρ).intervalIntegrable 0 s)]
      ring
    rw [hint]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, abs_zero, zero_pow (by norm_num : 5 ≠ 0)]
    rw [Real.sqrt_sq hs, ← ball4_eq_closedBall]; ring
  · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    let φ : ℝ → ℝ := fun ρ => Real.sqrt (a ^ 2 + ρ ^ 2)
    let φ' : ℝ → ℝ := fun ρ => ρ / Real.sqrt (a ^ 2 + ρ ^ 2)
    have hpos : ∀ ρ : ℝ, 0 < a ^ 2 + ρ ^ 2 := fun ρ => by positivity
    have hrad := integral_radial_closedBall 4 (by norm_num) hs φ φ'
      (by fun_prop)
      (continuousOn_id.div (by fun_prop) (fun ρ _ => (Real.sqrt_pos.mpr (hpos ρ)).ne'))
      (fun ρ _ => by
        have h1 : HasDerivAt (fun r : ℝ => a ^ 2 + r ^ 2) (2 * ρ) ρ := by
          convert (hasDerivAt_const ρ (a ^ 2)).add (hasDerivAt_pow 2 ρ) using 1; ring
        have h2 := h1.sqrt (hpos ρ).ne'
        convert h2 using 1
        dsimp only [φ']; field_simp [(Real.sqrt_pos.mpr (hpos ρ)).ne'])
      (fun ρ hρ => div_nonneg hρ.1 (Real.sqrt_nonneg _))
    rw [hrad]
    -- Primitive explicite de 4 * ρ^3 * √(a^2 + ρ^2)
    let F : ℝ → ℝ := fun ρ =>
      (4 / 5) * (a ^ 2 + ρ ^ 2) ^ 2 * Real.sqrt (a ^ 2 + ρ ^ 2) -
      (4 / 3) * a ^ 2 * (a ^ 2 + ρ ^ 2) * Real.sqrt (a ^ 2 + ρ ^ 2)
    have hF_deriv : ∀ ρ : ℝ, HasDerivAt F (4 * ρ ^ 3 * Real.sqrt (a ^ 2 + ρ ^ 2)) ρ := by
      intro ρ
      set w := a ^ 2 + ρ ^ 2
      have hw_pos : 0 < w := hpos ρ
      have hw_d : HasDerivAt (fun r : ℝ => a ^ 2 + r ^ 2) (2 * ρ) ρ := by
        convert (hasDerivAt_const ρ (a ^ 2)).add (hasDerivAt_pow 2 ρ) using 1; ring
      have hsq_d : HasDerivAt (fun r : ℝ => Real.sqrt (a ^ 2 + r ^ 2))
          (ρ / Real.sqrt w) ρ := by
        have h := hw_d.sqrt hw_pos.ne'
        refine h.congr_deriv ?_
        have hne : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
        change 2 * ρ / (2 * Real.sqrt w) = ρ / Real.sqrt w
        field_simp [hne]
      have hw2_d : HasDerivAt (fun r : ℝ => (a ^ 2 + r ^ 2) ^ 2) (4 * ρ * w) ρ := by
        convert hw_d.pow 2 using 1; ring
      have ht1 := (hw2_d.mul hsq_d).const_mul (4 / 5 : ℝ)
      have ht2 := (hw_d.mul hsq_d).const_mul ((4 / 3) * a ^ 2)
      have hsub := ht1.sub ht2
      refine (hsub.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      · have hrt_sq : (Real.sqrt w) ^ 2 = w := Real.sq_sqrt hw_pos.le
        have hne : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
        change 4 / 5 * (4 * ρ * w * Real.sqrt w + w ^ 2 * (ρ / Real.sqrt w)) -
            4 / 3 * a ^ 2 * (2 * ρ * Real.sqrt w + w * (ρ / Real.sqrt w)) =
          4 * ρ ^ 3 * Real.sqrt w
        field_simp [hne]
        rw [hrt_sq]
        dsimp only [w]
        ring
      · dsimp only [F, Pi.sub_apply, Pi.mul_apply]; ring
    have hint : (4 : ℝ) * ∫ ρ in (0 : ℝ)..s, ρ ^ 3 * φ ρ = F s - F 0 := by
      rw [← intervalIntegral.integral_const_mul]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ => hF_deriv ρ)
        ((by fun_prop : Continuous fun ρ : ℝ => 4 * ρ ^ 3 * Real.sqrt (a ^ 2 + ρ ^ 2)).intervalIntegrable 0 s)
      convert h using 1
      refine intervalIntegral.integral_congr fun ρ _ => by dsimp only [φ]; ring
    have hF0 : F 0 = -(8 / 15) * |a| ^ 5 := by
      dsimp only [F]
      rw [zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
      have : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
      rw [this]; ring
    have hmul : (4 : ℝ) * (volume (Metric.closedBall (0 : E4) 1)).toReal *
          ∫ ρ in (0 : ℝ)..s, ρ ^ 3 * φ ρ =
        (volume (ball4 1)).toReal *
          ((4 : ℝ) * ∫ ρ in (0 : ℝ)..s, ρ ^ 3 * φ ρ) := by
      rw [ball4_eq_closedBall]; ring
    simp only [Nat.cast_ofNat, show (4 : ℕ) - 1 = 3 by norm_num]
    rw [hmul, hint, hF0]; dsimp only [F]; ring

/-- **Théorème 2** : potentiel exact de la boule 5D :
    `∫ y in ball5 R, ‖x - y‖ = vol(B_5(1)) * R^6 * g5_in (‖x‖ / R)`. -/
theorem integral_ball5_norm_sub {R : ℝ} (hR : 0 < R) {x : E5} (hx : ‖x‖ ≤ R) :
    ∫ y in ball5 R, ‖x - y‖ =
      (volume (ball5 1)).toReal * R ^ 6 * Open100.Open064.g5_in (‖x‖ / R) := by
  rw [integral_ball5_norm_sub_eq_e0]
  set r := ‖x‖
  have hr0 : 0 ≤ r := norm_nonneg x
  have hcont_f : IntegrableOn (fun y : E5 => ‖r • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) - y‖)
      (ball5 R) := by
    rw [ball5_eq_closedBall]
    exact (by fun_prop : Continuous fun y : E5 =>
      ‖r • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) - y‖).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  rw [integral_ball5_slice hR.le hcont_f]
  have hinner : ∀ t ∈ Icc (-R) R,
      ∫ u in ball4 (Real.sqrt (R ^ 2 - t ^ 2)),
        ‖r • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) - e54.symm (t, u)‖ =
      (volume (ball4 1)).toReal *
        (((4 / 5) * (R ^ 2 + r ^ 2 - 2 * r * t) ^ 2 * Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * t) -
          (4 / 3) * (r - t) ^ 2 * (R ^ 2 + r ^ 2 - 2 * r * t) * Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * t)) +
         (8 / 15) * |r - t| ^ 5) := by
    intro t ht
    have hrew : (fun u : E4 =>
        ‖r • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) - e54.symm (t, u)‖) =
        (fun u : E4 => Real.sqrt ((r - t) ^ 2 + ‖u‖ ^ 2)) := by
      ext u
      rw [← e54_symm_sub_e0_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hrew, integral_ball4_sqrt (r - t) (Real.sqrt_nonneg _)]
    have hadd : (r - t) ^ 2 + (Real.sqrt (R ^ 2 - t ^ 2)) ^ 2 = R ^ 2 + r ^ 2 - 2 * r * t := by
      rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2])]; ring
    rw [hadd]
  rw [setIntegral_congr_fun measurableSet_Icc hinner,
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hi_q : IntervalIntegrable (fun t : ℝ =>
      (4 / 5) * (R ^ 2 + r ^ 2 - 2 * r * t) ^ 2 * Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * t) -
      (4 / 3) * (r - t) ^ 2 * (R ^ 2 + r ^ 2 - 2 * r * t) * Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * t))
      volume (-R) R :=
    (by fun_prop : Continuous fun t : ℝ => _).intervalIntegrable (-R) R
  have hi_abs : IntervalIntegrable (fun t : ℝ => (8 / 15 : ℝ) * |r - t| ^ 5) volume (-R) R :=
    (by fun_prop : Continuous fun t : ℝ => _).intervalIntegrable (-R) R
  rw [intervalIntegral.integral_add hi_q hi_abs]
  -- Intégrale de (8/15) * |r - t|^5 sur [-R, R]
  have hI_abs : ∫ t in (-R)..R, (8 / 15 : ℝ) * |r - t| ^ 5 =
      (4 / 45) * ((R + r) ^ 6 + (R - r) ^ 6) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun t : ℝ => (8 / 15 : ℝ) * |r - t| ^ 5).intervalIntegrable (-R) r)
      ((by fun_prop : Continuous fun t : ℝ => (8 / 15 : ℝ) * |r - t| ^ 5).intervalIntegrable r R)]
    have hL : ∫ t in (-R)..r, (8 / 15 : ℝ) * |r - t| ^ 5 = (4 / 45) * (R + r) ^ 6 := by
      have hc : EqOn (fun t : ℝ => (8 / 15 : ℝ) * |r - t| ^ 5)
          (fun t => (8 / 15) * (r - t) ^ 5) (uIcc (-R) r) := by
        intro t ht; rw [uIcc_of_le (by linarith)] at ht
        dsimp only; rw [abs_of_nonneg (by linarith [ht.2])]
      rw [intervalIntegral.integral_congr hc]
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -(4 / 45) * (r - s) ^ 6)
          ((8 / 15) * (r - t) ^ 5) t := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => r - s) (-1) t := by
          exact ((hasDerivAt_const t r).sub (hasDerivAt_id t)).congr_deriv (by ring)
        have h2 := (h1.pow 6).const_mul (-(4 / 45 : ℝ))
        exact h2.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((by fun_prop : Continuous fun t : ℝ => (8 / 15 : ℝ) * (r - t) ^ 5).intervalIntegrable (-R) r)]
      ring
    have hR' : ∫ t in r..R, (8 / 15 : ℝ) * |r - t| ^ 5 = (4 / 45) * (R - r) ^ 6 := by
      have hc : EqOn (fun t : ℝ => (8 / 15 : ℝ) * |r - t| ^ 5)
          (fun t => (8 / 15) * (t - r) ^ 5) (uIcc r R) := by
        intro t ht; rw [uIcc_of_le hx] at ht
        dsimp only; rw [abs_of_nonpos (by linarith [ht.1])]; ring
      rw [intervalIntegral.integral_congr hc]
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (4 / 45) * (s - r) ^ 6)
          ((8 / 15) * (t - r) ^ 5) t := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => s - r) 1 t := by
          exact ((hasDerivAt_id t).sub (hasDerivAt_const t r)).congr_deriv (by ring)
        have h2 := (h1.pow 6).const_mul (4 / 45 : ℝ)
        exact h2.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((by fun_prop : Continuous fun t : ℝ => (8 / 15 : ℝ) * (t - r) ^ 5).intervalIntegrable r R)]
      ring
    rw [hL, hR']; ring
  -- Intégrale de la partie en q = √(R² + r² - 2rt)
  set Q : ℝ → ℝ := fun t =>
    (4 / 5) * (R ^ 2 + r ^ 2 - 2 * r * t) ^ 2 * Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * t) -
    (4 / 3) * (r - t) ^ 2 * (R ^ 2 + r ^ 2 - 2 * r * t) * Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * t)
  have hI_q : (∫ t in (-R)..R, Q t) + (4 / 45) * ((R + r) ^ 6 + (R - r) ^ 6) =
      (16 / 15) * R ^ 6 * Open100.Open064.g5_in (r / R) := by
    by_cases hr_zero : r = 0
    · have hQ0 : ∀ t : ℝ, Q t = (4 / 5) * R ^ 5 - (4 / 3) * t ^ 2 * R ^ 3 := fun t => by
        dsimp only [Q]; rw [hr_zero]; simp [Real.sqrt_sq hR.le]; ring
      rw [intervalIntegral.integral_congr (fun t _ => hQ0 t)]
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (4 / 5) * R ^ 5 * s - (4 / 9) * R ^ 3 * s ^ 3)
          ((4 / 5) * R ^ 5 - (4 / 3) * t ^ 2 * R ^ 3) t := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => (4 / 5) * R ^ 5 * s) ((4 / 5) * R ^ 5) t := by
          simpa using (hasDerivAt_id t).const_mul ((4 / 5) * R ^ 5)
        have h2 : HasDerivAt (fun s : ℝ => (4 / 9) * R ^ 3 * s ^ 3) ((4 / 3) * t ^ 2 * R ^ 3) t := by
          convert (hasDerivAt_pow 3 t).const_mul ((4 / 9) * R ^ 3) using 1; ring
        exact h1.sub h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((by fun_prop : Continuous fun t : ℝ => (4 / 5) * R ^ 5 - (4 / 3) * t ^ 2 * R ^ 3).intervalIntegrable (-R) R)]
      rw [hr_zero]; unfold Open100.Open064.g5_in; ring
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      -- Changement de variable t(u) = (R^2 + r^2 - u^2) / (2r), u ∈ [R - r, R + r]
      let τ : ℝ → ℝ := fun u => (R ^ 2 + r ^ 2 - u ^ 2) / (2 * r)
      let τ' : ℝ → ℝ := fun u => -u / r
      have hτ_deriv : ∀ u : ℝ, HasDerivAt τ (τ' u) u := fun u => by
        have h1 : HasDerivAt (fun s : ℝ => R ^ 2 + r ^ 2 - s ^ 2) (-(2 * u)) u := by
          convert (hasDerivAt_const u (R ^ 2 + r ^ 2)).sub (hasDerivAt_pow 2 u) using 1; ring
        convert h1.div_const (2 * r) using 1
        dsimp only [τ']; field_simp [hr_pos.ne']
      have hsub := intervalIntegral.integral_comp_mul_deriv'
        (a := R - r) (b := R + r) (f := τ) (f' := τ') (g := Q)
        (fun u _ => hτ_deriv u)
        ((by fun_prop : Continuous τ').continuousOn)
        ((by unfold Q; fun_prop : Continuous Q).continuousOn)
      have hτ_lo : τ (R - r) = R := by dsimp only [τ]; field_simp [hr_pos.ne']; ring
      have hτ_hi : τ (R + r) = -R := by dsimp only [τ]; field_simp [hr_pos.ne']; ring
      rw [hτ_lo, hτ_hi, intervalIntegral.integral_symm (-R) R] at hsub
      set d := R ^ 2 - r ^ 2
      let P : ℝ → ℝ := fun u =>
        ((4 / 5) * u ^ 6 - (1 / (3 * r ^ 2)) * (u ^ 2 - d) ^ 2 * u ^ 4) / r
      have hrew_int : EqOn (fun u : ℝ => (Q ∘ τ) u * τ' u) (fun u => -P u) (uIcc (R - r) (R + r)) := by
        intro u hu
        rw [uIcc_of_le (by linarith)] at hu
        have hu_nn : 0 ≤ u := by linarith [hu.1]
        have harg : R ^ 2 + r ^ 2 - 2 * r * τ u = u ^ 2 := by
          dsimp only [τ]; field_simp [hr_pos.ne']; ring
        have hdiff : r - τ u = (u ^ 2 - d) / (2 * r) := by
          dsimp only [τ, d]; field_simp [hr_pos.ne']; ring
        dsimp only [Function.comp_apply, Q, τ', P]
        rw [harg, hdiff, Real.sqrt_sq hu_nn]
        field_simp [hr_pos.ne']; ring
      rw [intervalIntegral.integral_congr hrew_int, intervalIntegral.integral_neg] at hsub
      have hQ_eq : ∫ t in (-R)..R, Q t = ∫ u in (R - r)..(R + r), P u := by linarith
      rw [hQ_eq]
      let Fp : ℝ → ℝ := fun u =>
        ((4 / 35) * u ^ 7 - (1 / (3 * r ^ 2)) *
          (u ^ 9 / 9 - 2 * d * u ^ 7 / 7 + d ^ 2 * u ^ 5 / 5)) / r
      have hFp_d : ∀ u : ℝ, HasDerivAt Fp (P u) u := fun u => by
        have h1 := (hasDerivAt_pow 7 u).const_mul (4 / 35 : ℝ)
        have h2a := (hasDerivAt_pow 9 u).div_const (9 : ℝ)
        have h2b := ((hasDerivAt_pow 7 u).const_mul (2 * d)).div_const (7 : ℝ)
        have h2c := ((hasDerivAt_pow 5 u).const_mul (d ^ 2)).div_const (5 : ℝ)
        have h2 := ((h2a.sub h2b).add h2c).const_mul (1 / (3 * r ^ 2))
        have htot := (h1.sub h2).div_const r
        exact htot.congr_deriv (by dsimp only [P]; field_simp [hr_pos.ne']; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hFp_d u)
        ((by unfold P; fun_prop : Continuous P).intervalIntegrable (R - r) (R + r))]
      dsimp only [Fp, d]; unfold Open100.Open064.g5_in
      field_simp [hr_pos.ne', hR.ne']; ring
  rw [hI_abs, hI_q, volume_ball5_eq_vol_ball4]
  ring

/-! ## 6. Intégrales doubles exactes de `‖x - y‖` -/

theorem integral_ball5_cross_norm_sub {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hR : 0 < R) :
    ∫ x in ball5 r, ∫ y in ball5 R, ‖x - y‖ =
      (volume (ball5 1)).toReal ^ 2 * R ^ 11 * Open100.Open064.G5_in (r / R) := by
  have h1 : ∀ x ∈ ball5 r, ∫ y in ball5 R, ‖x - y‖ =
      (volume (ball5 1)).toReal * R ^ 6 * Open100.Open064.g5_in (‖x‖ / R) :=
    fun x hx => integral_ball5_norm_sub hR (hx.trans hrR)
  rw [setIntegral_congr_fun (measurableSet_ball5 r) h1,
      MeasureTheory.integral_const_mul, ball5_eq_closedBall r]
  let φ : ℝ → ℝ := fun ρ => Open100.Open064.g5_in (ρ / R)
  let φ' : ℝ → ℝ := fun ρ => (1 / R) * (ρ / R - 2 / 7 * (ρ / R) ^ 3 + 1 / 21 * (ρ / R) ^ 5)
  have hφ_cont : ContinuousOn φ (Icc 0 r) :=
    (by dsimp only [φ]; unfold Open100.Open064.g5_in; fun_prop : Continuous φ).continuousOn
  have hφ'_cont : ContinuousOn φ' (Icc 0 r) :=
    (by dsimp only [φ']; fun_prop : Continuous φ').continuousOn
  have hderiv : ∀ ρ ∈ Ioo 0 r, HasDerivAt φ (φ' ρ) ρ := fun ρ _ => by
    have hs : HasDerivAt (fun s : ℝ => s / R) (1 / R) ρ := (hasDerivAt_id ρ).div_const R
    have h2 := (hs.pow 2).const_mul (1 / 2 : ℝ)
    have h3 := (hs.pow 4).const_mul (1 / 14 : ℝ)
    have h4 := (hs.pow 6).const_mul (1 / 126 : ℝ)
    have h := (((hasDerivAt_const ρ (5 / 6 : ℝ)).add h2).sub h3).add h4
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · dsimp only [φ']; ring
    · dsimp only [φ, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]; unfold Open100.Open064.g5_in; ring
  have hφ'_nn : ∀ ρ ∈ Icc 0 r, 0 ≤ φ' ρ := fun ρ hρ => by
    dsimp only [φ']
    set t := ρ / R
    have ht0 : 0 ≤ t := div_nonneg hρ.1 hR.le
    have ht1 : t ≤ 1 := (div_le_one hR).mpr (hρ.2.trans hrR)
    have hfac : t - 2 / 7 * t ^ 3 + 1 / 21 * t ^ 5 = t * (1 - 2 / 7 * t ^ 2 + 1 / 21 * t ^ 4) := by
      ring
    rw [hfac]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    exact mul_nonneg (by positivity) (mul_nonneg ht0 (by nlinarith [pow_nonneg ht0 4]))
  have hrad : ∫ x in Metric.closedBall (0 : E5) r, φ ‖x‖ =
      (5 : ℝ) * (volume (Metric.closedBall (0 : E5) 1)).toReal *
        ∫ ρ in (0 : ℝ)..r, ρ ^ 4 * φ ρ := by
    have h := integral_radial_closedBall 5 (by norm_num) hr φ φ' hφ_cont hφ'_cont hderiv hφ'_nn
    simpa only [Nat.cast_ofNat, show (5 : ℕ) - 1 = 4 by norm_num] using h
  rw [show ∫ a in Metric.closedBall (0 : E5) r, Open100.Open064.g5_in (‖a‖ / R) =
        ∫ x in Metric.closedBall (0 : E5) r, φ ‖x‖ from rfl, hrad]
  have hint : (5 : ℝ) * ∫ ρ in (0 : ℝ)..r, ρ ^ 4 * φ ρ =
      R ^ 5 * Open100.Open064.G5_in (r / R) := by
    rw [← intervalIntegral.integral_const_mul]
    let F : ℝ → ℝ := fun ρ => R ^ 5 * Open100.Open064.G5_in (ρ / R)
    have hFd : ∀ ρ : ℝ, HasDerivAt F (5 * (ρ ^ 4 * φ ρ)) ρ := fun ρ => by
      have hs : HasDerivAt (fun s : ℝ => s / R) (1 / R) ρ := (hasDerivAt_id ρ).div_const R
      have hc := ((Open100.Open064.hasDerivAt_G5_in (ρ / R)).comp ρ hs).const_mul (R ^ 5)
      exact hc.congr_deriv (by dsimp only [φ]; field_simp [hR.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ => hFd ρ)
      ((by dsimp only [φ]; unfold Open100.Open064.g5_in; fun_prop : Continuous fun ρ : ℝ => _).intervalIntegrable 0 r)]
    dsimp only [F]
    rw [zero_div, show Open100.Open064.G5_in 0 = 0 by unfold Open100.Open064.G5_in; norm_num]
    ring
  rw [← ball5_eq_closedBall 1]
  have hre : (volume (ball5 1)).toReal * R ^ 6 *
        ((5 : ℝ) * (volume (ball5 1)).toReal * ∫ ρ in (0 : ℝ)..r, ρ ^ 4 * φ ρ) =
      (volume (ball5 1)).toReal ^ 2 * R ^ 6 * ((5 : ℝ) * ∫ ρ in (0 : ℝ)..r, ρ ^ 4 * φ ρ) := by
    ring
  rw [hre, hint]; ring

theorem integral_ball5_double_norm_sub {R : ℝ} (hR : 0 < R) :
    ∫ x in ball5 R, ∫ y in ball5 R, ‖x - y‖ =
      (volume (ball5 1)).toReal ^ 2 * R ^ 11 * (800 / 693) := by
  have h := integral_ball5_cross_norm_sub hR.le le_rfl hR
  rw [div_self hR.ne', Open100.Open064.g3_g5_values_at_one.2.2.2.2.1] at h
  exact h

private lemma setIntegral_ball5_eq_add_annulus {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    {f : E5 → ℝ} (hf : IntegrableOn f (ball5 R)) :
    ∫ x in ball5 R, f x = (∫ x in ball5 r, f x) + (∫ x in annulus5 r R, f x) := by
  have hunion : ball5 R = ball5 r ∪ annulus5 r R := by
    ext x; simp only [ball5, annulus5, mem_ofPred_eq, mem_union]
    constructor
    · intro h; by_cases hxr : ‖x‖ ≤ r <;> [exact Or.inl hxr; exact Or.inr ⟨le_of_not_ge hxr, h⟩]
    · rintro (h | ⟨_, h⟩) <;> [exact h.trans hrR; exact h]
  have hae : AEDisjoint volume (ball5 r) (annulus5 r R) := by
    have hinter : ball5 r ∩ annulus5 r R = {x : E5 | ‖x‖ = r} := by
      ext x; simp only [mem_inter_iff, ball5, annulus5, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2, _⟩ => le_antisymm h1 h2, fun heq => ⟨heq.le, heq.ge, heq.le.trans hrR⟩⟩
    change volume (ball5 r ∩ annulus5 r R) = 0
    rw [hinter]
    exact volume_sphere_zero 5 (by norm_num) hr
  rw [hunion]
  exact MeasureTheory.setIntegral_union₀ hae (measurableSet_annulus5 r R).nullMeasurableSet
    (hf.mono_set (fun x hx => hx.trans hrR))
    (hf.mono_set (fun x hx => hx.2))

theorem integral_annulus5_double_norm_sub {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∫ x in annulus5 r R, ∫ y in annulus5 r R, ‖x - y‖ =
      (volume (ball5 1)).toReal ^ 2 *
        (R ^ 11 * (800 / 693) - 2 * R ^ 11 * Open100.Open064.G5_in (r / R) +
          r ^ 11 * (800 / 693)) := by
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hball_int_y : ∀ x : E5, IntegrableOn (fun y : E5 => ‖x - y‖) (ball5 R) := fun x => by
    rw [ball5_eq_closedBall]
    exact (by fun_prop : Continuous fun y : E5 => ‖x - y‖).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  have hinner_split : ∀ x : E5,
      ∫ y in ball5 R, ‖x - y‖ =
        (∫ y in ball5 r, ‖x - y‖) + (∫ y in annulus5 r R, ‖x - y‖) :=
    fun x => setIntegral_ball5_eq_add_annulus hr.le hrR (hball_int_y x)
  have hprod_int : Integrable (fun p : E5 × E5 => ‖p.1 - p.2‖)
      ((volume.restrict (ball5 R)).prod (volume.restrict (ball5 R))) := by
    have hc : ContinuousOn (fun p : E5 × E5 => ‖p.1 - p.2‖) (ball5 R ×ˢ ball5 R) := by fun_prop
    have hcomp : IsCompact (ball5 R ×ˢ ball5 R) := by
      rw [ball5_eq_closedBall]; exact (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact hcomp
  have hIntR : IntegrableOn (fun x => ∫ y in ball5 R, ‖x - y‖) (ball5 R) :=
    hprod_int.integral_prod_left
  have hInt_r : IntegrableOn (fun x => ∫ y in ball5 r, ‖x - y‖) (ball5 R) := by
    have hc : ContinuousOn (fun p : E5 × E5 => ‖p.1 - p.2‖) (ball5 R ×ˢ ball5 r) := by fun_prop
    have hcomp : IsCompact (ball5 R ×ˢ ball5 r) := by
      rw [ball5_eq_closedBall, ball5_eq_closedBall]
      exact (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 r)
    have hpi : Integrable (fun p : E5 × E5 => ‖p.1 - p.2‖)
        ((volume.restrict (ball5 R)).prod (volume.restrict (ball5 r))) := by
      rw [Measure.prod_restrict]; exact hc.integrableOn_compact hcomp
    exact hpi.integral_prod_left
  have hInt_A : IntegrableOn (fun x => ∫ y in annulus5 r R, ‖x - y‖) (ball5 R) := by
    have h := hIntR.sub hInt_r
    refine h.congr_fun (fun x _ => ?_) (measurableSet_ball5 R)
    simp only [Pi.sub_apply]; linarith [hinner_split x]
  have hsub_r : ball5 r ⊆ ball5 R := fun x hx => hx.trans hrR
  have hsub_A : annulus5 r R ⊆ ball5 R := fun x hx => hx.2
  -- Symétrie ∫_A ∫_{B_r} = ∫_{B_r} ∫_A
  have hsymm : ∫ x in annulus5 r R, ∫ y in ball5 r, ‖x - y‖ =
      ∫ x in ball5 r, ∫ y in annulus5 r R, ‖x - y‖ := by
    have hpi : Integrable (fun p : E5 × E5 => ‖p.1 - p.2‖)
        ((volume.restrict (annulus5 r R)).prod (volume.restrict (ball5 r))) := by
      have hc : ContinuousOn (fun p : E5 × E5 => ‖p.1 - p.2‖) (ball5 R ×ˢ ball5 R) := by fun_prop
      have hcomp : IsCompact (ball5 R ×ˢ ball5 R) := by
        rw [ball5_eq_closedBall]; exact (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)
      rw [Measure.prod_restrict]
      exact (hc.integrableOn_compact hcomp).mono_set (Set.prod_mono hsub_A hsub_r)
    rw [MeasureTheory.integral_integral_swap hpi]
    congr 1; ext x; congr 1; ext y; exact norm_sub_rev y x
  have htot : ∫ x in ball5 R, ∫ y in ball5 R, ‖x - y‖ =
      (∫ x in ball5 r, ∫ y in ball5 r, ‖x - y‖) +
      (∫ x in ball5 r, ∫ y in annulus5 r R, ‖x - y‖) +
      (∫ x in annulus5 r R, ∫ y in ball5 r, ‖x - y‖) +
      (∫ x in annulus5 r R, ∫ y in annulus5 r R, ‖x - y‖) := by
    have h1 := setIntegral_ball5_eq_add_annulus hr.le hrR hIntR
    have h2 : ∫ x in ball5 r, ∫ y in ball5 R, ‖x - y‖ =
        (∫ x in ball5 r, ∫ y in ball5 r, ‖x - y‖) +
        (∫ x in ball5 r, ∫ y in annulus5 r R, ‖x - y‖) := by
      rw [setIntegral_congr_fun (measurableSet_ball5 r) (fun x _ => hinner_split x)]
      exact MeasureTheory.integral_add (hInt_r.mono_set hsub_r) (hInt_A.mono_set hsub_r)
    have h3 : ∫ x in annulus5 r R, ∫ y in ball5 R, ‖x - y‖ =
        (∫ x in annulus5 r R, ∫ y in ball5 r, ‖x - y‖) +
        (∫ x in annulus5 r R, ∫ y in annulus5 r R, ‖x - y‖) := by
      rw [setIntegral_congr_fun (measurableSet_annulus5 r R) (fun x _ => hinner_split x)]
      exact MeasureTheory.integral_add (hInt_r.mono_set hsub_A) (hInt_A.mono_set hsub_A)
    linarith
  have hcross : ∫ x in ball5 r, ∫ y in ball5 R, ‖x - y‖ =
      (∫ x in ball5 r, ∫ y in ball5 r, ‖x - y‖) +
      (∫ x in ball5 r, ∫ y in annulus5 r R, ‖x - y‖) := by
    rw [setIntegral_congr_fun (measurableSet_ball5 r) (fun x _ => hinner_split x)]
    exact MeasureTheory.integral_add (hInt_r.mono_set hsub_r) (hInt_A.mono_set hsub_r)
  have halg : ∫ x in annulus5 r R, ∫ y in annulus5 r R, ‖x - y‖ =
      (∫ x in ball5 R, ∫ y in ball5 R, ‖x - y‖) -
      2 * (∫ x in ball5 r, ∫ y in ball5 R, ‖x - y‖) +
      (∫ x in ball5 r, ∫ y in ball5 r, ‖x - y‖) := by
    linarith [htot, hcross, hsymm]
  rw [halg,
      integral_ball5_double_norm_sub hR,
      integral_ball5_cross_norm_sub hr.le hrR hR,
      integral_ball5_double_norm_sub hr]
  ring

/-! ## 7. Moment d'ordre 2 exact par symétrie `x ↦ -x` -/

lemma integral_norm_sub_sq_of_neg_inv {Ω : Set E5}
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ⊤)
    (hΩ_bdd : ∃ M : ℝ, ∀ x ∈ Ω, ‖x‖ ≤ M)
    (hΩ_neg : ∀ x : E5, -x ∈ Ω ↔ x ∈ Ω) :
    ∫ x in Ω, ∫ y in Ω, ‖x - y‖ ^ 2 =
      2 * (volume Ω).toReal * ∫ x in Ω, ‖x‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hΩ_bdd
  have hint_sq : IntegrableOn (fun y : E5 => ‖y‖ ^ 2) Ω :=
    Integrable.mono' (integrableOn_const (C := M ^ 2) (hs := hΩ_fin.ne))
      (continuous_norm.pow 2).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hΩ_meas] with y hy
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg y) (hM y hy) 2)
  have hint_inner : ∀ x : E5, IntegrableOn (fun y : E5 => ⟪x, y⟫) Ω := fun x =>
    Integrable.mono' (integrableOn_const (C := ‖x‖ * M) (hs := hΩ_fin.ne))
      (continuous_const.inner continuous_id).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hΩ_meas] with y hy
          exact (abs_real_inner_le_norm x y).trans
            (mul_le_mul_of_nonneg_left (hM y hy) (norm_nonneg x)))
  have hzero_inner : ∀ x : E5, ∫ y in Ω, ⟪x, y⟫ = 0 := fun x => by
    let eNeg : E5 ≃ᵐ E5 := (Homeomorph.neg E5).toMeasurableEquiv
    have hmp : MeasurePreserving eNeg volume volume :=
      Measure.measurePreserving_neg volume
    have hneg_eq : ∫ y in Ω, ⟪x, y⟫ = ∫ y in Ω, ⟪x, -y⟫ := by
      rw [← MeasureTheory.integral_indicator hΩ_meas,
          ← MeasureTheory.integral_indicator hΩ_meas]
      have h := hmp.integral_comp' (g := Ω.indicator (fun z => ⟪x, z⟫))
      rw [← h]
      congr 1; ext y
      have heNeg : eNeg y = -y := rfl
      rw [heNeg]
      by_cases hy : y ∈ Ω
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hΩ_neg y).mpr hy)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt (hΩ_neg y).mp hy)]
    have hflip : ∫ y in Ω, ⟪x, -y⟫ = -∫ y in Ω, ⟪x, y⟫ := by
      rw [← MeasureTheory.integral_neg]
      exact setIntegral_congr_fun hΩ_meas fun y _ => by rw [inner_neg_right]
    linarith
  have hinner : ∀ x : E5, ∫ y in Ω, ‖x - y‖ ^ 2 =
      (volume Ω).toReal * ‖x‖ ^ 2 + ∫ y in Ω, ‖y‖ ^ 2 := fun x => by
    have hexp : (fun y : E5 => ‖x - y‖ ^ 2) =
        (fun y => (‖x‖ ^ 2 + ‖y‖ ^ 2) - 2 * ⟪x, y⟫) := by
      ext y; rw [norm_sub_sq_real]; ring
    have hsub_i := MeasureTheory.integral_sub (μ := volume.restrict Ω)
      ((integrableOn_const (C := ‖x‖ ^ 2) (hs := hΩ_fin.ne)).add hint_sq)
      ((hint_inner x).const_mul 2)
    have hadd_i := MeasureTheory.integral_add (μ := volume.restrict Ω)
      (integrableOn_const (C := ‖x‖ ^ 2) (hs := hΩ_fin.ne)) hint_sq
    simp only [Pi.add_apply] at hsub_i hadd_i
    rw [hexp, hsub_i, hadd_i, MeasureTheory.integral_const_mul,
        hzero_inner x, mul_zero, sub_zero,
        MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def]
  simp_rw [hinner]
  rw [MeasureTheory.integral_add (hint_sq.const_mul (volume Ω).toReal)
        (integrableOn_const (hs := hΩ_fin.ne)),
      MeasureTheory.integral_const_mul,
      MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def]
  ring

theorem integral_ball5_norm_sub_sq {R : ℝ} :
    ∫ x in ball5 R, ∫ y in ball5 R, ‖x - y‖ ^ 2 =
      2 * (volume (ball5 R)).toReal * ∫ x in ball5 R, ‖x‖ ^ 2 :=
  integral_norm_sub_sq_of_neg_inv (measurableSet_ball5 R) (volume_ball5_lt_top R)
    ⟨R, fun _ hx => hx⟩ (fun _ => neg_mem_ball5)

theorem integral_annulus5_norm_sub_sq {r R : ℝ} :
    ∫ x in annulus5 r R, ∫ y in annulus5 r R, ‖x - y‖ ^ 2 =
      2 * (volume (annulus5 r R)).toReal * ∫ x in annulus5 r R, ‖x‖ ^ 2 :=
  integral_norm_sub_sq_of_neg_inv (measurableSet_annulus5 r R)
    (lt_of_le_of_lt (measure_mono (fun _ hx => hx.2)) (volume_ball5_lt_top R))
    ⟨R, fun _ hx => hx.2⟩ (fun _ => neg_mem_annulus5)

lemma integral_norm_sq_ball5 {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in ball5 R, ‖x‖ ^ 2 = (5 / 7) * (volume (ball5 1)).toReal * R ^ 7 := by
  rw [ball5_eq_closedBall]
  have hrad := integral_radial_closedBall 5 (by norm_num) hR (fun ρ => ρ ^ 2) (fun ρ => 2 * ρ)
    (continuous_pow 2).continuousOn (continuous_const.mul continuous_id).continuousOn
    (fun ρ _ => by simpa using hasDerivAt_pow 2 ρ)
    (fun ρ hρ => mul_nonneg (by norm_num) hρ.1)
  rw [hrad]
  have hint : ∫ ρ in (0 : ℝ)..R, ρ ^ 4 * ρ ^ 2 = R ^ 7 / 7 := by
    have hd : ∀ ρ : ℝ, HasDerivAt (fun s : ℝ => s ^ 7 / 7) (ρ ^ 4 * ρ ^ 2) ρ := fun ρ => by
      convert (hasDerivAt_pow 7 ρ).div_const 7 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ => hd ρ)
      ((by fun_prop : Continuous fun ρ : ℝ => ρ ^ 4 * ρ ^ 2).intervalIntegrable 0 R)]
    ring
  simp only [Nat.cast_ofNat, show (5 : ℕ) - 1 = 4 by norm_num]
  rw [hint, ← ball5_eq_closedBall]; ring

lemma integral_norm_sq_annulus5 {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    ∫ x in annulus5 r R, ‖x‖ ^ 2 =
      (5 / 7) * (volume (ball5 1)).toReal * (R ^ 7 - r ^ 7) := by
  have hint : IntegrableOn (fun x : E5 => ‖x‖ ^ 2) (ball5 R) := by
    rw [ball5_eq_closedBall]
    exact (continuous_norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hsplit := setIntegral_ball5_eq_add_annulus hr hrR hint
  have hR := integral_norm_sq_ball5 (hr.trans hrR)
  have hr' := integral_norm_sq_ball5 hr
  linarith

/-! ## 8. Théorème final : la couronne 5D bat la boule unité -/

/-- **Théorème final (OPEN-064)** :
    En dimension `5`, la couronne `A_5(1/4, (1 + (1/4)^5)^(1/5))` a exactement le même
    volume de Lebesgue que la boule unité `B_5(1)` et une variance des distances
    strictement inférieure. -/
theorem annulus5_beats_unit_ball :
    let r : ℝ := 1 / 4
    let R : ℝ := (1 + r ^ 5) ^ ((1 : ℝ) / 5)
    volume (annulus5 r R) = volume (ball5 1) ∧
      distVar5 (annulus5 r R) < distVar5 (ball5 1) := by
  dsimp only
  set r : ℝ := 1 / 4
  set R : ℝ := (1 + r ^ 5) ^ ((1 : ℝ) / 5)
  have hvol_eq : volume (annulus5 r R) = volume (ball5 1) := volume_annulus5_witness
  refine ⟨hvol_eq, ?_⟩
  have hR5 : R ^ 5 = 1 + r ^ 5 := by
    rw [← Real.rpow_natCast R 5, ← Real.rpow_mul (by positivity : 0 ≤ 1 + r ^ 5)]
    norm_num
  have hR_pos : 0 < R := by positivity
  have hr_pos : 0 < r := by norm_num [r]
  have hrR : r ≤ R := by
    by_contra hlt; push Not at hlt
    have : R ^ 5 < r ^ 5 := pow_lt_pow_left₀ hlt hR_pos.le (by norm_num)
    linarith
  obtain ⟨R', hR'_gt, hR'5, hwit⟩ := Open100.Open064.witness_A5_lt_B5
  have hRR' : R = R' := by
    have hpow_eq : R ^ 5 = R' ^ 5 := by dsimp only [r] at hR5; linarith
    rcases lt_trichotomy R R' with hlt | heq | hgt
    · exact absurd hpow_eq (pow_lt_pow_left₀ hlt hR_pos.le (by norm_num)).ne
    · exact heq
    · exact absurd hpow_eq (pow_lt_pow_left₀ hgt (by linarith) (by norm_num)).ne'
  rw [← hRR'] at hwit
  set ω := (volume (ball5 1)).toReal
  have hω_pos : 0 < ω := volume_ball5_pos
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  have hVar_B5 : distVar5 (ball5 1) = (10 / 7 : ℝ) - (800 / 693) ^ 2 := by
    unfold distVar5
    change (ω ^ 2)⁻¹ * (∫ x in ball5 1, ∫ y in ball5 1, ‖x - y‖ ^ 2) -
        ((ω ^ 2)⁻¹ * (∫ x in ball5 1, ∫ y in ball5 1, ‖x - y‖)) ^ 2 = _
    rw [integral_ball5_norm_sub_sq,
        integral_norm_sq_ball5 (by norm_num),
        integral_ball5_double_norm_sub one_pos]
    change (ω ^ 2)⁻¹ * (2 * ω * (5 / 7 * ω * 1 ^ 7)) -
        ((ω ^ 2)⁻¹ * (ω ^ 2 * 1 ^ 11 * (800 / 693))) ^ 2 = _
    field_simp [hω_ne]; ring
  have hVar_A5 : distVar5 (annulus5 r R) =
      (10 / 7 : ℝ) * (R ^ 7 - r ^ 7) -
        (R ^ 11 * (800 / 693) - 2 * R ^ 11 * Open100.Open064.G5_in (r / R) +
          r ^ 11 * (800 / 693)) ^ 2 := by
    unfold distVar5
    rw [hvol_eq]
    change (ω ^ 2)⁻¹ * (∫ x in annulus5 r R, ∫ y in annulus5 r R, ‖x - y‖ ^ 2) -
        ((ω ^ 2)⁻¹ * (∫ x in annulus5 r R, ∫ y in annulus5 r R, ‖x - y‖)) ^ 2 = _
    rw [integral_annulus5_norm_sub_sq, hvol_eq,
        integral_norm_sq_annulus5 hr_pos.le hrR,
        integral_annulus5_double_norm_sub hr_pos hrR]
    change (ω ^ 2)⁻¹ * (2 * ω * (5 / 7 * ω * (R ^ 7 - r ^ 7))) -
        ((ω ^ 2)⁻¹ * (ω ^ 2 * (R ^ 11 * (800 / 693) -
          2 * R ^ 11 * Open100.Open064.G5_in (r / R) + r ^ 11 * (800 / 693)))) ^ 2 = _
    field_simp [hω_ne]; ring
  rw [hVar_A5, hVar_B5]
  exact hwit

end Open100.Open064Bridge
