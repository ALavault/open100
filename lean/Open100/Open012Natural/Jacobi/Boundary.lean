import Open100.Open012Natural.Jacobi.Rays
import Open100.Open012Natural.Jacobi.Straight
import Open100.Open012Natural.Certs.Cones.Strip3Low
import Open100.Open012Natural.Certs.Cones.Box
import Open100.Open012Natural.Certs.Cones.Cert38
import Open100.Open012Natural.Certs.Cones.Cert39
import Open100.Open012Natural.Certs.Cones.Cert310
import Open100.Open012Natural.Certs.Cones.Cert311
import Open100.Open012Natural.Certs.Cones.Cert312
import Open100.Open012Natural.Certs.Cones.Cert313
import Open100.Open012Natural.Certs.Graeffe.Strip3Lo
import Open100.Open012Natural.Certs.Graeffe.Strip3MidA
import Open100.Open012Natural.Certs.Graeffe.Strip3MidB
import Open100.Open012Natural.Certs.Graeffe.Strip3_16a
import Open100.Open012Natural.Certs.Graeffe.Strip3_16b
import Open100.Open012Natural.Certs.Graeffe.Strip3_16c

/-!
# Jacobi.Boundary (REDUCTION) — Complete classification for a + c ≤ 11 and sharp boundary at a = 3
-/

namespace Open100.Natural012
open Polynomial Open100.Open012

/-! ## Parametric Full-Cut Helpers (Zero Boilerplate) -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem full_cut1 (d s X w0 J0 E0 : ℕ) (signs : ℕ → ℤ)
    (hfin : ∀ p, 4 ≤ p → p < s → realCount 3 (p - 3) (3 + d) p)
    (hhom : ∀ t z : ℝ, 0 ≤ t → 0 ≤ z → 0 < qHom (s + t) d (X + z) 2)
    (htr0 : ∀ n ≤ 25, trOK d X 0 s n (signs n) = true)
    (htr9 : ∀ n ≤ 25, trOK d X 9 s n (signs n) = true)
    (hs0 : sampleOK 3 d J0 w0 E0 1 s = true)
    (p : ℕ) (hp : 4 ≤ p)
    (hs44 : 44 ≤ s := by decide) (hd13 : d ≤ 13 := by decide)
    (hX : 0 < X := by decide) (hX100 : X ≤ 100 := by decide)
    (hX46 : 46 ≤ s ∨ X ≤ 96 := by decide)
    (hw0 : 0 < w0 := by decide) (hwX : w0 ≤ X := by decide)
    (hJs : J0 < s := by decide) (hE0 : 0 < E0 := by decide)
    (hfl : flips signs 25 = 1 := by decide +kernel)
    (htt0 : tailTest J0 w0 1 E0 0 := by unfold tailTest; decide +kernel) :
    realCount 3 (p - 3) (3 + d) p := by
  by_cases hs : p < s
  · exact hfin p hp hs
  have ht : s ≤ p := by omega
  have hXp : 46 ≤ p ∨ X ≤ 96 := hX46.imp (fun h ↦ h.trans ht) id
  let w : ℕ → ℕ := fun i ↦ i + w0
  refine full_cut 3 d p X 1 (by decide) (by omega) (by omega) hX (by decide)
    (hom_link p d 2 s X (by omega) ht hX hhom)
    (fun B hB ↦ hfl ▸ var_count p d X signs (by omega) hd13 hX hX100 hXp (fun n hn ↦
      mix_sign p d X n (signs n) (by omega) hd13 hX hX100 hXp hn
        (tr_pos d X 0 s n p _ ht (htr0 n hn)) (tr_pos d X 9 s n p _ ht (htr9 n hn))) B hB)
    w (strictMono_nat_of_lt_succ fun i ↦ by dsimp [w]; omega)
    (by dsimp [w]; omega) (by dsimp [w]; omega) ?_
  intro i hi
  interval_cases i
  simpa [w] using sample_sign 3 d J0 w0 E0 1 s p (by decide) (by omega) hJs hw0 hE0 htt0 hs0 ht (by omega)

private theorem full_cut2 (d X w0 J0 E0 w1 J1 E1 : ℕ) (signs : ℕ → ℤ)
    (hfin : ∀ p, 5 ≤ p → p < 50 → realCount 4 (p - 4) (4 + d) p)
    (hhom : ∀ t z : ℝ, 0 ≤ t → 0 ≤ z → 0 < qHom (50 + t) d (X + z) 3)
    (htr0 : ∀ n ≤ 25, trOK d X 0 50 n (signs n) = true)
    (htr9 : ∀ n ≤ 25, trOK d X 9 50 n (signs n) = true)
    (hs0 : sampleOK 4 d J0 w0 E0 1 50 = true) (hs1 : sampleOK 4 d J1 w1 E1 2 50 = true)
    (p : ℕ) (hp : 5 ≤ p)
    (hd13 : d ≤ 13 := by decide) (hX : 0 < X := by decide)
    (hX100 : X ≤ 100 := by decide) (hX46 : 46 ≤ 50 ∨ X ≤ 96 := by decide)
    (hw0 : 0 < w0 := by decide) (hw01 : w0 < w1 := by decide) (hwX : w1 ≤ X := by decide)
    (hJ0s : J0 < 50 := by decide) (hE0 : 0 < E0 := by decide)
    (hJ1s : J1 < 50 := by decide) (hE1 : 0 < E1 := by decide)
    (hfl : flips signs 25 = 2 := by decide +kernel)
    (htt0 : tailTest J0 w0 1 E0 0 := by unfold tailTest; decide +kernel)
    (htt1 : tailTest J1 w1 1 E1 0 := by unfold tailTest; decide +kernel) :
    realCount 4 (p - 4) (4 + d) p := by
  by_cases hs : p < 50
  · exact hfin p hp hs
  have ht : 50 ≤ p := by omega
  have hXp : 46 ≤ p ∨ X ≤ 96 := hX46.imp (fun h ↦ h.trans ht) id
  let w : ℕ → ℕ := fun i ↦ if i = 0 then w0 else i + (w1 - 1)
  refine full_cut 4 d p X 2 (by decide) (by omega) (by omega) hX (by decide)
    (hom_link p d 3 50 X (by omega) ht hX hhom)
    (fun B hB ↦ hfl ▸ var_count p d X signs (by omega) hd13 hX hX100 hXp (fun n hn ↦
      mix_sign p d X n (signs n) (by omega) hd13 hX hX100 hXp hn
        (tr_pos d X 0 50 n p _ ht (htr0 n hn)) (tr_pos d X 9 50 n p _ ht (htr9 n hn))) B hB)
    w (strictMono_nat_of_lt_succ fun i ↦ by dsimp [w]; split_ifs <;> omega)
    (by dsimp [w]; exact hw0) (by dsimp [w]; omega) ?_
  intro i hi
  interval_cases i
  · simpa [w] using sample_sign 4 d J0 w0 E0 1 50 p (by decide) (by decide) hJ0s hw0 hE0 htt0 hs0 ht (by omega)
  · have hw1 : w 1 = w1 := by dsimp [w]; omega
    simpa [hw1] using sample_sign 4 d J1 w1 E1 2 50 p (by decide) (by decide) hJ1s (by omega) hE1 htt1 hs1 ht (by omega)

/-! ## Five Box Families (4,4..7) and (5,5) -/

theorem full_4_4 (p : ℕ) (hp : 5 ≤ p) : realCount 4 (p - 4) 4 p :=
  full_cut2 0 15 4 10 189942231 12 10 1072 signs40 finite_4_4
    hom40 tr40_0 tr40_9 sample40_1 sample40_2 p hp

theorem full_4_5 (p : ℕ) (hp : 5 ≤ p) : realCount 4 (p - 4) 5 p :=
  full_cut2 1 20 6 10 2195925 17 11 196 signs41 finite_4_5
    hom41 tr41_0 tr41_9 sample41_1 sample41_2 p hp

theorem full_4_6 (p : ℕ) (hp : 5 ≤ p) : realCount 4 (p - 4) 6 p :=
  full_cut2 2 28 10 10 7966 23 13 327 signs42 finite_4_6
    hom42 tr42_0 tr42_9 sample42_1 sample42_2 p hp

theorem full_4_7 (p : ℕ) (hp : 5 ≤ p) : realCount 4 (p - 4) 7 p :=
  full_cut2 3 35 14 10 196 30 16 4898 signs43 finite_4_7
    hom43 tr43_0 tr43_9 sample43_1 sample43_2 p hp

theorem full_5_5 (p : ℕ) (hp : 6 ≤ p) : realCount 5 (p - 5) 5 p := by
  by_cases hs : p < 50
  · exact finite_5_5 p hp hs
  have ht : 50 ≤ p := by omega
  let w : ℕ → ℕ := fun i ↦ if i = 0 then 4 else if i = 1 then 12 else i + 22
  refine full_cut 5 0 p 32 3 (by decide) (by omega) (by omega) (by decide) (by decide)
    (hom_link p 0 4 50 32 (by omega) ht (by decide) hom50)
    (var_count p 0 32 signs50 (by omega) (by decide) (by decide) (by decide) (by omega) fun n hn ↦
      mix_sign p 0 32 n (signs50 n) (by omega) (by decide) (by decide) (by decide) (by omega) hn
        (tr_pos 0 32 0 50 n p _ ht (tr50_0 n hn)) (tr_pos 0 32 9 50 n p _ ht (tr50_9 n hn)))
    w (strictMono_nat_of_lt_succ fun i ↦ by dsimp [w]; by_cases h : i = 0 <;> by_cases g : i = 1 <;> simp [h, g])
    (by decide) (by decide) ?_
  intro i hi
  interval_cases i
  · exact sample_sign 5 0 10 4 189942231 1 50 p (by decide) (by decide) (by decide)
      (by decide) (by decide) (by unfold tailTest; decide +kernel) sample50_1 ht (by omega)
  · exact sample_sign 5 0 10 12 1072 2 50 p (by decide) (by decide) (by decide)
      (by decide) (by decide) (by unfold tailTest; decide +kernel) sample50_2 ht (by omega)
  · exact sample_sign 5 0 13 24 180 3 50 p (by decide) (by decide) (by decide)
      (by decide) (by decide) (by unfold tailTest; decide +kernel) sample50_3 ht (by omega)

/-! ## Complete a = 3 Strip: c = 3 .. 16 -/

theorem full_3_3  (p : ℕ) (hp : 4 ≤ p) : realCount 3 (p - 3) 3  p :=
  full_cut1 0  50  5  3 10 4497256296 signs30  finite_3_3  hom30  tr30_0  tr30_9  sample30_1  p hp
theorem full_3_4  (p : ℕ) (hp : 4 ≤ p) : realCount 3 (p - 3) 4  p :=
  full_cut1 1  50  8  5 10 16315913   signs31  finite_3_4  hom31  tr31_0  tr31_9  sample31_1  p hp
theorem full_3_5  (p : ℕ) (hp : 4 ≤ p) : realCount 3 (p - 3) 5  p :=
  full_cut1 2  50 12  8 10 92745      signs32  finite_3_5  hom32  tr32_0  tr32_9  sample32_1  p hp
theorem full_3_6  (p : ℕ) (hp : 4 ≤ p) : realCount 3 (p - 3) 6  p :=
  full_cut1 3  50 16 12 10 1072       signs33  finite_3_6  hom33  tr33_0  tr33_9  sample33_1  p hp
theorem full_3_7  (p : ℕ) (hp : 4 ≤ p) : realCount 3 (p - 3) 7  p :=
  full_cut1 4  50 21 17 11 196        signs34  finite_3_7  hom34  tr34_0  tr34_9  sample34_1  p hp
theorem full_3_8  (p : ℕ) (hp : 4 ≤ p) : realCount 3 (p - 3) 8  p :=
  full_cut1 5  50 26 22 13 610        signs35  finite_3_8  hom35  tr35_0  tr35_9  sample35_1  p hp
theorem full_3_9  (p : ℕ) (hp : 4 ≤ p) : realCount 3 (p - 3) 9  p :=
  full_cut1 6  50 32 28 15 1533       signs36  finite_3_9  hom36  tr36_0  tr36_9  sample36_1  p hp
theorem full_3_10 (p : ℕ) (hp : 4 ≤ p) : realCount 3 (p - 3) 10 p :=
  full_cut1 7  50 38 34 17 5559       signs37  finite_3_10 hom37  tr37_0  tr37_9  sample37_1  p hp
theorem full_3_11 (p : ℕ) (hp : 4 ≤ p) : realCount 3 (p - 3) 11 p :=
  full_cut1 8  55 45 41 20 176683     signs38  finite_3_11 hom38  tr38_0  tr38_9  sample38_1  p hp
theorem full_3_12 (p : ℕ) (hp : 4 ≤ p) : realCount 3 (p - 3) 12 p :=
  full_cut1 9  70 53 50 21 26494      signs39  finite_3_12 hom39  tr39_0  tr39_9  sample39_1  p hp
theorem full_3_13 (p : ℕ) (hp : 4 ≤ p) : realCount 3 (p - 3) 13 p :=
  full_cut1 10 80 61 59 23 60804      signs310 finite_3_13 hom310 tr310_0 tr310_9 sample310_1 p hp
theorem full_3_14 (p : ℕ) (hp : 4 ≤ p) : realCount 3 (p - 3) 14 p :=
  full_cut1 11 90 70 69 25 125930     signs311 finite_3_14 hom311 tr311_0 tr311_9 sample311_1 p hp
theorem full_3_15 (p : ℕ) (hp : 4 ≤ p) : realCount 3 (p - 3) 15 p :=
  full_cut1 12 110 80 80 28 2526027   signs312 finite_3_15 hom312 tr312_0 tr312_9 sample312_1 p hp
theorem full_3_16 (p : ℕ) (hp : 4 ≤ p) : realCount 3 (p - 3) 16 p :=
  full_cut1 13 145 100 93 31 35306864 signs313
    (fun q hq hs ↦ if h1 : q ≤ 125 then finite_3_16_a q hq h1
      else if h2 : q ≤ 138 then finite_3_16_b q (by omega) h2
      else finite_3_16_c q (by omega) (by omega))
    hom313 tr313_0 tr313_9 sample313_1 p hp

end

/-! ## Overhang-Sum ≤ 11 and Sharp a = 3 Boundary Theorems -/

theorem natural_three_full (c p : ℕ) (hc : 3 ≤ c) (hu : c ≤ 10) (hp : 4 ≤ p) :
    realCount 3 (p - 3) c p := by
  interval_cases c
  · exact full_3_3 p hp
  · exact full_3_4 p hp
  · exact full_3_5 p hp
  · exact full_3_6 p hp
  · exact full_3_7 p hp
  · exact full_3_8 p hp
  · exact full_3_9 p hp
  · exact full_3_10 p hp

theorem natural_three_exact_boundary (c p : ℕ) (hc : 3 ≤ c) (hu : c ≤ 16) (hp : 4 ≤ p) :
    realCount 3 (p - 3) c p := by
  by_cases h10 : c ≤ 10
  · exact natural_three_full c p hc h10 hp
  interval_cases c
  · exact full_3_11 p hp
  · exact full_3_12 p hp
  · exact full_3_13 p hp
  · exact full_3_14 p hp
  · exact full_3_15 p hp
  · exact full_3_16 p hp

theorem natural_five_full (a c p : ℕ)
    (h : (a = 4 ∧ 4 ≤ c ∧ c ≤ 7) ∨ (a = 5 ∧ c = 5)) (hp : a < p) :
    realCount a (p - a) c p := by
  rcases h with ⟨rfl, hl, hu⟩ | ⟨rfl, rfl⟩
  · interval_cases c
    · exact full_4_4 p hp
    · exact full_4_5 p hp
    · exact full_4_6 p hp
    · exact full_4_7 p hp
  · exact full_5_5 p hp

theorem ordered_boundary (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hs : a + c ≤ 11) (he : ¬(a = 5 ∧ c = 6)) : RealRooted (N (skew2Row a b c)) := by
  apply full_real _ _ _ ha hac
  by_cases h : a ≤ 2
  · simpa only [min_eq_left hac] using natural_small_overhang a b c ha hb (by omega) (by omega)
  by_cases h3 : a = 3
  · subst a; simpa using natural_three_full c (3 + b) hac (by omega) (by omega)
  simpa using natural_five_full a c (a + b) (by omega) (by omega)

theorem natural_box (a b c : ℕ) (ha : 3 ≤ a) (ha' : a ≤ 5) (hb : 0 < b)
    (hc : 3 ≤ c) (hc' : c ≤ 5) : RealRooted (N (skew2Row a b c)) := by
  rcases le_total a c with h | h
  · exact ordered_boundary _ _ _ (by omega) hb h (by omega) (by omega)
  · exact (swap_real _ _ _).mpr (ordered_boundary _ _ _ (by omega) hb h (by omega) (by omega))

theorem natural_straight (b c : ℕ) (hb : 0 < b) : RealRooted (N (skew2Row 0 b c)) := by
  have h := straight_roots b c hb
  rw [← straight_link b c hb] at h
  exact (splits_mul'.mp h).2.resolve_right (C_ne_zero.mpr (by positivity))

private theorem ordered_sum (a b c : ℕ) (hb : 0 < b) (hac : a ≤ c)
    (hn : ¬RealRooted (N (skew2Row a b c))) : 11 < a + c ∨ (a = 5 ∧ c = 6) := by
  by_cases ha : a = 0
  · subst a; exact (hn (natural_straight b c hb)).elim
  by_contra! h
  exact hn (ordered_boundary a b c (by omega) hb hac h.1 (by tauto))

theorem natural_sum_bound (a b c : ℕ) (hb : 0 < b)
    (hn : ¬RealRooted (N (skew2Row a b c))) :
    11 ≤ a + c ∧ (a + c = 11 → (a = 5 ∧ c = 6) ∨ (a = 6 ∧ c = 5)) := by
  rcases le_total a c with h | h
  · have := ordered_sum a b c hb h hn; omega
  · have := ordered_sum c b a hb h (fun hr ↦ hn ((swap_real a b c).mpr hr)); omega

theorem natural_sum_eleven (a c : ℕ) (h : a + c = 11) :
    (∃ b : ℕ, 0 < b ∧ ¬RealRooted (N (skew2Row a b c))) ↔
      (a = 5 ∧ c = 6) ∨ (a = 6 ∧ c = 5) := by
  constructor
  · rintro ⟨b, hb, hn⟩; exact (natural_sum_bound a b c hb hn).2 h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨263, by decide, jacobi_5_6_p268⟩
    · exact ⟨263, by decide, fun hr ↦ jacobi_5_6_p268 ((swap_real 6 263 5).mp hr)⟩

theorem natural_sum_le_10 (a b c : ℕ) (hb : 0 < b) (hs : a + c ≤ 10) :
    RealRooted (N (skew2Row a b c)) := by
  by_contra hn; have := (natural_sum_bound a b c hb hn).1; omega

theorem natural_sum_le_11_except_56 (a b c : ℕ) (hb : 0 < b) (hs : a + c ≤ 11)
    (h1 : ¬(a = 5 ∧ c = 6)) (h2 : ¬(a = 6 ∧ c = 5)) : RealRooted (N (skew2Row a b c)) := by
  by_contra hn
  have ⟨hge, heq⟩ := natural_sum_bound a b c hb hn
  rcases heq (by omega) with h | h <;> tauto

theorem natural_counterexample_bounds (a b c : ℕ) (hb : 0 < b)
    (hn : ¬RealRooted (N (skew2Row a b c))) : 3 ≤ a ∧ 3 ≤ c ∧ 11 ≤ a + c := by
  have hs := (natural_sum_bound a b c hb hn).1
  have ha0 : a ≠ 0 := fun h ↦ hn (h ▸ natural_straight b c hb)
  have hc0 : c ≠ 0 := fun h ↦ hn (h ▸ (swap_real a b 0).mpr (natural_straight b a hb))
  have hm : 3 ≤ min a c := by
    by_contra h
    apply hn
    rcases le_total a c with hac | hca
    · exact full_real a b c (Nat.pos_of_ne_zero ha0) hac
        (by simpa only [min_eq_left hac] using
          natural_small_overhang a b c (Nat.pos_of_ne_zero ha0) hb (Nat.pos_of_ne_zero hc0) (by omega))
    · exact (swap_real a b c).mpr (full_real c b a (Nat.pos_of_ne_zero hc0) hca
        (by simpa only [min_eq_left hca] using
          natural_small_overhang c b a (Nat.pos_of_ne_zero hc0) hb (Nat.pos_of_ne_zero ha0) (by omega)))
  omega

/-- Complete unconditional classification for every connected two-row shape with `a + c ≤ 11`. -/
theorem natural_classification_sum_le_11 (a b c : ℕ) (hb : 0 < b) (hs : a + c ≤ 11) :
    RealRooted (N (skew2Row a b c)) ↔
      (¬((a = 5 ∧ c = 6) ∨ (a = 6 ∧ c = 5)) ∨ b < 263) := by
  by_cases h56 : a = 5 ∧ c = 6
  · rcases h56 with ⟨rfl, rfl⟩
    have ht := threshold_5_6 b hb
    exact ⟨fun hr ↦ Or.inr (by have := ht.mp hr; omega),
      fun | Or.inl hno => (hno (Or.inl ⟨rfl, rfl⟩)).elim | Or.inr hlt => ht.mpr (by omega)⟩
  · by_cases h65 : a = 6 ∧ c = 5
    · rcases h65 with ⟨rfl, rfl⟩
      have ht := threshold_5_6 b hb
      exact ⟨fun hr ↦ Or.inr (by have := ht.mp ((swap_real 6 b 5).mp hr); omega),
        fun | Or.inl hno => (hno (Or.inr ⟨rfl, rfl⟩)).elim
            | Or.inr hlt => (swap_real 6 b 5).mpr (ht.mpr (by omega))⟩
    · exact ⟨fun _ ↦ Or.inl (by tauto), fun _ ↦ natural_sum_le_11_except_56 a b c hb hs h56 h65⟩

theorem natural_a3_real_3_to_16 (b c : ℕ) (hb : 0 < b) (hc : 3 ≤ c) (hu : c ≤ 16) :
    RealRooted (N (skew2Row 3 b c)) := by
  apply full_real 3 b c (by decide) (by omega)
  simpa using natural_three_exact_boundary c (3 + b) hc hu (by omega)

theorem natural_a3_real_le_16 (b c : ℕ) (hb : 0 < b) (hc : c ≤ 16) :
    RealRooted (N (skew2Row 3 b c)) := by
  by_cases hc0 : c = 0
  · subst hc0; exact (swap_real 3 b 0).mpr (natural_straight b 3 hb)
  by_cases hc2 : c ≤ 2
  · exact (swap_real 3 b c).mpr (full_real c b 3 (Nat.pos_of_ne_zero hc0) (by omega)
      (by simpa only [min_eq_left (show c ≤ 3 by omega)] using
        natural_small_overhang c b 3 (Nat.pos_of_ne_zero hc0) hb (by decide) (by omega)))
  · exact natural_a3_real_3_to_16 b c hb (by omega) hc

theorem natural_a3_boundary (c : ℕ) (hc : c ≤ 17) :
    (∃ b : ℕ, 0 < b ∧ ¬RealRooted (N (skew2Row 3 b c))) ↔ c = 17 :=
  ⟨fun ⟨b, hb, hn⟩ ↦ by by_contra hne; exact hn (natural_a3_real_le_16 b c hb (by omega)),
    fun h ↦ h ▸ ⟨802, by decide, natural_seven_persist 3 17 805 (by decide) 805 (by decide)⟩⟩

#print axioms full_3_11
#print axioms full_3_12
#print axioms full_3_13
#print axioms full_3_14
#print axioms full_3_15
#print axioms full_3_16
#print axioms natural_three_full
#print axioms natural_three_exact_boundary
#print axioms natural_five_full
#print axioms natural_box
#print axioms natural_straight
#print axioms natural_sum_bound
#print axioms natural_sum_eleven
#print axioms natural_sum_le_10
#print axioms natural_sum_le_11_except_56
#print axioms natural_counterexample_bounds
#print axioms natural_a3_real_3_to_16
#print axioms natural_a3_real_le_16
#print axioms natural_a3_boundary
#print axioms natural_classification_sum_le_11

end Open100.Natural012
