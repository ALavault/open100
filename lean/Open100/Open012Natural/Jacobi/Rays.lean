import Open100.Open012Natural.Jacobi.CutCriterion
import Open100.Open012Natural.Jacobi.LaguerreTail
import Open100.Open012Natural.Certs.Cones.Rays
import Open100.Open012Natural.Certs.Graeffe.Low
import Open100.Open012Natural.Certs.Graeffe.Ray56_0
import Open100.Open012Natural.Certs.Graeffe.Ray56_1
import Open100.Open012Natural.Certs.Graeffe.Ray56_2
import Open100.Open012Natural.Certs.Graeffe.Ray56_3
import Open100.Open012Natural.Certs.Graeffe.Ray56_4
import Open100.Open012Natural.Certs.Graeffe.Ray56_5
import Open100.Open012Natural.Certs.Graeffe.Ray56_6
import Open100.Open012Natural.Certs.Graeffe.Ray56_7
import Open100.Open012Natural.Certs.Graeffe.Ray56_8
import Open100.Open012Natural.Certs.Graeffe.Ray56_9
import Open100.Open012Natural.Certs.Graeffe.Ray56_10
import Open100.Open012Natural.Certs.Graeffe.Ray56_11
import Open100.Open012Natural.Certs.Graeffe.Ray56_12
import Open100.Open012Natural.Certs.Graeffe.Ray56_13
import Open100.Open012Natural.Certs.Graeffe.Ray56_14
import Open100.Open012Natural.Certs.Graeffe.Ray56_15
import Open100.Open012Natural.Certs.Grids.SevenSeven

/-!
# Jacobi.Rays (REDUCTION) — Exact thresholds on the seven critical rays, including (5,6) at p = 268
-/

namespace Open100.Natural012
open Polynomial Open100.Open012

/-! ## Exact Pair Bounds & Seven-Ray Specifications -/

/-- A nonreal pair uses the entire deficit allowed by the general bound for `a ≤ 4`. -/
theorem natural_exact_of_two (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : a ≤ c) (hm : a ≤ 4)
    (h : nonrealCount ((N (skew2Row a b c)).map (Int.castRingHom ℝ)) = 2) :
    realCount a b c (a + b - 2) := by
  let P := (N (skew2Row a b c)).map (Int.castRingHom ℝ)
  have hd : P.natDegree = a + b := by
    unfold P
    rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)), (natural_strict a b c).1]
    simp [ha.ne', min_eq_left (show a + b ≤ b + c by omega)]
  have he := root_partition P
  change nonrealCount P = 2 at h
  have hp : P ≠ 0 := by intro e; rw [e, natDegree_zero] at hd; omega
  obtain ⟨S, hs, hr⟩ := natural_jacobi_bound a b c ha hb hc
  have hsub : S ⊆ P.roots.toFinset :=
    fun x hx ↦ Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hr x hx).2)
  have hle := P.roots.toFinset_card_le
  have hl := Finset.card_le_card hsub
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  change P.roots.card = _ ∧ P.roots.toFinset.card = _ ∧ ∀ x ∈ P.roots, x < 0
  exact ⟨by omega, by omega, fun x hx ↦ (hr x (heq.symm ▸ Multiset.mem_toFinset.mpr hx)).1⟩

/-- Each row specifies `(a, c, t)` where `t` is the first failing bottom-row length `p = a + b`. -/
def jacobiCases : List (ℕ × ℕ × ℕ) :=
  [(3,17,805), (4,8,964), (5,6,268), (6,6,55), (6,7,44), (6,8,45), (7,7,48)]

/-- All smaller admissible lengths work, and two degrees are lost at the first failure. -/
def firstFailure (a c t : ℕ) : Prop :=
  (∀ p : ℕ, a < p → p < t → realCount a (p - a) c p) ∧
  realCount a (t - a) c (t - 2) ∧
  nonrealCount ((N (skew2Row a (t - a) c)).map (Int.castRingHom ℝ)) = 2

/-! ## Persistent Laguerre Obstruction on the Seven Rays -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem persist_of_gap (a d J x m E s : ℕ)
    (hgap : gapOK a d J x m E s = true) (p : ℕ) (hp : s ≤ p)
    (ha : 0 < a := by decide) (has : a < s := by decide) (hJs : J < s := by decide)
    (hJ : 2 ≤ J := by decide) (hx : 0 < x := by decide)
    (hm : 0 < m := by decide) (hE : 0 < E := by decide)
    (ht0 : tailTest J x m E 0 := by unfold tailTest; decide +kernel)
    (ht1 : tailTest J x m E 1 := by unfold tailTest; decide +kernel)
    (ht2 : tailTest J x m E 2 := by unfold tailTest; decide +kernel) :
    ¬RealRooted (N (skew2Row a (p - a) (a + d))) :=
  persistent_not_real a d J x m E s ha has hJs hJ hx hm hE ht0 ht1 ht2 hgap p hp

theorem persist_6_6 (p : ℕ) (hp : 55 ≤ p) : ¬RealRooted (N (skew2Row 6 (p - 6) 6)) :=
  persist_of_gap 6 0 22 43 1 8998795 55 gap_6_6 p hp

theorem persist_6_7 (p : ℕ) (hp : 44 ≤ p) : ¬RealRooted (N (skew2Row 6 (p - 6) 7)) :=
  persist_of_gap 6 1 25 54 1 73785377 44 gap_6_7 p hp

theorem persist_6_8 (p : ℕ) (hp : 45 ≤ p) : ¬RealRooted (N (skew2Row 6 (p - 6) 8)) :=
  persist_of_gap 6 2 29 65 1 14417483229 45 gap_6_8 p hp

theorem persist_7_7 (p : ℕ) (hp : 48 ≤ p) : ¬RealRooted (N (skew2Row 7 (p - 7) 7)) := by
  by_cases hs : p < 60
  · intro h
    have hr := finite_7_7_nonreal p hp hs
    have ne := nonreal_of_count _ _ _ _ (by decide) (by decide) hr
    have eq := root_partition ((N (skew2Row 7 (p - 7) 7)).map (Int.castRingHom ℝ))
    have hd := Splits.natDegree_eq_card_roots h
    omega
  exact persist_of_gap 7 0 25 68 1 184067 60 gap_7_7 p (by omega)

theorem persist_5_6 (p : ℕ) (hp : 268 ≤ p) : ¬RealRooted (N (skew2Row 5 (p - 5) 6)) :=
  persist_of_gap 5 1 22 32261 1000 6673733842 268 gap_5_6 p hp

theorem persist_4_8 (p : ℕ) (hp : 964 ≤ p) : ¬RealRooted (N (skew2Row 4 (p - 4) 8)) :=
  persist_of_gap 4 4 27 37873 1000 297865242407049 964 gap_4_8 p hp

theorem persist_3_17 (p : ℕ) (hp : 805 ≤ p) : ¬RealRooted (N (skew2Row 3 (p - 3) 17)) :=
  persist_of_gap 3 14 40 103853 1000 11875364459488592 805 gap_3_17 p hp

theorem persist_exact_4_8 (p : ℕ) (hp : 964 ≤ p) : realCount 4 (p - 4) 8 (p - 2) := by
  have h := natural_one_pair 4 (p - 4) 8 (by decide) (by omega) (by decide) (by decide) (persist_4_8 p hp)
  have he := natural_exact_of_two 4 (p - 4) 8 (by decide) (by omega) (by decide) (by decide) h
  rwa [show 4 + (p - 4) = p by omega] at he

theorem persist_exact_3_17 (p : ℕ) (hp : 805 ≤ p) : realCount 3 (p - 3) 17 (p - 2) := by
  have h := natural_one_pair 3 (p - 3) 17 (by decide) (by omega) (by decide) (by decide) (persist_3_17 p hp)
  have he := natural_exact_of_two 3 (p - 3) 17 (by decide) (by omega) (by decide) (by decide) h
  rwa [show 3 + (p - 3) = p by omega] at he

theorem natural_seven_persist (a c t : ℕ) (h : (a, c, t) ∈ jacobiCases) (p : ℕ) (hp : t ≤ p) :
    ¬RealRooted (N (skew2Row a (p - a) c)) := by
  simp only [jacobiCases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl, rfl⟩
  · exact persist_3_17 p hp
  · exact persist_4_8 p hp
  · exact persist_5_6 p hp
  · exact persist_6_6 p hp
  · exact persist_6_7 p hp
  · exact persist_6_8 p hp
  · exact persist_7_7 p hp

/-! ## Exact Root Counts on the Remaining Five Rays (Parametric Cut Helpers) -/

private theorem ray_cut1 (a d s X w0 J0 E0 : ℕ) (signs : ℕ → ℤ)
    (hhom : ∀ t z : ℝ, 0 ≤ t → 0 ≤ z → 0 < qHom (s + t) d (X + z) (a - 1))
    (htr0 : ∀ n ≤ 25, trOK d X 0 s n (signs n) = true)
    (htr9 : ∀ n ≤ 25, trOK d X 9 s n (signs n) = true)
    (hs0 : sampleOK a d J0 w0 E0 1 s = true)
    (p : ℕ) (hp : s ≤ p) (hn : ¬RealRooted (N (skew2Row a (p - a) (a + d))))
    (ha : 0 < a := by decide) (hs44 : 44 ≤ s := by decide) (has : a < s := by decide)
    (hd13 : d ≤ 13 := by decide) (hX : 0 < X := by decide)
    (hX100 : X ≤ 100 := by decide) (hX46 : 46 ≤ s ∨ X ≤ 96 := by decide)
    (hw0 : 0 < w0 := by decide) (hwX : w0 ≤ X := by decide)
    (hJs : J0 < s := by decide) (hE0 : 0 < E0 := by decide)
    (hfl : flips signs 25 = 3 := by decide +kernel)
    (htt0 : tailTest J0 w0 1 E0 0 := by unfold tailTest; decide +kernel) :
    realCount a (p - a) (a + d) (p - 2) := by
  let w : ℕ → ℕ := fun i ↦ i + w0
  refine use_cut a d p X 1 ha (by omega) (by omega) hX (by decide)
    (hom_link p d (a - 1) s X (by omega) hp (by omega) hhom)
    (transfer_count d X s 1 p signs hp (by omega) hd13 hX hX100 hX46 htr0 htr9 hfl)
    w (strictMono_nat_of_lt_succ fun i ↦ by dsimp [w]; omega)
    (by dsimp [w]; omega) (by dsimp [w]; omega) ?_ hn
  intro i hi
  interval_cases i
  simpa [w] using sample_sign a d J0 w0 E0 1 s p ha has hJs hw0 hE0 htt0 hs0 hp (by omega)

private theorem ray_cut2 (a d s X w0 J0 E0 w1 J1 E1 : ℕ) (signs : ℕ → ℤ)
    (hhom : ∀ t z : ℝ, 0 ≤ t → 0 ≤ z → 0 < qHom (s + t) d (X + z) (a - 1))
    (htr0 : ∀ n ≤ 25, trOK d X 0 s n (signs n) = true)
    (htr9 : ∀ n ≤ 25, trOK d X 9 s n (signs n) = true)
    (hs0 : sampleOK a d J0 w0 E0 1 s = true) (hs1 : sampleOK a d J1 w1 E1 2 s = true)
    (p : ℕ) (hp : s ≤ p) (hn : ¬RealRooted (N (skew2Row a (p - a) (a + d))))
    (ha : 0 < a := by decide) (hs44 : 44 ≤ s := by decide) (has : a < s := by decide)
    (hd13 : d ≤ 13 := by decide) (hX : 0 < X := by decide)
    (hX100 : X ≤ 100 := by decide) (hX46 : 46 ≤ s ∨ X ≤ 96 := by decide)
    (hw0 : 0 < w0 := by decide) (hw01 : w0 < w1 := by decide) (hwX : w1 ≤ X := by decide)
    (hJ0s : J0 < s := by decide) (hE0 : 0 < E0 := by decide)
    (hJ1s : J1 < s := by decide) (hE1 : 0 < E1 := by decide)
    (hfl : flips signs 25 = 4 := by decide +kernel)
    (htt0 : tailTest J0 w0 1 E0 0 := by unfold tailTest; decide +kernel)
    (htt1 : tailTest J1 w1 1 E1 0 := by unfold tailTest; decide +kernel) :
    realCount a (p - a) (a + d) (p - 2) := by
  let w : ℕ → ℕ := fun i ↦ if i = 0 then w0 else i + (w1 - 1)
  refine use_cut a d p X 2 ha (by omega) (by omega) hX (by decide)
    (hom_link p d (a - 1) s X (by omega) hp (by omega) hhom)
    (transfer_count d X s 2 p signs hp (by omega) hd13 hX hX100 hX46 htr0 htr9 hfl)
    w (strictMono_nat_of_lt_succ fun i ↦ by dsimp [w]; split_ifs <;> omega)
    (by dsimp [w]; exact hw0) (by dsimp [w]; omega) ?_ hn
  intro i hi
  interval_cases i
  · simpa [w] using sample_sign a d J0 w0 E0 1 s p ha has hJ0s hw0 hE0 htt0 hs0 hp (by omega)
  · have hw1 : w 1 = w1 := by dsimp [w]; omega
    simpa [hw1] using sample_sign a d J1 w1 E1 2 s p ha has hJ1s (by omega) hE1 htt1 hs1 hp (by omega)

theorem persist_exact_5_6 (p : ℕ) (hp : 268 ≤ p) : realCount 5 (p - 5) 6 (p - 2) :=
  ray_cut1 5 1 268 40 7 10 402905 signs51 hom51 tr51_0 tr51_9 sample51_1 p hp (persist_5_6 p hp)

theorem persist_exact_6_6 (p : ℕ) (hp : 55 ≤ p) : realCount 6 (p - 6) 6 (p - 2) :=
  ray_cut2 6 0 55 50 4 10 189942231 12 10 1072 signs60 hom60 tr60_0 tr60_9
    sample60_1 sample60_2 p hp (persist_6_6 p hp)

theorem persist_exact_6_7 (p : ℕ) (hp : 44 ≤ p) : realCount 6 (p - 6) 7 (p - 2) :=
  ray_cut2 6 1 44 68 7 10 402905 17 10 23 signs61 hom61 tr61_0 tr61_9
    sample61_1 sample61_2 p hp (persist_6_7 p hp)

theorem persist_exact_6_8 (p : ℕ) (hp : 45 ≤ p) : realCount 6 (p - 6) 8 (p - 2) :=
  ray_cut2 6 2 45 80 10 10 7966 24 13 180 signs62 hom62 tr62_0 tr62_9
    sample62_1 sample62_2 p hp (persist_6_8 p hp)

theorem persist_exact_7_7 (p : ℕ) (hp : 48 ≤ p) : realCount 7 (p - 7) 7 (p - 2) := by
  by_cases hs : p < 60
  · exact finite_7_7_nonreal p hp hs
  have hp60 : 60 ≤ p := by omega
  let w : ℕ → ℕ := fun i ↦ if i = 0 then 4 else if i = 1 then 12 else i + 22
  refine use_cut 7 0 p 88 3 (by decide) (by omega) (by omega) (by decide) (by decide)
    (hom_link p 0 6 60 88 (by omega) hp60 (by decide) hom70)
    (transfer_count 0 88 60 3 p signs70 hp60 (by omega) (by decide) (by decide) (by decide) (by decide)
      tr70_0 tr70_9 (by decide +kernel))
    w (strictMono_nat_of_lt_succ fun i ↦ by dsimp [w]; by_cases h : i = 0 <;> by_cases g : i = 1 <;> simp [h, g])
    (by decide) (by decide) ?_ (persist_7_7 p hp)
  intro i hi
  interval_cases i
  · exact sample_sign 7 0 10 4 189942231 1 60 p (by decide) (by decide) (by decide)
      (by decide) (by decide) (by unfold tailTest; decide +kernel) sample70_1 hp60 (by omega)
  · exact sample_sign 7 0 10 12 1072 2 60 p (by decide) (by decide) (by decide)
      (by decide) (by decide) (by unfold tailTest; decide +kernel) sample70_2 hp60 (by omega)
  · exact sample_sign 7 0 12 24 22 3 60 p (by decide) (by decide) (by decide)
      (by decide) (by decide) (by unfold tailTest; decide +kernel) sample70_3 hp60 (by omega)

/-- Exact counts on all seven rays, for every length from the listed bound onwards. -/
theorem natural_seven_exact (a c t : ℕ) (h : (a, c, t) ∈ jacobiCases) (p : ℕ) (hp : t ≤ p) :
    realCount a (p - a) c (p - 2) ∧
    nonrealCount ((N (skew2Row a (p - a) c)).map (Int.castRingHom ℝ)) = 2 := by
  have data : 0 < a ∧ a ≤ c ∧ a ≤ p ∧ 2 ≤ p ∧ realCount a (p - a) c (p - 2) := by
    simp only [jacobiCases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with h | h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl, rfl⟩ <;>
      refine ⟨by decide, by decide, by omega, by omega, ?_⟩
    · exact persist_exact_3_17 p hp
    · exact persist_exact_4_8 p hp
    · exact persist_exact_5_6 p hp
    · exact persist_exact_6_6 p hp
    · exact persist_exact_6_7 p hp
    · exact persist_exact_6_8 p hp
    · exact persist_exact_7_7 p hp
  obtain ⟨ha, hc, _, _, hr⟩ := data
  exact ⟨hr, (nonreal_of_count _ _ _ _ ha hc hr).trans (by omega)⟩

theorem natural_seven_cases (a c p : ℕ) (h : (a, c, p) ∈ jacobiCases) :
    realCount a (p - a) c (p - 2) ∧
    nonrealCount ((N (skew2Row a (p - a) c)).map (Int.castRingHom ℝ)) = 2 :=
  natural_seven_exact a c p h p le_rfl

theorem first_6_6 : firstFailure 6 6 55 :=
  ⟨finite_6_6_lt, natural_seven_cases 6 6 55 (by decide)⟩

theorem first_6_7 : firstFailure 6 7 44 :=
  ⟨finite_6_7, natural_seven_cases 6 7 44 (by decide)⟩

theorem first_6_8 : firstFailure 6 8 45 :=
  ⟨finite_6_8, natural_seven_cases 6 8 45 (by decide)⟩

theorem first_7_7 : firstFailure 7 7 48 :=
  ⟨finite_7_7_lt, natural_seven_cases 7 7 48 (by decide)⟩

end

/-! ## Sharp Thresholds: (5,6) and All Five Certified Rays -/

theorem finite_5_6 (p : ℕ) (h : 6 ≤ p) (h' : p < 268) : realCount 5 (p - 5) 6 p := by
  by_cases h0  : p ≤ 100; · exact ray56_0  p h h0
  by_cases h1  : p ≤ 125; · exact ray56_1  p (by omega) h1
  by_cases h2  : p ≤ 140; · exact ray56_2  p (by omega) h2
  by_cases h3  : p ≤ 173; · exact ray56_3  p (by omega) h3
  by_cases h4  : p ≤ 192; · exact ray56_4  p (by omega) h4
  by_cases h5  : p ≤ 206; · exact ray56_5  p (by omega) h5
  by_cases h6  : p ≤ 217; · exact ray56_6  p (by omega) h6
  by_cases h7  : p ≤ 226; · exact ray56_7  p (by omega) h7
  by_cases h8  : p ≤ 234; · exact ray56_8  p (by omega) h8
  by_cases h9  : p ≤ 241; · exact ray56_9  p (by omega) h9
  by_cases h10 : p ≤ 247; · exact ray56_10 p (by omega) h10
  by_cases h11 : p ≤ 252; · exact ray56_11 p (by omega) h11
  by_cases h12 : p ≤ 257; · exact ray56_12 p (by omega) h12
  by_cases h13 : p ≤ 262; · exact ray56_13 p (by omega) h13
  by_cases h14 : p ≤ 266; · exact ray56_14 p (by omega) h14
  exact ray56_15 p (by omega) (by omega)

theorem grid_267 : realCount 5 262 6 267 := finite_5_6 267 (by decide) (by decide)

theorem grid_268 : realCount 5 263 6 266 := persist_exact_5_6 268 le_rfl

theorem first_5_6 : firstFailure 5 6 268 :=
  ⟨fun p h ht ↦ finite_5_6 p h ht, natural_seven_cases 5 6 268 (by decide)⟩

private theorem threshold_of_first {a c t b : ℕ} (ha : 0 < a) (hc : a ≤ c) (hb : 0 < b)
    (hm : (a, c, t) ∈ jacobiCases) (hf : firstFailure a c t) :
    RealRooted (N (skew2Row a b c)) ↔ a + b < t := by
  constructor
  · intro hs
    by_contra! hle
    have hn := natural_seven_persist a c t hm (a + b) hle
    rw [Nat.add_sub_cancel_left] at hn
    exact hn hs
  · intro hlt
    have hr := hf.1 (a + b) (by omega) hlt
    rw [Nat.add_sub_cancel_left] at hr
    exact full_real a b c ha hc hr

theorem threshold_5_6 (b : ℕ) (hb : 0 < b) : RealRooted (N (skew2Row 5 b 6)) ↔ 5 + b < 268 :=
  threshold_of_first (by decide) (by decide) hb (by decide) first_5_6

def sharpCases : List (ℕ × ℕ × ℕ) := [(6,6,55), (6,7,44), (6,8,45), (7,7,48)]

theorem natural_four_thresholds (a c t : ℕ) (h : (a, c, t) ∈ sharpCases)
    (b : ℕ) (hb : 0 < b) : RealRooted (N (skew2Row a b c)) ↔ a + b < t := by
  simp only [sharpCases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact threshold_of_first (by decide) (by decide) hb (by decide) first_6_6
  · exact threshold_of_first (by decide) (by decide) hb (by decide) first_6_7
  · exact threshold_of_first (by decide) (by decide) hb (by decide) first_6_8
  · exact threshold_of_first (by decide) (by decide) hb (by decide) first_7_7

def sharpCasesFive : List (ℕ × ℕ × ℕ) :=
  [(5, 6, 268), (6, 6, 55), (6, 7, 44), (6, 8, 45), (7, 7, 48)]

theorem natural_five_thresholds (a c t : ℕ) (h : (a, c, t) ∈ sharpCasesFive)
    (b : ℕ) (hb : 0 < b) : RealRooted (N (skew2Row a b c)) ↔ a + b < t := by
  simp only [sharpCasesFive, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | h4
  · exact threshold_5_6 b hb
  · exact natural_four_thresholds a c t (by
      simp only [sharpCases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]; exact h4) b hb

/-- Count complex roots with multiplicity on the seven rays, for either orientation. -/
theorem natural_ray_bounds (a b c t : ℕ) (h : (min a c, max a c, t) ∈ jacobiCases)
    (hb : 0 < b) (hp : t ≤ min a c + b) :
    let n := nonrealCount ((N (skew2Row a b c)).map (Int.castRingHom ℝ))
    2 ≤ n ∧ n ≤ 2 * ((min a c - 1) / 2) := by
  have ha : 0 < min a c := by
    simp only [jacobiCases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; omega
  have hn := natural_seven_persist _ _ t h _ hp
  rw [Nat.add_sub_cancel_left] at hn
  have hs : ¬RealRooted (N (skew2Row a b c)) := by
    rcases le_total a c with hle | hle
    · rwa [min_eq_left hle, max_eq_right hle] at hn
    · rw [natural_rotate]; rwa [min_eq_right hle, max_eq_left hle] at hn
  refine ⟨?_, natural_nonreal_roots a b c (by omega) hb (by omega)⟩
  let P := (N (skew2Row a b c)).map (Int.castRingHom ℝ)
  have he := root_partition P
  change 2 ≤ nonrealCount P
  by_contra! hlt
  obtain ⟨q, hq, hdeg, _⟩ := P.exists_prod_multiset_X_sub_C_mul
  apply hs
  change P.Splits
  rw [← hq]
  refine Splits.mul (Splits.multisetProd ?_) (Splits.of_natDegree_le_one (by omega))
  intro f hf
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hf
  exact Splits.X_sub_C x

#print axioms natural_seven_cases
#print axioms grid_267
#print axioms grid_268
#print axioms first_5_6
#print axioms first_6_6
#print axioms first_6_7
#print axioms first_6_8
#print axioms first_7_7
#print axioms natural_seven_persist
#print axioms persist_exact_3_17
#print axioms persist_exact_4_8
#print axioms persist_exact_5_6
#print axioms persist_exact_6_6
#print axioms persist_exact_6_7
#print axioms persist_exact_6_8
#print axioms persist_exact_7_7
#print axioms natural_seven_exact
#print axioms finite_5_6
#print axioms threshold_5_6
#print axioms natural_four_thresholds
#print axioms natural_five_thresholds
#print axioms natural_ray_bounds

end Open100.Natural012
