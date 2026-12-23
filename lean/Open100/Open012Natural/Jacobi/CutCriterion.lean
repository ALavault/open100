import Open100.Open012Natural.Jacobi.LaguerreTail
import Mathlib.Algebra.Polynomial.RuleOfSigns

/-!
# Jacobi.CutCriterion (PILLAR) — Cut criterion, Descartes, variation, unified cone (p ≥ 44, d ≤ 13, X ≤ 96 or (p ≥ 46 ∧ X ≤ 100)), transfer, homotopy, assembly
-/

namespace Open100.Natural012
open Polynomial Filter Open100.Open012

/-! ## Cut -/

/-- Replace the first m extrema by s prescribed samples in the original negative
variable. At index zero the sample list includes an additional left endpoint.
The upper bound on the number of skipped extrema need not be sharp. -/
theorem natural_jacobi_cut (a b d p m s : ℕ) (hp : p = a+1+b) (hb : 0 < b)
    (hm : m < p) (hs : s ≤ m) (hpar : Even (m-s)) (z : ℝ) (hz : z < 0)
    (hq : ∀ x : ℝ, z < x → x < 0 → 0 < (1+(jr p d a).1).eval x)
    (hc : ∀ B : Finset ℝ, (∀ x ∈ B, x ≤ z ∧ (jb p (p+d) 1).IsRoot x) → B.card ≤ m)
    (v : ℕ → ℝ) (hv : StrictMono v) (hvz : v s ≤ z)
    (hsg : ∀ i ≤ s, 0 < (-1:ℝ)^(p-i)*(jN a b d).eval (v i)) :
    ∃ S : Finset ℝ, S.card = p-(m-s) ∧ ∀ x ∈ S, x < 0 ∧ (jN a b d).IsRoot x := by
  classical
  obtain ⟨u,hu,_,hu0,hf,hr,_⟩ := jb_chain p (p+d) p 0 (by omega) (by omega)
    (fun _ ↦ True) (by simp) (by simp)
  have cut : z < u (m+1) := by
    by_contra! h
    have hmp : m+1 < p := by
      by_contra! hh
      rw [show m+1=p by omega, hu0] at h
      exact (not_le_of_gt hz) h
    let B := (Finset.range (m+1)).image fun i ↦ u (i+1)
    have hB := hc B (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      have := Finset.mem_range.mp hi
      exact ⟨(hu.monotone (show i+1 ≤ m+1 by omega)).trans h, hr i (by omega)⟩)
    unfold B at hB
    rw [Finset.card_image_of_injective _ (fun i j he ↦ by
      have := hu.injective he
      omega), Finset.card_range] at hB
    omega
  let e := m-s
  let w := fun i ↦ if i ≤ s then v i else u (e+i)
  have hw : StrictMono w := by
    intro i j hij
    unfold w
    split_ifs with h1 h2
    · exact hv hij
    · exact (hv.monotone h1).trans_lt (hvz.trans_lt
        (cut.trans_le (hu.monotone (by unfold e; omega))))
    · omega
    · exact hu (by omega)
  have wn : w (p-e) = 0 := by
    have : e+s = m := by unfold e; omega
    simp [w, show ¬p-e ≤ s by omega, Nat.add_sub_of_le (show e ≤ p by omega), hu0]
  have hwsg (i : ℕ) (hi : i ≤ p-e) : 0 < (-1:ℝ)^(p-i)*(jN a b d).eval (w i) := by
    unfold w
    split
    · exact hsg i ‹_›
    · rename_i h
      have hi' : e+i ≤ p := by unfold e at *; omega
      have hpow : (-1:ℝ)^(p-i) = (-1:ℝ)^(p-(e+i)) := by
        rw [show p-i = p-(e+i)+e by omega, pow_add, hpar.neg_one_pow, mul_one]
      rw [hpow]
      by_cases endpt : e+i = p
      · simp [endpt, hu0, (jN_deg a b d p hp).2.2]
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show e+i ≠ 0 by omega)
      have hr' : (jb p (p+d) 1).eval (u (e+i)) = 0 := by rw [hj]; exact hr j (by omega)
      rw [jacobi_compare a b d p hp hb _ hr', ← mul_assoc]
      exact mul_pos (hf _ hi') (hq _ (cut.trans_le (hu.monotone (by unfold e; omega)))
        ((hu (lt_of_le_of_ne hi' endpt)).trans_eq hu0))
  obtain ⟨r,rmono,_,_,rz,rg,rl⟩ := jb_nodes (jN a b d) (p-e) w hw
    (fun i hi ↦ alt_neg p i (by omega) _ _ (hwsg i hi.le) (hwsg _ hi))
    (w 0-1) 0 (by linarith) wn.le
  refine ⟨(Finset.range (p-e)).image (fun i ↦ r (i+1)), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun i j he ↦ by
      have := rmono.injective he
      omega), Finset.card_range]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have h := Finset.mem_range.mp hi
    exact ⟨((rg (i+1) h).1.trans_le (hw.monotone h)).trans_eq wn,rz i h⟩
#print axioms natural_jacobi_cut

/-! ## Descartes -/

theorem jacobi_descartes (P : ℝ[X]) (z : ℝ) (hz : P.eval z ≠ 0)
    (B : Finset ℝ) (hb : ∀ x ∈ B, x ≤ z ∧ P.IsRoot x) :
    B.card ≤ (P.comp (C z-X)).signVariations := by
  classical
  let Q := P.comp (C z-X)
  have hn : Q ≠ 0 := by
    intro h
    have := congrArg (eval (0 : ℝ)) h
    simp [Q, eval_comp, hz] at this
  let T := B.image fun x ↦ z-x
  have ht : T.card = B.card := Finset.card_image_of_injective _ (fun x y h ↦ by
    change z-x = z-y at h
    linarith)
  have hs : T ⊆ (Q.roots.filter (0 < ·)).toFinset := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hle,hr⟩ := hb y hy
    refine Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨(mem_roots hn).mpr ?_,?_⟩)
    · simpa [Q, IsRoot.def, eval_comp] using hr
    · exact sub_pos.mpr (hle.lt_of_ne (by rintro rfl; exact hz hr))
  rw [← ht]
  apply (Finset.card_le_card hs).trans
  apply (Multiset.toFinset_card_le _).trans
  rw [← Multiset.countP_eq_card_filter]
  exact Q.roots_countP_pos_le_signVariations

theorem jacobi_cut_signs (a b d p m s : ℕ) (hp : p = a+1+b) (hb : 0 < b)
    (hm : m < p) (hs : s ≤ m) (hpar : Even (m-s)) (z : ℝ) (hz : z < 0)
    (hq : ∀ x : ℝ, z < x → x < 0 → 0 < (1+(jr p d a).1).eval x)
    (hne : (jb p (p+d) 1).eval z ≠ 0)
    (hvar : ((jb p (p+d) 1).comp (C z-X)).signVariations ≤ m)
    (v : ℕ → ℝ) (hv : StrictMono v) (hvz : v s ≤ z)
    (hsg : ∀ i ≤ s, 0 < (-1:ℝ)^(p-i)*(jN a b d).eval (v i)) :
    ∃ S : Finset ℝ, S.card = p-(m-s) ∧ ∀ x ∈ S, x < 0 ∧ (jN a b d).IsRoot x :=
  natural_jacobi_cut a b d p m s hp hb hm hs hpar z hz hq
    (fun B hB ↦ (jacobi_descartes _ _ hne B hB).trans hvar) v hv hvz hsg

#print axioms jacobi_cut_signs

/-! ## Variation -/

theorem jb_variation (p q i : ℕ) (hq : p ≤ q) (hi : i < p) (z : ℝ) (hz : z < 0)
    (hn : (jb p q i).eval z ≠ 0) (hn' : (jb p q (i+1)).eval z ≠ 0)
    (m : ℕ) (hm : ∀ B : Finset ℝ,
      (∀ x ∈ B, x ≤ z ∧ (jb p q (i+1)).IsRoot x) → B.card ≤ m) :
    ∀ B : Finset ℝ, (∀ x ∈ B, x ≤ z ∧ (jb p q i).IsRoot x) →
      B.card ≤ m + (if 0 < (jb p q i).eval z * (jb p q (i+1)).eval z then 1 else 0) := by
  classical
  let n := p-i
  have hnpos : 0 < n := by omega
  obtain ⟨u, hu, hu0, hun, hs, hr, hg⟩ :=
    jb_chain p q n i (by omega) hq (fun x ↦ x < z) (Filter.eventually_lt_atBot z)
      (by omega)
  have ex : ∃ l : ℕ, z ≤ u l := ⟨n, hun ▸ hz.le⟩
  let l := Nat.find ex
  have hl : z ≤ u l := Nat.find_spec ex
  have hln : l ≤ n := Nat.find_min' ex (hun ▸ hz.le)
  have hlpos : 0 < l := by
    by_contra! h
    have e : l = 0 := by omega
    exact (not_le_of_gt hu0) (e ▸ hl)
  let k := l - 1
  have hkl : k + 1 = l := by omega
  have hkn : k < n := by omega
  have hleft : u k < z := lt_of_not_ge (Nat.find_min ex (by omega : k < l))
  have hright : z < u (k+1) := by
    rw [hkl]
    apply hl.lt_of_ne
    intro e
    by_cases h : l = n
    · exact hz.ne (e.trans (h ▸ hun))
    · exact hn' (e ▸ (hkl ▸ hr k (by omega)))
  let A := (Finset.range k).image (fun j ↦ u (j+1))
  have hA : A.card ≤ m := by
    apply hm A
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hjk := Finset.mem_range.mp hj
    exact ⟨(hu.monotone (by omega : j+1 ≤ k)).trans hleft.le, hr j (by omega)⟩
  rw [show A.card = k by
    exact (Finset.card_image_of_injective _ (fun a b e ↦ by
      have := hu.injective e
      omega)).trans (Finset.card_range _)] at hA
  let P := jb p q i
  let Q := jb p q (i+1)
  let good := 0 < P.eval z * Q.eval z
  let w := fun j ↦ if j = k ∧ ¬ good then z else u j
  have hw : StrictMono w := by
    apply strictMono_nat_of_lt_succ
    intro j
    dsimp only [w]
    by_cases h : j = k ∧ ¬ good
    · have h' : ¬ (j+1 = k ∧ ¬ good) := by
        intro e
        have := e.1
        have := h.1
        omega
      rw [ite_eq_left h, ite_eq_right h', h.1]
      exact hright
    · rw [ite_eq_right h]
      split
      · rename_i h'
        have := h'.1
        exact (hu (show j < k by omega)).trans hleft
      · exact hu (Nat.lt_succ_self j)
  have hws (j : ℕ) (hj : j ≤ n) : 0 < (-1:ℝ)^(n-j) * P.eval (w j) := by
    dsimp only [w]
    split_ifs with h
    · obtain ⟨hjk, hg'⟩ := h
      subst j
      have hneg : P.eval z * Q.eval z < 0 :=
        lt_of_le_of_ne (le_of_not_gt hg') (mul_ne_zero hn hn')
      have hqz := hg k hkn z hleft hright
      have hh := mul_neg_of_neg_of_pos hneg hqz
      have hh' : P.eval z * (-1:ℝ)^(n-(k+1)) * (Q.eval z)^2 < 0 := by
        convert hh using 1
        ring
      have hpp := neg_of_mul_neg_left hh' (sq_nonneg _)
      rw [show n-k=n-(k+1)+1 by omega, pow_succ, mul_neg_one, neg_mul, neg_pos, mul_comm]
      exact hpp
    · exact hs j hj
  obtain ⟨v,hv,_,_,hvr,hvg,hvl⟩ :=
    jb_nodes P n w hw (fun j hj ↦ alt_neg n j hj _ _ (hws j hj.le) (hws _ (by omega)))
      (w 0 - 1) (w n) (by linarith) le_rfl
  have hP : P ≠ 0 := by intro e; exact hn (by simp [show jb p q i = 0 from e])
  have hd : P.natDegree = n := (jb_size p q i n (by omega) hq).1
  let S := (Finset.range n).image (fun j ↦ v (j+1))
  have hinj : Function.Injective (fun j ↦ v (j+1)) := by
    intro a b e
    have := hv.injective e
    omega
  have hS : P.roots = S.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero (p := P) (S := S) ?_ ?_ hP
    · intro t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      exact hvr j (Finset.mem_range.mp hj)
    · rw [hd, show S.card = n from
        (Finset.card_image_of_injective _ hinj).trans (Finset.card_range _)]
  let d := if good then 1 else 0
  intro B hB
  have hsub : B ⊆ (Finset.range (k+d)).image (fun j ↦ v (j+1)) := by
    intro x hx
    obtain ⟨hxz, hroot⟩ := hB x hx
    have hmem : x ∈ S := by
      have := (mem_roots hP).mpr hroot
      rwa [hS] at this
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem
    have hjn := Finset.mem_range.mp hj
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
    by_contra! hlarge
    have hzj : z ≤ w j := by
      by_cases he : j = k
      · have hb : ¬good := by
          intro hgood
          have hd' : d = 1 := ite_eq_left hgood
          omega
        simp [w, he, hb]
      · have hjk : k < j := by omega
        simpa [w, he] using (hright.trans_le (hu.monotone (by omega : k+1 ≤ j))).le
    exact (not_lt_of_ge hxz) (hzj.trans_lt (hvl j hjn))
  exact (Finset.card_le_card hsub).trans (by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    exact Nat.add_le_add_right hA d)

/-! ## Unified Cone (p ≥ 44, d ≤ 13, X ≤ 96 or (p ≥ 46 ∧ X ≤ 100)) -/

noncomputable def js (p d X i : ℕ) : ℝ :=
  (-1 : ℝ)^(p-i) * (jb p (p+d) i).eval (-(p : ℝ)^2 / X)

private theorem jb_vanish (p q i : ℕ) (h : p < i) : jb p q i = 0 := by
  ext k
  rw [jb_coeff, Nat.choose_eq_zero_of_lt (by omega : p < k+i)]
  simp

private theorem jb_top (p q : ℕ) : jb p q p = 1 := by
  ext k
  cases k with
  | zero => simp [jb_coeff]
  | succ k =>
    rw [jb_coeff, Nat.choose_eq_zero_of_lt (by omega : p < k+1+p)]
    simp [Polynomial.coeff_one]

theorem js_rec (p d X i : ℕ) (hi : i < p) (hx : 0 < X) :
    ((p:ℝ)-i)*X*js p d X i =
      (((d:ℝ)+i+1)*p^2-(i+1)*X)*js p d X (i+1) -
      ((p:ℝ)+d+i+2)*p^2*js p d X (i+2) := by
  have hx' : (X : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  let x : ℝ := -(p:ℝ)^2 / X
  have hx_eq : (X:ℝ)*x = -(p:ℝ)^2 := by
    dsimp [x]
    field_simp [hx']
  have h := jb_rec p (p+d) i x
  push_cast at h ⊢
  unfold js
  change _ * (_ * (jb p (p+d) i).eval x) =
    _ * (_ * (jb p (p+d) (i+1)).eval x) -
    _ * (_ * (jb p (p+d) (i+2)).eval x)
  have he :
      -(p:ℝ)^2 * ((p:ℝ)+d+i+2) * (jb p (p+d) (i+2)).eval x =
        X*((p:ℝ)-i)*(jb p (p+d) i).eval x +
          (((d:ℝ)+i+1)*p^2-(i+1)*X)*(jb p (p+d) (i+1)).eval x := by
    linear_combination (X:ℝ)*h -
      (((p:ℝ)+d+i+2)*(jb p (p+d) (i+2)).eval x +
        ((d:ℝ)+i+1)*(jb p (p+d) (i+1)).eval x) * hx_eq
  rw [show p-i = (p-(i+1))+1 by omega, pow_succ, mul_neg_one]
  by_cases hlast : i+2 ≤ p
  · rw [show p-(i+1) = (p-(i+2))+1 by omega, pow_succ, mul_neg_one]
    linear_combination -(-1 : ℝ)^(p-(i+2)) * he
  · rw [jb_vanish p (p+d) (i+2) (by omega), eval_zero] at he ⊢
    linear_combination (-1 : ℝ)^(p-(i+1)) * he

theorem js_cone (p d X i : ℕ) (hp : 44 ≤ p) (hd : d ≤ 13) (hx : 0 < X)
    (hX : X ≤ 100) (hX46 : 46 ≤ p ∨ X ≤ 96) (hi : 26 ≤ i) (hip : i ≤ p) :
    0 < js p d X i ∧ (p:ℝ)*js p d X (i+1) ≤ 9 * js p d X i := by
  induction hip using Nat.decreasingInduction with
  | self =>
    simp [js, jb_top, jb_vanish p (p+d) (p+1) (by omega)]
  | of_succ i hip ih =>
    have hil : i < p := by omega
    obtain ⟨hy, hzt⟩ := ih (by omega)
    have hpr : (44 : ℝ) ≤ p := by exact_mod_cast hp
    have hpd : (d : ℝ) ≤ 13 := by exact_mod_cast hd
    have hir : (26 : ℝ) ≤ i := by exact_mod_cast hi
    have hli : (i : ℝ) + 1 ≤ p := by exact_mod_cast hil
    have hxr : (0 : ℝ) < X := by exact_mod_cast hx
    have hXr : (X : ℝ) ≤ 100 := by exact_mod_cast hX
    let a : ℝ := ((d:ℝ)+i+1)*p^2-(i+1)*X
    let b : ℝ := ((p:ℝ)+d+i+2)*p^2
    let c : ℝ := ((p:ℝ)-i)*X
    have hcoef : 9*((p:ℝ)*a - 9*b) ≥ (p:ℝ)^2*c := by
      have hd' := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (show (0:ℝ) ≤ p^3 by positivity)
      have hi' := mul_nonneg (sub_nonneg.mpr hir) (show (0:ℝ) ≤ p^3 by positivity)
      have hp' : (0:ℝ) ≤ p^3 := by positivity
      dsimp [a, b, c]
      rcases hX46 with hp46 | hX96
      · have hpr' : (46 : ℝ) ≤ p := by exact_mod_cast hp46
        have hpow : 20*(X:ℝ) ≤ (p:ℝ)^2 := by
          nlinarith [sq_nonneg ((p:ℝ)-46)]
        have hA := mul_le_mul_of_nonneg_right hpow
          (show 0 ≤ (p:ℝ)*((i:ℝ)+1) by positivity)
        have hB := mul_le_mul_of_nonneg_right hpr'
          (show 0 ≤ 9*((d:ℝ)+i+2)*(p:ℝ)^2 by positivity)
        have hC : ((p:ℝ)-i)*X ≤ 100*(p:ℝ) :=
          (mul_le_mul (by linarith : (p:ℝ)-i ≤ p) hXr hxr.le (by positivity)).trans_eq (mul_comm _ _)
        have hC' := mul_le_mul_of_nonneg_left hC (sq_nonneg (p:ℝ))
        linarith only [hA, hB, hC', hd', hi', hp']
      · have hXr' : (X : ℝ) ≤ 96 := by exact_mod_cast hX96
        have hpow : 20*(X:ℝ) ≤ (p:ℝ)^2 := by
          nlinarith [sq_nonneg ((p:ℝ)-44)]
        have hA := mul_le_mul_of_nonneg_right hpow
          (show 0 ≤ (p:ℝ)*((i:ℝ)+1) by positivity)
        have hB := mul_le_mul_of_nonneg_right hpr
          (show 0 ≤ 9*((d:ℝ)+i+2)*(p:ℝ)^2 by positivity)
        have hC : ((p:ℝ)-i)*X ≤ 96*(p:ℝ) :=
          (mul_le_mul (by linarith : (p:ℝ)-i ≤ p) hXr' hxr.le (by positivity)).trans_eq (mul_comm _ _)
        have hC' := mul_le_mul_of_nonneg_left hC (sq_nonneg (p:ℝ))
        linarith only [hA, hB, hC', hd', hi', hp']
    have hrec : c*js p d X i = a*js p d X (i+1) - b*js p d X (i+2) :=
      js_rec p d X i hil hx
    have hcomp := mul_le_mul_of_nonneg_left hzt (show 0 ≤ b by dsimp [b]; positivity)
    have hcoef' := mul_le_mul_of_nonneg_right hcoef hy.le
    have hc : 0 < c := by
      dsimp [c]
      exact mul_pos (by linarith) hxr
    have ht : c*((p:ℝ)*js p d X (i+1)) ≤ c*(9*js p d X i) := by
      have ht' : (p:ℝ)*(c*((p:ℝ)*js p d X (i+1))) ≤
          (p:ℝ)*(c*(9*js p d X i)) := by
        linear_combination (norm := linarith) hcoef' + 9*hcomp - 9*(p:ℝ)*hrec
      exact le_of_mul_le_mul_left ht' (by linarith)
    have hmono := le_of_mul_le_mul_left ht hc
    have hpos : 0 < (p:ℝ)*js p d X (i+1) := mul_pos (by linarith) hy
    exact ⟨pos_of_mul_pos_right (lt_of_lt_of_le hpos hmono) (by norm_num), hmono⟩

/-! ## Transfer -/

/-- Two boundary rays for the descending three-term recurrence. -/
def trZ (d X h p : ℕ) : ℕ → ℤ × ℤ
  | 0 => (p,h)
  | n+1 =>
    let i : ℤ := ↑(25-n:ℕ)
    let w := trZ d X h p n
    ((((d:ℤ)+i+1)*p^2-(i+1)*X)*w.1 - ((p:ℤ)+d+i+2)*p^2*w.2,
      ((p:ℤ)-i)*X*w.1)

def trOK (d X h s n : ℕ) (u : ℤ) : Bool :=
  diffOK (2*n+1) ((List.range (2*n+2)).map fun j ↦ u*(trZ d X h (s+j) n).1)

/-! ## TransferPoly -/

noncomputable section

/-- Polynomial version of the boundary ray recurrence, with the parameter `p` as variable. -/
private def trP (d x h : ℕ) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (X, C (h : ℝ))
  | n + 1 =>
    let i : ℝ := ↑(25-n : ℕ)
    let w := trP d x h n
    ((C ((d:ℝ)+i+1)*X^2-C ((i+1)*x))*w.1 -
      (X+C ((d:ℝ)+i+2))*X^2*w.2,
      (X-C i)*C (x:ℝ)*w.1)

private theorem trP_deg (d x h n : ℕ) :
    (trP d x h n).1.natDegree ≤ 2*n+1 ∧ (trP d x h n).2.natDegree ≤ 2*n := by
  induction n with
  | zero => simp [trP]
  | succ n ih =>
    let i : ℝ := ↑(25-n : ℕ)
    have hA : (C ((d:ℝ)+i+1)*X^2-C ((i+1)*x)).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le
        ((natDegree_C_mul_le _ _).trans (by simp)) (by rw [natDegree_C]; omega))
    have hB : (X+C ((d:ℝ)+i+2)).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (by simp)
    have hC : ((X-C i)*C (x:ℝ)).natDegree ≤ 1 :=
      (natDegree_mul_C_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
    have hX : ((X : ℝ[X])^2).natDegree = 2 := by simp
    dsimp only [i] at hA hC
    rw [trP]
    constructor
    · apply (natDegree_sub_le _ _).trans
      apply max_le
      · exact natDegree_mul_le.trans (by omega)
      · have hb : ((X+C ((d:ℝ)+i+2))*X^2).natDegree ≤ 3 :=
          natDegree_mul_le.trans (by omega)
        dsimp only [i] at hb
        exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by omega)

private theorem trP_eval (d x h p n : ℕ) :
    (trP d x h n).1.eval (p:ℝ) = ((trZ d x h p n).1 : ℝ) ∧
    (trP d x h n).2.eval (p:ℝ) = ((trZ d x h p n).2 : ℝ) := by
  induction n with
  | zero => simp [trP, trZ]
  | succ n ih =>
    simp only [trP, trZ, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow, ih.1, ih.2]
    push_cast
    constructor
    · ring
    · rfl

/-- The transfer certificate implies positivity at each integer from the cutoff onward. -/
theorem tr_pos (d X h s n p : ℕ) (u : ℤ) (hp : s ≤ p) (ht : trOK d X h s n u = true) :
    0 < (u:ℝ) * ((trZ d X h p n).1 : ℝ) := by
  let P := C (u:ℝ) * (trP d X h n).1
  have hd : P.natDegree ≤ 2*n+1 :=
    (natDegree_C_mul_le _ _).trans (trP_deg d X h n).1
  have he (j : ℕ) : P.eval ((s+j:ℕ):ℝ) =
      (u:ℝ) * ((trZ d X h (s+j) n).1 : ℝ) := by
    rw [eval_mul, eval_C, (trP_eval d X h (s+j) n).1]
  have hh := diff_pos (fun j ↦ u*(trZ d X h (s+j) n).1) P s (2*n+1) hd
    (fun j ↦ by rw [← Nat.cast_add, he, Int.cast_mul]) ht p hp
  simpa only [P, eval_mul, eval_C, (trP_eval d X h p n).1] using hh

#print axioms tr_pos
end

/-! ## Mix -/

/-- The two boundary transfers preserve a common strict sign for the descended jet. -/
theorem mix_sign (p d X n : ℕ) (u : ℤ) (hp : 44 ≤ p) (hd : d ≤ 13)
    (hx : 0 < X) (hX : X ≤ 100) (hX46 : 46 ≤ p ∨ X ≤ 96) (hn : n ≤ 25)
    (h0 : 0 < (u : ℝ) * ((trZ d X 0 p n).1 : ℝ))
    (h9 : 0 < (u : ℝ) * ((trZ d X 9 p n).1 : ℝ)) :
    0 < (u : ℝ) * js p d X (26 - n) := by
  let A := 9 * js p d X 26 - (p : ℝ) * js p d X 27
  let B := (p : ℝ) * js p d X 27
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hxR : (0 : ℝ) < X := by exact_mod_cast hx
  have hA : 0 ≤ A := sub_nonneg.mpr (js_cone p d X 26 hp hd hx hX hX46 (by omega) (by omega)).2
  have hB : 0 < B := mul_pos hpR (js_cone p d X 27 hp hd hx hX hX46 (by omega) (by omega)).1
  have hmix (m : ℕ) (hm : m ≤ 25) : ∃ L : ℝ, 0 < L ∧
      L * js p d X (26 - m) = A * ((trZ d X 0 p m).1 : ℝ) + B * ((trZ d X 9 p m).1 : ℝ) ∧
      L * js p d X (26 - m + 1) =
        A * ((trZ d X 0 p m).2 : ℝ) + B * ((trZ d X 9 p m).2 : ℝ) := by
    induction m with
    | zero =>
      refine ⟨9 * p, by positivity, ?_, ?_⟩ <;> simp [trZ, A, B] <;> ring
    | succ m ih =>
      obtain ⟨L, hL, h1, h2⟩ := ih (by omega)
      let i := 25 - m
      have hi : i < p := by dsimp [i]; omega
      have hDi : (0 : ℝ) < ((p : ℝ) - i) := sub_pos.mpr (by exact_mod_cast hi)
      have hi0 : 26 - (m + 1) = i := by dsimp [i]; omega
      have hi1 : 26 - m = i + 1 := by dsimp [i]; omega
      rw [hi1] at h1 h2
      have hr := js_rec p d X i hi hx
      refine ⟨((p : ℝ) - i) * X * L, mul_pos (mul_pos hDi hxR) hL, ?_, ?_⟩
      · rw [show 26 - m.succ = i from hi0]
        simp only [trZ, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow,
          Int.cast_natCast, Int.cast_ofNat, ← show i = 25 - m from rfl]
        calc
          _ = L * (((p : ℝ) - i) * X * js p d X i) := by ring
          _ = _ := by
            rw [hr]
            linear_combination
              (((d : ℝ) + i + 1) * p ^ 2 - (i + 1) * X) * h1 -
                ((p : ℝ) + d + i + 2) * p ^ 2 * h2
      · rw [show 26 - m.succ = i from hi0]
        simp only [trZ, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
          ← show i = 25 - m from rfl]
        linear_combination (((p : ℝ) - i) * X) * h1
  obtain ⟨L, hL, h1, _⟩ := hmix n hn
  have hpos : 0 < L * ((u : ℝ) * js p d X (26 - n)) := by
    calc
      _ = (u : ℝ) * (L * js p d X (26 - n)) := by ring
      _ = A * ((u : ℝ) * ((trZ d X 0 p n).1 : ℝ)) +
          B * ((u : ℝ) * ((trZ d X 9 p n).1 : ℝ)) := by rw [h1]; ring
      _ > 0 := add_pos_of_nonneg_of_pos (mul_nonneg hA h0.le) (mul_pos hB h9)
  exact pos_of_mul_pos_right hpos hL.le

/-! ## VarCount -/

def flips (u : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => flips u n + (if u n * u (n+1) < 0 then 1 else 0)

theorem var_count (p d X : ℕ) (u : ℕ → ℤ) (hp : 44 ≤ p) (hd : d ≤ 13)
    (hx : 0 < X) (hX : X ≤ 100) (hX46 : 46 ≤ p ∨ X ≤ 96)
    (hu : ∀ n ≤ 25, 0 < (u n : ℝ) * js p d X (26-n)) :
    ∀ B : Finset ℝ, (∀ x ∈ B, x ≤ -(p : ℝ)^2/X ∧ (jb p (p+d) 1).IsRoot x) →
      B.card ≤ flips u 25 := by
  let z : ℝ := -(p : ℝ)^2/X
  have hz : z < 0 := by
    have hp' : 0 < p := by omega
    dsimp [z]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  let Q := fun i ↦ jb p (p+d) i
  have hq : p ≤ p+d := by omega
  have hjs (i : ℕ) : js p d X i = (-1:ℝ)^(p-i) * (Q i).eval z := rfl
  have hne (i : ℕ) (h : js p d X i ≠ 0) : (Q i).eval z ≠ 0 :=
    fun e ↦ h (by simp [hjs, e])
  have hprod (i : ℕ) (hi : i < p) :
      js p d X i * js p d X (i+1) = -((Q i).eval z * (Q (i+1)).eval z) := by
    rw [hjs i, hjs (i+1), mul_mul_mul_comm, show p-i = p-(i+1)+1 by omega, pow_succ]
    rw [mul_right_comm _ (-1 : ℝ), ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, neg_one_mul]
  let Count := fun i m ↦ ∀ B : Finset ℝ,
    (∀ x ∈ B, x ≤ z ∧ (Q i).IsRoot x) → B.card ≤ m
  have hlarge (i : ℕ) (hlo : 26 ≤ i) (hhi : i ≤ p) : Count i 0 := by
    refine Nat.decreasingInduction' (m := i) (n := p) (motive := fun j ↦ Count j 0)
      ?_ hhi ?_
    · intro j hj hij ih
      have hleft := (js_cone p d X j hp hd hx hX hX46 (by omega) hj.le).1
      have hright := (js_cone p d X (j+1) hp hd hx hX hX46 (by omega) (by omega)).1
      have hs : ¬ 0 < (Q j).eval z * (Q (j+1)).eval z := by
        have h := mul_pos hleft hright
        rw [hprod j (by omega)] at h
        linarith
      have hstep := jb_variation p (p+d) j hq hj z hz (hne j hleft.ne')
          (hne (j+1) hright.ne') 0 ih
      change Count j (0 + if 0 < (Q j).eval z * (Q (j+1)).eval z then 1 else 0) at hstep
      simpa only [hs, ite_false, Nat.add_zero] using hstep
    · intro B hB
      have hnon := hne p (js_cone p d X p hp hd hx hX hX46 (by omega) le_rfl).1.ne'
      have hnon' : Q p ≠ 0 := by intro e; exact hnon (by simp [e])
      have hbound := card_le_degree_of_subset_roots
        (p := Q p) (Z := B) (fun x hx ↦ (mem_roots hnon').mpr (hB x hx).2)
      simpa only [Q, (jb_size p (p+d) p 0 (by omega) hq).1] using hbound
  have hsmall (n : ℕ) (hn : n ≤ 25) : Count (26-n) (flips u n) := by
    induction n with
    | zero => exact hlarge 26 le_rfl (by omega)
    | succ n ih =>
      let i := 26-(n+1)
      have hi : i < p := by omega
      have hin : i+1 = 26-n := by omega
      have hl := hu (n+1) hn
      have hr := hu n (by omega)
      have hsr : 0 < (u n : ℝ) * js p d X (i+1) := by rwa [hin]
      have hsl : 0 < (u (n+1) : ℝ) * js p d X i := hl
      have hleft : js p d X i ≠ 0 := right_ne_zero_of_mul hsl.ne'
      have hright : js p d X (i+1) ≠ 0 := right_ne_zero_of_mul hsr.ne'
      have hsign : 0 < (Q i).eval z * (Q (i+1)).eval z ↔ u n * u (n+1) < 0 := by
        have h := mul_pos hsl hsr
        rw [mul_mul_mul_comm, hprod i hi, mul_comm (u (n+1) : ℝ)] at h
        have hcast : ((u n * u (n+1) : ℤ) : ℝ) = (u n : ℝ) * (u (n+1) : ℝ) :=
          Int.cast_mul _ _
        rw [← hcast] at h
        rcases mul_pos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hb' : ¬ 0 < (Q i).eval z * (Q (i+1)).eval z := by linarith
          have ha' : ¬ u n * u (n+1) < 0 := by exact_mod_cast not_lt_of_ge ha.le
          simp [hb', ha']
        · have hb' : 0 < (Q i).eval z * (Q (i+1)).eval z := by linarith
          have ha' : u n * u (n+1) < 0 := by exact_mod_cast ha
          simp [hb', ha']
      have hprev : Count (i+1) (flips u n) := hin ▸ ih (by omega)
      have hstep := jb_variation p (p+d) i hq hi z hz (hne i hleft) (hne (i+1) hright)
        (flips u n) hprev
      change Count i (flips u n + if 0 < (Q i).eval z * (Q (i+1)).eval z then 1 else 0)
        at hstep
      simpa only [flips, hsign] using hstep
  exact hsmall 25 le_rfl

/-! ## Hom -/

noncomputable section

def jHom (p d M : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (p+d+2, -p, -p*(2*M-(d+2)*p^2))
  | i+1 =>
    let j := (i:ℝ)+1
    let h := d+2*j+1
    let l := (p-j-1)*(p+d+j+2)
    let w := (p-j+1)*(p+d+j+2)
    let t := jHom p d M i
    let r := l*M*t.2.1+h*t.2.2
    (w*M*t.1,r,(l+2*h)*M*t.2.2-(h+1)*p^2*r)

def qHom (p d M : ℝ) (i : ℕ) := (jHom p d M i).1 + (jHom p d M i).2.1

end

/-! ## HomLink -/
section

set_option maxRecDepth 4096 in
private theorem hom_eval (p d i : ℕ) (hi : i + 2 ≤ p) (M x : ℝ)
    (hM : 0 < M) (hx : M * x = -(p:ℝ)^2) :
    let T := jHom p d M i
    0 < T.1 ∧ T.2.1 = T.1 * (jr p d i).1.eval x ∧
      T.2.2 = T.1 * M * (jr p d i).2.eval x := by
  induction i with
  | zero =>
    have hd : 0 < (p:ℝ) + d + 2 := by positivity
    simp only [jHom, jr, eval_C, eval_mul, eval_add, eval_X, eval_ofNat]
    refine ⟨hd, ?_, ?_⟩
    · field_simp [hd.ne']
    · field_simp [hd.ne']
      linear_combination ((d:ℝ)+2) * hx
  | succ i ih =>
    obtain ⟨hD, hR, hS⟩ := ih (by omega)
    let j : ℝ := (i:ℝ) + 1
    let a : ℝ := d + 2*j + 1
    let l : ℝ := ((p:ℝ)-j-1)*(p+d+j+2)
    let w : ℝ := ((p:ℝ)-j+1)*(p+d+j+2)
    let T := jHom p d M i
    let r := l*M*T.2.1+a*T.2.2
    let R := (jr p d i).1.eval x
    let S := (jr p d i).2.eval x
    let R' := (1/w)*(l*R+a*S)
    have hw : 0 < w := by
      have hh : (i:ℝ) + 3 ≤ p := by exact_mod_cast hi
      exact mul_pos (by dsimp [j]; linarith) (by positivity)
    have hr : r = w*M*T.1*R' := by
      change T.2.1 = T.1 * R at hR
      change T.2.2 = T.1 * M * S at hS
      dsimp only [r, R']
      rw [hR, hS]
      field_simp [hw.ne']
    rw [jHom, jr]
    simp only [eval_C, eval_mul, eval_add, eval_X]
    change 0 < w*M*T.1 ∧ r = w*M*T.1*R' ∧
      (l+2*a)*M*T.2.2-(a+1)*p^2*r =
        w*M*T.1*M*(((l+2*a)/w)*S+(a+1)*x*R')
    refine ⟨mul_pos (mul_pos hw hM) hD, hr, ?_⟩
    change T.2.2 = T.1 * M * S at hS
    rw [hS, hr]
    have hc : w * ((l+2*a)/w) = l+2*a := by
      rw [mul_comm, div_mul_cancel₀ _ hw.ne']
    linear_combination -(a+1)*w*M*T.1*R' * hx - M^2*T.1*S * hc

/-- Homogeneous positivity transfers to the Jacobi polynomial on the open negative interval. -/
theorem hom_link (p d i s X : ℕ) (hi : i+2 ≤ p) (hs : s ≤ p) (hx : 0 < X)
    (h : ∀ t z : ℝ, 0 ≤ t → 0 ≤ z → 0 < qHom (s+t) d (X+z) i)
    (x : ℝ) (hz : -(p:ℝ)^2/X < x) (hneg : x < 0) : 0 < (1+(jr p d i).1).eval x := by
  let M := -(p:ℝ)^2 / x
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  have hMX : (X:ℝ) < M := by
    apply (lt_div_iff_of_neg hneg).2
    have hh := (div_lt_iff₀ hx').1 hz
    linarith only [hh]
  have hM : 0 < M := hx'.trans hMX
  have hxeq : M*x = -(p:ℝ)^2 := div_mul_cancel₀ _ hneg.ne
  obtain ⟨hD, hR, _⟩ := hom_eval p d i hi M x hM hxeq
  have hh := h ((p:ℝ)-s) (M-X) (sub_nonneg.mpr (by exact_mod_cast hs))
    (sub_nonneg.mpr hMX.le)
  have he : (s:ℝ) + ((p:ℝ)-s) = p := by ring
  have he' : (X:ℝ) + (M-X) = M := by ring
  rw [he, he', qHom, hR] at hh
  simp only [eval_add, eval_one]
  apply pos_of_mul_pos_right _ hD.le
  simpa only [mul_comm (1 + (jr p d i).1.eval x), mul_add, mul_one] using hh

#print axioms hom_link

end

/-! ## HomCert -/
section

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem hom51 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (268+t) 1 (40+z) 4 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem hom60 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (55+t) 0 (50+z) 5 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem hom61 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (44+t) 1 (68+z) 5 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem hom62 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (45+t) 2 (80+z) 5 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

theorem hom70 (t z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 < qHom (60+t) 0 (88+z) 6 := by
  simp only [qHom, jHom, Nat.cast_zero, Nat.cast_succ]
  ring_nf
  positivity

end

/-! ## Sample -/

def sampleZ (a d J x E i p : ℕ) : ℤ :=
  (-1:ℤ)^i * E * jetZ a d J x 1 0 p (J+1) - (↑(binom (p+d) d * p^(2*J)):ℤ)

def sampleOK (a d J x E i s : ℕ) : Bool :=
  diffOK (2*J+d) ((List.range (2*J+d+1)).map fun n ↦ sampleZ a d J x E i (s+n))

private lemma sample_pos (a d J x E i s p : ℕ) (ha : a ≤ s) (hp : s ≤ p)
    (hg : sampleOK a d J x E i s = true) : 0 < (sampleZ a d J x E i p : ℝ) := by
  let Q : ℝ[X] := C ((-1:ℝ)^i * E) * jetP a d J x 1 0 (J+1) -
      cbP d (X + C (d:ℝ)) * X^(2*J)
  have he (n : ℕ) (hn : a ≤ n) : Q.eval (n:ℝ) = (sampleZ a d J x E i n : ℝ) := by
    unfold Q sampleZ
    simp only [eval_sub, eval_mul, eval_C, jetP_eval _ _ _ _ _ _ _ _ hn,
      cbP_eval d (n+d) (X + C (d:ℝ)) (n:ℝ) (by simp), eval_pow, eval_X]
    push_cast
    rfl
  have hd : Q.natDegree ≤ 2*J+d := by
    unfold Q
    apply (natDegree_sub_le _ _).trans
    apply max_le ((natDegree_C_mul_le _ _).trans (jetP_deg a d J x 1 0 (J+1) le_rfl))
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    have := cbP_deg d (X + C (d:ℝ)) ((natDegree_add_le _ _).trans (by simp))
    omega
  rw [← he p (ha.trans hp)]
  exact diff_pos _ Q s _ hd (fun n ↦ by rw [← Nat.cast_add, he _ (by omega)]) hg p hp

theorem sample_sign (a d J x E i s p : ℕ) (ha : 0 < a) (has : a < s) (hJ : J < s)
    (hx : 0 < x) (hE : 0 < E) (ht : tailTest J x 1 E 0)
    (hg : sampleOK a d J x E i s = true) (hp : s ≤ p) (hi : i ≤ p) :
    0 < (-1:ℝ)^(p-i)*(jN (a-1) (p-a) d).eval (-(p:ℝ)^2/x) := by
  let P := jN (a-1) (p-a) d
  let L : ℝ := (p:ℝ)^(2*J)
  let t : ℝ := -(x:ℝ)/(p:ℝ)^2
  let v : ℝ := (jetZ a d J x 1 0 p (J+1) : ℝ)
  let b : ℝ := ((p+d).choose d : ℝ) * L
  have hpp : 0 < p := by omega
  have hL : 0 < L := by unfold L; positivity
  have hEr : (0:ℝ) < E := by exact_mod_cast hE
  have hv : b < (-1:ℝ)^i * (E:ℝ) * v := by
    have h := sample_pos a d J x E i s p has.le hp hg
    unfold sampleZ at h
    push_cast at h
    rw [← choose_binom] at h
    exact sub_pos.mp h
  have herror : |P.reverse.eval t * L - v| ≤ b / E := by
    simpa [P, L, t, v, b] using
      jet_approx a d J x 1 0 E p ha (by omega) (by omega) (by omega) hx (by decide) hE ht
  have herr := (le_abs_self ((-1:ℝ)^i * (v - P.reverse.eval t * L))).trans
    (show |(-1:ℝ)^i * (v - P.reverse.eval t * L)| ≤ b / E by
      simpa [abs_mul, abs_pow, abs_sub_comm] using herror)
  have hs : 0 < (-1:ℝ)^i * P.reverse.eval t := by
    rw [le_div_iff₀ hEr] at herr
    have hh : 0 < ((-1:ℝ)^i * P.reverse.eval t) * L * E := by linarith
    exact pos_of_mul_pos_left (pos_of_mul_pos_left hh hEr.le) hL.le
  let y : ℝ := (p:ℝ)^2/x
  have hy : 0 < y := by unfold y; positivity
  have hny : -y ≠ 0 := neg_ne_zero.mpr hy.ne'
  let : Invertible (-y) := invertibleOfNonzero hny
  have htin : ⅟(-y) = t := by
    rw [invOf_eq_inv]
    simp [y, t, neg_div, inv_div]
  have hdeg : P.natDegree = p := (jN_deg _ _ _ p (by omega)).1
  have he := eval₂_reverse_mul_pow (RingHom.id ℝ) (-y) P
  rw [htin, hdeg] at he
  change P.reverse.eval t * (-y)^p = P.eval (-y) at he
  rw [neg_pow] at he
  rw [neg_div]
  change 0 < (-1:ℝ)^(p-i)*P.eval (-y)
  rw [← he]
  have hsign : (-1:ℝ)^(p-i) * (-1:ℝ)^p = (-1:ℝ)^i := by
    have hpow : (-1:ℝ)^p = (-1:ℝ)^(p-i) * (-1:ℝ)^i := by
      rw [← pow_add, show p-i+i = p by omega]
    rw [hpow, ← mul_assoc, ← pow_two, ← pow_mul, Nat.mul_comm (p-i) 2, pow_mul]
    norm_num
  convert mul_pos hs (pow_pos hy p) using 1
  calc
    _ = ((-1:ℝ)^(p-i)*(-1:ℝ)^p) * P.reverse.eval t * y^p := by ring
    _ = _ := by rw [hsign]

/-! ## Assemble -/

theorem transfer_count (d X s k p : ℕ) (u : ℕ → ℤ) (hp : s ≤ p) (hp44 : 44 ≤ p)
    (hd : d ≤ 13) (hx : 0 < X) (hX : X ≤ 100) (hX46 : 46 ≤ s ∨ X ≤ 96)
    (h0 : ∀ n ≤ 25, trOK d X 0 s n (u n) = true)
    (h9 : ∀ n ≤ 25, trOK d X 9 s n (u n) = true) (hf : flips u 25 = k+2) :
    ∀ B : Finset ℝ, (∀ x ∈ B, x ≤ -(p:ℝ)^2/X ∧ (jb p (p+d) 1).IsRoot x) →
      B.card ≤ k+2 := by
  have hXp : 46 ≤ p ∨ X ≤ 96 := hX46.imp (fun h ↦ h.trans hp) id
  rw [← hf]
  exact var_count p d X u hp44 hd hx hX hXp fun n hn ↦
    mix_sign p d X n (u n) hp44 hd hx hX hXp hn
      (tr_pos d X 0 s n p _ hp (h0 n hn)) (tr_pos d X 9 s n p _ hp (h9 n hn))

private theorem cut_roots (a d p X m k : ℕ) (ha : 0 < a) (hap : a < p) (hmp : m < p)
    (hkm : k ≤ m) (hpar : Even (m - k)) (hx : 0 < X) (hk : 0 < k)
    (hq : ∀ x:ℝ, -(p:ℝ)^2/X < x → x < 0 → 0 < (1+(jr p d (a-1)).1).eval x)
    (hc : ∀ B : Finset ℝ, (∀ x ∈ B, x ≤ -(p:ℝ)^2/X ∧ (jb p (p+d) 1).IsRoot x) →
      B.card ≤ m)
    (w : ℕ → ℕ) (hw : StrictMono w) (hw0 : 0 < w 0) (hwk : w (k-1) ≤ X)
    (hs : ∀ i < k, 0 < (-1:ℝ)^(p-(i+1))*(jN (a-1) (p-a) d).eval (-(p:ℝ)^2/w i)) :
    ∃ S : Finset ℝ, S.card = p - (m - k) ∧ ∀ x ∈ S, x < 0 ∧ (jN (a-1) (p-a) d).IsRoot x := by
  have hp : 0 < p := by omega
  have hwpos (i : ℕ) : 0 < (w i : ℝ) := by exact_mod_cast hw0.trans_le (hw.monotone (Nat.zero_le i))
  let t := fun i ↦ -(p:ℝ)^2 / (w i:ℝ)
  have ht : StrictMono t := by
    intro i j hij
    unfold t
    rw [neg_div, neg_div]
    exact neg_lt_neg (div_lt_div_of_pos_left (by positivity) (hwpos i) (by exact_mod_cast hw hij))
  obtain ⟨hd,hl,_⟩ := jN_deg (a-1) (p-a) d p (by omega)
  have hf := far_left _ hl
  rw [hd] at hf
  obtain ⟨l,hlt,hpos⟩ := ((eventually_lt_atBot (t 0)).and hf).exists
  let v : ℕ → ℝ := fun i ↦ if i = 0 then l else t (i-1)
  have hv : StrictMono v := by
    apply strictMono_nat_of_lt_succ
    intro i
    cases i with
    | zero => exact hlt
    | succ i => exact ht (Nat.lt_succ_self i)
  have hvz : v k ≤ -(p:ℝ)^2/X := by
    simp only [v, ite_eq_right hk.ne', t, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (hwpos _) (by exact_mod_cast hwk))
  exact natural_jacobi_cut (a-1) (p-a) d p m k
    (by omega) (by omega) hmp hkm hpar _ (by rw [neg_div]; exact neg_neg_of_pos (by positivity))
    hq hc v hv hvz (by
      intro i hi
      cases i with
      | zero => exact hpos
      | succ i => exact hs i (by omega))

/-- Replacing k+2 extrema by k samples loses at most two roots.
Non-splitting excludes both higher counts, even with multiplicities. -/
theorem use_cut (a d p X k : ℕ) (ha : 0 < a) (hap : a < p) (hkp : k+2 < p)
    (hx : 0 < X) (hk : 0 < k)
    (hq : ∀ x:ℝ, -(p:ℝ)^2/X < x → x < 0 → 0 < (1+(jr p d (a-1)).1).eval x)
    (hc : ∀ B : Finset ℝ, (∀ x ∈ B, x ≤ -(p:ℝ)^2/X ∧ (jb p (p+d) 1).IsRoot x) →
      B.card ≤ k+2)
    (w : ℕ → ℕ) (hw : StrictMono w) (hw0 : 0 < w 0) (hwk : w (k-1) ≤ X)
    (hs : ∀ i < k, 0 < (-1:ℝ)^(p-(i+1))*(jN (a-1) (p-a) d).eval (-(p:ℝ)^2/w i))
    (hn : ¬ RealRooted (N (skew2Row a (p-a) (a+d)))) :
    realCount a (p-a) (a+d) (p-2) := by
  classical
  obtain ⟨S, hcard, hS⟩ := cut_roots a d p X (k+2) k ha hap hkp (by omega) (by simp) hx hk hq hc w hw hw0 hwk hs
  let P := jN (a-1) (p-a) d
  have hdeg : P.natDegree = p := (jN_deg (a-1) (p-a) d p (by omega)).1
  have hne : P ≠ 0 := by intro h; rw [h, natDegree_zero] at hdeg; omega
  have he : P = (N (skew2Row a (p-a) (a+d))).map (Int.castRingHom ℝ) := by
    unfold P jN; rw [Nat.sub_add_cancel ha]
  have hsub : S ⊆ P.roots.toFinset := fun x hx ↦
    Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hS x hx).2)
  have hupper : P.roots.card ≤ p-2 := by
    by_contra! h
    obtain ⟨u, hmul, hu, _⟩ := P.exists_prod_multiset_X_sub_C_mul
    apply hn; unfold RealRooted; rw [← he, ← hmul]
    refine Splits.mul (Splits.multisetProd ?_) (Splits.of_natDegree_le_one (by omega))
    intro f hmem; obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hmem; exact Splits.X_sub_C y
  have hlo := Finset.card_le_card hsub
  have hle := P.roots.toFinset_card_le
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hr : P.roots.card = p-2 ∧ P.roots.toFinset.card = p-2 ∧ ∀ x ∈ P.roots, x < 0 := by
    rw [← heq]; exact ⟨by omega, by omega, fun x hx ↦ (hS x (heq.symm ▸ Multiset.mem_toFinset.mpr hx)).1⟩
  unfold realCount; rwa [← he]

/-! ## FullCut -/

theorem full_cut (a d p X k : ℕ) (ha : 0 < a) (hap : a < p) (hkp : k < p)
    (hx : 0 < X) (hk : 0 < k)
    (hq : ∀ x:ℝ, -(p:ℝ)^2/X < x → x < 0 → 0 < (1+(jr p d (a-1)).1).eval x)
    (hc : ∀ B : Finset ℝ, (∀ x ∈ B, x ≤ -(p:ℝ)^2/X ∧ (jb p (p+d) 1).IsRoot x) →
      B.card ≤ k)
    (w : ℕ → ℕ) (hw : StrictMono w) (hw0 : 0 < w 0) (hwk : w (k-1) ≤ X)
    (hs : ∀ i < k, 0 < (-1:ℝ)^(p-(i+1))*(jN (a-1) (p-a) d).eval (-(p:ℝ)^2/w i))
    : realCount a (p-a) (a+d) p := by
  classical
  obtain ⟨S, hcard, hS⟩ := cut_roots a d p X k k ha hap hkp le_rfl (by simp) hx hk hq hc w hw hw0 hwk hs
  let P := jN (a-1) (p-a) d
  have hdeg : P.natDegree = p := (jN_deg (a-1) (p-a) d p (by omega)).1
  have hne : P ≠ 0 := by intro h; rw [h, natDegree_zero] at hdeg; omega
  have he : P = (N (skew2Row a (p-a) (a+d))).map (Int.castRingHom ℝ) := by
    unfold P jN; rw [Nat.sub_add_cancel ha]
  have hsize : S.card = p := by simpa using hcard
  have hroots : P.roots = S.val :=
    roots_eq_of_natDegree_le_card_of_ne_zero (fun x hx ↦ (hS x hx).2)
      (by rw [hdeg, hsize]) hne
  unfold realCount; rw [← he]
  change P.roots.card = p ∧ P.roots.toFinset.card = p ∧ ∀ x ∈ P.roots, x < 0
  rw [hroots]; exact ⟨hsize, by simpa using hsize, fun x hx ↦ (hS x hx).1⟩

end Open100.Natural012
