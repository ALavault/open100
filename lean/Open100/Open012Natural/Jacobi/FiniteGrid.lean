import Open100.Open012Natural.Spec
import Open100.Open012Natural.Turan89
import Open100.Open012Natural.Roots89
import Mathlib.Algebra.Group.ForwardDiff

/-!
# Jacobi.FiniteGrid (PLUMBING) — Finite grids, Newton forward differences, and gap predicates
-/

namespace Open100.Natural012
open Polynomial Open100.Open012

/-! ## Gaps -/

/-- Between consecutive nodes, the polynomial cannot change sign. -/
theorem gap_sign (P : ℝ[X]) (n : ℕ) (u : ℕ → ℝ) (hu : StrictMono u) (hp : P ≠ 0)
    (hd : P.natDegree = n) (hz : ∀ i < n, P.eval (u (i + 1)) = 0)
    (i : ℕ) (_hi : i ≤ n) (x y : ℝ) (hx : u i < x) (hxy : x ≤ y) (hy : y < u (i + 1)) :
    0 < P.eval x * P.eval y := by
  classical
  let nodes := (Finset.range n).image (fun j ↦ u (j + 1))
  have hcard : nodes.card = n := by
    rw [show nodes = (Finset.range n).image (fun j ↦ u (j + 1)) from rfl,
      Finset.card_image_of_injective _ (fun a b hab ↦ by
        have h := hu.injective hab
        omega), Finset.card_range]
  have hsub : nodes ⊆ P.roots.toFinset := by
    intro z h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hz j (Finset.mem_range.mp hj)))
  have heq : nodes = P.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard, ← hd]
    exact (Multiset.toFinset_card_le _).trans (card_roots' P)
  have hnz (z : ℝ) (hzx : x ≤ z) (hzy : z ≤ y) : P.eval z ≠ 0 := by
    intro he
    have hm : z ∈ nodes := heq ▸ Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
    by_cases hj : j + 1 ≤ i
    · exact (not_lt_of_ge (hu.monotone hj)) (hx.trans_le hzx)
    · exact (not_lt_of_ge (hu.monotone (show i + 1 ≤ j + 1 by omega))) (hzy.trans_lt hy)
  have hc : ContinuousOn P.eval (Set.Icc x y) := P.continuous.continuousOn
  rcases lt_or_gt_of_ne (hnz x le_rfl hxy) with hxl | hxg <;>
    rcases lt_or_gt_of_ne (hnz y hxy le_rfl) with hyl | hyg
  · exact mul_pos_of_neg_of_neg hxl hyl
  · obtain ⟨z, hz, he⟩ := intermediate_value_Icc hxy hc ⟨hxl.le, hyg.le⟩
    exact False.elim (hnz z hz.1 hz.2 he)
  · obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hxy hc ⟨hyl.le, hxg.le⟩
    exact False.elim (hnz z hz.1 hz.2 he)
  · exact mul_pos hxg hyg

/-! ## Newton -/
section
open Finset fwdDiff

/-- Sufficient sign test for each cleared polynomial in a uniform cutoff certificate. -/
theorem jacobi_newton (P : ℝ[X]) (d start : ℕ) (hd : P.natDegree ≤ d)
    (h0 : 0 < P.eval (start:ℝ))
    (h : ∀ i : ℕ, 0 < i → i ≤ d → 0 ≤ Δ_[1]^[i] P.eval (start : ℝ))
    (p : ℕ) (hp : start ≤ p) : 0 < P.eval (p:ℝ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hp
  have he := shift_eq_sum_fwdDiff_iter (1:ℝ) P.eval n (start:ℝ)
  rw [nsmul_eq_mul, mul_one] at he
  rw [Nat.cast_add, he]
  apply Finset.sum_pos' _ ⟨0, by simp, by simpa using h0⟩
  intro i _
  rw [nsmul_eq_mul]
  apply mul_nonneg (by positivity)
  by_cases hi : i = 0
  · simpa [hi] using h0.le
  by_cases hid : i ≤ d
  · exact h i (by omega) hid
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega : P.natDegree < i)]
  exact le_rfl

#print axioms jacobi_newton

end

/-! ## Finite -/

def jc (a b c k : ℕ) : ℤ :=
  (binom (a + b) k : ℤ) * binom (b + c) k -
    if k = 0 then 0 else
      (binom (a + b + (b + c) - b - 1) (k - 1) : ℤ) * binom (b + 1) (k + 1)

def exactGrid (a b c l : ℕ) (xs : List ℤ) : Bool :=
  decide (xs.length = l) && changes (fun z ↦ scaled (jc a b c) z (a + b + 1)) (-10000000) xs

def realCount (a b c l : ℕ) : Prop :=
  let p := (N (skew2Row a b c)).map (Int.castRingHom ℝ)
  p.roots.card = l ∧ p.roots.toFinset.card = l ∧ ∀ x ∈ p.roots, x < 0

lemma jc_eq (a b c : ℕ) : (N (skew2Row a b c)).coeff = jc a b c := by
  funext k
  rw [formula]
  simp only [count, choose_binom, jc]

private lemma degree_eq (a b c : ℕ) (ha : 0 < a) (hc : a ≤ c) :
    (N (skew2Row a b c)).natDegree = a + b := by
  simpa [ha.ne', min_eq_left (show a + b ≤ b + c by omega)] using
    (natural_strict a b c).1

theorem exact_grid_of_not_split (a b c l : ℕ) (ha : 0 < a) (hc : a ≤ c) (xs : List ℤ)
    (hg : exactGrid a b c l xs = true)
    (hu : l = a + b ∨
      (l = a + b - 2 ∧ ¬ RealRooted (N (skew2Row a b c)))) :
    realCount a b c l := by
  let q := N (skew2Row a b c)
  let p := q.map (Int.castRingHom ℝ)
  have hqdeg : q.natDegree = a + b := degree_eq a b c ha hc
  have hpdeg : p.natDegree = a + b := by
    dsimp only [p]
    rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)), hqdeg]
  have hcoeff : q.coeff = jc a b c := jc_eq a b c
  have he (z : ℤ) : (scaled (jc a b c) z (a + b + 1) : ℝ) =
      p.eval ((z : ℝ) / 1000) * 1000 ^ (a + b + 1) := by
    rw [scaled_sum, eval_eq_sum_range' (show p.natDegree < a + b + 1 by omega)]
    simp only [p, coeff_map, hcoeff, Int.coe_castRingHom]
  simp only [exactGrid, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨S, hcard, hS⟩ := brackets p _ _ (by positivity) he _ _ hg.2
  have hcard : S.card = l := hcard.trans hg.1
  have hp : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hpdeg; omega
  have hsub : S ⊆ p.roots.toFinset := fun x hx ↦
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hS x hx).2.2)
  have hupper : p.roots.card ≤ l := by
    rcases hu with hl | ⟨hl, hnot⟩
    · simpa only [hl, hpdeg] using p.card_roots'
    · by_contra! h
      obtain ⟨u, hmul, hdeg, _⟩ := p.exists_prod_multiset_X_sub_C_mul
      apply hnot
      change p.Splits
      rw [← hmul]
      refine Splits.mul (Splits.multisetProd ?_) (Splits.of_natDegree_le_one (by omega))
      intro f hf
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hf
      exact Splits.X_sub_C y
  have hlo := Finset.card_le_card hsub
  have hle := p.roots.toFinset_card_le
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  change p.roots.card = l ∧ p.roots.toFinset.card = l ∧ ∀ x ∈ p.roots, x < 0
  rw [← heq]
  exact ⟨by omega, hcard, fun x hx ↦ (hS x (heq.symm ▸ Multiset.mem_toFinset.mpr hx)).2.1⟩

theorem exact_grid (a b c l : ℕ) (ha : 0 < a) (hc : a ≤ c) (xs : List ℤ)
    (hg : exactGrid a b c l xs = true)
    (hu : l = a + b ∨
      (l = a + b - 2 ∧ ∃ x : ℤ, laguerreValue (jc a b c) x (a + b + 1) < 0)) :
    realCount a b c l := by
  apply exact_grid_of_not_split a b c l ha hc xs hg
  rcases hu with hl | ⟨hl, x, hx⟩
  · exact Or.inl hl
  · refine Or.inr ⟨hl, not_realRooted_of_laguerre (n := a + b + 1) ?_ x ?_⟩
    · rw [degree_eq a b c ha hc]
      omega
    · rwa [jc_eq]

end Open100.Natural012
