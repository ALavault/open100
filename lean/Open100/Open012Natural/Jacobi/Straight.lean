import Open100.Open012Natural.Jacobi.Extrema

/-!
# Jacobi.Straight (REDUCTION) — Real-rootedness for straight two-row skew shapes (a = 0)
-/

namespace Open100.Natural012
open Polynomial Filter Open100.Open012

/-! ## Straight Link -/

/-- The straight two-row descent polynomial is a linear combination of two Jacobi polynomials. -/
theorem straight_link (b c : ℕ) (hb : 0 < b) :
    C ((b : ℝ)+c) * (N (skew2Row 0 b c)).map (Int.castRingHom ℝ) =
      C (c:ℝ) * jb b (b+c) 0 + jb b (b+c) 1 := by
  ext k
  rw [coeff_C_mul, coeff_map, jc_eq, coeff_add, coeff_C_mul, jb_coeff, jb_coeff]
  have hidx : b + (b + c) - b - 1 = b+c-1 := by omega
  simp only [jc, zero_add, hidx, ← choose_binom, Int.coe_castRingHom,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, add_zero]
  cases k with
  | zero => simp [add_comm]
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Int.cast_mul, Int.cast_natCast]
    have hq : b+c-1+1 = b+c := by omega
    have h1 := Nat.add_one_mul_choose_eq (b+c-1) k
    rw [hq] at h1
    have h1r : ((b:ℝ)+c) * ((b+c-1).choose k : ℝ) =
        ((b+c).choose (k+1) : ℝ) * ((k:ℝ)+1) := by
      exact_mod_cast h1
    have h2 : ((b:ℝ)+1) * (b.choose (k+1) : ℝ) =
        ((b+1).choose (k+2) : ℝ) * ((k:ℝ)+2) := by
      exact_mod_cast Nat.add_one_mul_choose_eq b (k+1)
    have h3 : ((b+1).choose (k+2) : ℝ) =
        (b.choose (k+1) : ℝ) + (b.choose (k+2) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ b (k+1)
    linear_combination -( ((b+1).choose (k+2) : ℝ)) * h1r +
      ((b+c).choose (k+1) : ℝ) * (h2 + h3)

#print axioms straight_link

/-! ## Straight Roots -/

private theorem splits_of_alternation (P : ℝ[X]) (n : ℕ) (u : ℕ → ℝ)
    (hu : StrictMono u) (hd : P.natDegree = n)
    (hs : ∀ i ≤ n, 0 < (-1 : ℝ) ^ (n - i) * P.eval (u i)) : P.Splits := by
  classical
  have hp : P ≠ 0 := by
    intro hz
    simpa [hz] using hs n le_rfl
  obtain ⟨v, hv, _, _, hr, _, _⟩ :=
    jb_nodes P n u hu (fun i hi ↦ alt_neg n i hi _ _ (hs i hi.le) (hs (i + 1) hi))
      (u 0 - 1) (u n) (by linarith) le_rfl
  let S := (Finset.range n).image (fun i ↦ v (i + 1))
  have hcard : S.card = n := by
    rw [show S = (Finset.range n).image (fun i ↦ v (i + 1)) from rfl,
      Finset.card_image_of_injective _ (fun i j h ↦ by
        have := hv.injective h
        omega), Finset.card_range]
  have hsub : S ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hr i (Finset.mem_range.mp hi)))
  rw [splits_iff_card_roots]
  apply le_antisymm (card_roots' P)
  rw [hd, ← hcard]
  exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)

/-- The Jacobi polynomial for a straight two-row shape splits over the reals. -/
theorem straight_roots (b c : ℕ) (hb : 0 < b) :
    (C (c : ℝ) * jb b (b + c) 0 + jb b (b + c) 1).Splits := by
  by_cases hc : c = 0
  · subst c
    obtain ⟨u, hu, _, _, hs, _, _⟩ := jb_chain b b (b - 1) 1
      (by omega) le_rfl (fun _ ↦ True) (by simp) (by simp)
    simpa using splits_of_alternation _ _ u hu
      (jb_size b b 1 (b - 1) (by omega) le_rfl).1 hs
  · have hcR : (0 : ℝ) < c := by exact_mod_cast (Nat.pos_of_ne_zero hc)
    let P := C (c : ℝ) * jb b (b + c) 0 + jb b (b + c) 1
    have hq : b ≤ b + c := by omega
    obtain ⟨h0, hl0, he0⟩ := jb_size b (b + c) 0 b (by omega) hq
    obtain ⟨h1, _, he1⟩ := jb_size b (b + c) 1 (b - 1) (by omega) hq
    have hc1 : (jb b (b + c) 1).coeff b = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have hcb : 0 < P.coeff b := by
      rw [leadingCoeff, h0] at hl0
      simp only [P, coeff_add, coeff_C_mul, hc1, add_zero]
      exact mul_pos hcR hl0
    have hd : P.natDegree = b := by
      apply natDegree_eq_of_le_of_coeff_ne_zero _ hcb.ne'
      apply (natDegree_add_le _ _).trans
      apply max_le
      · exact (natDegree_C_mul_le _ _).trans h0.le
      · omega
    have hl : 0 < P.leadingCoeff := by rwa [leadingCoeff, hd]
    have ht := far_left P hl
    rw [hd] at ht
    obtain ⟨u, hu, hu0, hub, hs, hz, _⟩ := jb_chain b (b + c) b 0
      (by omega) hq (fun x ↦ 0 < (-1 : ℝ) ^ b * P.eval x) ht (by omega)
    apply splits_of_alternation P b u hu hd
    intro i hi
    rcases i with _ | i
    · simpa using hu0
    · by_cases hib : i + 1 = b
      · rw [hib, hub, Nat.sub_self, pow_zero, one_mul]
        simp only [P, eval_add, eval_mul, eval_C]
        exact add_pos (mul_pos hcR he0) he1
      · have hz' := hz i (by omega)
        simp only [P, eval_add, eval_mul, eval_C, hz', add_zero]
        rw [mul_left_comm]
        exact mul_pos hcR (hs (i + 1) hi)

end Open100.Natural012
