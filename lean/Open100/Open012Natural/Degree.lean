import Open100.Open012Natural.Interfaces
namespace Open100.Natural012
open Open100.Open012
theorem degreeN (hf : Formula) (a b c : ℕ) :
    (N (skew2Row a b c)).natDegree =
      (if a = 0 ∧ c = 0 then b - 1 else min (a+b) (b+c)) := by
  by_cases h : a = 0 ∧ c = 0
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ite_true, zero_add, add_zero]
    apply le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [hf]
      have hb : b ≤ k := by omega
      rcases hb.eq_or_lt with rfl | hbk
      · have hb0 : b ≠ 0 := by omega
        simp [count, hb0]
      · simp [count, Nat.choose_eq_zero_of_lt hbk,
          Nat.choose_eq_zero_of_lt (show b + 1 < k + 1 by omega)]
    · by_cases hb : b ≤ 1
      · have : b - 1 = 0 := by omega
        simp [this]
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [hf]
        have hb0 : b - 1 ≠ 0 := by omega
        have htop : b + b - b - 1 = b - 1 := by omega
        have hchoose (n : ℕ) : (n + 1).choose n = n + 1 := by
          rw [Nat.choose_symm_add]
          simpa only [Nat.zero_add, Nat.mul_one, Nat.choose_zero_right, Nat.one_mul,
            Nat.sub_zero] using Nat.choose_succ_right_eq (n + 1) 0
        have h₁ : b.choose (b - 1) = b := by
          have he : b - 1 + 1 = b := by omega
          simpa only [he] using hchoose (b - 1)
        have h₂ : (b - 1).choose (b - 1 - 1) = b - 1 := by
          have he : b - 1 - 1 + 1 = b - 1 := by omega
          simpa only [he] using hchoose (b - 1 - 1)
        have h₃ : (b + 1).choose (b - 1 + 1) = b + 1 := by
          rw [show b - 1 + 1 = b by omega, hchoose]
        simp only [zero_add, add_zero, count, ite_eq_right hb0, htop, h₁, h₂, h₃,
          Nat.cast_add, Nat.cast_one]
        rw [Nat.cast_sub (show 1 ≤ b by omega)]
        have hval : (b : ℤ) * b - ((b : ℤ) - 1) * ((b : ℤ) + 1) = 1 := by ring
        simpa only [Nat.cast_one, hval] using (one_ne_zero : (1 : ℤ) ≠ 0)
  · rw [ite_eq_right h]
    let k := min (a + b) (b + c)
    have hkp : k ≤ a + b := min_le_left _ _
    have hkq : k ≤ b + c := min_le_right _ _
    have hbk : b ≤ k := le_min (by omega) (by omega)
    apply le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      change k < j at hj
      rw [hf]
      have hreflect : (b + 1).choose (j + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rcases min_choice (a + b) (b + c) with hp | hq
      · simp [count, hreflect, Nat.choose_eq_zero_of_lt (show a + b < j by omega)]
      · simp [count, hreflect, Nat.choose_eq_zero_of_lt (show b + c < j by omega)]
    · change k ≤ _
      by_cases hk0 : k = 0
      · simp [hk0]
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [hf]
        rcases hbk.eq_or_lt with hk | hk
        · rw [← hk]
          have hb0 : b ≠ 0 := hk ▸ hk0
          have boundary (n : ℕ) (hn : b < n) :
              (n.choose b : ℤ) - (n - 1).choose (b - 1) ≠ 0 := by
            rw [Nat.choose_eq_choose_pred_add (by omega : 0 < n) (by omega : 0 < b)]
            push_cast
            have hpos : (0 : ℤ) < ((n - 1).choose b : ℤ) := by
              exact_mod_cast Nat.choose_pos (show b ≤ n - 1 by omega)
            omega
          rcases min_choice (a + b) (b + c) with hp | hq
          · have ha : a = 0 := by omega
            subst a
            have hc : b < b + c := by omega
            have htop : b + (b + c) - b - 1 = b + c - 1 := by omega
            simpa [count, hb0, htop] using boundary (b + c) hc
          · have hc : c = 0 := by omega
            subst c
            have ha : b < a + b := by omega
            have htop : a + b + b - b - 1 = a + b - 1 := by omega
            simpa [count, hb0, htop] using boundary (a + b) ha
        · have hp := (Nat.choose_pos hkp).ne'
          have hq := (Nat.choose_pos hkq).ne'
          simp [count, Nat.choose_eq_zero_of_lt (show b + 1 < k + 1 by omega), hp, hq]
end Open100.Natural012
