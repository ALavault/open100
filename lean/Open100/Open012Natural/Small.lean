import Open100.Open012Natural.Interfaces
namespace Open100.Natural012
private theorem chooseTwoRat (n : ℕ) (hn : 1 ≤ n) :
    (n.choose 2 : ℚ) = (n : ℚ) * (n - 1) / 2 := by
  have hh := Nat.descFactorial_eq_factorial_mul_choose n 2
  norm_num [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial] at hh
  have hh' : ((n - 1 : ℕ) : ℚ) * n = 2 * (n.choose 2 : ℚ) := by
    exact_mod_cast hh
  rw [Nat.cast_sub hn] at hh'
  push_cast at hh'
  linarith

private theorem chooseThreeRat (n : ℕ) (hn : 2 ≤ n) :
    (n.choose 3 : ℚ) = (n : ℚ) * (n - 1) * (n - 2) / 6 := by
  have hh := Nat.descFactorial_eq_factorial_mul_choose n 3
  norm_num [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial] at hh
  have hh' : ((n - 2 : ℕ) : ℚ) * (((n - 1 : ℕ) : ℚ) * n) =
      6 * (n.choose 3 : ℚ) := by
    exact_mod_cast hh
  have hn' : 1 ≤ n := by omega
  rw [Nat.cast_sub hn, Nat.cast_sub hn'] at hh'
  push_cast at hh'
  linarith

private theorem chooseFourRat (n : ℕ) (hn : 3 ≤ n) :
    (n.choose 4 : ℚ) = (n : ℚ) * (n - 1) * (n - 2) * (n - 3) / 24 := by
  have hh := Nat.descFactorial_eq_factorial_mul_choose n 4
  norm_num [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial] at hh
  have hh' : ((n - 3 : ℕ) : ℚ) * (((n - 2 : ℕ) : ℚ) * (((n - 1 : ℕ) : ℚ) * n)) =
      24 * (n.choose 4 : ℚ) := by
    exact_mod_cast hh
  have hn₂ : 2 ≤ n := by omega
  have hn₁ : 1 ≤ n := by omega
  rw [Nat.cast_sub hn, Nat.cast_sub hn₂, Nat.cast_sub hn₁] at hh'
  push_cast at hh'
  linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem smallGap (p q b k : ℕ) (hb : b < p) (hp : p ≤ q) (hk : k < p)
    (h : k = 1 ∨ k = 2) (hkb : k ≤ b) : gap p q b k := by
  obtain ⟨x, rfl⟩ : ∃ x, b = k + x := ⟨b - k, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, p = k + x + 1 + y := ⟨p - (k + x + 1), by omega⟩
  obtain ⟨z, rfl⟩ : ∃ z, q = k + x + 1 + y + z := ⟨q - (k + x + 1 + y), by omega⟩
  have hr : k + x + 1 + y + (k + x + 1 + y + z) - (k + x) - 1 =
      k + x + 1 + y + y + z := by omega
  have hd : k + x + 1 + y - k = x + 1 + y := by omega
  rw [gap]
  apply (Int.cast_lt (R := ℚ)).mp
  simp only [count, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast, hr, hd]
  rcases h with rfl | rfl
  · norm_num [Nat.choose_zero_right, Nat.choose_one_right]
    simp (disch := omega) only [chooseTwoRat, chooseThreeRat, Nat.cast_add, Nat.cast_one]
    apply sub_pos.mp
    ring_nf
    positivity
  · norm_num [Nat.choose_zero_right, Nat.choose_one_right]
    simp (disch := omega) only [chooseTwoRat, chooseThreeRat, chooseFourRat,
      Nat.cast_add, Nat.cast_one]
    apply sub_pos.mp
    ring_nf
    positivity
end Open100.Natural012
