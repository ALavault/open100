import Open100.Open012Natural.Rec
import Open100.Open012Natural.Words

namespace Open100.Natural012
open Open100.Open012

private lemma pascal (u v : ℕ) :
    (((u+1).choose (v+1) : ℕ) : ℤ) = u.choose v + (u.choose (v+1) : ℤ) := by
  rw [Nat.choose_succ_succ', Nat.cast_add]

private lemma cstep (p q a k : ℕ) (h : a < q) :
    count (p+1) (q+1) (q-a) (k+1) =
    count p (q+1) (q-(a+1)) (k+1) + count (p+1) q (q-a) (k+1) +
    count p q (q-(a+1)) k - count p q (q-(a+1)) (k+1) := by
  obtain ⟨d,hd⟩ : ∃ d, q-a = d+1 := ⟨q-a-1, by omega⟩
  let L := p+a
  have e : (((L+1).choose k : ℕ) : ℤ) = (L.choose k : ℤ) +
      (if k = 0 then 0 else (L.choose (k-1) : ℤ)) := by
    cases k with
    | zero => simp
    | succ k => simp [pascal, add_comm]
  unfold count
  rw [show p+1+(q+1)-(q-a)-1 = L+1 by omega,
    show p+(q+1)-(q-(a+1))-1 = L+1 by omega,
    show p+1+q-(q-a)-1 = L by omega, show p+q-(q-(a+1))-1 = L by omega,
    show q-(a+1) = d by omega, hd]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, e,
    pascal p k, pascal q k, pascal (d+1) (k+1)]
  split <;> ring

private lemma cstart (p q k : ℕ) :
    count (p+1) (q+1) (q+1) (k+1) = count p (q+1) q (k+1) := by
  unfold count
  rw [show p+1+(q+1)-(q+1)-1 = p by omega, show p+(q+1)-q-1 = p by omega]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pascal p k, pascal (q+1) (k+1)]
  ring

theorem words_formula (p q a k : ℕ) (h : q ≤ p+a) :
    F p q a k = count p q (q-a) k := by
  by_cases ha : q ≤ a
  · rw [trivialBal p q a k ha, Nat.sub_eq_zero_of_le ha]
    cases k with
    | zero => simp [count]
    | succ k => simp [count, Nat.choose_eq_zero_of_lt (show 1 < k+1+1 by omega)]
  cases k with
  | zero => simp [Fzero p q a h, count]
  | succ k =>
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    cases a with
    | zero =>
      rw [zeroBal, words_formula p (q+1) 1 (k+1) (by omega)]
      simpa using (cstart p q k).symm
    | succ a =>
      rw [recF, words_formula p (q+1) (a+2) (k+1) (by omega),
        words_formula (p+1) q a (k+1) (by omega), words_formula p q (a+1) k (by omega),
        words_formula p q (a+1) (k+1) (by omega)]
      simpa using (cstep p q a k (by omega)).symm
termination_by p+q
decreasing_by all_goals omega

theorem formula : Formula := by
  intro a b c k
  rw [coeffF, words_formula _ _ _ _ (by omega), show a+b-a=b by omega]
  simp only [count, add_comm (b+c) (a+b), mul_comm]
#print axioms formula
end Open100.Natural012
