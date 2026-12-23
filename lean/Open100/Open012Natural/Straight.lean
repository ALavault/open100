import Open100.Open012Natural.Interfaces
namespace Open100.Natural012
private theorem chooseCross (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    (n.choose (k-1) : ℤ) * n.choose (k+1) * ((k : ℤ)+1) * ((n : ℤ)-k+1) =
      (n.choose k : ℤ)^2 * k * ((n : ℤ)-k) := by
  have ha := congrArg (fun x : ℕ ↦ (x : ℤ)) (Nat.choose_succ_right_eq n (k-1))
  have hb := congrArg (fun x : ℕ ↦ (x : ℤ)) (Nat.choose_succ_right_eq n k)
  rw [show k-1+1 = k by omega, show n-(k-1) = n-k+1 by omega] at ha
  push_cast [Nat.cast_sub hn] at ha hb
  calc
    _ = ((n.choose (k-1) : ℤ) * ((n : ℤ)-k+1)) *
        ((n.choose (k+1) : ℤ) * ((k : ℤ)+1)) := by ring
    _ = _ := by rw [← ha, hb]; ring

private theorem chooseStrict (n k : ℕ) (hk : 1 ≤ k) (hn : k < n) :
    (n.choose (k-1) : ℤ) * n.choose (k+1) < (n.choose k : ℤ)^2 := by
  have hcross := chooseCross n k hk hn.le
  have hpos : 0 < (n.choose k : ℤ) := by exact_mod_cast Nat.choose_pos hn.le
  have hnk : 0 < (n : ℤ) - k := by omega
  by_contra! h
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (show 0 ≤ (k : ℤ)+1 by omega))
    (show 0 ≤ (n : ℤ)-k+1 by omega)
  rw [hcross] at hh
  have hdiff : 0 < ((k : ℤ)+1)*((n : ℤ)-k+1) - k*((n : ℤ)-k) := by ring_nf; omega
  nlinarith only [hh, mul_pos (pow_pos hpos 2) hdiff]

private theorem countScaled (p q j : ℕ) :
    count p q p j * (q : ℤ) * ((j : ℤ)+1) =
      (p.choose j : ℤ) * q.choose j * ((q : ℤ) + j*((q : ℤ)-p-1)) := by
  by_cases hj : j = 0
  · subst j
    simp [count]
  have hq := congrArg (fun x : ℕ ↦ (x : ℤ)) (Nat.add_one_mul_choose_eq (q-1) (j-1))
  have hp := congrArg (fun x : ℕ ↦ (x : ℤ)) (Nat.add_one_mul_choose_eq p j)
  by_cases h : q = 0
  · subst q
    simp [Nat.choose_eq_zero_of_lt (show 0 < j by omega)]
  rw [show q-1+1 = q by omega, show j-1+1 = j by omega] at hq
  push_cast at hq hp
  simp only [count, ite_eq_right hj, show p+q-p-1 = q-1 by omega]
  calc
    _ = (p.choose j : ℤ) * q.choose j * q * ((j : ℤ)+1) -
        ((q : ℤ) * (q-1).choose (j-1)) * ((p+1).choose (j+1) * ((j : ℤ)+1)) := by
          ring
    _ = _ := by rw [hq, ← hp]; ring

private theorem countChoose (p q j : ℕ) :
    count p q p j * ((q : ℤ)*((q : ℤ)+1)) =
      (p.choose j : ℤ) * (q+1).choose (j+1) * ((q : ℤ) + j*((q : ℤ)-p-1)) := by
  have ha := countScaled p q j
  have hb := congrArg (fun x : ℕ ↦ (x : ℤ)) (Nat.add_one_mul_choose_eq q j)
  push_cast at hb
  have hj : 0 < (j : ℤ)+1 := by omega
  apply (mul_left_inj' (ne_of_gt hj)).mp
  calc
    _ = (count p q p j * q * ((j : ℤ)+1)) * ((q : ℤ)+1) := by ring
    _ = _ := by rw [ha]; linear_combination
                  (p.choose j : ℤ) * ((q : ℤ)+j*((q : ℤ)-p-1)) * hb

private theorem countSquare (p j : ℕ) (hj : j < p) :
    count p p p j * ((p : ℤ)+1) = ((p-1).choose j : ℤ) * (p+1).choose (j+1) := by
  have ha := countChoose p p j
  have hb := congrArg (fun x : ℕ ↦ (x : ℤ)) (Nat.choose_mul_succ_eq (p-1) j)
  rw [show p-1+1 = p by omega] at hb
  push_cast [Nat.cast_sub hj.le] at hb
  apply (mul_left_inj' (show (p : ℤ) ≠ 0 by omega)).mp
  calc
    _ = count p p p j * ((p : ℤ)*((p : ℤ)+1)) := by ring
    _ = _ := by rw [ha]; linear_combination - ((p+1).choose (j+1) : ℤ) * hb

private theorem gapOfScaled (d k : ℕ) (hk : 1 ≤ k) (hd : k < d)
    (a b c s u v w : ℤ) (hs : 0 < s) (hv : u*w < v^2)
    (ha : a*s = (d.choose (k-1) : ℤ)*u)
    (hb : b*s = (d.choose k : ℤ)*v)
    (hc : c*s = (d.choose (k+1) : ℤ)*w) :
    a*c*((k : ℤ)+1)*((d : ℤ)-k+1) < b^2*k*((d : ℤ)-k) := by
  have hpos : 0 < (d.choose k : ℤ)^2 * k * ((d : ℤ)-k) := by
    have hchoose : 0 < (d.choose k : ℤ) := by exact_mod_cast Nat.choose_pos hd.le
    exact mul_pos (mul_pos (pow_pos hchoose 2) (by omega)) (by omega)
  apply (Int.mul_lt_mul_right (pow_pos hs 2)).mp
  calc
    _ = (a*s)*(c*s)*((k : ℤ)+1)*((d : ℤ)-k+1) := by ring
    _ = ((d.choose (k-1) : ℤ)*d.choose (k+1)*((k : ℤ)+1)*((d : ℤ)-k+1))*(u*w) := by
          rw [ha, hc]
          ring
    _ = ((d.choose k : ℤ)^2*k*((d : ℤ)-k))*(u*w) := by rw [chooseCross d k hk hd.le]
    _ < ((d.choose k : ℤ)^2*k*((d : ℤ)-k))*v^2 := mul_lt_mul_of_pos_left hv hpos
    _ = _ := by rw [show b^2*k*((d : ℤ)-k)*s^2 = (b*s)^2*k*((d : ℤ)-k) by ring, hb]; ring

theorem straightGap (p q k : ℕ) (hp : p ≤ q) (hk : 1 ≤ k)
    (hd : k < if p = q then p-1 else p) :
    let d := if p = q then p-1 else p
    count p q p k ^ 2 * (k : ℤ) * ((d-k : ℕ) : ℤ) >
      count p q p (k-1) * count p q p (k+1) * ((k+1 : ℕ) : ℤ) * ((d-k+1 : ℕ) : ℤ) := by
  by_cases he : p = q
  · subst q
    simp only [ite_true, eq_self] at hd ⊢
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hd.le]
    have hstrict := chooseStrict (p+1) (k+1) (by omega) (by omega)
    rw [show k+1-1 = k by omega] at hstrict
    apply gapOfScaled (p-1) k hk hd _ _ _ ((p : ℤ)+1)
      ((p+1).choose k : ℤ) ((p+1).choose (k+1) : ℤ) ((p+1).choose (k+1+1) : ℤ)
      (by omega) hstrict
    · simpa only [show k-1+1 = k by omega] using countSquare p (k-1) (by omega)
    · exact countSquare p k (by omega)
    · exact countSquare p (k+1) (by omega)
  · simp only [ite_eq_right he] at hd ⊢
    push_cast [Nat.cast_sub hd.le]
    let L (j : ℕ) : ℤ := (q : ℤ) + j*((q : ℤ)-p-1)
    have hL (j : ℕ) : 0 < L j := by
      exact add_pos_of_pos_of_nonneg (by omega) (mul_nonneg (by omega) (by omega))
    have hLgap : L (k-1)*L (k+1) ≤ L k ^ 2 := by
      dsimp [L]
      push_cast [Nat.cast_sub hk]
      nlinarith only [sq_nonneg ((q : ℤ)-p-1)]
    have hstrict := chooseStrict (q+1) (k+1) (by omega) (by omega)
    rw [show k+1-1 = k by omega] at hstrict
    have hmul :
        ((q+1).choose k : ℤ)*L (k-1)*((q+1).choose (k+1+1) : ℤ)*L (k+1) <
          (((q+1).choose (k+1) : ℤ)*L k)^2 := by
      calc
        _ = (((q+1).choose k : ℤ)* (q+1).choose (k+1+1))*(L (k-1)*L (k+1)) := by ring
        _ < ((q+1).choose (k+1) : ℤ)^2*(L (k-1)*L (k+1)) :=
          mul_lt_mul_of_pos_right hstrict (mul_pos (hL _) (hL _))
        _ ≤ ((q+1).choose (k+1) : ℤ)^2*L k^2 :=
          mul_le_mul_of_nonneg_left hLgap (sq_nonneg _)
        _ = _ := by ring
    apply gapOfScaled p k hk hd _ _ _ ((q : ℤ)*((q : ℤ)+1))
      (((q+1).choose k : ℤ)*L (k-1)) (((q+1).choose (k+1) : ℤ)*L k)
      (((q+1).choose (k+1+1) : ℤ)*L (k+1)) (mul_pos (by omega) (by omega))
      (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul)
    · simpa only [L, mul_assoc, show k-1+1 = k by omega] using countChoose p q (k-1)
    · simpa only [L, mul_assoc] using countChoose p q k
    · simpa only [L, mul_assoc] using countChoose p q (k+1)
end Open100.Natural012
