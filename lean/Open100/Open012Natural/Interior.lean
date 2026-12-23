import Open100.Open012Natural.Ratio
namespace Open100.Natural012
open Open100.ULC
private lemma slopes (x y j d e l r s : ℚ) (hx : 0 < x) (hy : 0 < y)
    (hj : 3 ≤ j) (hd : 1 ≤ d) (he : 1 ≤ e) (hxy : y=x+e-d)
    (hl : l * (x-d+1)*(y+d+1) = r*(x+1)*(y+1))
    (hr : s*x*y = r*(x-d)*(y+d)) (ha : d ≤ x) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1+j*r-(j+1)*s)*((j-1)*y) ≤ (1+(j-1)*l-j*r)*((j+1)*(y+2)) := by
  let A := (x-d+1)*(y+d+1)
  have hA : 0 < A := mul_pos (by linarith) (by linarith)
  have hm : A ≤ x*(y+2) := by
    unfold A
    rw [hxy]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ e+1 by linarith)]
  have eq : (l-r)*A = r*d*e := by
    unfold A
    linear_combination hl + r*d*hxy
  have eq' : (r-s)*(x*y) = r*d*e := by
    linear_combination -hr + r*d*hxy
  have lr : 0 ≤ l-r := by
    apply nonneg_of_mul_nonneg_left _ hA
    rw [eq]
    exact mul_nonneg (mul_nonneg hr0 (by linarith)) (by linarith)
  have aux : (r-s)*y ≤ (l-r)*(y+2) := by
    apply le_of_mul_le_mul_left _ hx
    linarith only [eq,eq',mul_le_mul_of_nonneg_left hm lr]
  have pos : 0 ≤ (j-1)*(j+1) := mul_nonneg (by linarith) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left aux pos,
    mul_nonneg (show 0 ≤ 1-r by linarith) (show 0 ≤ 2*y+2*j+2 by linarith)]

theorem vgap (p q b k : ℕ) (hb : b < p) (hp : p ≤ q) (hk : k < p)
    (h3 : 3 ≤ k) (hkb : k ≤ b) :
    V p q b (k-1)*V p q b (k+1)*(((k:ℚ)+1)*(q-k)) <
      V p q b k ^ 2 * (((k:ℚ)+2)*((q:ℚ)-k+1)) := by
  have hk1 : 1 ≤ k := by omega
  have hj : (3:ℚ) ≤ k := by exact_mod_cast h3
  have hx : 0 < (p:ℚ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have hy : 1 ≤ (q:ℚ)-k := by
    rw [le_sub_iff_add_le]; exact_mod_cast (show 1+k ≤ q by omega)
  have hd : 1 ≤ (p:ℚ)-b := by
    rw [le_sub_iff_add_le]; exact_mod_cast (show 1+b ≤ p by omega)
  have he : 1 ≤ (q:ℚ)-b := by
    rw [le_sub_iff_add_le]; exact_mod_cast (show 1+b ≤ q by omega)
  apply quad _ _ _ _ _ (vpos _ _ _ _ hb hp (by omega)) (vpos _ _ _ _ hb hp hk.le) hj hy
  have e1 := stepR p q b (k-1) hb hp (by omega)
  rw [Nat.sub_add_cancel hk1, Nat.cast_sub hk1, Nat.cast_one] at e1
  have e2 := stepR p q b k hb hp hk
  obtain ⟨hl,hu⟩ := bounds p q b k hb hp hk.le
  have hs := slopes _ _ _ _ _ (R p q b (k-1)) (R p q b k) (R p q b (k+1))
    hx (lt_of_lt_of_le zero_lt_one hy) hj hd he (by ring)
    (by linear_combination -e1) (by linear_combination e2)
    (by linarith [(show (k:ℚ) ≤ b by exact_mod_cast hkb)]) hl hu
  unfold V
  rw [Nat.cast_sub hk1, Nat.cast_one, Nat.cast_add, Nat.cast_one]
  linarith only [hs]

lemma outside (p q b k : ℕ) (hb : b < p) (hp : p ≤ q) (hk : k < p)
    (hkb : b < k) :
    V p q b (k-1)*V p q b (k+1)*(((k:ℚ)+1)*(q-k)) <
      V p q b k ^ 2 * (((k:ℚ)+2)*((q:ℚ)-k+1)) := by
  have he (j : ℕ) (hj : b < j) : V p q b j = (j:ℚ)+1 := by
    simp [V,R,pair,Nat.choose_eq_zero_of_lt hj]
  have hy : 0 < (q:ℚ)-k := sub_pos.mpr (by exact_mod_cast (show k < q by omega))
  have hl : V p q b (k-1) ≤ (k:ℚ) := by
    unfold V
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℚ) (k-1))
      (bounds p q b (k-1) hb hp (by omega)).1
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at hn ⊢
    linarith
  rw [he k hkb, he (k+1) (by omega), Nat.cast_add, Nat.cast_one]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (by positivity)) (by positivity)) ?_
  have h : 0 < ((k:ℚ)+1)*(k+2)*((↑q-k)+(k+1)) := by positivity
  linarith only [h]

private lemma move (x y j P l v r a c d : ℚ) (hx : 0 < x) (hy : 0 < y)
    (hj : 0 < j) (hp : 0 < P)
    (h : l*r*((j+1)*y) < v^2*((j+2)*(y+1)))
    (ha : a*(x+1)*(y+1) = P*j*l)
    (hc : c*(j+1) = P*v)
    (hd : d*(j+2)*(j+1)^2 = P*x*y*r) :
    a*d*(j+1)*(x+1) < c^2*j*x := by
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (y+1)*(j+2)*(j+1)^2 by positivity)
  calc
    _ = (a*(x+1)*(y+1))*(d*(j+2)*(j+1)^2)*(j+1) := by ring
    _ = (P^2*j*x)*(l*r*((j+1)*y)) := by rw [ha,hd]; ring
    _ < (P^2*j*x)*(v^2*((j+2)*(y+1))) := mul_lt_mul_of_pos_left h (by positivity)
    _ = (P*v)^2*j*x*(y+1)*(j+2) := by ring
    _ = _ := by rw [← hc]; ring

set_option maxHeartbeats 800000 in
theorem liftGap (p q b k : ℕ) (hb : b < p) (hp : p ≤ q) (hk : k < p)
    (hk1 : 1 ≤ k)
    (h : V p q b (k-1)*V p q b (k+1)*(((k:ℚ)+1)*(q-k)) <
      V p q b k ^ 2 * (((k:ℚ)+2)*((q:ℚ)-k+1))) : gap p q b k := by
  have hx : 0 < (p:ℚ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have hy : 0 < (q:ℚ)-k := sub_pos.mpr (by exact_mod_cast (show k < q by omega))
  have hj : 0 < (k:ℚ) := by exact_mod_cast hk1
  have e := congrArg (fun z : ℤ ↦ (z:ℚ)) (prev p q k hk1)
  have f := congrArg (fun z : ℤ ↦ (z:ℚ)) (pair_next p q k)
  push_cast at e f
  have hl := factor p q b (k-1) hb hp (by omega)
  rw [Nat.cast_sub hk1, Nat.cast_one, sub_add_cancel] at hl
  have hr := factor p q b (k+1) hb hp hk
  rw [Nat.cast_add, Nat.cast_one] at hr
  unfold gap
  apply (Int.cast_lt (R := ℚ)).mp
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  push_cast [Nat.cast_sub hk.le]
  refine move _ _ _ _ _ _ _ _ _ _ hx hy hj (pp p q k hp hk.le) h ?_ (factor p q b k hb hp hk.le) ?_
  · apply mul_right_cancel₀ hj.ne'
    linear_combination ((↑p-↑k+1)*(↑q-↑k+1))*hl + V p q b (k-1)*e
  · linear_combination (↑k+1)^2 * hr + V p q b (k+1)*f
end Open100.Natural012
