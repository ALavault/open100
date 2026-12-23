import Open100.Open012Ext
namespace Open100.ULC
theorem gap (A x y z u : ℤ) (ha : 0 < A) (hx : 0 < x) (hy : 1 ≤ y)
    (hz : 0 ≤ z) (hu : 0 < u) (hs : A - x*y ≤ 2*x) :
    (u*A-z)*(u*(x*y)+z) ≤ u^2*A*x*(y+1) := by
  have hgap : z * (u * (A - x * y) - z) ≤ u ^ 2 * A * x := by
    by_cases h : A ≤ x * y
    · have hprod := mul_nonpos_of_nonneg_of_nonpos hu.le (sub_nonpos.mpr h)
      exact (mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos_of_le (hprod.trans hz))).trans
        (mul_nonneg (mul_nonneg (sq_nonneg u) ha.le) hx.le)
    · have hAx : x ≤ A :=
        le_of_lt (by calc
          x = x * 1 := (mul_one x).symm
          _ ≤ x * y := mul_le_mul_of_nonneg_left hy hx.le
          _ < A := lt_of_not_ge h)
      have hscaled := mul_le_mul_of_nonneg_left hs hu.le
      calc
        z * (u * (A - x * y) - z) ≤ z * (u * (2 * x) - z) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hscaled z) hz
        _ ≤ u ^ 2 * x * x := by nlinarith only [sq_nonneg (u * x - z)]
        _ ≤ u ^ 2 * A * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAx (sq_nonneg u)) hx.le
  calc
    (u * A - z) * (u * (x * y) + z) =
        u ^ 2 * A * x * y + z * (u * (A - x * y) - z) := by ring
    _ ≤ u ^ 2 * A * x * y + u ^ 2 * A * x := add_le_add_right hgap _
    _ = u ^ 2 * A * x * (y + 1) := by ring
end Open100.ULC

namespace Open100.ULC
def pair (p q k : ℕ) : ℤ := (p.choose k : ℤ) * (q.choose k : ℤ)
theorem pair_next (p q k : ℕ) :
    pair p q (k+1) * ((k:ℤ)+1)^2 = pair p q k * ((p:ℤ)-k) * ((q:ℤ)-k) := by
  have step (n : ℕ) :
      (n.choose (k + 1) : ℤ) * ((k : ℤ) + 1) = (n.choose k : ℤ) * ((n : ℤ) - k) := by
    by_cases h : k ≤ n
    · have e := congrArg (fun m : ℕ ↦ (m : ℤ)) (Nat.choose_succ_right_eq n k)
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] using e
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 1),
          Nat.choose_eq_zero_of_lt (by omega : n < k)]
      simp
  unfold pair
  calc
    _ = ((p.choose (k + 1) : ℤ) * ((k : ℤ) + 1)) *
        ((q.choose (k + 1) : ℤ) * ((k : ℤ) + 1)) := by ring
    _ = _ := by rw [step p, step q]; ring
theorem pair_gt (p q h s k : ℕ) (hp : h < p) (hq : p ≤ q)
    (hs : h+s=p+q) (hk : 1 ≤ k) (hle : k ≤ p) :
    pair h s k < pair p q k := by
  have hpz : (h : ℤ) < p := by exact_mod_cast hp
  have hqz : (h : ℤ) < q := by exact_mod_cast (lt_of_lt_of_le hp hq)
  have hsz : (h : ℤ) + s = (p : ℤ) + q := by exact_mod_cast hs
  have diff_pos : 0 < ((p : ℤ) - h) * ((q : ℤ) - h) :=
    mul_pos (sub_pos.mpr hpz) (sub_pos.mpr hqz)
  have gap (j : ℕ) :
      ((h : ℤ) - j) * ((s : ℤ) - j) < ((p : ℤ) - j) * ((q : ℤ) - j) := by
    have identity :
        ((p : ℤ) - j) * ((q : ℤ) - j) - ((h : ℤ) - j) * ((s : ℤ) - j) =
          ((p : ℤ) - h) * ((q : ℤ) - h) := by
      have es : (s : ℤ) = (p : ℤ) + q - h := by linarith
      rw [es]
      ring
    linarith
  have pair_pos (j : ℕ) (hj : j ≤ p) : 0 < pair p q j := by
    unfold pair
    exact mul_pos (by exact_mod_cast Nat.choose_pos hj)
      (by exact_mod_cast Nat.choose_pos (hj.trans hq))
  have hz (j : ℕ) (hj : h < j) : pair h s j = 0 := by
    simp [pair, Nat.choose_eq_zero_of_lt hj]
  cases k with
  | zero => omega
  | succ n =>
    clear hk
    induction n with
    | zero =>
      simpa [pair, Nat.choose_one_right] using gap 0
    | succ n ih =>
      by_cases hh : h < n + 1 + 1
      · rw [hz _ hh]
        exact pair_pos _ hle
      · have hb : (n : ℤ) + 1 ≤ h := by exact_mod_cast (show n + 1 ≤ h by omega)
        have hc : (n : ℤ) + 1 ≤ s := by omega
        have hfactor : 0 ≤ ((h : ℤ) - (↑(n + 1 : ℕ) : ℤ)) *
            ((s : ℤ) - (↑(n + 1 : ℕ) : ℤ)) := by
          push_cast
          exact mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)
        have hn : n + 1 ≤ p := by omega
        have compare := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (ih hn).le hfactor)
          (mul_lt_mul_of_pos_left (gap (n + 1)) (pair_pos _ hn))
        have scaled :
            pair h s (n + 1 + 1) * ((↑(n + 1 : ℕ) : ℤ) + 1)^2 <
              pair p q (n + 1 + 1) * ((↑(n + 1 : ℕ) : ℤ) + 1)^2 := by
          rw [pair_next, pair_next, mul_assoc, mul_assoc]
          exact compare
        exact lt_of_mul_lt_mul_right scaled (sq_nonneg _)
end Open100.ULC

namespace Open100.ULC

/-- Eliminate the auxiliary variables in the adjacent-coefficient bound. -/
theorem transfer (A x y z u l r k : ℤ) (ha : 0 < A) (hx : 0 < x) (hy : 1 ≤ y)
    (hz : 0 ≤ z) (hu : 0 < u) (hs : A - x*y ≤ 2*x)
    (hl : l * (x+1)*(y+1)*A ≤ k^2*(u*A-z))
    (hr : r*(k+1)^2 = u*(x*y)+z) :
    l*r*(x+1)*(k+1)^2 ≤ k^2*u^2*x := by
  have hp : 0 < (y+1)*A := by positivity
  apply le_of_mul_le_mul_right _ hp
  have hn : 0 ≤ u*(x*y)+z := by positivity
  calc
    _ = l*(x+1)*(y+1)*A * (r*(k+1)^2) := by ring
    _ ≤ k^2*(u*A-z)*(u*(x*y)+z) := by rw [hr]; exact mul_le_mul_of_nonneg_right hl hn
    _ = k^2*((u*A-z)*(u*(x*y)+z)) := by ring
    _ ≤ k^2*(u^2*A*x*(y+1)) :=
      mul_le_mul_of_nonneg_left (gap A x y z u ha hx hy hz hu hs) (sq_nonneg _)
    _ = _ := by ring

/-- The same coefficient bound implies both normalizations. -/
theorem both (x u l r k : ℤ) (hx : 0 < x) (hu : 0 < u) (hk : 2 ≤ k)
    (h : l*r*(x+1)*(k+1)^2 ≤ k^2*u^2*x) :
    u^2*k*x > l*r*(k+1)*(x+1) ∧ u^2*(k-1)*x > l*r*k*(x+1) := by
  have ht : 0 < k := by omega
  have hp : 0 < u^2*x := by positivity
  constructor
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ k+1 by omega)
    calc
      _ = l*r*(x+1)*(k+1)^2 := by ring
      _ ≤ k^2*u^2*x := h
      _ < _ := by nlinarith only [mul_pos ht hp]
  · apply lt_of_mul_lt_mul_right _ (sq_nonneg (k+1))
    have hg : 0 < k^2-k-1 := by nlinarith
    calc
      _ = l*r*(x+1)*(k+1)^2*k := by ring
      _ ≤ k^2*u^2*x*k := mul_le_mul_of_nonneg_right h ht.le
      _ < _ := by nlinarith only [mul_pos hg hp]
end Open100.ULC

namespace Open100.ULC

def w (p q h s k : ℕ) := pair p q k - pair h s k

lemma prev (p q k : ℕ) (hk : 1 ≤ k) :
    pair p q (k-1) * ((p:ℤ)-k+1) * ((q:ℤ)-k+1) = pair p q k * (k:ℤ)^2 := by
  have H := pair_next p q (k-1)
  rw [Nat.sub_add_cancel hk, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel,
    sub_sub_eq_add_sub, sub_sub_eq_add_sub] at H
  convert H.symm using 1
  ring

set_option maxHeartbeats 1200000 in
theorem interior (p q h s k : ℕ) (hp : h < p) (hq : p ≤ q)
    (hs : h+s=p+q) (hk : 2 ≤ k) (hle : k < p) :
    w p q h s k ^ 2 * (k:ℤ) * ((p:ℤ)-k) >
      w p q h s (k-1) * w p q h s (k+1) * ((k:ℤ)+1) * ((p:ℤ)-k+1) ∧
    w p q h s k ^ 2 * ((k:ℤ)-1) * ((p:ℤ)-k) >
      w p q h s (k-1) * w p q h s (k+1) * (k:ℤ) * ((p:ℤ)-k+1) := by
  let x : ℤ := (p:ℤ)-k
  let y : ℤ := (q:ℤ)-k
  have hx : 0 < x := by unfold x; omega
  have hy : 1 ≤ y := by unfold y; omega
  have hu : 0 < w p q h s k :=
    sub_pos.mpr (pair_gt p q h s k hp hq hs (by omega) hle.le)
  apply both x _ _ _ _ hx hu (by omega)
  have pl := prev p q k (by omega)
  have pr := pair_next p q k
  by_cases hh : h < k
  · have h0 : pair h s k = 0 := by simp [pair, Nat.choose_eq_zero_of_lt hh]
    have h1 : pair h s (k+1) = 0 := by
      simp [pair, Nat.choose_eq_zero_of_lt (show h < k+1 by omega)]
    apply transfer (x*y) x y 0 _ _ _ _ (by positivity) hx hy le_rfl hu (by omega)
    · unfold w
      rw [h0, sub_zero, sub_zero]
      have hnon : 0 ≤ pair h s (k-1) := by unfold pair; positivity
      have hpos : 0 ≤ (x+1)*(y+1)*(x*y) := by positivity
      calc
        _ = (pair p q (k-1)-pair h s (k-1))*((x+1)*(y+1)*(x*y)) := by ring
        _ ≤ pair p q (k-1)*((x+1)*(y+1)*(x*y)) :=
          mul_le_mul_of_nonneg_right (sub_le_self _ hnon) hpos
        _ = _ := by unfold x y; linear_combination ((p:ℤ)-k)*((q:ℤ)-k)*pl
    · unfold w x y
      rw [h0,h1,sub_zero,sub_zero,add_zero,pr,mul_assoc]
  · let A : ℤ := ((h:ℤ)-k+1)*((s:ℤ)-k+1)
    let D : ℤ := ((p:ℤ)-h)*((q:ℤ)-h)
    have ha : 0 < A := mul_pos (by omega) (by omega)
    have hd : 0 < D := mul_pos (by omega) (by omega)
    have hz : 0 ≤ D*pair h s k := by unfold pair; positivity
    have es : (s:ℤ) = (p:ℤ)+q-h := by omega
    have da : (x+1)*(y+1)-A = D := by unfold x y A D; rw [es]; ring
    have db : x*y-((h:ℤ)-k)*((s:ℤ)-k) = D := by unfold x y D; rw [es]; ring
    have hbound : A-x*y ≤ 2*x := by
      have he : y-x+1 ≤ D := by
        have tmp : 1*((q:ℤ)-h) ≤ D := mul_le_mul_of_nonneg_right (by omega) (by omega)
        unfold x y
        omega
      nlinarith only [da, he]
    apply transfer A x y (D*pair h s k) _ _ _ _ ha hx hy hz hu hbound
    · apply le_of_eq
      have tl := prev h s k (by omega)
      change pair p q (k-1)*(x+1)*(y+1) = _ at pl
      rw [mul_assoc] at tl
      change pair h s (k-1)*A = _ at tl
      unfold w
      linear_combination A*pl - (x+1)*(y+1)*tl - (k:ℤ)^2*pair h s k*da
    · have tr := pair_next h s k
      unfold w
      rw [sub_mul, pr, tr]
      unfold x y at *
      linear_combination pair h s k*db
end Open100.ULC


/-! Strict ultra-log-concavity for the ordinary two-row descent polynomial at every
positive overlap. The actual polynomials are those of Open012 and Open012Ext. -/
namespace Open100.ULC
open Polynomial Open100.Open012 Open100.Open012Ext

lemma ordered (p q h s : ℕ) (hp : h < p) (hq : p ≤ q) (hs : h+s=p+q)
    (F G : Polynomial ℤ) (hf : ∀ k, F.coeff k = w p q h s k) (hg : F = X * G) :
    StrictULC F p ∧ StrictULC G (p-1) := by
  constructor
  · intro k hk he
    rw [hf,hf,hf]
    by_cases h1 : k = 1
    · subst k
      have hw : w p q h s 0 = 0 := by simp [w,pair]
      have hpos : 0 < w p q h s 1 := sub_pos.mpr (pair_gt p q h s 1 hp hq hs le_rfl (by omega))
      have ht : 0 < p-1 := by omega
      simp only [Nat.sub_self, hw, zero_mul, gt_iff_lt]
      positivity
    · rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : k ≤ p)]
      exact (interior p q h s k hp hq hs (by omega) (by omega)).1
  · intro j hj he
    have eq (i : ℕ) : G.coeff i = w p q h s (i+1) := by
      rw [← hf,hg,coeff_X_mul]
    rw [eq,eq,eq,Nat.sub_add_cancel hj]
    have H := (interior p q h s (j+1) hp hq hs (by omega) (by omega)).2
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at H
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : j ≤ p-1),
        Nat.cast_sub (by omega : 1 ≤ p)]
    rw [Nat.cast_one, show (p:ℤ)-1-j = (p:ℤ)-(j+1) by ring]
    exact H

/-- All positive overlaps, including the reduced polynomial for any exact quotient. -/
theorem strictULC_twoRow (a b c : ℕ) (hb : 1 ≤ b) (P : Polynomial ℤ)
    (hP : descentPoly (skew2Row a b c) = X * P) :
    StrictULC (descentPoly (skew2Row a b c)) (min (a+b) (b+c)) ∧
    StrictULC P (min (a+b) (b+c)-1) := by
  rcases le_total (a+b) (b+c) with h | h
  · rw [min_eq_left h]
    apply ordered (a+b) (b+c) (b-1) (a+b+c+1) (by omega) h (by omega) _ P _ hP
    intro k
    rw [coeff_descentPoly_skew2Row a b c k hb]
    simp [w, pair, mul_comm]
  · rw [min_eq_right h]
    apply ordered (b+c) (a+b) (b-1) (a+b+c+1) (by omega) h (by omega) _ P _ hP
    intro k
    rw [coeff_descentPoly_skew2Row a b c k hb]
    simp [w, pair]

/-- Strict ULC at both normalizations directly from the shape parameters. -/
theorem strictULC_all (a b c : ℕ) (hb : 1 ≤ b) :
    StrictULC (descentPoly (skew2Row a b c)) (min (a+b) (b+c)) ∧
    StrictULC (skew2RowQuot a b c) (min (a+b) (b+c)-1) :=
  strictULC_twoRow a b c hb _ (descentPoly_skew2Row_eq_X_mul_quot a b c hb)

#print axioms strictULC_all
#print axioms strictULC_twoRow
end Open100.ULC

namespace Open100.ULC
open Polynomial Open100.Open012 Open100.Open012Ext

/-- Both degrees in the two-row strict ULC theorem are exact. -/
theorem degrees (a b c : ℕ) (hb : 1 ≤ b) :
    (descentPoly (skew2Row a b c)).natDegree = min (a+b) (b+c) ∧
    (skew2RowQuot a b c).natDegree = min (a+b) (b+c)-1 := by
  let d := min (a+b) (b+c)
  have hd : (descentPoly (skew2Row a b c)).natDegree = d := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_descentPoly_skew2Row a b c k hb]
      unfold d at hk
      rw [Nat.choose_eq_zero_of_lt (by omega : b-1 < k)]
      rcases lt_or_ge (a+b) k with h | h
      · simp [Nat.choose_eq_zero_of_lt h]
      · simp [Nat.choose_eq_zero_of_lt (by omega : b+c < k)]
    · rw [coeff_descentPoly_skew2Row a b c d hb,
        Nat.choose_eq_zero_of_lt (by unfold d; omega : b-1 < d), zero_mul,
        Nat.cast_zero,sub_zero]
      exact_mod_cast (Nat.mul_pos (Nat.choose_pos (min_le_right (a+b) (b+c)))
        (Nat.choose_pos (min_le_left (a+b) (b+c)))).ne'
  refine ⟨hd, ?_⟩
  rw [descentPoly_skew2Row_eq_X_mul_quot a b c hb] at hd
  have hn : skew2RowQuot a b c ≠ 0 := by
    intro h
    rw [h,mul_zero,natDegree_zero] at hd
    unfold d at hd
    omega
  rw [natDegree_X_mul hn] at hd
  unfold d at hd
  omega

/-- Strict ultra-log-concavity with the intrinsic degrees, for every positive overlap. -/
theorem strictULC_intrinsic (a b c : ℕ) (hb : 1 ≤ b) :
    StrictULC (descentPoly (skew2Row a b c)) (descentPoly (skew2Row a b c)).natDegree ∧
    StrictULC (skew2RowQuot a b c) (skew2RowQuot a b c).natDegree := by
  rw [(degrees a b c hb).1, (degrees a b c hb).2]
  exact strictULC_all a b c hb

#print axioms strictULC_intrinsic
end Open100.ULC

