import Open100.Open012Natural.Interfaces
import Open100.Open012ULC
namespace Open100.Natural012
open Open100.ULC
def R (p q b k : ℕ) : ℚ :=
  ((b:ℚ)+1) * pair b (p+q-b) k / ((↑(p+q-b : ℕ) : ℚ) * pair p q k)

def V (p q b k : ℕ) : ℚ := (k:ℚ)+1-k * R p q b k

lemma pp (p q k : ℕ) (hp : p ≤ q) (hk : k ≤ p) : 0 < (pair p q k : ℚ) := by
  unfold pair
  exact_mod_cast mul_pos (Nat.choose_pos hk) (Nat.choose_pos (hk.trans hp))

lemma bounds (p q b k : ℕ) (hb : b < p) (hp : p ≤ q) (hk : k ≤ p) :
    0 ≤ R p q b k ∧ R p q b k < 1 := by
  have ha := pp p q k hp hk
  have hl : (b:ℚ)+1 < ↑(p+q-b : ℕ) := by exact_mod_cast (show b+1 < p+q-b by omega)
  have he : (pair b (p+q-b) k : ℚ) ≤ pair p q k := by
    by_cases h : k = 0
    · simp [pair,h]
    · exact_mod_cast (pair_gt p q b (p+q-b) k hb hp (by omega) (by omega) hk).le
  unfold R
  constructor
  · unfold pair; push_cast; positivity
  · have hl0 : 0 < (↑(p+q-b : ℕ) : ℚ) := lt_trans (by positivity) hl
    rw [div_lt_one (by positivity)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by positivity))
      (mul_lt_mul_of_pos_right hl ha)

lemma vpos (p q b k : ℕ) (hb : b < p) (hp : p ≤ q) (hk : k ≤ p) :
    0 < V p q b k := by
  unfold V
  nlinarith [(bounds p q b k hb hp hk).2]

lemma factor (p q b k : ℕ) (hb : b < p) (hp : p ≤ q) (hk : k ≤ p) :
    (count p q b k : ℚ) * ((k:ℚ)+1) = pair p q k * V p q b k := by
  cases k with
  | zero => simp [count, pair, V]
  | succ k =>
    obtain ⟨l,hl⟩ : ∃ l, p+q-b = l+1 := ⟨p+q-b-1, by omega⟩
    have ha := (pp p q (k+1) hp hk).ne'
    have h1 := congrArg (fun t : ℕ ↦ (t : ℚ)) (Nat.add_one_mul_choose_eq l k)
    have h2 := congrArg (fun t : ℕ ↦ (t : ℚ)) (Nat.add_one_mul_choose_eq b (k+1))
    have h3 : (↑(l+1:ℕ) : ℚ) ≠ 0 := by positivity
    unfold V R
    rw [hl, mul_sub, mul_left_comm (pair p q _ : ℚ) (↑(k+1 : ℕ) : ℚ),
      ← mul_div_assoc, mul_comm (↑(l+1:ℕ) : ℚ), mul_div_mul_left _ _ ha]
    simp only [count, Nat.succ_ne_zero, ↓reduceIte, hl, Nat.add_sub_cancel, pair]
    push_cast at h1 h2 ⊢
    field_simp
    linear_combination -(↑((b+1).choose (k+1+1)) : ℚ) * (↑k+2) * h1 +
      (↑((l+1).choose (k+1)) : ℚ) * (↑k+1) * h2

lemma stepR (p q b k : ℕ) (hb : b < p) (hp : p ≤ q) (hk : k < p) :
    R p q b (k+1) * ((p:ℚ)-k)*((q:ℚ)-k) =
    R p q b k * ((b:ℚ)-k)*((p:ℚ)+q-b-k) := by
  let L := p+q-b
  have hl : (L:ℚ) = (p:ℚ)+q-b := by simp [L, Nat.cast_sub (show b ≤ p+q by omega)]
  have hn := (pp p q k hp hk.le).ne'
  have hn' := (pp p q (k+1) hp hk).ne'
  have hp0 : 0 < (L:ℚ) := by exact_mod_cast (show 0 < L by unfold L; omega)
  have st (u v : ℕ) := congrArg (fun z : ℤ ↦ (z : ℚ)) (pair_next u v k)
  have e := st p q
  have f := st b L
  push_cast at e f
  rw [← hl]
  change ((b:ℚ)+1)*pair b L (k+1) / ((L:ℚ)*pair p q (k+1)) * _ * _ =
    ((b:ℚ)+1)*pair b L k / ((L:ℚ)*pair p q k) * _ * _
  field_simp
  linear_combination -(↑(pair b L (k+1)) : ℚ) * e + (↑(pair p q (k+1)) : ℚ) * f

lemma quad (u v w j y : ℚ) (hu : 0 < u) (hv : 0 < v) (hj : 3 ≤ j) (hy : 1 ≤ y)
    (hs : (w-v)*((j-1)*y) ≤ (v-u)*((j+1)*(y+2))) :
    u*w*((j+1)*y) < v^2*((j+2)*(y+1)) := by
  let a := (j-1)*y
  let b := (j+1)*(y+2)
  have ha : 0 < a := mul_pos (by linarith) (by linarith)
  have hb : 0 < b := mul_pos (by linarith) (by linarith)
  have hh : 4*a*b*(u*w) ≤ v^2*(a+b)^2 := by
    change (w-v)*a ≤ (v-u)*b at hs
    have e := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*b*u by positivity)
    linarith only [e, sq_nonneg (2*b*u-v*(a+b))]
  have h : (a+b)^2*((j+1)*y) < 4*a*b*((j+2)*(y+1)) := by
    obtain ⟨x,hx,rfl⟩ := le_iff_exists_nonneg_add.mp hj
    obtain ⟨z,hz,rfl⟩ := le_iff_exists_nonneg_add.mp hy
    unfold a b
    apply sub_pos.mp
    ring_nf
    positivity
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*a*b by positivity)
  have hy' : 0 < (j+1)*y := mul_pos (by linarith) (by linarith)
  linarith only [mul_le_mul_of_nonneg_right hh hy'.le, mul_lt_mul_of_pos_left h (sq_pos_of_pos hv)]
end Open100.Natural012
