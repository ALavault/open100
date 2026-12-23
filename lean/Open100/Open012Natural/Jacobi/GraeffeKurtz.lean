import Open100.Open012Natural.Jacobi.FiniteGrid

/-!
# Jacobi.GraeffeKurtz — Kernel-fast Graeffe–Kurtz real-rootedness certificate

Pure structural-recursion implementation of the Graeffe root-squaring iteration
paired with Kurtz's sufficient condition for real-rootedness (`4 c_{k-1} c_{k+1} < c_k^2`),
plus an elementary proof of soundness linking directly to `Open100.Natural012.realCount`.
-/

namespace Open100.Natural012
open Polynomial Open100.Open012

/-! ## Pure Structural-Recursion Computations -/

/-- Incremental binomial loop computing coefficients of `N (skew2Row a (p - a) c)`. -/
def natCoeffsAux (p q p1 q1 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℤ → List ℤ
  | 0, _, _, _, _, _, acc => acc.reverse
  | rem + 1, k, c1, c2, d1, d2, acc =>
    let v : ℤ := (c1 : ℤ) * (c2 : ℤ) - (d1 : ℤ) * (d2 : ℤ)
    let c1n := c1 * (p - k) / (k + 1)
    let c2n := c2 * (q - k) / (k + 1)
    let d1n := if k == 0 then p1 * (p1 - 1) / 2 else d1 * (p1 - (k + 1)) / (k + 2)
    let d2n := if k == 0 then 1 else d2 * (q1 - (k - 1)) / k
    natCoeffsAux p q p1 q1 rem (k + 1) c1n c2n d1n d2n (v :: acc)

/-- Coefficient list of `N (skew2Row a (p - a) c)` in ascending degree order. -/
def natCoeffs (a c p : ℕ) : List ℤ :=
  natCoeffsAux p (p + c - a) (p - a + 1) (p + c - 1) (p + 1) 0 1 1 0 0 []

/-- Split a coefficient list into even- and odd-indexed sublists. -/
def splitEO : List ℤ → List ℤ × List ℤ
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: r =>
    let (e, o) := splitEO r
    (x :: e, y :: o)

/-- Negate odd-indexed coefficients: maps `P(x)` to `P(-x)`. -/
def altSign : List ℤ → List ℤ
  | [] => []
  | [x] => [x]
  | x :: y :: r => x :: (-y) :: altSign r

/-- Pointwise sum of two coefficient lists. -/
def addList : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addList xs ys

/-- Exact square of a coefficient list with zero trailing padding
(length `2 * xs.length - 1` for nonempty `xs`). -/
def squareList : List ℤ → List ℤ
  | [] => []
  | [x] => [x * x]
  | x :: xs =>
    let twoX := x + x
    (x * x) :: addList (xs.map (twoX * ·)) (0 :: squareList xs)

/-- One Graeffe root-squaring step: `G(-x^2) = P(x) * P(-x)`. -/
def graeffeList (cs : List ℤ) : List ℤ :=
  let (e, o) := splitEO cs
  let ae := altSign e
  let ao := altSign o
  addList (squareList ae) (0 :: squareList ao)

/-- Every entry of `cs` is strictly positive. -/
def allPos : List ℤ → Bool
  | [] => true
  | x :: xs => decide (0 < x) && allPos xs

/-- Kurtz's consecutive-triple condition `4 * c_{k-1} * c_{k+1} < c_k^2`. -/
def kurtzTriples : List ℤ → Bool
  | a :: b :: c :: r => decide (4 * a * c < b * b) && kurtzTriples (b :: c :: r)
  | _ => true

/-- Full Kurtz predicate on a coefficient list. -/
def isKurtzList (cs : List ℤ) : Bool :=
  allPos cs && kurtzTriples cs

/-- Iterate up to `k` Graeffe steps, requiring positivity at every step and
terminating as soon as Kurtz's condition holds. -/
def gkLoop : ℕ → List ℤ → Bool
  | 0, cs => isKurtzList cs
  | j + 1, cs => allPos cs && (kurtzTriples cs || gkLoop j (graeffeList cs))

/-- Graeffe–Kurtz check for a single `p` with at most `k` squaring steps. -/
def gkCheck (a c p k : ℕ) : Bool :=
  gkLoop k (natCoeffs a c p)

def gkRangeAux (a c k : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, p => gkCheck a c p k && gkRangeAux a c k rem (p + 1)

/-- Graeffe–Kurtz check for all `p` with `lo ≤ p ≤ hi`. -/
def gkRange (a c lo hi k : ℕ) : Bool :=
  gkRangeAux a c k (hi + 1 - lo) lo

/-! ## Length & Predicate Lemmas -/

private lemma length_splitEO (cs : List ℤ) :
    (splitEO cs).1.length = (cs.length + 1) / 2 ∧ (splitEO cs).2.length = cs.length / 2 := by
  induction cs using splitEO.induct with
  | case1 => simp [splitEO]
  | case2 x => simp [splitEO]
  | case3 x y r ih =>
    simp only [splitEO, List.length_cons]
    omega

private lemma length_altSign (cs : List ℤ) : (altSign cs).length = cs.length := by
  induction cs using altSign.induct with
  | case1 => simp [altSign]
  | case2 x => simp [altSign]
  | case3 x y r ih => simp [altSign, ih]

private lemma length_addList (xs ys : List ℤ) :
    (addList xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [addList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addList]
    | cons y ys => simp [addList, ih, Nat.succ_max_succ]

private lemma length_squareList (xs : List ℤ) :
    (squareList xs).length = 2 * xs.length - 1 := by
  induction xs with
  | nil => simp [squareList]
  | cons x xs ih =>
    cases xs with
    | nil => simp [squareList]
    | cons y ys =>
      simp only [squareList, List.length_cons, length_addList, List.length_map, ih]
      omega

private lemma length_graeffeList (cs : List ℤ) (h : cs ≠ []) :
    (graeffeList cs).length = cs.length := by
  unfold graeffeList
  have ⟨he, ho⟩ := length_splitEO cs
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil h
  simp only [length_addList, length_squareList, List.length_cons, length_altSign, he, ho]
  omega

private lemma allPos_iff (cs : List ℤ) : allPos cs = true ↔ ∀ x ∈ cs, 0 < x := by
  induction cs with
  | nil => simp [allPos]
  | cons x xs ih => simp [allPos, ih]

private lemma getD_of_lt (cs : List ℤ) (k : ℕ) (hk : k < cs.length) :
    cs.getD k 0 = cs[k] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

private lemma getD_of_ge (cs : List ℤ) (k : ℕ) (hk : cs.length ≤ k) :
    cs.getD k 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]

private lemma allPos_getD (cs : List ℤ) (h : allPos cs = true) (k : ℕ) (hk : k < cs.length) :
    0 < cs.getD k 0 := by
  rw [allPos_iff] at h
  rw [getD_of_lt cs k hk]
  exact h _ (List.getElem_mem hk)

private lemma kurtzTriples_getD (cs : List ℤ) (h : kurtzTriples cs = true) :
    ∀ k : ℕ, 1 ≤ k → k + 1 < cs.length →
      4 * cs.getD (k - 1) 0 * cs.getD (k + 1) 0 < cs.getD k 0 * cs.getD k 0 := by
  induction cs using kurtzTriples.induct with
  | case1 a b c r ih =>
    simp only [kurtzTriples, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k hk1 hk2
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => simpa using h.1
      | succ k'' =>
        have hrec := ih h.2 (k'' + 1) (by omega) (by simpa using hk2)
        simpa [show k'' + 1 + 1 = k'' + 2 from rfl] using hrec
  | case2 cs hnc =>
    intro k hk1 hk2
    match cs with
    | [] => simp at hk2
    | [_] => simp at hk2
    | [_, _] => simp at hk2; omega
    | a :: b :: c :: r => exact (hnc a b c r rfl).elim

/-! ## Polynomial Interpretation -/

/-- Interpret an ascending-degree `List ℤ` as a real polynomial. -/
noncomputable def ofList : List ℤ → ℝ[X]
  | [] => 0
  | a :: l => C (a : ℝ) + X * ofList l

private lemma coeff_ofList (cs : List ℤ) (k : ℕ) :
    (ofList cs).coeff k = (cs.getD k 0 : ℝ) := by
  induction cs generalizing k with
  | nil => simp [ofList]
  | cons a l ih =>
    cases k with
    | zero => simp [ofList]
    | succ k =>
      simp only [ofList, coeff_add, coeff_C_succ, coeff_X_mul, ih, zero_add]
      rfl

private lemma ofList_addList (xs ys : List ℤ) :
    ofList (addList xs ys) = ofList xs + ofList ys := by
  induction xs generalizing ys with
  | nil => simp [addList, ofList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addList, ofList]
    | cons y ys =>
      simp only [addList, ofList, Int.cast_add, map_add, ih]
      ring

private lemma ofList_map_mul (c : ℤ) (xs : List ℤ) :
    ofList (xs.map (c * ·)) = C (c : ℝ) * ofList xs := by
  induction xs with
  | nil => simp [ofList]
  | cons x xs ih =>
    simp only [List.map_cons, ofList, Int.cast_mul, map_mul, ih]
    ring

private lemma ofList_squareList (xs : List ℤ) :
    ofList (squareList xs) = (ofList xs) ^ 2 := by
  induction xs with
  | nil => simp [squareList, ofList]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [squareList, ofList, mul_zero, add_zero, Int.cast_mul, map_mul]
      ring
    | cons y ys =>
      simp only [squareList, ofList, ofList_addList, ofList_map_mul, ih,
        Int.cast_mul, Int.cast_add, Int.cast_zero, map_mul, map_add, map_zero]
      ring

private lemma ofList_altSign_eval (cs : List ℤ) (x : ℝ) :
    (ofList (altSign cs)).eval x = (ofList cs).eval (-x) := by
  induction cs using altSign.induct generalizing x with
  | case1 => simp [altSign, ofList]
  | case2 a => simp [altSign, ofList]
  | case3 a b r ih =>
    simp only [altSign, ofList, eval_add, eval_mul, eval_C, eval_X, Int.cast_neg, ih]
    ring

private lemma ofList_splitEO_eval (cs : List ℤ) (x : ℝ) :
    (ofList cs).eval x =
      (ofList (splitEO cs).1).eval (x ^ 2) + x * (ofList (splitEO cs).2).eval (x ^ 2) := by
  induction cs using splitEO.induct generalizing x with
  | case1 => simp [splitEO, ofList]
  | case2 a => simp [splitEO, ofList]
  | case3 a b r e o hsp ih1 =>
    simp only [splitEO, hsp, eval_add, eval_mul, eval_C, eval_X, ofList] at ih1 ⊢
    rw [ih1 x]
    ring

/-- Fundamental Graeffe identity: `G(-x^2) = P(x) * P(-x)`. -/
theorem graeffe_eval (cs : List ℤ) (x : ℝ) :
    (ofList (graeffeList cs)).eval (-(x ^ 2)) =
      (ofList cs).eval x * (ofList cs).eval (-x) := by
  unfold graeffeList
  rw [ofList_addList, eval_add, ofList_squareList]
  simp only [ofList, eval_mul, eval_X, Int.cast_zero, map_zero, zero_add,
    ofList_squareList, eval_pow]
  rw [ofList_altSign_eval, ofList_altSign_eval, neg_neg]
  rw [ofList_splitEO_eval cs x, ofList_splitEO_eval cs (-x)]
  have hsq : (-x) ^ 2 = x ^ 2 := by ring
  rw [hsq]
  ring

/-- A nonempty list of strictly positive coefficients is strictly positive on `[0, ∞)`. -/
theorem allPos_eval_pos (cs : List ℤ) (hpos : allPos cs = true) (hne : cs ≠ [])
    (x : ℝ) (hx : 0 ≤ x) : 0 < (ofList cs).eval x := by
  induction cs with
  | nil => exact (hne rfl).elim
  | cons a r ih =>
    simp only [allPos, Bool.and_eq_true, decide_eq_true_eq] at hpos
    have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hpos.1
    cases r with
    | nil => simpa [ofList] using ha
    | cons b r' =>
      have hr : 0 < (ofList (b :: r')).eval x := ih hpos.2 (List.cons_ne_nil _ _)
      have he : (ofList (a :: b :: r')).eval x = (a : ℝ) + x * (ofList (b :: r')).eval x := by
        simp [ofList]
      rw [he]
      nlinarith

/-- A list of length `n + 1` with all-positive entries represents a nonzero polynomial of
exact degree `n`. -/
theorem ofList_natDegree_eq (cs : List ℤ) (n : ℕ) (hpos : allPos cs = true)
    (hlen : cs.length = n + 1) :
    (ofList cs).natDegree = n ∧ ofList cs ≠ 0 := by
  have hlast : (ofList cs).coeff n ≠ 0 := by
    rw [coeff_ofList]
    have hgt : 0 < cs.getD n 0 := allPos_getD cs hpos n (by omega)
    exact_mod_cast hgt.ne'
  have hle : (ofList cs).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [coeff_ofList, getD_of_ge _ _ (by omega)]
    simp
  have hdeg : (ofList cs).natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero hle hlast
  have hne : ofList cs ≠ 0 := fun h => hlast (by simp [h])
  exact ⟨hdeg, hne⟩

/-! ## Alternating Nodes & Kurtz's Theorem -/

/-- If a degree-`n` real polynomial strictly alternates in sign on `n + 1` strictly increasing
nodes `u 0 < u 1 < ... < u n ≤ 0`, then it has `n` distinct strictly negative real roots. -/
theorem roots_of_alternating_nodes (P : ℝ[X]) (n : ℕ) (u : ℕ → ℝ)
    (hu : StrictMono u) (hneg : u n ≤ 0) (hd : P.natDegree = n)
    (hsign : ∀ i ≤ n, 0 < (-1 : ℝ) ^ i * P.eval (u i)) :
    P.roots.card = n ∧ P.roots.toFinset.card = n ∧ ∀ x ∈ P.roots, x < 0 := by
  classical
  have hne : P ≠ 0 := by
    intro h
    have := hsign 0 (Nat.zero_le n)
    simp [h] at this
  have hroot : ∀ i < n, ∃ r : ℝ, u i < r ∧ r < u (i + 1) ∧ P.eval r = 0 := by
    intro i hi
    have hlt : u i < u (i + 1) := hu (Nat.lt_succ_self i)
    have h1 := hsign i (le_of_lt hi)
    have h2 := hsign (i + 1) hi
    have hprod : P.eval (u i) * P.eval (u (i + 1)) < 0 := by
      have hsq : ((-1 : ℝ) ^ i) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hm : 0 < (-1 : ℝ) ^ i * P.eval (u i) * ((-1 : ℝ) ^ (i + 1) * P.eval (u (i + 1))) :=
        mul_pos h1 h2
      have heq : (-1 : ℝ) ^ i * P.eval (u i) * ((-1 : ℝ) ^ (i + 1) * P.eval (u (i + 1))) =
          -(P.eval (u i) * P.eval (u (i + 1))) := by
        calc (-1 : ℝ) ^ i * P.eval (u i) * ((-1 : ℝ) ^ (i + 1) * P.eval (u (i + 1)))
            = -(((-1 : ℝ) ^ i) ^ 2 * (P.eval (u i) * P.eval (u (i + 1)))) := by
              rw [pow_succ]; ring
          _ = -(P.eval (u i) * P.eval (u (i + 1))) := by rw [hsq, one_mul]
      linarith
    have hnz1 : P.eval (u i) ≠ 0 := by intro h; simp [h] at hprod
    have hnz2 : P.eval (u (i + 1)) ≠ 0 := by intro h; simp [h] at hprod
    have hcont : ContinuousOn P.eval (Set.Icc (u i) (u (i + 1))) := P.continuous.continuousOn
    rcases lt_or_gt_of_ne hnz1 with h1l | h1g
    · have h2g : 0 < P.eval (u (i + 1)) := by nlinarith
      obtain ⟨r, hr, hre⟩ := intermediate_value_Icc hlt.le hcont ⟨h1l.le, h2g.le⟩
      exact ⟨r, lt_of_le_of_ne hr.1 (fun he => hnz1 (he ▸ hre)),
        lt_of_le_of_ne hr.2 (fun he => hnz2 (he ▸ hre)), hre⟩
    · have h2l : P.eval (u (i + 1)) < 0 := by nlinarith
      obtain ⟨r, hr, hre⟩ := intermediate_value_Icc' hlt.le hcont ⟨h2l.le, h1g.le⟩
      exact ⟨r, lt_of_le_of_ne hr.1 (fun he => hnz1 (he ▸ hre)),
        lt_of_le_of_ne hr.2 (fun he => hnz2 (he ▸ hre)), hre⟩
  let r : ℕ → ℝ := fun i => if hi : i < n then Classical.choose (hroot i hi) else 0
  have hr_spec : ∀ i (hi : i < n), u i < r i ∧ r i < u (i + 1) ∧ P.eval (r i) = 0 := by
    intro i hi
    simp only [r, dite_eq_left hi]
    exact Classical.choose_spec (hroot i hi)
  have hmono_r : ∀ i j, i < j → j < n → r i < r j := by
    intro i j hij hjn
    have h1 := (hr_spec i (lt_trans hij hjn)).2.1
    have h2 := hu.monotone (show i + 1 ≤ j by omega)
    have h3 := (hr_spec j hjn).1
    linarith
  let S : Finset ℝ := (Finset.range n).image r
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (ne_of_lt (hmono_r i j hlt hj))
    · exact heq
    · exact absurd hij (ne_of_gt (hmono_r j i hgt hi))
  have hsub : S ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hr_spec i (Finset.mem_range.mp hi)).2.2)
  have hlo : n ≤ P.roots.toFinset.card := hcard ▸ Finset.card_le_card hsub
  have hle : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have hup : P.roots.card ≤ n := hd ▸ card_roots' P
  have heq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨by omega, by omega, fun x hx => ?_⟩
  have hxm : x ∈ S := heq.symm ▸ Multiset.mem_toFinset.mpr hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxm
  have hi' := Finset.mem_range.mp hi
  have h1 := (hr_spec i hi').2.1
  have h2 := hu.monotone (show i + 1 ≤ n by omega)
  linarith

/-- Alternating sum of a strictly decreasing positive sequence lies in `(0, a 0]`. -/
private lemma alt_sum_bounds (a : ℕ → ℝ) (m : ℕ)
    (hpos : ∀ i ≤ m, 0 < a i) (hdec : ∀ i < m, a (i + 1) < a i) :
    0 < ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * a i ∧
      ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * a i ≤ a 0 := by
  induction m generalizing a with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
    exact ⟨hpos 0 le_rfl, le_rfl⟩
  | succ m ih =>
    have hsplit : ∑ i ∈ Finset.range (m + 2), (-1 : ℝ) ^ i * a i =
        a 0 - ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * a (i + 1) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, pow_succ]
      rw [show ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * -1 * a (k + 1) =
          -(∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * a (k + 1)) by
        rw [← Finset.sum_neg_distrib]; congr 1; ext k; ring]
      ring
    have ⟨hlo, hhi⟩ := ih (fun i => a (i + 1))
      (fun i hi => hpos (i + 1) (by omega))
      (fun i hi => hdec (i + 1) (by omega))
    have h01 : a 1 < a 0 := hdec 0 (Nat.zero_lt_succ m)
    rw [hsplit]
    exact ⟨by linarith, by linarith⟩

/-- Sign alternation for Kurtz's test point `t_m = 2 c_{m-1} / c_m` (`1 ≤ m ≤ n`). -/
private lemma kurtz_sign_at (c : ℕ → ℝ) (n m : ℕ)
    (hc_pos : ∀ k ≤ n, 0 < c k)
    (hc_kurtz : ∀ k, 1 ≤ k → k < n → 4 * c (k - 1) * c (k + 1) < c k * c k)
    (hm1 : 1 ≤ m) (hm : m ≤ n) :
    let tm := 2 * c (m - 1) / c m
    0 < (-1 : ℝ) ^ m * ∑ k ∈ Finset.range (n + 1), c k * (-tm) ^ k := by
  intro tm
  have htm : 0 < tm :=
    div_pos (mul_pos (by norm_num) (hc_pos (m - 1) (by omega))) (hc_pos m hm)
  let T : ℕ → ℝ := fun k => c k * tm ^ k
  have hT_pos : ∀ k ≤ n, 0 < T k := fun k hk' =>
    mul_pos (hc_pos k hk') (pow_pos htm k)
  have hratio_dec : ∀ k, 1 ≤ k → k < n → 4 * (c (k + 1) / c k) < c k / c (k - 1) := by
    intro k hk1 hk2
    have hkm : 0 < c (k - 1) := hc_pos (k - 1) (by omega)
    have hkc : 0 < c k := hc_pos k (by omega)
    have hkz := hc_kurtz k hk1 hk2
    rw [show 4 * (c (k + 1) / c k) = 4 * c (k + 1) / c k by ring, div_lt_div_iff₀ hkc hkm]
    linarith
  have hratio_T : ∀ k, 1 ≤ k → k ≤ n →
      T k = T (k - 1) * (2 * (c k / c (k - 1)) / (c m / c (m - 1))) := by
    intro k hk1 hk2
    have hckm : c (k - 1) ≠ 0 := (hc_pos (k - 1) (by omega)).ne'
    have hcm : c m ≠ 0 := (hc_pos m hm).ne'
    have hcm1 : c (m - 1) ≠ 0 := (hc_pos (m - 1) (by omega)).ne'
    dsimp only [T, tm]
    have hpow : (2 * c (m - 1) / c m) ^ k =
        (2 * c (m - 1) / c m) ^ (k - 1) * (2 * c (m - 1) / c m) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hpow]
    field_simp
  have hratio_lt : ∀ i j, 1 ≤ i → i < j → j ≤ n → c j / c (j - 1) < c i / c (i - 1) := by
    intro i j hi hij hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j by omega)
    induction d with
    | zero =>
      simp only [add_zero, Nat.add_sub_cancel]
      have h := hratio_dec i hi (by omega)
      have hpos_r : 0 < c (i + 1) / c i := div_pos (hc_pos (i + 1) (by omega)) (hc_pos i (by omega))
      linarith
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hratio_dec (i + 1 + d) (by omega) (by omega)
      have hpos_r : 0 < c (i + 1 + d + 1) / c (i + 1 + d) :=
        div_pos (hc_pos (i + 1 + d + 1) (by omega)) (hc_pos (i + 1 + d) (by omega))
      have h3 : c (i + 1 + d + 1) / c (i + 1 + d + 1 - 1) < c (i + 1 + d) / c (i + 1 + d - 1) := by
        simp only [Nat.add_sub_cancel] at h2 ⊢
        linarith
      have heq : i + 1 + (d + 1) = i + 1 + d + 1 := by omega
      rw [heq]
      exact lt_trans h3 h1
  have hratio_4 : ∀ j, m < j → j ≤ n → 4 * (c j / c (j - 1)) < c m / c (m - 1) := by
    intro j hmj hj
    have hstep1 : 4 * (c (m + 1) / c m) < c m / c (m - 1) := hratio_dec m hm1 (by omega)
    by_cases hjm : j = m + 1
    · subst hjm; simpa using hstep1
    · have hlt := hratio_lt (m + 1) j (by omega) (by omega) hj
      simp only [Nat.add_sub_cancel] at hlt
      linarith
  have hTm1 : T (m - 1) = T m / 2 := by
    have h := hratio_T m hm1 hm
    have hr_ne : c m / c (m - 1) ≠ 0 :=
      (div_pos (hc_pos m hm) (hc_pos (m - 1) (by omega))).ne'
    rw [mul_div_assoc, div_self hr_ne, mul_one] at h
    linarith
  have hleft_inc : ∀ k, 1 ≤ k → k ≤ m - 1 → T (k - 1) < T k := by
    intro k hk1 hk2
    have h := hratio_T k hk1 (by omega)
    have hlt := hratio_lt k m hk1 (by omega) hm
    have hpos_m : 0 < c m / c (m - 1) := div_pos (hc_pos m hm) (hc_pos (m - 1) (by omega))
    have hf : 2 < 2 * (c k / c (k - 1)) / (c m / c (m - 1)) := by
      rw [lt_div_iff₀ hpos_m]; linarith
    have hTk : 0 < T (k - 1) := hT_pos (k - 1) (by omega)
    rw [h]
    nlinarith
  have hright_dec : ∀ j, m < j → j ≤ n → 2 * T j < T (j - 1) := by
    intro j hmj hj
    have h := hratio_T j (by omega) hj
    have h4 := hratio_4 j hmj hj
    have hpos_m : 0 < c m / c (m - 1) := div_pos (hc_pos m hm) (hc_pos (m - 1) (by omega))
    have hf : 2 * (c j / c (j - 1)) / (c m / c (m - 1)) < 1 / 2 := by
      rw [div_lt_iff₀ hpos_m]; linarith
    have hTj : 0 < T (j - 1) := hT_pos (j - 1) (by omega)
    rw [h]
    nlinarith
  have hmain_eq : (-1 : ℝ) ^ m * ∑ k ∈ Finset.range (n + 1), c k * (-tm) ^ k =
      T m
        - (∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * T (m - 1 - i))
        - (∑ i ∈ Finset.range (n - m), (-1 : ℝ) ^ i * T (m + 1 + i)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ k, (-1 : ℝ) ^ m * (c k * (-tm) ^ k) = (-1 : ℝ) ^ (m + k) * T k := by
      intro k
      dsimp only [T]
      rw [show -tm = (-1 : ℝ) * tm by ring, mul_pow, pow_add]
      ring
    simp_rw [hterm]
    have hsplit1 : Finset.range (n + 1) =
        Finset.range (m + 1) ∪ Finset.Ico (m + 1) (n + 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj1 : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (n + 1)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [show ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ (m + k) * T k =
        (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m + k) * T k) +
          (∑ k ∈ Finset.Ico (m + 1) (n + 1), (-1 : ℝ) ^ (m + k) * T k) by
      rw [← Finset.sum_union hdisj1, ← hsplit1]]
    rw [Finset.sum_range_succ]
    have hTm_term : (-1 : ℝ) ^ (m + m) * T m = T m := by
      rw [← two_mul, pow_mul]; norm_num
    have hL_eq : ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (m + k) * T k =
        -(∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * T (m - 1 - i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun k _ => m - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_range] at hk1 hk2; omega
      · intro i hi; simp only [Finset.mem_range] at hi
        exact ⟨m - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        simp only [Finset.mem_range] at hk
        rw [show m - 1 - (m - 1 - k) = k by omega]
        have hpar : (-1 : ℝ) ^ (m + k) = -((-1 : ℝ) ^ (m - 1 - k)) := by
          have hdiff : m + k = (m - 1 - k) + 1 + 2 * k := by omega
          rw [hdiff, pow_add, pow_add, pow_mul]; norm_num
        rw [hpar]; ring
    have hR_eq : ∑ k ∈ Finset.Ico (m + 1) (n + 1), (-1 : ℝ) ^ (m + k) * T k =
        -(∑ i ∈ Finset.range (n - m), (-1 : ℝ) ^ i * T (m + 1 + i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun k _ => k - (m + 1)) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Ico] at hk1 hk2; omega
      · intro i hi; simp only [Finset.mem_range] at hi
        exact ⟨m + 1 + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        rw [show m + 1 + (k - (m + 1)) = k by omega]
        have hpar : (-1 : ℝ) ^ (m + k) = -((-1 : ℝ) ^ (k - (m + 1))) := by
          have hdiff : m + k = (k - (m + 1)) + 1 + 2 * m := by omega
          rw [hdiff, pow_add, pow_add, pow_mul]; norm_num
        rw [hpar]; ring
    rw [hTm_term, hL_eq, hR_eq]
    ring
  have hL_le : ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * T (m - 1 - i) ≤ T m / 2 := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have ⟨_, hhi⟩ := alt_sum_bounds (fun i => T (m' + 1 - 1 - i)) m'
      (fun i hi => hT_pos (m' + 1 - 1 - i) (by omega))
      (fun i hi => by
        have := hleft_inc (m' + 1 - 1 - i) (by omega) (by omega)
        rw [show m' + 1 - 1 - (i + 1) = m' + 1 - 1 - i - 1 by omega]
        exact this)
    simp only [Nat.sub_zero] at hhi
    linarith
  have hR_lt : ∑ i ∈ Finset.range (n - m), (-1 : ℝ) ^ i * T (m + 1 + i) < T m / 2 := by
    by_cases hmn : m = n
    · rw [hmn]
      simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty]
      exact div_pos (hT_pos n le_rfl) (by norm_num)
    · obtain ⟨d, hd_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - m ≠ 0)
      have ⟨_, hhi⟩ := alt_sum_bounds (fun i => T (m + 1 + i)) d
        (fun i hi => hT_pos (m + 1 + i) (by omega))
        (fun i hi => by
          have h2 := hright_dec (m + 1 + i + 1) (by omega) (by omega)
          have hpos_next := hT_pos (m + 1 + i + 1) (by omega)
          simp only [Nat.add_sub_cancel] at h2
          rw [show m + 1 + (i + 1) = m + 1 + i + 1 by omega]
          linarith)
      simp only [add_zero] at hhi
      have hfirst := hright_dec (m + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hfirst
      rw [hd_eq]
      linarith
  rw [hmain_eq]
  linarith

/-- **Kurtz's Theorem** for a positive coefficient list satisfying
`4 * c_{k-1} * c_{k+1} < c_k^2`: all `cs.length - 1` roots are real, distinct, and
strictly negative. -/
theorem kurtz_real_roots (cs : List ℤ) (hk : isKurtzList cs = true) (hne : cs ≠ []) :
    let P := ofList cs
    let n := cs.length - 1
    P.roots.card = n ∧ P.roots.toFinset.card = n ∧ ∀ x ∈ P.roots, x < 0 := by
  intro P n
  have hlen : cs.length = n + 1 := by
    have := List.length_pos_of_ne_nil hne
    omega
  simp only [isKurtzList, Bool.and_eq_true] at hk
  have ⟨hpos, htri⟩ := hk
  have ⟨hdeg, _⟩ := ofList_natDegree_eq cs n hpos hlen
  let c : ℕ → ℝ := fun k => (cs.getD k 0 : ℝ)
  have hc_pos : ∀ k ≤ n, 0 < c k := fun k hk' => by
    dsimp only [c]
    exact_mod_cast allPos_getD cs hpos k (by omega)
  have hc_kurtz : ∀ k, 1 ≤ k → k < n → 4 * c (k - 1) * c (k + 1) < c k * c k := by
    intro k hk1 hk2
    have h := kurtzTriples_getD cs htri k hk1 (by omega)
    dsimp only [c]
    exact_mod_cast h
  let t : ℕ → ℝ := fun m => if m = 0 then 0 else 2 * c (m - 1) / c m
  have ht_step : ∀ m < n, t m < t (m + 1) := by
    intro m hm
    cases m with
    | zero =>
      simp only [t, ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero 0), Nat.add_sub_cancel]
      exact div_pos (mul_pos (by norm_num) (hc_pos 0 (Nat.zero_le n))) (hc_pos 1 (by omega))
    | succ m' =>
      simp only [t, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
      have h1 : 0 < c (m' + 1) := hc_pos (m' + 1) (by omega)
      have h2 : 0 < c (m' + 2) := hc_pos (m' + 2) (by omega)
      rw [div_lt_div_iff₀ h1 h2]
      have hkz := hc_kurtz (m' + 1) (by omega) hm
      simp only [Nat.add_sub_cancel] at hkz
      have h0 : 0 < c m' := hc_pos m' (by omega)
      have hprod : 0 < c m' * c (m' + 2) := mul_pos h0 h2
      linarith
  have hsign_t : ∀ m ≤ n, 0 < (-1 : ℝ) ^ m * P.eval (-t m) := by
    intro m hm
    cases m with
    | zero =>
      simp only [t, ite_eq_left rfl, neg_zero, pow_zero, one_mul]
      rw [← coeff_zero_eq_eval_zero, coeff_ofList]
      exact hc_pos 0 (Nat.zero_le n)
    | succ m' =>
      have heval : P.eval (-t (m' + 1)) = ∑ k ∈ Finset.range (n + 1), c k * (-t (m' + 1)) ^ k := by
        rw [eval_eq_sum_range' (show P.natDegree < n + 1 by dsimp [P]; omega)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [coeff_ofList]
      rw [heval]
      simp only [t, ite_eq_right (Nat.succ_ne_zero _)]
      exact kurtz_sign_at c n (m' + 1) hc_pos hc_kurtz (Nat.succ_pos m') hm
  -- Extend u i = -t (n - i) strictly monotonically to all of ℕ
  let u : ℕ → ℝ := fun i => if i ≤ n then -t (n - i) else (i - n : ℝ)
  have hu : StrictMono u := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    by_cases hi : i < n
    · simp only [u, ite_eq_left (le_of_lt hi), ite_eq_left (show i + 1 ≤ n by omega)]
      have := ht_step (n - (i + 1)) (by omega)
      rw [show n - (i + 1) + 1 = n - i by omega] at this
      linarith
    · by_cases hieq : i = n
      · rw [hieq]
        simp only [u, ite_eq_left le_rfl, ite_eq_right (by omega : ¬(n + 1 ≤ n)), Nat.sub_self, t]
        push_cast; norm_num
      · simp only [u, ite_eq_right (by omega : ¬(i ≤ n)), ite_eq_right (by omega : ¬(i + 1 ≤ n))]
        push_cast; linarith
  have hneg : u n ≤ 0 := by simp [u, t]
  -- Apply roots_of_alternating_nodes to Q = C ((-1)^n) * P
  let Q : ℝ[X] := C ((-1 : ℝ) ^ n) * P
  have hsc_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hQ_deg : Q.natDegree = n := by
    rw [natDegree_C_mul hsc_ne, hdeg]
  have hQ_roots : Q.roots = P.roots := roots_C_mul P hsc_ne
  have hQ_sign : ∀ i ≤ n, 0 < (-1 : ℝ) ^ i * Q.eval (u i) := by
    intro i hi
    simp only [Q, eval_mul, eval_C, u, ite_eq_left hi]
    have hpar : (-1 : ℝ) ^ i * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - i) := by
      have heq : i + n = (n - i) + 2 * i := by omega
      rw [← pow_add, heq, pow_add, pow_mul]; norm_num
    rw [show (-1 : ℝ) ^ i * ((-1 : ℝ) ^ n * P.eval (-t (n - i))) =
        ((-1 : ℝ) ^ i * (-1 : ℝ) ^ n) * P.eval (-t (n - i)) by ring, hpar]
    exact hsign_t (n - i) (by omega)
  have h := roots_of_alternating_nodes Q n u hu hneg hQ_deg hQ_sign
  rwa [hQ_roots] at h

/-! ## Graeffe Pullback -/

/-- One-step Graeffe pullback: if `allPos cs` and `ofList (graeffeList cs)` has
`cs.length - 1` distinct strictly negative real roots, so does `ofList cs`. -/
theorem graeffe_pullback (cs : List ℤ) (hpos : allPos cs = true) (hne : cs ≠ [])
    (hg : let G := ofList (graeffeList cs); let n := cs.length - 1
      G.roots.card = n ∧ G.roots.toFinset.card = n ∧ ∀ y ∈ G.roots, y < 0) :
    let P := ofList cs
    let n := cs.length - 1
    P.roots.card = n ∧ P.roots.toFinset.card = n ∧ ∀ x ∈ P.roots, x < 0 := by
  classical
  intro P n
  have hlen : cs.length = n + 1 := by
    have := List.length_pos_of_ne_nil hne; omega
  have ⟨hdeg, hPne⟩ := ofList_natDegree_eq cs n hpos hlen
  let G := ofList (graeffeList cs)
  change G.roots.card = n ∧ G.roots.toFinset.card = n ∧ ∀ y ∈ G.roots, y < 0 at hg
  let f : ℝ → ℝ := fun y => -Real.sqrt (-y)
  let S : Finset ℝ := G.roots.toFinset.image f
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injOn, hg.2.1]
    intro y1 hy1 y2 hy2 heq
    have h1 : y1 < 0 := hg.2.2 y1 (Multiset.mem_toFinset.mp hy1)
    have h2 : y2 < 0 := hg.2.2 y2 (Multiset.mem_toFinset.mp hy2)
    have hsq : Real.sqrt (-y1) = Real.sqrt (-y2) := by dsimp [f] at heq; linarith
    have := congrArg (· ^ 2) hsq
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] at this
    linarith
  have hsub : S ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hylt : y < 0 := hg.2.2 y (Multiset.mem_toFinset.mp hy)
    have hG0 : G.eval y = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy)
    let r := Real.sqrt (-y)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr_sq : -(r ^ 2) = y := by
      rw [Real.sq_sqrt (by linarith)]; ring
    have hprod : P.eval r * P.eval (-r) = 0 := by
      rw [← graeffe_eval cs r, hr_sq]
      exact hG0
    have hPr : 0 < P.eval r := allPos_eval_pos cs hpos hne r hr_pos.le
    have hPnr : P.eval (-r) = 0 := by
      rcases mul_eq_zero.mp hprod with h | h
      · exact absurd h hPr.ne'
      · exact h
    exact Multiset.mem_toFinset.mpr ((mem_roots hPne).mpr hPnr)
  have hlo : n ≤ P.roots.toFinset.card := hcard ▸ Finset.card_le_card hsub
  have hle : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have hup : P.roots.card ≤ n := hdeg ▸ card_roots' P
  have heq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨by omega, by omega, fun x hx => ?_⟩
  have hxm : x ∈ S := heq.symm ▸ Multiset.mem_toFinset.mpr hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxm
  have hylt : y < 0 := hg.2.2 y (Multiset.mem_toFinset.mp hy)
  exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith))

/-- Soundness of `gkLoop`: if `gkLoop k cs = true` and `cs ≠ []`, then `ofList cs`
has `cs.length - 1` distinct strictly negative real roots. -/
theorem gkLoop_roots (k : ℕ) (cs : List ℤ) (hne : cs ≠ []) (h : gkLoop k cs = true) :
    let P := ofList cs
    let n := cs.length - 1
    P.roots.card = n ∧ P.roots.toFinset.card = n ∧ ∀ x ∈ P.roots, x < 0 := by
  induction k generalizing cs with
  | zero => exact kurtz_real_roots cs h hne
  | succ k ih =>
    simp only [gkLoop, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with htri | hrec
    · exact kurtz_real_roots cs (by simp [isKurtzList, h.1, htri]) hne
    · have hgl_len : (graeffeList cs).length = cs.length := length_graeffeList cs hne
      have hgl_ne : graeffeList cs ≠ [] := by
        intro he
        have := List.length_pos_of_ne_nil hne
        simp [he] at hgl_len
        omega
      have hg := ih (graeffeList cs) hgl_ne hrec
      rw [hgl_len] at hg
      exact graeffe_pullback cs h.1 hne hg

/-! ## Link to Frozen `N (skew2Row a (p - a) c)` -/

private lemma choose_succ_div (n k : ℕ) :
    n.choose k * (n - k) / (k + 1) = n.choose (k + 1) := by
  rw [← Nat.choose_succ_right_eq n k]
  exact Nat.mul_div_cancel _ (Nat.succ_pos k)

private lemma natCoeffsAux_eq (p q p1 q1 rem k c1 c2 d1 d2 : ℕ) (acc : List ℤ)
    (hc1 : c1 = p.choose k) (hc2 : c2 = q.choose k)
    (hd1 : d1 = if k = 0 then 0 else p1.choose (k + 1))
    (hd2 : d2 = if k = 0 then 0 else q1.choose (k - 1)) :
    natCoeffsAux p q p1 q1 rem k c1 c2 d1 d2 acc =
      acc.reverse ++ (List.range rem).map fun j =>
        (p.choose (k + j) : ℤ) * (q.choose (k + j) : ℤ) -
          if k + j = 0 then 0 else (p1.choose (k + j + 1) : ℤ) * (q1.choose (k + j - 1) : ℤ) := by
  induction rem generalizing k c1 c2 d1 d2 acc with
  | zero => simp [natCoeffsAux]
  | succ rem ih =>
    unfold natCoeffsAux
    have hv : (c1 : ℤ) * (c2 : ℤ) - (d1 : ℤ) * (d2 : ℤ) =
        (p.choose k : ℤ) * (q.choose k : ℤ) -
          if k = 0 then 0 else (p1.choose (k + 1) : ℤ) * (q1.choose (k - 1) : ℤ) := by
      subst hc1; subst hc2; subst hd1; subst hd2
      split_ifs <;> simp
    have hc1n : c1 * (p - k) / (k + 1) = p.choose (k + 1) := by
      rw [hc1, choose_succ_div]
    have hc2n : c2 * (q - k) / (k + 1) = q.choose (k + 1) := by
      rw [hc2, choose_succ_div]
    have hd1n : (if k == 0 then p1 * (p1 - 1) / 2 else d1 * (p1 - (k + 1)) / (k + 2)) =
        if k + 1 = 0 then 0 else p1.choose (k + 1 + 1) := by
      rw [ite_eq_right (Nat.succ_ne_zero k)]
      by_cases hk : k = 0
      · subst hk; simp [Nat.choose_two_right]
      · simp only [beq_iff_eq, ite_eq_right hk, hd1]
        exact choose_succ_div p1 (k + 1)
    have hd2n : (if k == 0 then 1 else d2 * (q1 - (k - 1)) / k) =
        if k + 1 = 0 then 0 else q1.choose (k + 1 - 1) := by
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      by_cases hk : k = 0
      · subst hk; simp
      · simp only [beq_iff_eq, ite_eq_right hk, hd2]
        have := choose_succ_div q1 (k - 1)
        rwa [show k - 1 + 1 = k by omega] at this
    rw [ih (k + 1) _ _ _ _ _ hc1n hc2n hd1n hd2n]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    simp only [Nat.add_zero, hv, Function.comp_def]
    congr 2
    refine List.map_congr_left fun j _ => ?_
    rw [show k + 1 + j = k + (j + 1) by omega]

private lemma length_natCoeffs (a c p : ℕ) : (natCoeffs a c p).length = p + 1 := by
  unfold natCoeffs
  rw [natCoeffsAux_eq _ _ _ _ _ 0 1 1 0 0 [] (by simp) (by simp) (by simp) (by simp)]
  simp

/-- `natCoeffs a c p` represents the frozen polynomial `N (skew2Row a (p - a) c)` over `ℝ`. -/
theorem natCoeffs_ofList (a c p : ℕ) (ha : 0 < a) (hc : a ≤ c) (hp : a < p) :
    ofList (natCoeffs a c p) = (N (skew2Row a (p - a) c)).map (Int.castRingHom ℝ) := by
  have hnc : natCoeffs a c p = (List.range (p + 1)).map (jc a (p - a) c) := by
    unfold natCoeffs
    rw [natCoeffsAux_eq _ _ _ _ _ 0 1 1 0 0 [] (by simp) (by simp) (by simp) (by simp)]
    simp only [List.reverse_nil, List.nil_append, zero_add]
    congr 1; ext k
    rw [jc, ← choose_binom, ← choose_binom, ← choose_binom, ← choose_binom]
    have h1 : a + (p - a) = p := by omega
    have h2 : p - a + c = p + c - a := by omega
    have h3 : p + (p + c - a) - (p - a) - 1 = p + c - 1 := by omega
    rw [h1, h2, h3]
    split_ifs <;> ring
  have hdeg : (N (skew2Row a (p - a) c)).natDegree = p := by
    have hd := (natural_strict a (p - a) c).1
    rw [hd, ite_eq_right (by simp [ha.ne']), show a + (p - a) = p by omega,
      min_eq_left (by omega)]
  ext k
  rw [coeff_ofList, coeff_map, Int.coe_castRingHom, jc_eq, hnc]
  by_cases hk : k < p + 1
  · rw [getD_of_lt _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
  · rw [getD_of_ge _ _ (by simp; omega)]
    have hzero : (N (skew2Row a (p - a) c)).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [jc_eq] at hzero
    simp [hzero]

/-! ## Main Certified Theorems -/

/-- If `gkCheck a c p k = true`, then `N (skew2Row a (p - a) c)` has `p` distinct
strictly negative real roots (`realCount a (p - a) c p`). -/
theorem graeffe_kurtz_realCount (a c p k : ℕ) (ha : 0 < a) (hc : a ≤ c) (hp : a < p)
    (h : gkCheck a c p k = true) :
    realCount a (p - a) c p := by
  have hlen : (natCoeffs a c p).length = p + 1 := length_natCoeffs a c p
  have hne : natCoeffs a c p ≠ [] := by
    intro he; simp [he] at hlen
  have hg := gkLoop_roots k (natCoeffs a c p) hne h
  rw [natCoeffs_ofList a c p ha hc hp, hlen] at hg
  simpa [realCount] using hg

private lemma gkRangeAux_spec (a c k rem lo : ℕ)
    (h : gkRangeAux a c k rem lo = true) :
    ∀ p, lo ≤ p → p < lo + rem → gkCheck a c p k = true := by
  induction rem generalizing lo with
  | zero => intro p h1 h2; omega
  | succ rem ih =>
    simp only [gkRangeAux, Bool.and_eq_true] at h
    intro p h1 h2
    by_cases heq : p = lo
    · exact heq ▸ h.1
    · exact ih (lo + 1) h.2 p (by omega) (by omega)

/-- Range certificate: if `gkRange a c lo hi k = true`, then `realCount a (p - a) c p`
holds for every `p` with `lo ≤ p ≤ hi`. -/
theorem graeffe_kurtz_range (a c lo hi k : ℕ) (ha : 0 < a) (hc : a ≤ c) (hlo : a < lo)
    (h : gkRange a c lo hi k = true) :
    ∀ p, lo ≤ p → p ≤ hi → realCount a (p - a) c p := by
  intro p h1 h2
  have hp : gkCheck a c p k = true :=
    gkRangeAux_spec a c k (hi + 1 - lo) lo h p h1 (by omega)
  exact graeffe_kurtz_realCount a c p k ha hc (by omega) hp

/-! ## Smoke Test & Axiom Audit -/

private theorem smoke_3_10_49 : realCount 3 46 10 49 :=
  graeffe_kurtz_realCount 3 10 49 4 (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms graeffe_kurtz_realCount
#print axioms graeffe_kurtz_range

end Open100.Natural012
