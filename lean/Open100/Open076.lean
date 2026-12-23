import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace Open100.Open076

open scoped BigOperators
open Finset

/-!
# OPEN-076 — Optimal number of hyperplane projections up to constants

We formalize the exact deterministic upper bound and adversarial lower bound of
OPEN-076:

For `n ≥ 2` and `0 < ε ≤ 1/4`,
`(log 4 / 96) * (n / ε²) ≤ K(n, ε) < n / ε²`,
where `K(n, ε)` is the worst-case (over invertible `A ∈ GL_n(ℝ)` and `x ∈ ℝⁿ`)
minimum number of orthogonal projections onto the hyperplanes `{y : (A y)_i = (A x)_i}`
needed to go from `y_0 = 0` to a point satisfying `‖A y - A x‖ ≤ ε ‖A‖ ‖x‖`.
The upper bound holds for every `0 < ε < 1`.
-/

/-- Euclidean inner product on `Fin n → ℝ`. -/
def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i : Fin n, u i * v i

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def normSq {n : ℕ} (u : Fin n → ℝ) : ℝ := dot u u

/-- Squared Frobenius norm of an `n × n` real matrix. -/
def frobNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, normSq (A i)

/-- Matrix-vector product `(A v)_i = ⟨A i, v⟩`. -/
def matVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => dot (A i) v

/-- `M` is an upper bound on the Euclidean operator norm of `A`. -/
def IsOpNormBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ v : Fin n → ℝ, normSq (matVec A v) ≤ M ^ 2 * normSq v

/-- Orthogonal projection of `y` onto the `i`-th hyperplane `{z : ⟨A i, z⟩ = b i}`. -/
noncomputable def projStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (i : Fin n) (y : Fin n → ℝ) : Fin n → ℝ :=
  let c := (dot (A i) y - b i) / normSq (A i)
  fun j => y j - c * A i j

/-- Apply a sequence of row projections from left to right. -/
noncomputable def applySeq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) : List (Fin n) → (Fin n → ℝ) → (Fin n → ℝ)
  | [], y => y
  | i :: rest, y => applySeq A b rest (projStep A b i y)

lemma dot_comm {n : ℕ} (u v : Fin n → ℝ) : dot u v = dot v u := by
  simp only [dot, mul_comm]

lemma dot_add_right {n : ℕ} (u v w : Fin n → ℝ) :
    dot u (fun j => v j + w j) = dot u v + dot u w := by
  simp only [dot, mul_add, sum_add_distrib]

lemma dot_sub_right {n : ℕ} (u v w : Fin n → ℝ) :
    dot u (fun j => v j - w j) = dot u v - dot u w := by
  simp only [dot, mul_sub, sum_sub_distrib]

lemma dot_smul_right {n : ℕ} (u v : Fin n → ℝ) (c : ℝ) :
    dot u (fun j => c * v j) = c * dot u v := by
  simp only [dot, Finset.mul_sum]
  refine sum_congr rfl fun j _ => by ring

lemma normSq_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ normSq u :=
  by unfold normSq dot; exact sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma normSq_eq_sum_sq {n : ℕ} (u : Fin n → ℝ) : normSq u = ∑ i : Fin n, (u i) ^ 2 := by
  simp only [normSq, dot, sq]

lemma frobNormSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNormSq A :=
  sum_nonneg fun i _ => normSq_nonneg (A i)

lemma normSq_zero {n : ℕ} : normSq (0 : Fin n → ℝ) = 0 := by
  simp [normSq, dot]

lemma normSq_sub_zero {n : ℕ} (x : Fin n → ℝ) :
    normSq (fun j => (0 : Fin n → ℝ) j - x j) = normSq x := by
  simp [normSq, dot]

lemma matVec_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matVec A 0 = 0 := by
  ext i; simp [matVec, dot]

/-- If `A` is invertible, every row of `A` has strictly positive squared norm. -/
lemma row_normSq_pos_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) (i : Fin n) : 0 < normSq (A i) := by
  by_contra h
  push Not at h
  have h0 : normSq (A i) = 0 := le_antisymm h (normSq_nonneg (A i))
  rw [normSq_eq_sum_sq] at h0
  have hrow : ∀ j, A i j = 0 := fun j =>
    sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (A i k)).mp h0 j (mem_univ j))
  have hdet0 : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i hrow
  exact hA.ne_zero hdet0

/-- `‖A‖_F² ≤ n * M²` for any operator norm bound `M` on `A`. -/
lemma frobNormSq_le_mul_opNormSq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : ℝ}
    (hM : IsOpNormBound A M) : frobNormSq A ≤ (n : ℝ) * M ^ 2 := by
  calc frobNormSq A
      = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
        simp only [frobNormSq, normSq_eq_sum_sq]
    _ = ∑ j : Fin n, ∑ i : Fin n, (A i j) ^ 2 := sum_comm
    _ = ∑ j : Fin n, normSq (matVec A (Pi.single j 1)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [normSq_eq_sum_sq]
        refine sum_congr rfl fun i _ => ?_
        simp [matVec, dot, Pi.single_apply]
    _ ≤ ∑ j : Fin n, M ^ 2 * normSq (Pi.single j (1 : ℝ)) :=
        sum_le_sum fun j _ => hM.2 (Pi.single j 1)
    _ = ∑ _j : Fin n, M ^ 2 := by
        refine sum_congr rfl fun j _ => ?_
        simp [normSq, dot, Pi.single_apply]
    _ = (n : ℝ) * M ^ 2 := by simp

/-! ### Part 1: Deterministic greedy upper bound -/

/-- Exact Pythagorean drop for a single orthogonal projection onto `{z : ⟨A i, z⟩ = ⟨A i, x⟩}`. -/
lemma projStep_pythagoras {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) (y : Fin n → ℝ) (hi : normSq (A i) ≠ 0) :
    normSq (fun j => y j - x j) -
      normSq (fun j => projStep A (matVec A x) i y j - x j) =
      (dot (A i) y - matVec A x i) ^ 2 / normSq (A i) := by
  set r := dot (A i) y - matVec A x i
  set c := r / normSq (A i)
  have hsub : ∀ j, projStep A (matVec A x) i y j - x j = (y j - x j) - c * A i j := fun j => by
    simp only [projStep, c, r]; ring
  have hdot : dot (fun j => y j - x j) (A i) = r := by
    rw [dot_comm, dot_sub_right]; rfl
  have hexp : normSq (fun j => (y j - x j) - c * A i j) =
      normSq (fun j => y j - x j) - 2 * c * dot (fun j => y j - x j) (A i) +
      c ^ 2 * normSq (A i) := by
    simp only [normSq, dot]
    calc ∑ j : Fin n, ((y j - x j) - c * A i j) * ((y j - x j) - c * A i j)
        = ∑ j : Fin n, ((y j - x j) * (y j - x j) -
            2 * c * ((y j - x j) * A i j) + c ^ 2 * (A i j * A i j)) := by
          refine sum_congr rfl fun j _ => by ring
      _ = (∑ j, (y j - x j) * (y j - x j)) -
            2 * c * (∑ j, (y j - x j) * A i j) + c ^ 2 * (∑ j, A i j * A i j) := by
          simp only [sum_add_distrib, sum_sub_distrib, Finset.mul_sum]
  simp_rw [hsub]
  rw [hexp, hdot]
  simp only [c]
  field_simp [hi]
  ring

/-- Weighted-average inequality: the best row achieves drop at least `‖Ay - b‖² / ‖A‖_F²`. -/
lemma exists_greedy_row {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hrows : ∀ i : Fin n, 0 < normSq (A i)) (b y : Fin n → ℝ) :
    ∃ i : Fin n,
      normSq (fun k => matVec A y k - b k) ≤
      frobNormSq A * ((dot (A i) y - b i) ^ 2 / normSq (A i)) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, mem_univ _⟩
  let d2 : Fin n → ℝ := fun i => (dot (A i) y - b i) ^ 2 / normSq (A i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image univ d2 hne
  refine ⟨i₀, ?_⟩
  calc normSq (fun k => matVec A y k - b k)
      = ∑ k : Fin n, normSq (A k) * d2 k := by
        rw [normSq_eq_sum_sq]
        refine sum_congr rfl fun k _ => ?_
        have hk : normSq (A k) ≠ 0 := (hrows k).ne'
        simp only [d2, matVec]
        field_simp [hk]
    _ ≤ ∑ k : Fin n, normSq (A k) * d2 i₀ :=
        sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hi₀ k (mem_univ k)) (normSq_nonneg (A k))
    _ = frobNormSq A * d2 i₀ := by
        rw [← sum_mul]; rfl

/-- Existence of a greedy row-projection sequence achieving the exact telescoping bound:
for every `T ≥ 1`, there is a list `L` of length `j < T` such that
`‖A y_j - A x‖² ≤ ‖A‖_F² ‖x‖² / T`. -/
theorem greedy_telescoping {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hrows : ∀ i : Fin n, 0 < normSq (A i)) (x : Fin n → ℝ)
    (T : ℕ) (hT : 1 ≤ T) :
    ∃ L : List (Fin n), L.length < T ∧
      normSq (fun k => matVec A (applySeq A (matVec A x) L 0) k - matVec A x k) ≤
        frobNormSq A * normSq x / (T : ℝ) := by
  have haux : ∀ (m : ℕ) (y : Fin n → ℝ), 1 ≤ m →
      ∃ L : List (Fin n), L.length < m ∧
        normSq (fun k => matVec A (applySeq A (matVec A x) L y) k - matVec A x k) ≤
          frobNormSq A * normSq (fun j => y j - x j) / (m : ℝ) := by
    intro m
    induction m with
    | zero => intro _ h; omega
    | succ m ih =>
      intro y _
      obtain ⟨i, hi⟩ := exists_greedy_row hn hrows (matVec A x) y
      have hdrop := projStep_pythagoras A x i y (hrows i).ne'
      set y' := projStep A (matVec A x) i y
      set res0 := normSq (fun k => matVec A y k - matVec A x k)
      set bound := frobNormSq A * normSq (fun j => y j - x j) / ((m + 1 : ℕ) : ℝ)
      by_cases hcase : res0 ≤ bound
      · exact ⟨[], by simp, by simpa [applySeq] using hcase⟩
      · push Not at hcase
        cases m with
        | zero =>
          -- Impossible since res0 ≤ frobNormSq A * drop ≤ frobNormSq A * normSq(y - x)
          have hle : res0 ≤ frobNormSq A * normSq (fun j => y j - x j) := by
            calc res0
                ≤ frobNormSq A * ((dot (A i) y - matVec A x i) ^ 2 / normSq (A i)) := hi
              _ = frobNormSq A *
                    (normSq (fun j => y j - x j) - normSq (fun j => y' j - x j)) := by
                    rw [← hdrop]
              _ ≤ frobNormSq A * normSq (fun j => y j - x j) := by
                    apply mul_le_mul_of_nonneg_left _ (frobNormSq_nonneg A)
                    linarith [normSq_nonneg (fun j => y' j - x j)]
          have : bound = frobNormSq A * normSq (fun j => y j - x j) := by simp [bound]
          linarith
        | succ m' =>
          obtain ⟨L', hL'len, hL'bd⟩ := ih y' (by omega)
          refine ⟨i :: L', by simp; omega, ?_⟩
          simp only [applySeq]
          have hm1 : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
          have hm2 : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) := by positivity
          have hrem : frobNormSq A * normSq (fun j => y' j - x j) ≤
              ((m' + 1 : ℕ) : ℝ) * bound := by
            have h1 : frobNormSq A * (normSq (fun j => y j - x j) - normSq (fun j => y' j - x j))
                ≥ res0 := by rwa [hdrop]
            have h2 : frobNormSq A * normSq (fun j => y j - x j) =
                ((m' + 2 : ℕ) : ℝ) * bound := by
              simp only [bound, Nat.cast_add, Nat.cast_one]
              field_simp
              ring
            push_cast at h2 ⊢
            linarith
          calc normSq (fun k => matVec A (applySeq A (matVec A x) L' y') k - matVec A x k)
              ≤ frobNormSq A * normSq (fun j => y' j - x j) / ((m' + 1 : ℕ) : ℝ) := hL'bd
            _ ≤ (((m' + 1 : ℕ) : ℝ) * bound) / ((m' + 1 : ℕ) : ℝ) := by
                exact div_le_div_of_nonneg_right hrem hm1.le
            _ = bound := by field_simp
  obtain ⟨L, hlen, hbd⟩ := haux T 0 hT
  refine ⟨L, hlen, ?_⟩
  have h0 : normSq (fun j : Fin n => (0 : Fin n → ℝ) j - x j) = normSq x := normSq_sub_zero x
  rwa [h0] at hbd

/-- Refined deterministic upper bound: `T = ⌈‖A‖_F² / (ε² M²)⌉₊` steps suffice. -/
theorem greedy_upper_bound_frob {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) (x : Fin n → ℝ) {M ε : ℝ}
    (hM : IsOpNormBound A M) (hε_pos : 0 < ε) :
    ∃ L : List (Fin n),
      (L.length : ℝ) < frobNormSq A / (ε ^ 2 * M ^ 2) ∧
      Real.sqrt (normSq (fun k => matVec A (applySeq A (matVec A x) L 0) k - matVec A x k)) ≤
        ε * M * Real.sqrt (normSq x) := by
  have hrows := row_normSq_pos_of_isUnit hA
  have hF_pos : 0 < frobNormSq A :=
    sum_pos (fun i _ => hrows i) ⟨⟨0, hn⟩, mem_univ _⟩
  have hM_pos : 0 < M := by
    have h1 := frobNormSq_le_mul_opNormSq hM
    have h2 : 0 < (n : ℝ) * M ^ 2 := lt_of_lt_of_le hF_pos h1
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hM2 : 0 < M ^ 2 := by nlinarith
    exact lt_of_le_of_ne hM.1 (by intro h; rw [← h] at hM2; norm_num at hM2)
  set r := frobNormSq A / (ε ^ 2 * M ^ 2)
  have hr_pos : 0 < r := by positivity
  set T := Nat.ceil r
  have hT_ge1 : 1 ≤ T := Nat.ceil_pos.mpr hr_pos
  have hr_le_T : r ≤ (T : ℝ) := Nat.le_ceil r
  obtain ⟨L, hlen, hbd⟩ := greedy_telescoping hn hrows x T hT_ge1
  have hlen_lt : (L.length : ℝ) < r := by
    have h1 : (L.length : ℝ) ≤ (T : ℝ) - 1 := by
      have : L.length + 1 ≤ T := hlen
      have : (L.length : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast this
      linarith
    have h2 : (T : ℝ) - 1 < r := by
      have := Nat.ceil_lt_add_one hr_pos.le
      linarith
    linarith
  have hsq : normSq (fun k => matVec A (applySeq A (matVec A x) L 0) k - matVec A x k) ≤
      (ε * M) ^ 2 * normSq x := by
    calc normSq (fun k => matVec A (applySeq A (matVec A x) L 0) k - matVec A x k)
        ≤ frobNormSq A * normSq x / (T : ℝ) := hbd
      _ ≤ frobNormSq A * normSq x / r := by
          apply div_le_div_of_nonneg_left _ hr_pos hr_le_T
          exact mul_nonneg (frobNormSq_nonneg A) (normSq_nonneg x)
      _ = (ε * M) ^ 2 * normSq x := by
          simp only [r]
          field_simp [hF_pos.ne', hε_pos.ne', hM_pos.ne']
  refine ⟨L, hlen_lt, ?_⟩
  calc Real.sqrt (normSq (fun k => matVec A (applySeq A (matVec A x) L 0) k - matVec A x k))
      ≤ Real.sqrt ((ε * M) ^ 2 * normSq x) := Real.sqrt_le_sqrt hsq
    _ = ε * M * Real.sqrt (normSq x) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Headline deterministic upper bound: `K(n, ε) ≤ n / ε²` (in fact strictly less than `n / ε²`)
for all `n ≥ 1` and `ε > 0` (in particular all `0 < ε < 1`). -/
theorem greedy_upper_bound {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) (x : Fin n → ℝ) {M ε : ℝ}
    (hM : IsOpNormBound A M) (hε_pos : 0 < ε) :
    ∃ L : List (Fin n),
      (L.length : ℝ) < (n : ℝ) / ε ^ 2 ∧
      Real.sqrt (normSq (fun k => matVec A (applySeq A (matVec A x) L 0) k - matVec A x k)) ≤
        ε * M * Real.sqrt (normSq x) := by
  obtain ⟨L, hlen, hbd⟩ := greedy_upper_bound_frob hn hA x hM hε_pos
  have hF_le := frobNormSq_le_mul_opNormSq hM
  have hF_pos : 0 < frobNormSq A :=
    sum_pos (fun i _ => row_normSq_pos_of_isUnit hA i) ⟨⟨0, hn⟩, mem_univ _⟩
  have hM2_pos : 0 < M ^ 2 := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    nlinarith
  have hM_ne : M ≠ 0 := fun h => by rw [h] at hM2_pos; norm_num at hM2_pos
  have hε2_pos : 0 < ε ^ 2 := by positivity
  refine ⟨L, lt_of_lt_of_le hlen ?_, hbd⟩
  calc frobNormSq A / (ε ^ 2 * M ^ 2)
      ≤ ((n : ℝ) * M ^ 2) / (ε ^ 2 * M ^ 2) :=
        div_le_div_of_nonneg_right hF_le (by positivity)
    _ = (n : ℝ) / ε ^ 2 := by field_simp [hM_ne, hε2_pos.ne']

/-! ### Part 2: Adversarial lower bound for ANY projection strategy -/

/-- Block-diagonal hard matrix `A` with `m = n / 2` copies of `B = [[p, q], [p, -q]]`
and a `[1]` block if `n` is odd. -/
def hardMatrix (n : ℕ) (p q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    let bi := i.val / 2
    let bj := j.val / 2
    if 2 * bi + 1 < n then
      if bi = bj then
        if i.val % 2 = 0 then
          if j.val % 2 = 0 then p else q
        else
          if j.val % 2 = 0 then p else -q
      else 0
    else
      if i = j then 1 else 0

/-- Hard vector `x`: `(0, 1)` in each 2×2 block, `0` on the leftover odd coordinate. -/
def hardVec (n : ℕ) : Fin n → ℝ :=
  fun i => if 2 * (i.val / 2) + 1 < n ∧ i.val % 2 = 1 then 1 else 0

/-- Explicit inverse of `hardMatrix n p q` when `p ≠ 0` and `q ≠ 0`. -/
noncomputable def hardMatrixInv (n : ℕ) (p q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    let bi := i.val / 2
    let bj := j.val / 2
    if 2 * bi + 1 < n then
      if bi = bj then
        if i.val % 2 = 0 then
          if j.val % 2 = 0 then 1 / (2 * p) else 1 / (2 * p)
        else
          if j.val % 2 = 0 then 1 / (2 * q) else -1 / (2 * q)
      else 0
    else
      if i = j then 1 else 0

lemma hardMatrix_mul_inv (n : ℕ) {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    hardMatrix n p q * hardMatrixInv n p q = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : 2 * (i.val / 2) + 1 < n
  · set b := i.val / 2
    have h0lt : 2 * b < n := by omega
    have h1lt : 2 * b + 1 < n := hi
    let k0 : Fin n := ⟨2 * b, h0lt⟩
    let k1 : Fin n := ⟨2 * b + 1, h1lt⟩
    have hne : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
    have hsum : ∑ k : Fin n, hardMatrix n p q i k * hardMatrixInv n p q k j =
        hardMatrix n p q i k0 * hardMatrixInv n p q k0 j +
        hardMatrix n p q i k1 * hardMatrixInv n p q k1 j := by
      have hp_eq := sum_pair (f := fun k : Fin n => hardMatrix n p q i k * hardMatrixInv n p q k j) hne
      rw [← hp_eq]
      symm
      refine sum_subset (subset_univ _) fun k _ hk => ?_
      have hkb : k.val / 2 ≠ b := by
        intro h
        apply hk
        simp only [mem_insert, mem_singleton]
        by_cases hm : k.val % 2 = 0
        · left; ext; dsimp [k0]; omega
        · right; ext; dsimp [k1]; omega
      simp only [hardMatrix, hi, b, hkb.symm, if_false, if_true, zero_mul]
    rw [hsum]
    by_cases hjb : j.val / 2 = b
    · have hjeq : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
      have hieq : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
      have hk0d : k0.val / 2 = b := by dsimp [k0]; omega
      have hk0m : k0.val % 2 = 0 := by dsimp [k0]; omega
      have hk1d : k1.val / 2 = b := by dsimp [k1]; omega
      have hk1m : k1.val % 2 = 1 := by dsimp [k1]; omega
      have hlt_k0 : 2 * (k0.val / 2) + 1 < n := by omega
      have hlt_k1 : 2 * (k1.val / 2) + 1 < n := by omega
      rcases hieq with hie | hie <;> rcases hjeq with hje | hje
      · have hij : i = j := by ext; omega
        rw [if_pos hij]
        unfold hardMatrix hardMatrixInv
        dsimp only
        rw [if_pos hi, if_pos (by omega : i.val / 2 = k0.val / 2), if_pos hie, if_pos hk0m,
            if_pos hlt_k0, if_pos (by omega : k0.val / 2 = j.val / 2), if_pos hk0m, if_pos hje,
            if_pos hi, if_pos (by omega : i.val / 2 = k1.val / 2), if_pos hie, if_neg (by omega : ¬k1.val % 2 = 0),
            if_pos hlt_k1, if_pos (by omega : k1.val / 2 = j.val / 2), if_neg (by omega : ¬k1.val % 2 = 0), if_pos hje]
        field_simp [hp, hq]; ring
      · have hij : i ≠ j := by intro h; have := congrArg Fin.val h; omega
        rw [if_neg hij]
        unfold hardMatrix hardMatrixInv
        dsimp only
        rw [if_pos hi, if_pos (by omega : i.val / 2 = k0.val / 2), if_pos hie, if_pos hk0m,
            if_pos hlt_k0, if_pos (by omega : k0.val / 2 = j.val / 2), if_pos hk0m, if_neg (by omega : ¬j.val % 2 = 0),
            if_pos hi, if_pos (by omega : i.val / 2 = k1.val / 2), if_pos hie, if_neg (by omega : ¬k1.val % 2 = 0),
            if_pos hlt_k1, if_pos (by omega : k1.val / 2 = j.val / 2), if_neg (by omega : ¬k1.val % 2 = 0), if_neg (by omega : ¬j.val % 2 = 0)]
        field_simp [hp, hq]; ring
      · have hij : i ≠ j := by intro h; have := congrArg Fin.val h; omega
        rw [if_neg hij]
        unfold hardMatrix hardMatrixInv
        dsimp only
        rw [if_pos hi, if_pos (by omega : i.val / 2 = k0.val / 2), if_neg (by omega : ¬i.val % 2 = 0), if_pos hk0m,
            if_pos hlt_k0, if_pos (by omega : k0.val / 2 = j.val / 2), if_pos hk0m, if_pos hje,
            if_pos hi, if_pos (by omega : i.val / 2 = k1.val / 2), if_neg (by omega : ¬i.val % 2 = 0), if_neg (by omega : ¬k1.val % 2 = 0),
            if_pos hlt_k1, if_pos (by omega : k1.val / 2 = j.val / 2), if_neg (by omega : ¬k1.val % 2 = 0), if_pos hje]
        field_simp [hp, hq]; ring
      · have hij : i = j := by ext; omega
        rw [if_pos hij]
        unfold hardMatrix hardMatrixInv
        dsimp only
        rw [if_pos hi, if_pos (by omega : i.val / 2 = k0.val / 2), if_neg (by omega : ¬i.val % 2 = 0), if_pos hk0m,
            if_pos hlt_k0, if_pos (by omega : k0.val / 2 = j.val / 2), if_pos hk0m, if_neg (by omega : ¬j.val % 2 = 0),
            if_pos hi, if_pos (by omega : i.val / 2 = k1.val / 2), if_neg (by omega : ¬i.val % 2 = 0), if_neg (by omega : ¬k1.val % 2 = 0),
            if_pos hlt_k1, if_pos (by omega : k1.val / 2 = j.val / 2), if_neg (by omega : ¬k1.val % 2 = 0), if_neg (by omega : ¬j.val % 2 = 0)]
        field_simp [hp, hq]; ring
    · have hij : i ≠ j := by intro h; apply hjb; rw [← h]
      have h_ne : ¬(i = j) := hij
      simp only [h_ne, ite_false]
      have hk0d : k0.val / 2 = b := by dsimp [k0]; omega
      have hk1d : k1.val / 2 = b := by dsimp [k1]; omega
      have hlt_k0 : 2 * (k0.val / 2) + 1 < n := by omega
      have hlt_k1 : 2 * (k1.val / 2) + 1 < n := by omega
      have h0j : k0.val / 2 ≠ j.val / 2 := by omega
      have h1j : k1.val / 2 ≠ j.val / 2 := by omega
      have h1 : hardMatrixInv n p q k0 j = 0 := by
        unfold hardMatrixInv; dsimp only; rw [if_pos hlt_k0, if_neg h0j]
      have h2 : hardMatrixInv n p q k1 j = 0 := by
        unfold hardMatrixInv; dsimp only; rw [if_pos hlt_k1, if_neg h1j]
      rw [h1, h2]; ring
  · have hsum : ∑ k : Fin n, hardMatrix n p q i k * hardMatrixInv n p q k j =
        hardMatrix n p q i i * hardMatrixInv n p q i j :=
      sum_eq_single i (fun k _ hk => by simp [hardMatrix, hi, Ne.symm hk])
        (fun h => (h (mem_univ i)).elim)
    rw [hsum]
    simp only [hardMatrix, hardMatrixInv, hi, if_false, if_true, one_mul]

lemma hardMatrix_isUnit (n : ℕ) {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    IsUnit (hardMatrix n p q).det :=
  (isUnit_iff_exists_inv).mpr ⟨(hardMatrixInv n p q).det, by
    rw [← Matrix.det_mul, hardMatrix_mul_inv n hp hq, Matrix.det_one]⟩

/-- Squared Euclidean norm of `hardVec n` is `n / 2 = ⌊n/2⌋`. -/
lemma normSq_hardVec (n : ℕ) : normSq (hardVec n) = ((n / 2 : ℕ) : ℝ) := by
  rw [normSq_eq_sum_sq]
  let f : Fin (n / 2) ↪ Fin n :=
    ⟨fun b => ⟨2 * b.val + 1, by omega⟩, fun a b h => by
      have hv : 2 * a.val + 1 = 2 * b.val + 1 := congrArg Fin.val h
      ext; omega⟩
  have hsub : ∑ i : Fin n, (hardVec n i) ^ 2 = ∑ b : Fin (n / 2), (hardVec n (f b)) ^ 2 := by
    rw [← sum_map univ f (fun i => (hardVec n i) ^ 2)]
    symm
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    have : ¬(2 * (i.val / 2) + 1 < n ∧ i.val % 2 = 1) := by
      intro ⟨h1, h2⟩
      apply hi
      refine mem_map.mpr ⟨⟨i.val / 2, Nat.div_lt_of_lt_mul (show i.val < 2 * (n / 2) by omega)⟩,
        mem_univ _, Fin.ext (show 2 * (i.val / 2) + 1 = i.val by omega)⟩
    have hv0 : hardVec n i = 0 := by unfold hardVec; simp [this]
    rw [hv0]; norm_num
  rw [hsub]
  have hone : ∀ b : Fin (n / 2), (hardVec n (f b)) ^ 2 = 1 := fun b => by
    have h1 : 2 * ((f b).val / 2) + 1 < n := by
      change 2 * ((2 * b.val + 1) / 2) + 1 < n
      have hb : b.val < n / 2 := b.isLt
      omega
    have h2 : (f b).val % 2 = 1 := by
      change (2 * b.val + 1) % 2 = 1; omega
    have hv1 : hardVec n (f b) = 1 := by unfold hardVec; simp [h1, h2]
    rw [hv1]; norm_num
  simp [hone]

/-- Helper: decomposing a sum over `Fin n` into `m = n / 2` pairs plus an optional last term. -/
lemma sum_fin_pairs {n : ℕ} (g : Fin n → ℝ) :
    ∑ i : Fin n, g i =
      (∑ b : Fin (n / 2), (g ⟨2 * b.val, by omega⟩ + g ⟨2 * b.val + 1, by omega⟩)) +
      (if h : 2 * (n / 2) < n then g ⟨2 * (n / 2), h⟩ else 0) := by
  let e : (Fin (n / 2) × Bool) ⊕ (Fin (n % 2)) ≃ Fin n :=
    { toFun := fun x => match x with
        | Sum.inl (b, false) => ⟨2 * b.val, by omega⟩
        | Sum.inl (b, true) => ⟨2 * b.val + 1, by omega⟩
        | Sum.inr r => ⟨2 * (n / 2) + r.val, by omega⟩
      invFun := fun i =>
        if h : i.val / 2 < n / 2 then
          Sum.inl (⟨i.val / 2, h⟩, decide (i.val % 2 = 1))
        else
          Sum.inr ⟨i.val - 2 * (n / 2), by omega⟩
      left_inv := fun x => by
        rcases x with ⟨b, flag⟩ | r
        · cases flag
          · have h1 : (2 * b.val) / 2 = b.val := by omega
            have h2 : (2 * b.val) % 2 = 0 := by omega
            simp [h1, h2, b.isLt]
          · have h1 : (2 * b.val + 1) / 2 = b.val := by omega
            have h2 : (2 * b.val + 1) % 2 = 1 := by omega
            simp [h1, h2, b.isLt]
        · have h1 : ¬((2 * (n / 2) + r.val) / 2 < n / 2) := by omega
          simp [h1]
      right_inv := fun i => by
        by_cases h : i.val / 2 < n / 2
        · simp only [h, dite_true]
          by_cases hm : i.val % 2 = 1
          · simp only [hm, decide_true]; ext; dsimp; omega
          · simp only [hm, decide_false]; ext; dsimp; omega
        · simp only [h, dite_false]; ext; dsimp; omega }
  rw [← Equiv.sum_comp e g, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine sum_congr rfl fun b _ => ?_
    simp [e, Fintype.sum_bool, add_comm]
  · have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with hm | hm
    · have hnot : ¬(2 * (n / 2) < n) := by omega
      simp only [hnot, dite_false]
      refine sum_eq_zero fun r _ => ?_
      have := r.isLt; omega
    · have hlt : 2 * (n / 2) < n := by omega
      simp only [hlt, dite_true]
      have huniq : ∀ r : Fin (n % 2), r = ⟨0, by omega⟩ := fun r => by ext; have := r.isLt; omega
      rw [sum_eq_single ⟨0, by omega⟩]
      · simp [e]
      · intro r _ hr; exact (hr (huniq r)).elim
      · intro h; exact (h (mem_univ _)).elim

lemma matVec_hardMatrix_even {n : ℕ} (p q : ℝ) (v : Fin n → ℝ) (b : Fin (n / 2)) :
    matVec (hardMatrix n p q) v ⟨2 * b.val, by omega⟩ =
      p * v ⟨2 * b.val, by omega⟩ + q * v ⟨2 * b.val + 1, by omega⟩ := by
  let k0 : Fin n := ⟨2 * b.val, by omega⟩
  let k1 : Fin n := ⟨2 * b.val + 1, by omega⟩
  have hne : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
  have hsum : dot (hardMatrix n p q k0) v =
      hardMatrix n p q k0 k0 * v k0 + hardMatrix n p q k0 k1 * v k1 := by
    simp only [dot]
    rw [← sum_pair (f := fun k : Fin n => hardMatrix n p q k0 k * v k) hne]
    symm
    refine sum_subset (subset_univ _) fun k _ hk => ?_
    have hk0 : k0.val / 2 = b.val := by dsimp [k0]; omega
    have hlt : 2 * (k0.val / 2) + 1 < n := by omega
    have hkb : k.val / 2 ≠ b.val := by
      intro h; apply hk; simp only [mem_insert, mem_singleton]
      by_cases hm : k.val % 2 = 0
      · left; exact Fin.ext (by dsimp [k0]; omega)
      · right; exact Fin.ext (by dsimp [k1]; omega)
    have h0 : hardMatrix n p q k0 k = 0 := by
      unfold hardMatrix; dsimp only [k0]
      rw [if_pos (by omega), if_neg (by omega)]
    rw [h0, zero_mul]
  have hk0d : k0.val / 2 = b.val := by dsimp [k0]; omega
  have hk0m : k0.val % 2 = 0 := by dsimp [k0]; omega
  have hk1d : k1.val / 2 = b.val := by dsimp [k1]; omega
  have hk1m : k1.val % 2 = 1 := by dsimp [k1]; omega
  have hlt : 2 * b.val + 1 < n := by omega
  change dot (hardMatrix n p q k0) v = p * v k0 + q * v k1
  rw [hsum]
  have h00 : hardMatrix n p q k0 k0 = p := by
    unfold hardMatrix; dsimp only [k0]
    rw [if_pos (by omega), if_pos rfl, if_pos (by omega), if_pos (by omega)]
  have h01 : hardMatrix n p q k0 k1 = q := by
    unfold hardMatrix; dsimp only [k0, k1]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega)]
  rw [h00, h01]

lemma matVec_hardMatrix_odd {n : ℕ} (p q : ℝ) (v : Fin n → ℝ) (b : Fin (n / 2)) :
    matVec (hardMatrix n p q) v ⟨2 * b.val + 1, by omega⟩ =
      p * v ⟨2 * b.val, by omega⟩ - q * v ⟨2 * b.val + 1, by omega⟩ := by
  let k0 : Fin n := ⟨2 * b.val, by omega⟩
  let k1 : Fin n := ⟨2 * b.val + 1, by omega⟩
  have hne : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
  have hsum : dot (hardMatrix n p q k1) v =
      hardMatrix n p q k1 k0 * v k0 + hardMatrix n p q k1 k1 * v k1 := by
    simp only [dot]
    rw [← sum_pair (f := fun k : Fin n => hardMatrix n p q k1 k * v k) hne]
    symm
    refine sum_subset (subset_univ _) fun k _ hk => ?_
    have hk1 : k1.val / 2 = b.val := by dsimp [k1]; omega
    have hlt : 2 * (k1.val / 2) + 1 < n := by omega
    have hkb : k.val / 2 ≠ b.val := by
      intro h; apply hk; simp only [mem_insert, mem_singleton]
      by_cases hm : k.val % 2 = 0
      · left; exact Fin.ext (by dsimp [k0]; omega)
      · right; exact Fin.ext (by dsimp [k1]; omega)
    have h0 : hardMatrix n p q k1 k = 0 := by
      unfold hardMatrix; dsimp only [k1]
      rw [if_pos (by omega), if_neg (by omega)]
    rw [h0, zero_mul]
  have hk0d : k0.val / 2 = b.val := by dsimp [k0]; omega
  have hk0m : k0.val % 2 = 0 := by dsimp [k0]; omega
  have hk1d : k1.val / 2 = b.val := by dsimp [k1]; omega
  have hk1m : k1.val % 2 = 1 := by dsimp [k1]; omega
  have hlt : 2 * b.val + 1 < n := by omega
  change dot (hardMatrix n p q k1) v = p * v k0 - q * v k1
  rw [hsum]
  have h10 : hardMatrix n p q k1 k0 = p := by
    unfold hardMatrix; dsimp only [k0, k1]
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
  have h11 : hardMatrix n p q k1 k1 = -q := by
    unfold hardMatrix; dsimp only [k1]
    rw [if_pos (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)]
  rw [h10, h11]; ring

lemma matVec_hardMatrix_last {n : ℕ} (p q : ℝ) (v : Fin n → ℝ) (h : 2 * (n / 2) < n) :
    matVec (hardMatrix n p q) v ⟨2 * (n / 2), h⟩ = v ⟨2 * (n / 2), h⟩ := by
  let kl : Fin n := ⟨2 * (n / 2), h⟩
  have hnot : ¬(2 * (kl.val / 2) + 1 < n) := by dsimp [kl]; omega
  change dot (hardMatrix n p q kl) v = v kl
  simp only [dot]
  rw [sum_eq_single kl]
  · simp [hardMatrix, hnot]
  · intro k _ hk; simp [hardMatrix, hnot, Ne.symm hk]
  · intro h'; exact (h' (mem_univ kl)).elim

/-- Exact operator norm bound `‖hardMatrix n p q‖² ≤ 1 + c` (in fact equality when `n ≥ 2`),
where `p² = (1 + c)/2`, `q² = (1 - c)/2`, and `0 ≤ c ≤ 1`. -/
lemma hardMatrix_opNormBound (n : ℕ) {c p q : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : p ^ 2 = (1 + c) / 2) (hq : q ^ 2 = (1 - c) / 2) :
    IsOpNormBound (hardMatrix n p q) (Real.sqrt (1 + c)) := by
  refine ⟨Real.sqrt_nonneg _, fun v => ?_⟩
  rw [Real.sq_sqrt (by linarith)]
  rw [normSq_eq_sum_sq, normSq_eq_sum_sq]
  rw [sum_fin_pairs (fun i => (matVec (hardMatrix n p q) v i) ^ 2)]
  rw [sum_fin_pairs (fun i => (v i) ^ 2)]
  rw [mul_add]
  apply add_le_add
  · rw [Finset.mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [matVec_hardMatrix_even, matVec_hardMatrix_odd]
    have hq_le_p : q ^ 2 ≤ p ^ 2 := by linarith
    nlinarith [sq_nonneg (v ⟨2 * b.val, by omega⟩), sq_nonneg (v ⟨2 * b.val + 1, by omega⟩)]
  · split_ifs with h
    · rw [matVec_hardMatrix_last]
      nlinarith [sq_nonneg (v ⟨2 * (n / 2), h⟩)]
    · simp

/-- Tightness: `‖hardMatrix n p q‖² = 1 + c` for `n ≥ 2` (attained at `e_0`). -/
lemma hardMatrix_opNorm_exact {n : ℕ} (hn : 2 ≤ n) {c p q : ℝ}
    (hp : p ^ 2 = (1 + c) / 2) (hq : q ^ 2 = (1 - c) / 2) :
    normSq (matVec (hardMatrix n p q) (Pi.single ⟨0, Nat.lt_of_lt_of_le (by norm_num) hn⟩ 1)) =
      (1 + c) * normSq (Pi.single ⟨0, Nat.lt_of_lt_of_le (by norm_num) hn⟩ 1) := by
  let e0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (by norm_num) hn⟩
  have h1 : ∑ i : Fin n, (Pi.single (M := fun _ : Fin n => ℝ) e0 1 i) ^ 2 = 1 := by
    rw [← normSq_eq_sum_sq]; simp [normSq, dot, Pi.single_apply]
  rw [normSq_eq_sum_sq, normSq_eq_sum_sq, h1, mul_one, sum_fin_pairs]
  let b0 : Fin (n / 2) := ⟨0, Nat.div_pos hn (by norm_num)⟩
  have hpair : ∑ b : Fin (n / 2),
      ((matVec (hardMatrix n p q) (Pi.single ⟨0, by omega⟩ 1) ⟨2 * b.val, by omega⟩) ^ 2 +
       (matVec (hardMatrix n p q) (Pi.single ⟨0, by omega⟩ 1) ⟨2 * b.val + 1, by omega⟩) ^ 2) =
      2 * p ^ 2 := by
    rw [sum_eq_single b0]
    · rw [matVec_hardMatrix_even, matVec_hardMatrix_odd]
      simp [b0, Pi.single_apply]; ring
    · intro b _ hb
      have hb0 : 2 * b.val ≠ 0 := by intro h; apply hb; ext; dsimp [b0]; omega
      have hb1 : 2 * b.val + 1 ≠ 0 := by omega
      rw [matVec_hardMatrix_even, matVec_hardMatrix_odd]
      simp [Pi.single_apply, hb0, hb1, Fin.ext_iff]
    · intro h; exact (h (mem_univ b0)).elim
  rw [hpair]
  have hlast : (if h : 2 * (n / 2) < n then
      (matVec (hardMatrix n p q) (Pi.single ⟨0, by omega⟩ 1) ⟨2 * (n / 2), h⟩) ^ 2 else 0) = 0 := by
    split_ifs with h
    · rw [matVec_hardMatrix_last]
      have hne : 2 * (n / 2) ≠ 0 := by
        have hpos : 0 < n / 2 := Nat.div_pos hn (by norm_num)
        omega
      simp [Pi.single_apply, hne, Fin.ext_iff]
    · rfl
  rw [hlast, add_zero, hp]
  ring

/-- Number of projections in list `L` that target block `b`. -/
def blockCount {n : ℕ} (b : Fin (n / 2)) (L : List (Fin n)) : ℕ :=
  L.countP (fun i => i.val / 2 == b.val)

lemma sum_blockCount_le {n : ℕ} (L : List (Fin n)) :
    ∑ b : Fin (n / 2), blockCount b L ≤ L.length := by
  induction L with
  | nil => simp [blockCount]
  | cons a rest ih =>
    have hsplit : ∑ b : Fin (n / 2), blockCount b (a :: rest) =
        (∑ b : Fin (n / 2), if a.val / 2 = b.val then 1 else 0) +
        ∑ b : Fin (n / 2), blockCount b rest := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      simp only [blockCount, List.countP_cons, beq_iff_eq]
      split_ifs <;> omega
    rw [hsplit]
    have hle1 : (∑ b : Fin (n / 2), if a.val / 2 = b.val then (1 : ℕ) else 0) ≤ 1 := by
      by_cases ha : a.val / 2 < n / 2
      · rw [sum_eq_single ⟨a.val / 2, ha⟩]
        · simp
        · intro b _ hb; simp only [ite_eq_right_iff]; intro h; exact (hb (Fin.ext h.symm)).elim
        · intro h; exact (h (mem_univ _)).elim
      · have h0 : ∀ b : Fin (n / 2), a.val / 2 ≠ b.val := by intro b h; omega
        simp [h0]
    simp only [List.length_cons]
    omega

/-- Invariant for the 2×2 block error `e = (e0, e1)` after `k` projections onto
the rows of `B = [[p, q], [p, -q]]`:
- If `k = 0`: `e = (0, -1)`.
- If `k ≥ 1`: there exists `t ∈ ℝ` with `|t| ≥ p * c^{k-1}` such that
  `e = (-q * t, p * t)` or `e = (q * t, p * t)`. -/
def BlockInvariant (c p q : ℝ) (k : ℕ) (e0 e1 : ℝ) : Prop :=
  (k = 0 ∧ e0 = 0 ∧ e1 = -1) ∨
  (1 ≤ k ∧ ∃ t : ℝ, p * c ^ (k - 1) ≤ |t| ∧
    ((e0 = -q * t ∧ e1 = p * t) ∨ (e0 = q * t ∧ e1 = p * t)))

/-- A single projection in a 2×2 block preserves `BlockInvariant` with `k ↦ k + 1`. -/
lemma blockInvariant_step {c p q : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp_pos : 0 < p) (hpq : p ^ 2 + q ^ 2 = 1) (hdif : p ^ 2 - q ^ 2 = c)
    {k : ℕ} {e0 e1 : ℝ} (hinv : BlockInvariant c p q k e0 e1) (isOdd : Bool) :
    let s : ℝ := if isOdd then -1 else 1
    let alpha := p * e0 + s * q * e1
    BlockInvariant c p q (k + 1) (e0 - alpha * p) (e1 - alpha * (s * q)) := by
  intro s alpha
  right
  refine ⟨by omega, ?_⟩
  rcases hinv with ⟨rfl, rfl, rfl⟩ | ⟨hk, t, ht, hor⟩
  · -- First projection: from (0, -1)
    cases isOdd
    · refine ⟨-p, ?_, Or.inl ?_⟩
      · simp [abs_neg, abs_of_pos hp_pos]
      · simp only [s, alpha, Bool.false_eq_true, if_false]
        constructor <;> nlinarith
    · refine ⟨-p, ?_, Or.inr ?_⟩
      · simp [abs_neg, abs_of_pos hp_pos]
      · simp only [s, alpha, if_true]
        constructor <;> nlinarith
  · -- Subsequent projection: same line preserves |t|, switch multiplies by c
    have hpow : p * c ^ k = c * (p * c ^ (k - 1)) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hle_t : c * (p * c ^ (k - 1)) ≤ |t| := by
      calc c * (p * c ^ (k - 1))
          ≤ 1 * |t| := mul_le_mul hc1 ht (by positivity) (by linarith)
        _ = |t| := one_mul _
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases isOdd
      · -- Same line (-q, p), row 0 (p, q)
        refine ⟨t, ?_, Or.inl ?_⟩
        · calc p * c ^ k = c * (p * c ^ (k - 1)) := hpow
            _ ≤ |t| := hle_t
        · simp only [s, alpha, Bool.false_eq_true, ite_false]
          constructor <;> ring
      · -- Switch line (-q, p) -> (q, p), row 1 (p, -q)
        refine ⟨c * t, ?_, Or.inr ?_⟩
        · rw [abs_mul, abs_of_nonneg hc0]
          calc p * c ^ k = c * (p * c ^ (k - 1)) := hpow
            _ ≤ c * |t| := mul_le_mul_of_nonneg_left ht hc0
        · simp only [s, alpha, ite_true]
          constructor
          · calc -q * t - (p * (-q * t) + -1 * q * (p * t)) * p
                = -q * t + 2 * p ^ 2 * q * t := by ring
              _ = q * (2 * p ^ 2 - 1) * t := by ring
              _ = q * (c * t) := by rw [show 2 * p ^ 2 - 1 = c by linarith]; ring
          · calc p * t - (p * (-q * t) + -1 * q * (p * t)) * (-1 * q)
                = p * t - 2 * q ^ 2 * p * t := by ring
              _ = p * (1 - 2 * q ^ 2) * t := by ring
              _ = p * (c * t) := by rw [show 1 - 2 * q ^ 2 = c by linarith]; ring
    · cases isOdd
      · -- Switch line (q, p) -> (-q, p), row 0 (p, q)
        refine ⟨c * t, ?_, Or.inl ?_⟩
        · rw [abs_mul, abs_of_nonneg hc0]
          calc p * c ^ k = c * (p * c ^ (k - 1)) := hpow
            _ ≤ c * |t| := mul_le_mul_of_nonneg_left ht hc0
        · simp only [s, alpha, Bool.false_eq_true, ite_false]
          constructor
          · calc q * t - (p * (q * t) + 1 * q * (p * t)) * p
                = q * t - 2 * p ^ 2 * q * t := by ring
              _ = -q * (2 * p ^ 2 - 1) * t := by ring
              _ = -q * (c * t) := by rw [show 2 * p ^ 2 - 1 = c by linarith]; ring
          · calc p * t - (p * (q * t) + 1 * q * (p * t)) * (1 * q)
                = p * t - 2 * q ^ 2 * p * t := by ring
              _ = p * (1 - 2 * q ^ 2) * t := by ring
              _ = p * (c * t) := by rw [show 1 - 2 * q ^ 2 = c by linarith]; ring
      · -- Same line (q, p), row 1 (p, -q)
        refine ⟨t, ?_, Or.inr ?_⟩
        · calc p * c ^ k = c * (p * c ^ (k - 1)) := hpow
            _ ≤ |t| := hle_t
        · simp only [s, alpha, ite_true]
          constructor <;> ring

/-- Exact residual lower bound on a single 2×2 block under `BlockInvariant`. -/
lemma blockInvariant_residual_ge {c p q : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp_pos : 0 < p)
    (hp : p ^ 2 = (1 + c) / 2) (hq : q ^ 2 = (1 - c) / 2)
    {k : ℕ} {e0 e1 : ℝ} (hinv : BlockInvariant c p q k e0 e1) :
    (1 - c) * c ^ (2 * k) ≤ (p * e0 + q * e1) ^ 2 + (p * e0 - q * e1) ^ 2 := by
  rcases hinv with ⟨rfl, rfl, rfl⟩ | ⟨hk, t, ht, hor⟩
  · simp; linarith
  · have hres : (p * e0 + q * e1) ^ 2 + (p * e0 - q * e1) ^ 2 = 4 * p ^ 2 * q ^ 2 * t ^ 2 := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    have ht2 : p ^ 2 * c ^ (2 * (k - 1)) ≤ t ^ 2 := by
      have hnn : 0 ≤ p * c ^ (k - 1) := mul_nonneg hp_pos.le (pow_nonneg hc0 _)
      have h1 := pow_le_pow_left₀ hnn ht 2
      rw [sq_abs] at h1
      calc p ^ 2 * c ^ (2 * (k - 1))
          = (p * c ^ (k - 1)) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm (k - 1) 2]
        _ ≤ t ^ 2 := h1
    have hpow2 : c ^ (2 * k) = c ^ 2 * c ^ (2 * (k - 1)) := by
      have : 2 * k = 2 + 2 * (k - 1) := by omega
      rw [this, pow_add]
    have hcoeff : c ^ 2 ≤ (1 + c) ^ 2 / 2 := by nlinarith
    rw [hres]
    calc (1 - c) * c ^ (2 * k)
        = (1 - c) * c ^ 2 * c ^ (2 * (k - 1)) := by rw [hpow2]; ring
      _ ≤ (1 - c) * ((1 + c) ^ 2 / 2) * c ^ (2 * (k - 1)) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc0 _)
          exact mul_le_mul_of_nonneg_left hcoeff (by linarith)
      _ = 4 * p ^ 2 * q ^ 2 * (p ^ 2 * c ^ (2 * (k - 1))) := by
          rw [hp, hq]; ring
      _ ≤ 4 * p ^ 2 * q ^ 2 * t ^ 2 := by
          apply mul_le_mul_of_nonneg_left ht2
          have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
          have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
          positivity

/-- A projection onto row `i` of `hardMatrix n p q` preserves `BlockInvariant` on every block:
it advances the targeted block `b` by 1 and leaves all other blocks unchanged. -/
lemma projStep_preserves_blockInvariant {n : ℕ} {c p q : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp_pos : 0 < p)
    (hp : p ^ 2 = (1 + c) / 2) (hq : q ^ 2 = (1 - c) / 2)
    (i : Fin n) (y : Fin n → ℝ) (L : List (Fin n))
    (hinv : ∀ b : Fin (n / 2), BlockInvariant c p q (blockCount b L)
      (y ⟨2 * b.val, by omega⟩ - hardVec n ⟨2 * b.val, by omega⟩)
      (y ⟨2 * b.val + 1, by omega⟩ - hardVec n ⟨2 * b.val + 1, by omega⟩)) :
    let y' := projStep (hardMatrix n p q) (matVec (hardMatrix n p q) (hardVec n)) i y
    ∀ b : Fin (n / 2), BlockInvariant c p q (blockCount b (i :: L))
      (y' ⟨2 * b.val, by omega⟩ - hardVec n ⟨2 * b.val, by omega⟩)
      (y' ⟨2 * b.val + 1, by omega⟩ - hardVec n ⟨2 * b.val + 1, by omega⟩) := by
  intro y' b
  have hpq : p ^ 2 + q ^ 2 = 1 := by linarith
  have hdif : p ^ 2 - q ^ 2 = c := by linarith
  set k0 : Fin n := ⟨2 * b.val, by omega⟩
  set k1 : Fin n := ⟨2 * b.val + 1, by omega⟩
  by_cases hib : i.val / 2 = b.val
  · -- Projection hits block b
    have hcnt : blockCount b (i :: L) = blockCount b L + 1 := by
      simp [blockCount, List.countP_cons, hib]
    rw [hcnt]
    have hlt_i : 2 * (i.val / 2) + 1 < n := by omega
    have hrow_nsq : normSq (hardMatrix n p q i) = 1 := by
      rw [normSq_eq_sum_sq, sum_fin_pairs]
      have hp_sum : ∑ b' : Fin (n / 2),
          ((hardMatrix n p q i ⟨2 * b'.val, by omega⟩) ^ 2 +
           (hardMatrix n p q i ⟨2 * b'.val + 1, by omega⟩) ^ 2) = p ^ 2 + q ^ 2 := by
        rw [sum_eq_single b]
        · have hk0d : k0.val / 2 = b.val := by dsimp [k0]; omega
          have hk0m : k0.val % 2 = 0 := by dsimp [k0]; omega
          have hk1d : k1.val / 2 = b.val := by dsimp [k1]; omega
          have hk1m : k1.val % 2 = 1 := by dsimp [k1]; omega
          change (hardMatrix n p q i k0) ^ 2 + (hardMatrix n p q i k1) ^ 2 = p ^ 2 + q ^ 2
          unfold hardMatrix
          dsimp only
          rw [if_pos hlt_i, if_pos (by omega : i.val / 2 = k0.val / 2),
              if_pos hlt_i, if_pos (by omega : i.val / 2 = k1.val / 2)]
          by_cases hm : i.val % 2 = 0
          · rw [if_pos hm, if_pos hk0m, if_pos hm, if_neg (by omega : ¬k1.val % 2 = 0)]
          · rw [if_neg hm, if_pos hk0m, if_neg hm, if_neg (by omega : ¬k1.val % 2 = 0)]; ring
        · intro b' _ hb'
          have hne : i.val / 2 ≠ (⟨2 * b'.val, by omega⟩ : Fin n).val / 2 := by
            dsimp; intro h; apply hb'; ext; omega
          have hne1 : i.val / 2 ≠ (⟨2 * b'.val + 1, by omega⟩ : Fin n).val / 2 := by
            dsimp; intro h; apply hb'; ext; omega
          unfold hardMatrix
          dsimp only
          rw [if_pos hlt_i, if_neg hne, if_pos hlt_i, if_neg hne1]
          ring
        · intro h; exact (h (mem_univ b)).elim
      have hlast : (if h : 2 * (n / 2) < n then
          (hardMatrix n p q i ⟨2 * (n / 2), h⟩) ^ 2 else 0) = 0 := by
        split_ifs with h
        · have hne : i.val / 2 ≠ (⟨2 * (n / 2), h⟩ : Fin n).val / 2 := by dsimp; omega
          unfold hardMatrix; dsimp only
          rw [if_pos hlt_i, if_neg hne]; ring
        · rfl
      rw [hp_sum, hlast, add_zero, hpq]
    have hdot_eq : dot (hardMatrix n p q i) y - matVec (hardMatrix n p q) (hardVec n) i =
        p * (y k0 - hardVec n k0) +
        (if i.val % 2 = 1 then -1 else 1) * q * (y k1 - hardVec n k1) := by
      change matVec (hardMatrix n p q) y i - matVec (hardMatrix n p q) (hardVec n) i = _
      by_cases hm : i.val % 2 = 1
      · have hieq : i = k1 := by ext; dsimp [k1]; omega
        rw [if_pos hm, hieq, matVec_hardMatrix_odd, matVec_hardMatrix_odd]; ring
      · have hieq : i = k0 := by ext; dsimp [k0]; omega
        rw [if_neg hm, hieq, matVec_hardMatrix_even, matVec_hardMatrix_even]; ring
    have hstep := blockInvariant_step hc0 hc1 hp_pos hpq hdif (hinv b) (decide (i.val % 2 = 1))
    by_cases hm : i.val % 2 = 1
    · have hk0d : k0.val / 2 = b.val := by dsimp [k0]; omega
      have hk0m : k0.val % 2 = 0 := by dsimp [k0]; omega
      have hk1d : k1.val / 2 = b.val := by dsimp [k1]; omega
      have hk1m : k1.val % 2 = 1 := by dsimp [k1]; omega
      have hAi0 : hardMatrix n p q i k0 = p := by
        have hk0m : k0.val % 2 = 0 := by dsimp [k0]; omega
        unfold hardMatrix; dsimp only
        rw [if_pos hlt_i, if_pos (by omega : i.val / 2 = k0.val / 2), if_neg (by omega : ¬i.val % 2 = 0), if_pos hk0m]
      have hAi1 : hardMatrix n p q i k1 = -q := by
        have hk1m : ¬k1.val % 2 = 0 := by dsimp [k1]; omega
        unfold hardMatrix; dsimp only
        rw [if_pos hlt_i, if_pos (by omega : i.val / 2 = k1.val / 2), if_neg (by omega : ¬i.val % 2 = 0), if_neg hk1m]
      have he0 : y' k0 - hardVec n k0 =
          (y k0 - hardVec n k0) -
          (p * (y k0 - hardVec n k0) + (-1) * q * (y k1 - hardVec n k1)) * p := by
        simp only [y', projStep, hrow_nsq, div_one, hdot_eq, hm, if_true, hAi0]; ring
      have he1 : y' k1 - hardVec n k1 =
          (y k1 - hardVec n k1) -
          (p * (y k0 - hardVec n k0) + (-1) * q * (y k1 - hardVec n k1)) * ((-1) * q) := by
        simp only [y', projStep, hrow_nsq, div_one, hdot_eq, hm, if_true, hAi1]; ring
      rw [he0, he1]
      simpa [hm] using hstep
    · have hk0d : k0.val / 2 = b.val := by dsimp [k0]; omega
      have hk0m : k0.val % 2 = 0 := by dsimp [k0]; omega
      have hk1d : k1.val / 2 = b.val := by dsimp [k1]; omega
      have hk1m : k1.val % 2 = 1 := by dsimp [k1]; omega
      have hAi0 : hardMatrix n p q i k0 = p := by
        have hm0 : i.val % 2 = 0 := by omega
        have hk0m : k0.val % 2 = 0 := by dsimp [k0]; omega
        unfold hardMatrix; dsimp only
        rw [if_pos hlt_i, if_pos (by omega : i.val / 2 = k0.val / 2), if_pos hm0, if_pos hk0m]
      have hAi1 : hardMatrix n p q i k1 = q := by
        have hm0 : i.val % 2 = 0 := by omega
        have hk1m : ¬k1.val % 2 = 0 := by dsimp [k1]; omega
        unfold hardMatrix; dsimp only
        rw [if_pos hlt_i, if_pos (by omega : i.val / 2 = k1.val / 2), if_pos hm0, if_neg hk1m]
      have he0 : y' k0 - hardVec n k0 =
          (y k0 - hardVec n k0) -
          (p * (y k0 - hardVec n k0) + 1 * q * (y k1 - hardVec n k1)) * p := by
        simp only [y', projStep, hrow_nsq, div_one, hdot_eq, hm, if_false, hAi0]; ring
      have he1 : y' k1 - hardVec n k1 =
          (y k1 - hardVec n k1) -
          (p * (y k0 - hardVec n k0) + 1 * q * (y k1 - hardVec n k1)) * (1 * q) := by
        simp only [y', projStep, hrow_nsq, div_one, hdot_eq, hm, if_false, hAi1]; ring
      rw [he0, he1]
      simpa [hm] using hstep
  · -- Projection targets a different block (or the leftover odd coordinate)
    have hcnt : blockCount b (i :: L) = blockCount b L := by
      simp [blockCount, List.countP_cons, hib]
    rw [hcnt]
    have hAi0 : hardMatrix n p q i k0 = 0 := by
      have hk0d : k0.val / 2 = b.val := by dsimp [k0]; omega
      by_cases hlt_i : 2 * (i.val / 2) + 1 < n
      · simp [hardMatrix, hlt_i, hk0d, hib]
      · have hne : i ≠ k0 := by intro h; apply hib; rw [h]; exact hk0d
        simp [hardMatrix, hlt_i, hne]
    have hAi1 : hardMatrix n p q i k1 = 0 := by
      have hk1d : k1.val / 2 = b.val := by dsimp [k1]; omega
      by_cases hlt_i : 2 * (i.val / 2) + 1 < n
      · simp [hardMatrix, hlt_i, hk1d, hib]
      · have hne : i ≠ k1 := by intro h; apply hib; rw [h]; exact hk1d
        simp [hardMatrix, hlt_i, hne]
    have he0 : y' k0 = y k0 := by simp [y', projStep, hAi0]
    have he1 : y' k1 = y k1 := by simp [y', projStep, hAi1]
    rw [he0, he1]
    exact hinv b

lemma applySeq_preserves_blockInvariant {n : ℕ} {c p q : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp_pos : 0 < p)
    (hp : p ^ 2 = (1 + c) / 2) (hq : q ^ 2 = (1 - c) / 2)
    (L : List (Fin n)) (y : Fin n → ℝ) (acc : List (Fin n))
    (hinv : ∀ b : Fin (n / 2), BlockInvariant c p q (blockCount b acc)
      (y ⟨2 * b.val, by omega⟩ - hardVec n ⟨2 * b.val, by omega⟩)
      (y ⟨2 * b.val + 1, by omega⟩ - hardVec n ⟨2 * b.val + 1, by omega⟩)) :
    let y' := applySeq (hardMatrix n p q) (matVec (hardMatrix n p q) (hardVec n)) L y
    ∀ b : Fin (n / 2), BlockInvariant c p q (blockCount b (L.reverse ++ acc))
      (y' ⟨2 * b.val, by omega⟩ - hardVec n ⟨2 * b.val, by omega⟩)
      (y' ⟨2 * b.val + 1, by omega⟩ - hardVec n ⟨2 * b.val + 1, by omega⟩) := by
  induction L generalizing y acc with
  | nil => simpa [applySeq] using hinv
  | cons i rest ih =>
    simp only [applySeq, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih _ (i :: acc) (projStep_preserves_blockInvariant hc0 hc1 hp_pos hp hq i y acc hinv)

/-- Convexity lower bound (Jensen on `t ↦ exp((2 log c) * t)`):
`∑_{b < m} c^{2 k_b} ≥ m * c^{2 (∑ k_b) / m} ≥ m * c^{2 k / m}`. -/
lemma jensen_pow_bound {m : ℕ} (hm : 0 < m) {c : ℝ} (hc_pos : 0 < c) (hc1 : c ≤ 1)
    (ks : Fin m → ℕ) {k : ℕ} (hsum : ∑ b : Fin m, ks b ≤ k) :
    (m : ℝ) * c ^ ((2 * (k : ℝ)) / (m : ℝ)) ≤ ∑ b : Fin m, c ^ (2 * ks b) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => Real.exp (2 * Real.log c * t)) :=
    convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (2 * Real.log c))
  have hj := hconv.map_sum_le (t := (univ : Finset (Fin m)))
    (w := fun _ => (1 : ℝ) / (m : ℝ))
    (p := fun b => (ks b : ℝ))
    (fun _ _ => by positivity)
    (by simp [hm_pos.ne'])
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  have hsum_eq : ∑ b : Fin m, ((1 : ℝ) / (m : ℝ)) * (ks b : ℝ) =
      (∑ b : Fin m, (ks b : ℝ)) / (m : ℝ) := by
    rw [← Finset.mul_sum]; ring
  rw [hsum_eq] at hj
  have hpow_eq : ∀ b : Fin m,
      Real.exp (2 * Real.log c * (ks b : ℝ)) = c ^ (2 * ks b) := fun b => by
    have : 2 * Real.log c * (ks b : ℝ) = ((2 * ks b : ℕ) : ℝ) * Real.log c := by
      push_cast; ring
    rw [this, Real.exp_nat_mul, Real.exp_log hc_pos]
  have hrhs_eq : ∑ b : Fin m, ((1 : ℝ) / (m : ℝ)) * Real.exp (2 * Real.log c * (ks b : ℝ)) =
      (∑ b : Fin m, c ^ (2 * ks b)) / (m : ℝ) := by
    rw [← Finset.mul_sum]
    simp_rw [hpow_eq]; ring
  rw [hrhs_eq] at hj
  have hmono : Real.exp (2 * Real.log c * ((k : ℝ) / (m : ℝ))) ≤
      Real.exp (2 * Real.log c * ((∑ b : Fin m, (ks b : ℝ)) / (m : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hlog_nonpos : Real.log c ≤ 0 := Real.log_nonpos hc_pos.le hc1
    have hsum_r : (∑ b : Fin m, (ks b : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hsum
    have hdiv : (∑ b : Fin m, (ks b : ℝ)) / (m : ℝ) ≤ (k : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right hsum_r hm_pos.le
    nlinarith
  have hcpow : c ^ ((2 * (k : ℝ)) / (m : ℝ)) =
      Real.exp (2 * Real.log c * ((k : ℝ) / (m : ℝ))) := by
    rw [Real.rpow_def_of_pos hc_pos]; congr 1; ring
  have hdiv_le : c ^ ((2 * (k : ℝ)) / (m : ℝ)) ≤
      (∑ b : Fin m, c ^ (2 * ks b)) / (m : ℝ) := by
    rw [hcpow]; exact le_trans hmono hj
  calc (m : ℝ) * c ^ ((2 * (k : ℝ)) / (m : ℝ))
      ≤ (m : ℝ) * ((∑ b : Fin m, c ^ (2 * ks b)) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv_le hm_pos.le
    _ = ∑ b : Fin m, c ^ (2 * ks b) := by field_simp [hm_pos.ne']

/-- Headline adversarial lower bound: for every `n ≥ 2` and `0 < ε ≤ 1/4`, there exist an
invertible matrix `A` (with exact operator norm `√(1 + c)`) and a vector `x` such that ANY
sequence `L` of orthogonal projections onto hyperplanes of `A y = A x` achieving
`‖A y - A x‖ ≤ ε * ‖A‖ * ‖x‖` must satisfy
`(log 4 / 96) * (n / ε²) ≤ L.length`. -/
theorem adversarial_lower_bound {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (M : ℝ),
      IsUnit A.det ∧
      IsOpNormBound A M ∧
      (∀ L : List (Fin n),
        Real.sqrt (normSq (fun k => matVec A (applySeq A (matVec A x) L 0) k - matVec A x k)) ≤
          ε * M * Real.sqrt (normSq x) →
        (Real.log 4 / 96) * ((n : ℝ) / ε ^ 2) ≤ (L.length : ℝ)) := by
  set c : ℝ := 1 - 8 * ε ^ 2
  have hc_ge_half : 1 / 2 ≤ c := by simp only [c]; nlinarith
  have hc_pos : 0 < c := by linarith
  have hc_lt_one : c < 1 := by simp only [c]; nlinarith
  set p : ℝ := Real.sqrt ((1 + c) / 2)
  set q : ℝ := Real.sqrt ((1 - c) / 2)
  have hp_pos : 0 < p := Real.sqrt_pos.mpr (by linarith)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have hp_sq : p ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
  have hq_sq : q ^ 2 = (1 - c) / 2 := Real.sq_sqrt (by linarith)
  set A := hardMatrix n p q
  set x := hardVec n
  set M := Real.sqrt (1 + c)
  refine ⟨A, x, M, hardMatrix_isUnit n hp_pos.ne' hq_pos.ne',
    hardMatrix_opNormBound n hc_pos.le hc_lt_one.le hp_sq hq_sq, ?_⟩
  intro L hacc
  set m : ℕ := n / 2
  have hm_pos : 0 < m := by omega
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  set y := applySeq A (matVec A x) L 0
  -- 1. Block invariant holds initially for y = 0, acc = []
  have hinit : ∀ b : Fin m, BlockInvariant c p q (blockCount b [])
      ((0 : Fin n → ℝ) ⟨2 * b.val, by omega⟩ - x ⟨2 * b.val, by omega⟩)
      ((0 : Fin n → ℝ) ⟨2 * b.val + 1, by omega⟩ - x ⟨2 * b.val + 1, by omega⟩) := fun b => by
    left
    have h0m : (2 * b.val) % 2 = 0 := by omega
    have h1m : (2 * b.val + 1) % 2 = 1 := by omega
    have h1lt : 2 * ((2 * b.val + 1) / 2) + 1 < n := by omega
    simp [blockCount, x, hardVec, h0m, h1m, h1lt]
  have hinv := applySeq_preserves_blockInvariant hc_pos.le hc_lt_one.le hp_pos hp_sq hq_sq
    L 0 [] hinit
  simp only [List.append_nil] at hinv
  have hcnt_rev : ∀ b : Fin m, blockCount b L.reverse = blockCount b L := fun b => by
    simp [blockCount, List.countP_reverse]
  -- 2. Residual lower bound via block decomposition and Jensen
  have hres_ge : (m : ℝ) * (1 - c) * c ^ ((2 * (L.length : ℝ)) / (m : ℝ)) ≤
      normSq (fun k => matVec A y k - matVec A x k) := by
    rw [normSq_eq_sum_sq, sum_fin_pairs]
    have hlast_nn : 0 ≤ (if h : 2 * m < n then
        (matVec A y ⟨2 * m, h⟩ - matVec A x ⟨2 * m, h⟩) ^ 2 else 0) := by
      split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    have hpair_ge : (m : ℝ) * (1 - c) * c ^ ((2 * (L.length : ℝ)) / (m : ℝ)) ≤
        ∑ b : Fin m,
          ((matVec A y ⟨2 * b.val, by omega⟩ - matVec A x ⟨2 * b.val, by omega⟩) ^ 2 +
           (matVec A y ⟨2 * b.val + 1, by omega⟩ - matVec A x ⟨2 * b.val + 1, by omega⟩) ^ 2) := by
      have hterm : ∀ b : Fin m,
          (1 - c) * c ^ (2 * blockCount b L) ≤
            (matVec A y ⟨2 * b.val, by omega⟩ - matVec A x ⟨2 * b.val, by omega⟩) ^ 2 +
            (matVec A y ⟨2 * b.val + 1, by omega⟩ - matVec A x ⟨2 * b.val + 1, by omega⟩) ^ 2 :=
        fun b => by
          have hb := blockInvariant_residual_ge hc_pos.le hc_lt_one.le hp_pos hp_sq hq_sq (hinv b)
          rw [hcnt_rev] at hb
          rw [matVec_hardMatrix_even, matVec_hardMatrix_even,
              matVec_hardMatrix_odd, matVec_hardMatrix_odd]
          have h1 : p * y ⟨2 * b.val, by omega⟩ + q * y ⟨2 * b.val + 1, by omega⟩ -
              (p * x ⟨2 * b.val, by omega⟩ + q * x ⟨2 * b.val + 1, by omega⟩) =
              p * (y ⟨2 * b.val, by omega⟩ - x ⟨2 * b.val, by omega⟩) +
              q * (y ⟨2 * b.val + 1, by omega⟩ - x ⟨2 * b.val + 1, by omega⟩) := by ring
          have h2 : p * y ⟨2 * b.val, by omega⟩ - q * y ⟨2 * b.val + 1, by omega⟩ -
              (p * x ⟨2 * b.val, by omega⟩ - q * x ⟨2 * b.val + 1, by omega⟩) =
              p * (y ⟨2 * b.val, by omega⟩ - x ⟨2 * b.val, by omega⟩) -
              q * (y ⟨2 * b.val + 1, by omega⟩ - x ⟨2 * b.val + 1, by omega⟩) := by ring
          rw [h1, h2]
          exact hb
      calc (m : ℝ) * (1 - c) * c ^ ((2 * (L.length : ℝ)) / (m : ℝ))
          = (1 - c) * ((m : ℝ) * c ^ ((2 * (L.length : ℝ)) / (m : ℝ))) := by ring
        _ ≤ (1 - c) * ∑ b : Fin m, c ^ (2 * blockCount b L) :=
            mul_le_mul_of_nonneg_left
              (jensen_pow_bound hm_pos hc_pos hc_lt_one.le (fun b => blockCount b L)
                (sum_blockCount_le L))
              (by linarith)
        _ = ∑ b : Fin m, (1 - c) * c ^ (2 * blockCount b L) := Finset.mul_sum _ _ _
        _ ≤ _ := sum_le_sum fun b _ => hterm b
    linarith
  -- 3. Combine with accuracy hypothesis
  have hres_le : normSq (fun k => matVec A y k - matVec A x k) ≤
      ε ^ 2 * (1 + c) * (m : ℝ) := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hacc 2
    rw [Real.sq_sqrt (normSq_nonneg _)] at hsq
    have hrhs : (ε * M * Real.sqrt (normSq x)) ^ 2 = ε ^ 2 * (1 + c) * (m : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (normSq_nonneg _),
          normSq_hardVec]
    linarith
  have hcpow_le : c ^ ((2 * (L.length : ℝ)) / (m : ℝ)) ≤ 1 / 4 := by
    have h1 : (m : ℝ) * (1 - c) * c ^ ((2 * (L.length : ℝ)) / (m : ℝ)) ≤
        ε ^ 2 * (1 + c) * (m : ℝ) := le_trans hres_ge hres_le
    have h1c : 1 - c = 8 * ε ^ 2 := by simp [c]
    have h2 : c ^ ((2 * (L.length : ℝ)) / (m : ℝ)) ≤ (1 + c) / 8 := by
      have hpos : 0 < (m : ℝ) * (8 * ε ^ 2) := by positivity
      rw [h1c] at h1
      nlinarith
    linarith
  -- 4. Take logarithms
  have hlog_ineq : (2 * (L.length : ℝ) / (m : ℝ)) * Real.log c ≤ -Real.log 4 := by
    have h1 : Real.log (c ^ ((2 * (L.length : ℝ)) / (m : ℝ))) ≤ Real.log (1 / 4) :=
      Real.log_le_log (Real.rpow_pos_of_pos hc_pos _) hcpow_le
    rw [Real.log_rpow hc_pos] at h1
    have h4 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
      rw [one_div, Real.log_inv]
    linarith
  have hneg_log_pos : 0 < -Real.log c := by
    linarith [Real.log_neg hc_pos hc_lt_one]
  -- -log c ≤ (1 - c) / c ≤ 16 ε²
  have hneg_log_le : -Real.log c ≤ 16 * ε ^ 2 := by
    have hinv : Real.log (c⁻¹) ≤ c⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hc_pos)
    rw [Real.log_inv] at hinv
    have h1 : c⁻¹ - 1 = (1 - c) / c := by field_simp [hc_pos.ne']
    have h2 : (1 - c) / c ≤ 16 * ε ^ 2 := by
      rw [div_le_iff₀ hc_pos]
      have : 1 - c = 8 * ε ^ 2 := by simp [c]
      nlinarith
    linarith
  -- m = ⌊n / 2⌋ ≥ n / 3 for all n ≥ 2
  have hm_ge : (n : ℝ) / 3 ≤ (m : ℝ) := by
    have : n ≤ 3 * m := by omega
    have : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast this
    linarith
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hstep1 : (m : ℝ) * Real.log 4 / (2 * (-Real.log c)) ≤ (L.length : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (m : ℝ) * Real.log 4 ≤ 2 * (L.length : ℝ) * (-Real.log c) := by
      have := mul_le_mul_of_nonneg_left hlog_ineq hm_rpos.le
      have hsimp : (m : ℝ) * ((2 * (L.length : ℝ) / (m : ℝ)) * Real.log c) =
          2 * (L.length : ℝ) * Real.log c := by field_simp [hm_rpos.ne']
      linarith
    linarith
  calc (Real.log 4 / 96) * ((n : ℝ) / ε ^ 2)
      = ((n : ℝ) / 3) * Real.log 4 / (2 * (16 * ε ^ 2)) := by ring
    _ ≤ (m : ℝ) * Real.log 4 / (2 * (-Real.log c)) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right hm_ge hlog4_pos.le)
          (by positivity)
          (by linarith)
    _ ≤ (L.length : ℝ) := hstep1

/-- Combined headline theorem of OPEN-076: for `n ≥ 2` and `0 < ε ≤ 1/4`,
every instance `(A, x)` can be solved in strictly fewer than `n / ε²` projections,
and there exists an adversarial instance `(A, x)` requiring at least `(log 4 / 96) * (n / ε²)`
projections under any strategy. -/
theorem optimal_projection_bounds {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    (∀ (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (M : ℝ),
      IsUnit A.det → IsOpNormBound A M →
      ∃ L : List (Fin n),
        (L.length : ℝ) < (n : ℝ) / ε ^ 2 ∧
        Real.sqrt (normSq (fun k => matVec A (applySeq A (matVec A x) L 0) k - matVec A x k)) ≤
          ε * M * Real.sqrt (normSq x)) ∧
    (∃ (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (M : ℝ),
      IsUnit A.det ∧ IsOpNormBound A M ∧
      ∀ L : List (Fin n),
        Real.sqrt (normSq (fun k => matVec A (applySeq A (matVec A x) L 0) k - matVec A x k)) ≤
          ε * M * Real.sqrt (normSq x) →
        (Real.log 4 / 96) * ((n : ℝ) / ε ^ 2) ≤ (L.length : ℝ)) :=
  ⟨fun _ x _ hA hM => greedy_upper_bound (by omega) hA x hM hε_pos,
   adversarial_lower_bound hn hε_pos hε_le⟩

end Open100.Open076
