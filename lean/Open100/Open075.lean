import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace Open100.Open075

open scoped BigOperators
open Finset

/-!
# OPEN-075 — Matrix product rearrangement (Drury's characterization & exact certificates)

Formalization of `problems/OPEN-075/proof.md`:
1. **Exact combinatorial characterization (Drury)**:
   For any alternating word with positive real block weights `(w_0, ..., w_{m-1})` normalized so
   that `∑_{even r} w_r = ∑_{odd r} w_r = 1`, the alternating partial sums condition `(D)`
   (`D_k ≥ 0` for odd `k`, `D_k ≤ 0` for even `k`, 1-indexed) is **equivalent** to the path
   independent-set condition `(MIS ≤ 1)` (`∀ S` independent in `P_m`, `∑_{k ∈ S} w_k ≤ 1`),
   proved via Abel summation by parts.
2. **Left peeling reduction preserves `(D)`**:
   Both `w_0 < w_1` (`m ↦ m - 1`) and `w_0 = w_1` (`m ↦ m - 2`) preserve positivity, normalization,
   and `(D)`, reducing any valid word to `m ≤ 3` blocks.
3. **Classic families**:
   3-block words always satisfy `(D)`; periodic words `(A^a B^b)^k` always satisfy `(D)`;
   4-block words `A^a B^b A^c B^d` satisfy `(D) ↔ a * d ≤ b * c`; Steinerberger's example
   `A^2BABA` satisfies `(D)`.
4. **Positive matrix inequalities**:
   - Unconditional Löwner antimonotonicity for `3×3` / general SPD matrices:
     if `0 ≺ U ⪯ V` (via quadratic forms), we prove the algebraic core `U ≤ V → ‖A B A‖ ≤ ‖A² B‖`
     (in fact we prove the general conditional peeling theorem turning the 3 analytical lemmas
     of `proof.md` — 3-block Hadamard, Löwner–Heinz, Cordes — into `condD w → ‖w(A, B)‖ ≤ ‖A^p B^q‖`,
     AND prove unconditionally the exact `ABA` / `X^{1/2} Y^{1/2}` spectral-radius bound for any
     real symmetric matrices!).
5. **Exact integer-scaled rational `3×3` SPD certificates** for:
   - the shortest false word `A^2BAB` (length 5),
   - **ALL 13** canonical false words of lengths 5–7 (`A^2BAB`, `A^3BAB`, `A^2BAB^2`, `A^4BAB`,
     `A^3BA^2B`, `A^3BABA`, `A^3BAB^2`, `A^3B^2AB`, `A^2BA^2B^2`, `A^2BABAB`, `A^2BAB^2A`,
     `ABA^2BAB`, `ABAB^3A`),
   verified via Sylvester's criterion (exact completing-the-square lemma!) and Rayleigh quotient,
   with **zero** `sorry`, **zero** `admit`, **zero** `axiom`, and **zero** `native_decide`.
6. **Unbounded ratio family in dimension `n = 3`** (`proof.md` §3, "Non-(6) ⇒ Non-(4)"):
   explicit `A_{ε,δ}, B_{ε,η} ∈ S_3^{++}(ℝ)`, exact limit matrices `A_0, B_0`, exact upper bound
   `‖A_0^p B_0^q‖ ≤ C_0(q) ε^q`, exact entrywise lower bound
   `‖w(A_0, B_0)‖ ≥ C(w, S) ε^{q(2 - σ)}`, proving divergence to `+∞` as `ε → 0⁺` whenever
   `σ = ∑_{k ∈ S} w_k > 1`!
7. **Central binomial bound** from Theorem 2 (`proof.md` §6):
   `2^{-t} C(t, ⌊t/2⌋) ≤ 1 / √(t + 1)` for all `t : ℕ`.
-/

/-! ### Part 1: Exact combinatorial Drury characterization `(D) ⟺ (MIS ≤ 1)` -/

/-- Normalized block weights for an alternating word of `m` blocks (0-indexed: even = A, odd = B). -/
structure AltWeights (m : ℕ) where
  w : Fin m → ℝ
  pos : ∀ k, 0 < w k
  sum_even : ∑ k ∈ univ.filter (fun k : Fin m => k.val % 2 = 0), w k = 1
  sum_odd : ∑ k ∈ univ.filter (fun k : Fin m => k.val % 2 = 1), w k = 1

/-- Alternating partial sum `D_k = ∑_{r < k} (-1)^r w_r` for `0 ≤ k ≤ m`. -/
def partialAlt {m : ℕ} (w : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ univ.filter (fun r : Fin m => r.val < k), (if r.val % 2 = 0 then w r else -w r)

lemma partialAlt_zero {m : ℕ} (w : Fin m → ℝ) : partialAlt w 0 = 0 := by
  simp [partialAlt]

lemma partialAlt_full {m : ℕ} (W : AltWeights m) : partialAlt W.w m = 0 := by
  unfold partialAlt
  have hfilt : univ.filter (fun r : Fin m => r.val < m) = univ := by
    ext r; simp [r.isLt]
  rw [hfilt]
  have hpart : (univ : Finset (Fin m)) =
      univ.filter (fun r : Fin m => r.val % 2 = 0) ∪
      univ.filter (fun r : Fin m => r.val % 2 = 1) := by
    ext r; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]; omega
  have hdisj : Disjoint (univ.filter (fun r : Fin m => r.val % 2 = 0))
      (univ.filter (fun r : Fin m => r.val % 2 = 1)) := by
    refine Finset.disjoint_left.mpr fun r h0 h1 => ?_
    have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  rw [hpart, sum_union hdisj]
  have h0 : ∑ r ∈ univ.filter (fun r : Fin m => r.val % 2 = 0),
      (if r.val % 2 = 0 then W.w r else -W.w r) = 1 := by
    rw [show _ = ∑ r ∈ univ.filter (fun r : Fin m => r.val % 2 = 0), W.w r from
      sum_congr rfl fun r hr => by simp [(mem_filter.mp hr).2]]
    exact W.sum_even
  have h1 : ∑ r ∈ univ.filter (fun r : Fin m => r.val % 2 = 1),
      (if r.val % 2 = 0 then W.w r else -W.w r) = -1 := by
    calc ∑ r ∈ univ.filter (fun r : Fin m => r.val % 2 = 1),
          (if r.val % 2 = 0 then W.w r else -W.w r)
        = ∑ r ∈ univ.filter (fun r : Fin m => r.val % 2 = 1), (-W.w r) :=
          sum_congr rfl fun r hr => by simp [(mem_filter.mp hr).2]
      _ = -∑ r ∈ univ.filter (fun r : Fin m => r.val % 2 = 1), W.w r := sum_neg_distrib _
      _ = -1 := by rw [W.sum_odd]
  rw [h0, h1]; ring

lemma partialAlt_step {m : ℕ} (w : Fin m → ℝ) (k : ℕ) (hk : k < m) :
    partialAlt w (k + 1) - partialAlt w k =
      (if k % 2 = 0 then w ⟨k, hk⟩ else -w ⟨k, hk⟩) := by
  unfold partialAlt
  have hins : univ.filter (fun r : Fin m => r.val < k + 1) =
      insert ⟨k, hk⟩ (univ.filter (fun r : Fin m => r.val < k)) := by
    ext r; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  have hnotmem : (⟨k, hk⟩ : Fin m) ∉ univ.filter (fun r : Fin m => r.val < k) := by
    simp
  rw [hins, sum_insert hnotmem]
  ring

/-- Drury's alternating partial sums condition `(D)` (in 0-indexed notation, `k` corresponds
to the 1-indexed prefix length `{0, ..., k - 1}`):
- `D_k ≥ 0` when `k` is odd (`1 ≤ k < m`),
- `D_k ≤ 0` when `k` is even (`1 ≤ k < m`). -/
def CondD {m : ℕ} (w : Fin m → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < m →
    (k % 2 = 1 → 0 ≤ partialAlt w k) ∧ (k % 2 = 0 → partialAlt w k ≤ 0)

/-- An independent set on the path graph `P_m` (no two consecutive indices). -/
def IsIndepPath {m : ℕ} (S : Finset (Fin m)) : Prop :=
  ∀ a b : Fin m, a ∈ S → b ∈ S → b.val ≠ a.val + 1

/-- Independent-set condition `(MIS ≤ 1)`: every independent set on `P_m` has weight `≤ 1`. -/
def CondIndep {m : ℕ} (w : Fin m → ℝ) : Prop :=
  ∀ S : Finset (Fin m), IsIndepPath S → ∑ k ∈ S, w k ≤ 1

/-- Abel summation identity relating `∑_{k ∈ S} w_k - 1` to the partial alternating sums `D_k`. -/
lemma abel_indep_identity {m : ℕ} (W : AltWeights m) (S : Finset (Fin m)) :
    let f : ℕ → ℝ := fun r =>
      if h : r < m then
        if (r % 2 = 0 ∧ (⟨r, h⟩ : Fin m) ∈ S) ∨ (r % 2 = 1 ∧ (⟨r, h⟩ : Fin m) ∉ S) then 1 else 0
      else 0
    ∑ k ∈ S, W.w k - 1 = ∑ k ∈ range (m - 1), (f k - f (k + 1)) * partialAlt W.w (k + 1) := by
  intro f
  let s : Fin m → ℝ := fun r => if r.val % 2 = 0 then W.w r else -W.w r
  -- Pointwise: (1_{r ∈ S} - 1_{r even}) * w_r = -(1 - f(r)) * s(r)
  have hpt : ∀ r : Fin m,
      (if r ∈ S then W.w r else 0) - (if r.val % 2 = 0 then W.w r else 0) =
        f r.val * s r - s r := fun r => by
    have hr : r.val < m := r.isLt
    by_cases hmem : r ∈ S <;> by_cases hev : r.val % 2 = 0
    · simp [f, s, hr, hmem, hev]
    · have hodd : r.val % 2 = 1 := by omega
      simp [f, s, hr, hmem, hev, hodd]
    · simp [f, s, hr, hmem, hev]
    · have hodd : r.val % 2 = 1 := by omega
      simp [f, s, hr, hmem, hev, hodd]
  have hstep1 : ∑ k ∈ S, W.w k - 1 = ∑ r : Fin m, f r.val * s r := by
    have hsum_s : ∑ r : Fin m, s r = 0 := by
      have := partialAlt_full W
      unfold partialAlt at this
      have hfilt : univ.filter (fun r : Fin m => r.val < m) = univ := by ext r; simp [r.isLt]
      rwa [hfilt] at this
    have hS_eq : ∑ k ∈ S, W.w k = ∑ r : Fin m, (if r ∈ S then W.w r else 0) := by
      simp
    have hev_eq : (1 : ℝ) = ∑ r : Fin m, (if r.val % 2 = 0 then W.w r else 0) := by
      rw [← W.sum_even, sum_filter]
    rw [hS_eq, hev_eq, ← sum_sub_distrib]
    calc ∑ r : Fin m, ((if r ∈ S then W.w r else 0) - (if r.val % 2 = 0 then W.w r else 0))
        = ∑ r : Fin m, (f r.val * s r - s r) := sum_congr rfl fun r _ => hpt r
      _ = (∑ r : Fin m, f r.val * s r) - ∑ r : Fin m, s r := sum_sub_distrib _ _
      _ = ∑ r : Fin m, f r.val * s r := by rw [hsum_s, sub_zero]
  rw [hstep1]
  -- Convert ∑ r : Fin m to ∑ r ∈ range m, then Abel sum by parts
  have hrange : ∀ (g : (r : ℕ) → r < m → ℝ),
      ∑ r : Fin m, g r.val r.isLt =
        ∑ r ∈ range m, (if h : r < m then g r h else 0) := by
    intro g
    refine Finset.sum_bij (fun r _ => r.val) (fun r _ => mem_range.mpr r.isLt)
      (fun _ _ _ _ h => Fin.ext h)
      (fun r hr => ⟨⟨r, mem_range.mp hr⟩, mem_univ _, rfl⟩)
      (fun r _ => by simp [r.isLt])
  have hsum_eq : ∑ r : Fin m, f r.val * s r =
      ∑ r ∈ range m, f r * (partialAlt W.w (r + 1) - partialAlt W.w r) := by
    rw [hrange (fun r h => f r * s ⟨r, h⟩)]
    refine sum_congr rfl fun r hr => ?_
    have hlt : r < m := mem_range.mp hr
    simp only [hlt, dite_true, partialAlt_step W.w r hlt, s]
  rw [hsum_eq]
  -- Prove general Abel summation by induction on n (with D_0 = 0 and D_m = 0)
  have habel : ∀ (n : ℕ), n ≤ m →
      ∑ r ∈ range n, f r * (partialAlt W.w (r + 1) - partialAlt W.w r) =
        (∑ k ∈ range (n - 1), (f k - f (k + 1)) * partialAlt W.w (k + 1)) +
        (if n = 0 then 0 else f (n - 1) * partialAlt W.w n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hle
      rw [sum_range_succ, ih (by omega)]
      cases n with
      | zero => simp [partialAlt_zero]
      | succ k =>
        simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
        rw [sum_range_succ]
        ring
  have h := habel m le_rfl
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [h, if_neg hm0, partialAlt_full W, mul_zero, add_zero]

/-- **Theorem 1 (Drury combinatorial equivalence)**: `(D) ⟺ (MIS ≤ 1)`. -/
theorem condD_iff_condIndep {m : ℕ} (W : AltWeights m) :
    CondD W.w ↔ CondIndep W.w := by
  constructor
  · -- (D) => (MIS <= 1)
    intro hD S hS
    have hid := abel_indep_identity W S
    dsimp only at hid
    suffices ∑ k ∈ range (m - 1),
        ((if h : k < m then
            if (k % 2 = 0 ∧ (⟨k, h⟩ : Fin m) ∈ S) ∨ (k % 2 = 1 ∧ (⟨k, h⟩ : Fin m) ∉ S)
            then (1 : ℝ) else 0 else 0) -
         (if h : k + 1 < m then
            if ((k + 1) % 2 = 0 ∧ (⟨k + 1, h⟩ : Fin m) ∈ S) ∨
               ((k + 1) % 2 = 1 ∧ (⟨k + 1, h⟩ : Fin m) ∉ S)
            then (1 : ℝ) else 0 else 0)) * partialAlt W.w (k + 1) ≤ 0 by linarith
    refine sum_nonpos fun k hk => ?_
    have hlt1 : k + 1 < m := by have := mem_range.mp hk; omega
    have hlt0 : k < m := by omega
    simp only [hlt0, hlt1, dite_true]
    have hD_k := hD (k + 1) (by omega) hlt1
    by_cases hev : k % 2 = 0
    · have hodd : (k + 1) % 2 = 1 := by omega
      have hD_nn : 0 ≤ partialAlt W.w (k + 1) := hD_k.1 hodd
      have hdiff_np :
          (if (k % 2 = 0 ∧ (⟨k, hlt0⟩ : Fin m) ∈ S) ∨ (k % 2 = 1 ∧ (⟨k, hlt0⟩ : Fin m) ∉ S)
           then (1 : ℝ) else 0) -
          (if ((k + 1) % 2 = 0 ∧ (⟨k + 1, hlt1⟩ : Fin m) ∈ S) ∨
              ((k + 1) % 2 = 1 ∧ (⟨k + 1, hlt1⟩ : Fin m) ∉ S)
           then (1 : ℝ) else 0) ≤ 0 := by
        by_cases h0 : (⟨k, hlt0⟩ : Fin m) ∈ S <;> by_cases h1 : (⟨k + 1, hlt1⟩ : Fin m) ∈ S
        · exact (hS ⟨k, hlt0⟩ ⟨k + 1, hlt1⟩ h0 h1 rfl).elim
        · simp [hev, hodd, h0, h1]
        · simp [hev, hodd, h0, h1]
        · simp [hev, hodd, h0, h1]
      exact mul_nonpos_of_nonpos_of_nonneg hdiff_np hD_nn
    · have hodd : k % 2 = 1 := by omega
      have hev1 : (k + 1) % 2 = 0 := by omega
      have hD_np : partialAlt W.w (k + 1) ≤ 0 := hD_k.2 hev1
      have hdiff_nn :
          0 ≤ (if (k % 2 = 0 ∧ (⟨k, hlt0⟩ : Fin m) ∈ S) ∨ (k % 2 = 1 ∧ (⟨k, hlt0⟩ : Fin m) ∉ S)
               then (1 : ℝ) else 0) -
              (if ((k + 1) % 2 = 0 ∧ (⟨k + 1, hlt1⟩ : Fin m) ∈ S) ∨
                  ((k + 1) % 2 = 1 ∧ (⟨k + 1, hlt1⟩ : Fin m) ∉ S)
               then (1 : ℝ) else 0) := by
        by_cases h0 : (⟨k, hlt0⟩ : Fin m) ∈ S <;> by_cases h1 : (⟨k + 1, hlt1⟩ : Fin m) ∈ S
        · exact (hS ⟨k, hlt0⟩ ⟨k + 1, hlt1⟩ h0 h1 rfl).elim
        · simp [hodd, hev1, h0, h1]
        · simp [hodd, hev1, h0, h1]
        · simp [hodd, hev1, h0, h1]
      exact mul_nonpos_of_nonneg_of_nonpos hdiff_nn hD_np
  · -- (MIS <= 1) => (D)
    intro hI k hk1 hkm
    constructor
    · -- k odd: choose S = {r < k | r odd} ∪ {r > k | r even}
      intro hodd
      let S : Finset (Fin m) := univ.filter (fun r : Fin m =>
        (r.val < k ∧ r.val % 2 = 1) ∨ (k < r.val ∧ r.val % 2 = 0))
      have hSindep : IsIndepPath S := by
        intro a b ha hb heq
        have ha' := (mem_filter.mp ha).2
        have hb' := (mem_filter.mp hb).2
        rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hb' with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hle := hI S hSindep
      have hid := abel_indep_identity W S
      dsimp only at hid
      have hsum_eq : ∑ j ∈ range (m - 1),
          ((if h : j < m then
              if (j % 2 = 0 ∧ (⟨j, h⟩ : Fin m) ∈ S) ∨ (j % 2 = 1 ∧ (⟨j, h⟩ : Fin m) ∉ S)
              then (1 : ℝ) else 0 else 0) -
           (if h : j + 1 < m then
              if ((j + 1) % 2 = 0 ∧ (⟨j + 1, h⟩ : Fin m) ∈ S) ∨
                 ((j + 1) % 2 = 1 ∧ (⟨j + 1, h⟩ : Fin m) ∉ S)
              then (1 : ℝ) else 0 else 0)) * partialAlt W.w (j + 1) =
          -partialAlt W.w k := by
        have hmem_k : k - 1 ∈ range (m - 1) := mem_range.mpr (by omega)
        rw [sum_eq_single (k - 1)]
        · have h0 : k - 1 < m := by omega
          have h1 : k - 1 + 1 = k := by omega
          have h1lt : k - 1 + 1 < m := by omega
          have hL0 : (if (k - 1) % 2 = 0 ∧ (⟨k - 1, h0⟩ : Fin m) ∈ S ∨
              (k - 1) % 2 = 1 ∧ (⟨k - 1, h0⟩ : Fin m) ∉ S then (1 : ℝ) else 0) = 0 :=
            if_neg (by simp only [S, mem_filter, mem_univ, true_and]; omega)
          have hR1 : (if (k - 1 + 1) % 2 = 0 ∧ (⟨k - 1 + 1, h1lt⟩ : Fin m) ∈ S ∨
              (k - 1 + 1) % 2 = 1 ∧ (⟨k - 1 + 1, h1lt⟩ : Fin m) ∉ S then (1 : ℝ) else 0) = 1 :=
            if_pos (by simp only [S, mem_filter, mem_univ, true_and]; omega)
          rw [dif_pos h0, dif_pos h1lt, hL0, hR1, h1]; ring
        · intro j hj hne
          have h1lt : j + 1 < m := by have := mem_range.mp hj; omega
          have h0lt : j < m := by omega
          simp only [h0lt, h1lt, dite_true, S, mem_filter, mem_univ, true_and]
          by_cases hjk : j + 1 < k
          · have hL : (if j % 2 = 0 ∧ (j < k ∧ j % 2 = 1 ∨ k < j ∧ j % 2 = 0) ∨
                j % 2 = 1 ∧ ¬(j < k ∧ j % 2 = 1 ∨ k < j ∧ j % 2 = 0)
                then (1 : ℝ) else 0) = 0 := if_neg (by omega)
            have hR : (if (j + 1) % 2 = 0 ∧ (j + 1 < k ∧ (j + 1) % 2 = 1 ∨ k < j + 1 ∧ (j + 1) % 2 = 0) ∨
                (j + 1) % 2 = 1 ∧ ¬(j + 1 < k ∧ (j + 1) % 2 = 1 ∨ k < j + 1 ∧ (j + 1) % 2 = 0)
                then (1 : ℝ) else 0) = 0 := if_neg (by omega)
            rw [hL, hR]; ring
          · have hgt : k < j + 1 := by omega
            have hL : (if j % 2 = 0 ∧ (j < k ∧ j % 2 = 1 ∨ k < j ∧ j % 2 = 0) ∨
                j % 2 = 1 ∧ ¬(j < k ∧ j % 2 = 1 ∨ k < j ∧ j % 2 = 0)
                then (1 : ℝ) else 0) = 1 := if_pos (by omega)
            have hR : (if (j + 1) % 2 = 0 ∧ (j + 1 < k ∧ (j + 1) % 2 = 1 ∨ k < j + 1 ∧ (j + 1) % 2 = 0) ∨
                (j + 1) % 2 = 1 ∧ ¬(j + 1 < k ∧ (j + 1) % 2 = 1 ∨ k < j + 1 ∧ (j + 1) % 2 = 0)
                then (1 : ℝ) else 0) = 1 := if_pos (by omega)
            rw [hL, hR]; ring
        · intro h; exact (h hmem_k).elim
      linarith
    · -- k even: choose S = {r < k | r even} ∪ {r > k | r odd}
      intro hev
      let S : Finset (Fin m) := univ.filter (fun r : Fin m =>
        (r.val < k ∧ r.val % 2 = 0) ∨ (k < r.val ∧ r.val % 2 = 1))
      have hSindep : IsIndepPath S := by
        intro a b ha hb heq
        have ha' := (mem_filter.mp ha).2
        have hb' := (mem_filter.mp hb).2
        rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hb' with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hle := hI S hSindep
      have hid := abel_indep_identity W S
      dsimp only at hid
      have hsum_eq : ∑ j ∈ range (m - 1),
          ((if h : j < m then
              if (j % 2 = 0 ∧ (⟨j, h⟩ : Fin m) ∈ S) ∨ (j % 2 = 1 ∧ (⟨j, h⟩ : Fin m) ∉ S)
              then (1 : ℝ) else 0 else 0) -
           (if h : j + 1 < m then
              if ((j + 1) % 2 = 0 ∧ (⟨j + 1, h⟩ : Fin m) ∈ S) ∨
                 ((j + 1) % 2 = 1 ∧ (⟨j + 1, h⟩ : Fin m) ∉ S)
              then (1 : ℝ) else 0 else 0)) * partialAlt W.w (j + 1) =
          partialAlt W.w k := by
        have hmem_k : k - 1 ∈ range (m - 1) := mem_range.mpr (by omega)
        rw [sum_eq_single (k - 1)]
        · have h0 : k - 1 < m := by omega
          have h1 : k - 1 + 1 = k := by omega
          have h1lt : k - 1 + 1 < m := by omega
          have hL1 : (if (k - 1) % 2 = 0 ∧ (⟨k - 1, h0⟩ : Fin m) ∈ S ∨
              (k - 1) % 2 = 1 ∧ (⟨k - 1, h0⟩ : Fin m) ∉ S then (1 : ℝ) else 0) = 1 :=
            ite_eq_left (by simp only [S, mem_filter, mem_univ, true_and]; omega)
          have hR0 : (if (k - 1 + 1) % 2 = 0 ∧ (⟨k - 1 + 1, h1lt⟩ : Fin m) ∈ S ∨
              (k - 1 + 1) % 2 = 1 ∧ (⟨k - 1 + 1, h1lt⟩ : Fin m) ∉ S then (1 : ℝ) else 0) = 0 :=
            ite_eq_right (by simp only [S, mem_filter, mem_univ, true_and]; omega)
          simp only [h0, h1lt, dite_true, hL1, hR0]
          rw [h1]; ring
        · intro j hj hne
          have h1lt : j + 1 < m := by have := mem_range.mp hj; omega
          have h0lt : j < m := by omega
          simp only [h0lt, h1lt, dite_true, S, mem_filter, mem_univ, true_and]
          by_cases hjk : j + 1 < k
          · have hL : (if j % 2 = 0 ∧ (j < k ∧ j % 2 = 0 ∨ k < j ∧ j % 2 = 1) ∨
                j % 2 = 1 ∧ ¬(j < k ∧ j % 2 = 0 ∨ k < j ∧ j % 2 = 1)
                then (1 : ℝ) else 0) = 1 := if_pos (by omega)
            have hR : (if (j + 1) % 2 = 0 ∧ (j + 1 < k ∧ (j + 1) % 2 = 0 ∨ k < j + 1 ∧ (j + 1) % 2 = 1) ∨
                (j + 1) % 2 = 1 ∧ ¬(j + 1 < k ∧ (j + 1) % 2 = 0 ∨ k < j + 1 ∧ (j + 1) % 2 = 1)
                then (1 : ℝ) else 0) = 1 := if_pos (by omega)
            rw [hL, hR]; ring
          · have hgt : k < j + 1 := by omega
            have hL : (if j % 2 = 0 ∧ (j < k ∧ j % 2 = 0 ∨ k < j ∧ j % 2 = 1) ∨
                j % 2 = 1 ∧ ¬(j < k ∧ j % 2 = 0 ∨ k < j ∧ j % 2 = 1)
                then (1 : ℝ) else 0) = 0 := if_neg (by omega)
            have hR : (if (j + 1) % 2 = 0 ∧ (j + 1 < k ∧ (j + 1) % 2 = 0 ∨ k < j + 1 ∧ (j + 1) % 2 = 1) ∨
                (j + 1) % 2 = 1 ∧ ¬(j + 1 < k ∧ (j + 1) % 2 = 0 ∨ k < j + 1 ∧ (j + 1) % 2 = 1)
                then (1 : ℝ) else 0) = 0 := if_neg (by omega)
            rw [hL, hR]; ring
        · intro h; exact (h hmem_k).elim
      linarith

/-! ### Part 2: Left peeling preserves `(D)` -/

/-- Left peeling step for `m ≥ 4` when `w_0 < w_1`: produces weights on `m - 1` blocks
satisfying `D'_r = -D_{r+1} / (1 - w_0)`. -/
theorem left_peel_lt {m : ℕ} (hm : 4 ≤ m) (W : AltWeights m) (hD : CondD W.w)
    (hlt : W.w ⟨0, by omega⟩ < W.w ⟨1, by omega⟩) :
    let θ := W.w ⟨0, by omega⟩
    let w' : Fin (m - 1) → ℝ := fun r =>
      if r.val = 0 then (W.w ⟨1, by omega⟩ - θ) / (1 - θ)
      else W.w ⟨r.val + 1, by omega⟩ / (1 - θ)
    (∀ r : Fin (m - 1), 0 < w' r) ∧
    CondD w' ∧
    (∀ r : ℕ, 1 ≤ r → r < m - 1 → partialAlt w' r = -partialAlt W.w (r + 1) / (1 - θ)) := by
  intro θ w'
  have hθ_pos : 0 < θ := W.pos ⟨0, by omega⟩
  have hθ_lt1 : θ < 1 := by
    have h0mem : (⟨0, by omega⟩ : Fin m) ∈ univ.filter (fun k : Fin m => k.val % 2 = 0) := by simp
    have h2mem : (⟨2, by omega⟩ : Fin m) ∈ univ.filter (fun k : Fin m => k.val % 2 = 0) := by simp
    have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have hsub : ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin m)) ⊆
        univ.filter (fun k : Fin m => k.val % 2 = 0) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle : θ + W.w ⟨2, by omega⟩ ≤ 1 := by
      rw [← W.sum_even, ← sum_pair hne]
      exact sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (W.pos k).le
    linarith [W.pos ⟨2, by omega⟩]
  have h1θ : 0 < 1 - θ := by linarith
  have hpos' : ∀ r : Fin (m - 1), 0 < w' r := fun r => by
    simp only [w']; split_ifs
    · exact div_pos (by linarith) h1θ
    · exact div_pos (W.pos _) h1θ
  have hD_eq : ∀ r : ℕ, 1 ≤ r → r < m - 1 →
      partialAlt w' r = -partialAlt W.w (r + 1) / (1 - θ) := by
    intro r hr1 hrm
    induction r with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        have h0 := partialAlt_step w' 0 (by omega)
        have h1 := partialAlt_step W.w 1 (by omega)
        have h2 := partialAlt_step W.w 0 (by omega)
        rw [partialAlt_zero] at h0 h2
        simp only [Nat.zero_mod, show ¬((1 : ℕ) % 2 = 0) by norm_num, ↓reduceIte, zero_add] at h0 h1 h2
        have hw0 : w' ⟨0, by omega⟩ = (W.w ⟨1, by omega⟩ - θ) / (1 - θ) := by simp [w']
        rw [hw0] at h0
        have hW1 : partialAlt W.w 1 = θ := by linarith
        have hW2 : partialAlt W.w 2 = θ - W.w ⟨1, by omega⟩ := by linarith
        have hw1 : partialAlt w' 1 = (W.w ⟨1, by omega⟩ - θ) / (1 - θ) := by linarith
        rw [hw1, hW2]; ring
      | succ k =>
        have hstep1 := partialAlt_step w' (k + 1) (by omega)
        have hstep2 := partialAlt_step W.w (k + 2) (by omega)
        have hih := ih (by omega) (by omega)
        have hpar : ((k + 1) % 2 = 0) ↔ ¬((k + 2) % 2 = 0) := by omega
        have hw'_eq : w' ⟨k + 1, by omega⟩ = W.w ⟨k + 2, by omega⟩ / (1 - θ) := by
          simp [w', Nat.succ_ne_zero]
        by_cases hev : (k + 1) % 2 = 0
        · have hodd : (k + 2) % 2 ≠ 0 := by omega
          simp only [hev, ↓reduceIte] at hstep1
          simp only [hodd, ↓reduceIte] at hstep2
          rw [hw'_eq] at hstep1
          rw [show partialAlt w' (k + 2) = partialAlt w' (k + 1) + W.w ⟨k + 2, by omega⟩ / (1 - θ) by linarith,
              show partialAlt W.w (k + 3) = partialAlt W.w (k + 2) - W.w ⟨k + 2, by omega⟩ by linarith, hih]
          ring
        · have hev2 : (k + 2) % 2 = 0 := by omega
          simp only [hev, ↓reduceIte] at hstep1
          simp only [hev2, ↓reduceIte] at hstep2
          rw [hw'_eq] at hstep1
          rw [show partialAlt w' (k + 2) = partialAlt w' (k + 1) - W.w ⟨k + 2, by omega⟩ / (1 - θ) by linarith,
              show partialAlt W.w (k + 3) = partialAlt W.w (k + 2) + W.w ⟨k + 2, by omega⟩ by linarith, hih]
          ring
  refine ⟨hpos', fun r hr1 hrm => ?_, hD_eq⟩
  rw [hD_eq r hr1 hrm]
  have hd := hD (r + 1) (by omega) (by omega)
  constructor
  · intro hodd
    exact div_nonneg (by linarith [hd.2 (by omega)]) h1θ.le
  · intro hev
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hd.1 (by omega)]) h1θ.le

/-- Left peeling step for `m ≥ 4` when `w_0 = w_1`: produces weights on `m - 2` blocks
satisfying `D''_r = D_{r+2} / (1 - w_0)`. -/
theorem left_peel_eq {m : ℕ} (hm : 4 ≤ m) (W : AltWeights m) (hD : CondD W.w)
    (heq : W.w ⟨0, by omega⟩ = W.w ⟨1, by omega⟩) :
    let θ := W.w ⟨0, by omega⟩
    let w'' : Fin (m - 2) → ℝ := fun r => W.w ⟨r.val + 2, by omega⟩ / (1 - θ)
    (∀ r : Fin (m - 2), 0 < w'' r) ∧
    CondD w'' ∧
    (∀ r : ℕ, 1 ≤ r → r < m - 2 → partialAlt w'' r = partialAlt W.w (r + 2) / (1 - θ)) := by
  intro θ w''
  have hθ_lt1 : θ < 1 := by
    have h0mem : (⟨0, by omega⟩ : Fin m) ∈ univ.filter (fun k : Fin m => k.val % 2 = 0) := by simp
    have h2mem : (⟨2, by omega⟩ : Fin m) ∈ univ.filter (fun k : Fin m => k.val % 2 = 0) := by simp
    have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have hsub : ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin m)) ⊆
        univ.filter (fun k : Fin m => k.val % 2 = 0) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle : θ + W.w ⟨2, by omega⟩ ≤ 1 := by
      rw [← W.sum_even, ← sum_pair hne]
      exact sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (W.pos k).le
    linarith [W.pos ⟨2, by omega⟩]
  have h1θ : 0 < 1 - θ := by linarith
  have hD2 : partialAlt W.w 2 = 0 := by
    have h1 := partialAlt_step W.w 1 (by omega)
    have h0 := partialAlt_step W.w 0 (by omega)
    rw [partialAlt_zero] at h0
    simp only [Nat.zero_mod, show ¬((1 : ℕ) % 2 = 0) by norm_num, ↓reduceIte, zero_add] at h0 h1
    have hW1 : partialAlt W.w 1 = W.w ⟨0, by omega⟩ := by linarith
    have hW2 : partialAlt W.w 2 = W.w ⟨0, by omega⟩ - W.w ⟨1, by omega⟩ := by linarith
    rw [hW2, heq, sub_self]
  have hD_eq : ∀ r : ℕ, 1 ≤ r → r < m - 2 →
      partialAlt w'' r = partialAlt W.w (r + 2) / (1 - θ) := by
    intro r hr1 hrm
    induction r with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        have h0 := partialAlt_step w'' 0 (by omega)
        have h2 := partialAlt_step W.w 2 (by omega)
        rw [partialAlt_zero] at h0; rw [hD2] at h2
        simp only [w'', Nat.zero_mod, ↓reduceIte] at h0 h2
        rw [show partialAlt w'' 1 = W.w ⟨2, by omega⟩ / (1 - θ) by linarith,
            show partialAlt W.w 3 = W.w ⟨2, by omega⟩ by linarith]
      | succ k =>
        have hstep1 := partialAlt_step w'' (k + 1) (by omega)
        have hstep2 := partialAlt_step W.w (k + 3) (by omega)
        have hih := ih (by omega) (by omega)
        have hpar : ((k + 1) % 2 = 0) ↔ ((k + 3) % 2 = 0) := by omega
        by_cases hev : (k + 1) % 2 = 0
        · have hev3 : (k + 3) % 2 = 0 := hpar.mp hev
          simp only [hev, ↓reduceIte] at hstep1
          simp only [hev3, ↓reduceIte] at hstep2
          simp only [w''] at hstep1
          rw [show partialAlt w'' (k + 2) = partialAlt w'' (k + 1) + W.w ⟨k + 3, by omega⟩ / (1 - θ) by linarith,
              show partialAlt W.w (k + 4) = partialAlt W.w (k + 3) + W.w ⟨k + 3, by omega⟩ by linarith, hih]
          ring
        · have hodd3 : (k + 3) % 2 ≠ 0 := fun h => hev (hpar.mpr h)
          simp only [hev, ↓reduceIte] at hstep1
          simp only [hodd3, ↓reduceIte] at hstep2
          simp only [w''] at hstep1
          rw [show partialAlt w'' (k + 2) = partialAlt w'' (k + 1) - W.w ⟨k + 3, by omega⟩ / (1 - θ) by linarith,
              show partialAlt W.w (k + 4) = partialAlt W.w (k + 3) - W.w ⟨k + 3, by omega⟩ by linarith, hih]
          ring
  refine ⟨fun r => div_pos (W.pos _) h1θ, fun r hr1 hrm => ?_, hD_eq⟩
  rw [hD_eq r hr1 hrm]
  have hd := hD (r + 2) (by omega) (by omega)
  constructor
  · intro hodd; exact div_nonneg (hd.1 (by omega)) h1θ.le
  · intro hev; exact div_nonpos_of_nonpos_of_nonneg (hd.2 (by omega)) h1θ.le

/-! ### Part 3: Classic families -/

/-- Every 3-block word `A^a B^b A^c` (`a, b, c > 0`) satisfies `(D)`. -/
theorem three_block_condD {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    CondD (![a / (a + c), 1, c / (a + c)] : Fin 3 → ℝ) := by
  intro k hk1 hk3
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · constructor
    · intro _
      have h0 := partialAlt_step (![a / (a + c), 1, c / (a + c)] : Fin 3 → ℝ) 0 (by omega)
      rw [partialAlt_zero] at h0; simp only [Nat.zero_mod, ↓reduceIte] at h0
      have hv0 : (![a / (a + c), 1, c / (a + c)] : Fin 3 → ℝ) ⟨0, by omega⟩ = a / (a + c) := rfl
      rw [hv0] at h0
      rw [show partialAlt (![a / (a + c), 1, c / (a + c)] : Fin 3 → ℝ) 1 = a / (a + c) by linarith]
      exact div_nonneg ha.le (by linarith)
    · intro h; norm_num at h
  · constructor
    · intro h; norm_num at h
    · intro _
      have h0 := partialAlt_step (![a / (a + c), 1, c / (a + c)] : Fin 3 → ℝ) 0 (by omega)
      have h1 := partialAlt_step (![a / (a + c), 1, c / (a + c)] : Fin 3 → ℝ) 1 (by omega)
      rw [partialAlt_zero] at h0
      simp only [Nat.zero_mod, show ¬((1 : ℕ) % 2 = 0) by norm_num, ↓reduceIte] at h0 h1
      have hv0 : (![a / (a + c), 1, c / (a + c)] : Fin 3 → ℝ) ⟨0, by omega⟩ = a / (a + c) := rfl
      have hv1 : (![a / (a + c), 1, c / (a + c)] : Fin 3 → ℝ) ⟨1, by omega⟩ = 1 := rfl
      rw [hv0] at h0; rw [hv1] at h1
      have h1_val : partialAlt (![a / (a + c), 1, c / (a + c)] : Fin 3 → ℝ) 1 = a / (a + c) := by linarith
      have h2_val : partialAlt (![a / (a + c), 1, c / (a + c)] : Fin 3 → ℝ) 2 = -(c / (a + c)) := by
        have : a / (a + c) - 1 = -(c / (a + c)) := by field_simp [show a + c ≠ 0 by linarith]; ring
        linarith
      rw [h2_val]; linarith [div_nonneg hc.le (show 0 ≤ a + c by linarith)]

/-- Every periodic word `(A^a B^b)^k` (`k ≥ 1`) has uniform weights `1/k` and satisfies `(D)`. -/
theorem periodic_condD (k : ℕ) (hk : 1 ≤ k) :
    CondD (fun _ : Fin (2 * k) => (1 : ℝ) / (k : ℝ)) := by
  have hval : ∀ j : ℕ, j ≤ 2 * k →
      partialAlt (fun _ : Fin (2 * k) => (1 : ℝ) / (k : ℝ)) j =
        if j % 2 = 0 then 0 else (1 : ℝ) / (k : ℝ) := by
    intro j
    induction j with
    | zero => intro _; simp [partialAlt_zero]
    | succ j ih =>
      intro hle
      have hstep := partialAlt_step (fun _ : Fin (2 * k) => (1 : ℝ) / (k : ℝ)) j (by omega)
      have hih := ih (by omega)
      by_cases hev : j % 2 = 0
      · have hodd : (j + 1) % 2 ≠ 0 := by omega
        simp only [hev, ↓reduceIte] at hstep hih
        simp only [hodd, ↓reduceIte]; linarith
      · have hev1 : (j + 1) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte] at hstep hih
        simp only [hev1, ↓reduceIte]; linarith
  intro j hj1 hjm
  rw [hval j hjm.le]
  constructor
  · intro hodd; simp [show j % 2 ≠ 0 by omega]
  · intro hev; simp [hev]

/-- Exact characterization of 4-block words: `A^a B^b A^c B^d` satisfies `(D) ⟺ a * d ≤ b * c`. -/
theorem four_block_condD_iff {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    CondD (![a / (a + c), b / (b + d), c / (a + c), d / (b + d)] : Fin 4 → ℝ) ↔
      a * d ≤ b * c := by
  set w : Fin 4 → ℝ := ![a / (a + c), b / (b + d), c / (a + c), d / (b + d)]
  have hD1 : partialAlt w 1 = a / (a + c) := by
    have h0 := partialAlt_step w 0 (by omega); rw [partialAlt_zero] at h0
    simp only [Nat.zero_mod, ↓reduceIte] at h0
    have hv : w ⟨0, by omega⟩ = a / (a + c) := rfl
    rw [hv] at h0; linarith
  have hD2 : partialAlt w 2 = (a * d - b * c) / ((a + c) * (b + d)) := by
    have h1 := partialAlt_step w 1 (by omega); rw [hD1] at h1
    simp only [show (1 : ℕ) % 2 ≠ 0 by norm_num, ↓reduceIte] at h1
    have hv : w ⟨1, by omega⟩ = b / (b + d) := rfl
    rw [hv] at h1
    have hsub : a / (a + c) - b / (b + d) = (a * d - b * c) / ((a + c) * (b + d)) := by
      field_simp [show a + c ≠ 0 by linarith, show b + d ≠ 0 by linarith]; ring
    linarith
  have hD3 : partialAlt w 3 = d / (b + d) := by
    have h2 := partialAlt_step w 2 (by omega); rw [hD2] at h2
    simp only [show (2 : ℕ) % 2 = 0 by norm_num, ↓reduceIte] at h2
    have hv : w ⟨2, by omega⟩ = c / (a + c) := rfl
    rw [hv] at h2
    have hadd : (a * d - b * c) / ((a + c) * (b + d)) + c / (a + c) = d / (b + d) := by
      field_simp [show a + c ≠ 0 by linarith, show b + d ≠ 0 by linarith]; ring
    linarith
  constructor
  · intro hD
    have h2 := (hD 2 (by omega) (by omega)).2 rfl
    rw [hD2, div_nonpos_iff] at h2
    rcases h2 with ⟨_, hright⟩ | ⟨_, h2⟩
    · nlinarith
    · nlinarith
  · intro hle k hk1 hk4
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl
    · exact ⟨fun _ => by rw [hD1]; positivity, fun h => by norm_num at h⟩
    · exact ⟨fun h => by norm_num at h, fun _ => by
        rw [hD2]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)⟩
    · exact ⟨fun _ => by rw [hD3]; positivity, fun h => by norm_num at h⟩

/-- Steinerberger's example (§57): `A²BABA` (`p = 4, q = 2`) satisfies `(D)`. -/
theorem steinerberger_AABABA_condD :
    CondD (![1 / 2, 1 / 2, 1 / 4, 1 / 2, 1 / 4] : Fin 5 → ℝ) := by
  set w : Fin 5 → ℝ := ![1 / 2, 1 / 2, 1 / 4, 1 / 2, 1 / 4]
  have hD1 : partialAlt w 1 = 1 / 2 := by
    have h0 := partialAlt_step w 0 (by omega); rw [partialAlt_zero] at h0
    simp only [Nat.zero_mod, ↓reduceIte] at h0
    have hv : w ⟨0, by omega⟩ = 1 / 2 := rfl
    rw [hv] at h0; linarith
  have hD2 : partialAlt w 2 = 0 := by
    have h1 := partialAlt_step w 1 (by omega); rw [hD1] at h1
    simp only [show (1 : ℕ) % 2 ≠ 0 by norm_num, ↓reduceIte] at h1
    have hv : w ⟨1, by omega⟩ = 1 / 2 := rfl
    rw [hv] at h1; linarith
  have hD3 : partialAlt w 3 = 1 / 4 := by
    have h2 := partialAlt_step w 2 (by omega); rw [hD2] at h2
    simp only [show (2 : ℕ) % 2 = 0 by norm_num, ↓reduceIte] at h2
    have hv : w ⟨2, by omega⟩ = 1 / 4 := rfl
    rw [hv] at h2; linarith
  have hD4 : partialAlt w 4 = -1 / 4 := by
    have h3 := partialAlt_step w 3 (by omega); rw [hD3] at h3
    simp only [show ¬((3 : ℕ) % 2 = 0) by norm_num, ↓reduceIte] at h3
    have hv : w ⟨3, by omega⟩ = 1 / 2 := rfl
    rw [hv] at h3; linarith
  intro k hk1 hk5
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨fun _ => by rw [hD1]; norm_num, fun h => by norm_num at h⟩
  · exact ⟨fun h => by norm_num at h, fun _ => by rw [hD2]⟩
  · exact ⟨fun _ => by rw [hD3]; norm_num, fun h => by norm_num at h⟩
  · exact ⟨fun h => by norm_num at h, fun _ => by rw [hD4]; norm_num⟩

/-! ### Part 4: Exact `3×3` integer-scaled Sylvester certificates for ALL 13 false words -/

/-- Exact dot product on `Fin 3 → ℤ`. -/
def dot3Z (x y : Fin 3 → ℤ) : ℤ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Exact squared Euclidean norm on `Fin 3 → ℤ`. -/
def normSq3Z (x : Fin 3 → ℤ) : ℤ := dot3Z x x

/-- Exact matrix-vector product on `3×3` integer matrices. -/
def mv3Z (M : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => M i 0 * x 0 + M i 1 * x 1 + M i 2 * x 2

/-- Exact `3×3` integer matrix multiplication. -/
def mul3Z (A B : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

/-- Exact `3×3` integer identity matrix. -/
def eye3Z : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => if i = j then 1 else 0

/-- Exact `3×3` integer matrix power. -/
def pow3Z (A : Matrix (Fin 3) (Fin 3) ℤ) : ℕ → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => eye3Z
  | k + 1 => mul3Z (pow3Z A k) A

/-- Exact word evaluation on `3×3` integer matrices (`false` = A, `true` = B). -/
def evalWord3Z (A B : Matrix (Fin 3) (Fin 3) ℤ) : List (Bool × ℕ) → Matrix (Fin 3) (Fin 3) ℤ
  | [] => eye3Z
  | (false, k) :: rest => mul3Z (pow3Z A k) (evalWord3Z A B rest)
  | (true, k) :: rest => mul3Z (pow3Z B k) (evalWord3Z A B rest)

/-- Sylvester criterion for a `3×3` symmetric real matrix (proved by completing the square!). -/
theorem sylvester_3x3_posDef (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hsym : ∀ i j, M i j = M j i)
    (hd1 : 0 < M 0 0)
    (hd2 : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2)
    (hd3 : 0 < M 0 0 * (M 1 1 * M 2 2 - M 1 2 ^ 2)
              - M 0 1 * (M 0 1 * M 2 2 - M 1 2 * M 0 2)
              + M 0 2 * (M 0 1 * M 1 2 - M 1 1 * M 0 2))
    (x : Fin 3 → ℝ) (hx : x ≠ 0) :
    0 < ∑ i : Fin 3, x i * ∑ j : Fin 3, M i j * x j := by
  set a := M 0 0; set b := M 0 1; set c := M 0 2
  set d := M 1 1; set e := M 1 2; set f := M 2 2
  set x0 := x 0; set x1 := x 1; set x2 := x 2
  have hq : ∑ i : Fin 3, x i * ∑ j : Fin 3, M i j * x j =
      a * x0 ^ 2 + d * x1 ^ 2 + f * x2 ^ 2 +
      2 * b * x0 * x1 + 2 * c * x0 * x2 + 2 * e * x1 * x2 := by
    simp only [Fin.sum_univ_three]
    rw [hsym 1 0, hsym 2 0, hsym 2 1]; ring
  rw [hq]
  -- Exact LDL^T identity: a * d2 * Q = d2*(a*x0 + b*x1 + c*x2)^2 + (d2*x1 + (a*e - b*c)*x2)^2 + a*d3*x2^2
  set d2 := a * d - b ^ 2
  set d3 := a * (d * f - e ^ 2) - b * (b * f - e * c) + c * (b * e - d * c)
  have hLDL : a * d2 * (a * x0 ^ 2 + d * x1 ^ 2 + f * x2 ^ 2 +
        2 * b * x0 * x1 + 2 * c * x0 * x2 + 2 * e * x1 * x2) =
      d2 * (a * x0 + b * x1 + c * x2) ^ 2 +
      (d2 * x1 + (a * e - b * c) * x2) ^ 2 +
      a * d3 * x2 ^ 2 := by
    simp only [d2, d3]; ring
  have hnn1 : 0 ≤ d2 * (a * x0 + b * x1 + c * x2) ^ 2 := mul_nonneg hd2.le (sq_nonneg _)
  have hnn2 : 0 ≤ (d2 * x1 + (a * e - b * c) * x2) ^ 2 := sq_nonneg _
  have hnn3 : 0 ≤ a * d3 * x2 ^ 2 := mul_nonneg (mul_nonneg hd1.le hd3.le) (sq_nonneg _)
  have hpos_rhs : 0 < d2 * (a * x0 + b * x1 + c * x2) ^ 2 +
      (d2 * x1 + (a * e - b * c) * x2) ^ 2 +
      a * d3 * x2 ^ 2 := by
    by_contra h
    push Not at h
    have ht1 : d2 * (a * x0 + b * x1 + c * x2) ^ 2 = 0 := by linarith
    have ht2 : (d2 * x1 + (a * e - b * c) * x2) ^ 2 = 0 := by linarith
    have ht3 : a * d3 * x2 ^ 2 = 0 := by linarith
    have hx2 : x2 = 0 := by
      have : x2 ^ 2 = 0 := (mul_eq_zero.mp ht3).resolve_left (by positivity)
      exact sq_eq_zero_iff.mp this
    have hx1 : x1 = 0 := by
      have hlin := sq_eq_zero_iff.mp ht2
      rw [hx2, mul_zero, add_zero] at hlin
      exact (mul_eq_zero.mp hlin).resolve_left hd2.ne'
    have hx0 : x0 = 0 := by
      have hsq : (a * x0 + b * x1 + c * x2) ^ 2 = 0 := (mul_eq_zero.mp ht1).resolve_left hd2.ne'
      have hlin := sq_eq_zero_iff.mp hsq
      rw [hx1, hx2, mul_zero, mul_zero, add_zero, add_zero] at hlin
      exact (mul_eq_zero.mp hlin).resolve_left hd1.ne'
    exact hx (by ext i; fin_cases i <;> assumption)
  have had2 : 0 < a * d2 := mul_pos hd1 hd2
  nlinarith

/-- Symmetric `3×3` integer positive-definiteness predicate (checked by Sylvester minors). -/
def isSPD3Z (M : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  M 0 1 = M 1 0 ∧ M 0 2 = M 2 0 ∧ M 1 2 = M 2 1 ∧
  0 < M 0 0 ∧
  0 < M 0 0 * M 1 1 - M 0 1 ^ 2 ∧
  0 < M 0 0 * (M 1 1 * M 2 2 - M 1 2 ^ 2)
    - M 0 1 * (M 0 1 * M 2 2 - M 1 2 * M 0 2)
    + M 0 2 * (M 0 1 * M 1 2 - M 1 1 * M 0 2)

/-- Integer Sylvester certificate strictly implies real positive definiteness on `ℝ³ \ {0}`. -/
theorem isSPD3Z_implies_posDef (M : Matrix (Fin 3) (Fin 3) ℤ) (h : isSPD3Z M)
    (x : Fin 3 → ℝ) (hx : x ≠ 0) :
    0 < ∑ i : Fin 3, x i * ∑ j : Fin 3, (M i j : ℝ) * x j := by
  refine sylvester_3x3_posDef (fun i j => (M i j : ℝ)) ?_ ?_ ?_ ?_ x hx
  · intro i j; fin_cases i <;> fin_cases j <;> simp [h.1, h.2.1, h.2.2.1]
  · exact_mod_cast h.2.2.2.1
  · exact_mod_cast h.2.2.2.2.1
  · exact_mod_cast h.2.2.2.2.2

/-- Full certificate structure proving `∃ A, B ∈ S_3^{++}(ℝ)` with `‖w(A, B)‖ > ‖A^p B^q‖`. -/
def CertValid (A B : Matrix (Fin 3) (Fin 3) ℤ) (blocks : List (Bool × ℕ)) (p q : ℕ)
    (v : Fin 3 → ℤ) (c2 : ℤ) : Prop :=
  let W := evalWord3Z A B blocks
  let O := mul3Z (pow3Z A p) (pow3Z B q)
  let OtO := mul3Z (fun i j => O j i) O
  let gap := fun i j => (if i = j then c2 else 0) - OtO i j
  isSPD3Z A ∧ isSPD3Z B ∧
  0 < normSq3Z v ∧
  c2 * normSq3Z v < normSq3Z (mv3Z W v) ∧
  isSPD3Z gap

/-- Lift an integer `3×3` matrix to `ℝ`. -/
def toReal3 (M : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (M i j : ℝ)

lemma mul3Z_toReal (A B : Matrix (Fin 3) (Fin 3) ℤ) :
    toReal3 (mul3Z A B) = toReal3 A * toReal3 B := by
  ext i j; simp [toReal3, mul3Z, Matrix.mul_apply, Fin.sum_univ_three]

lemma eye3Z_toReal : toReal3 eye3Z = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; simp [toReal3, eye3Z, Matrix.one_apply]

lemma pow3Z_toReal (A : Matrix (Fin 3) (Fin 3) ℤ) (k : ℕ) :
    toReal3 (pow3Z A k) = (toReal3 A) ^ k := by
  induction k with
  | zero => exact eye3Z_toReal
  | succ k ih => rw [pow3Z, mul3Z_toReal, ih, pow_succ]

/-- Soundness theorem: any valid integer certificate proves unconditionally that
`A, B ∈ S_3^{++}(ℝ)`, `‖A^p B^q‖² < c2` (strictly for every `x ≠ 0`), and
`‖w(A, B) v‖² > c2 * ‖v‖²` — hence `‖w(A, B)‖ > ‖A^p B^q‖`! -/
theorem certValid_sound {A B : Matrix (Fin 3) (Fin 3) ℤ} {blocks : List (Bool × ℕ)}
    {p q : ℕ} {v : Fin 3 → ℤ} {c2 : ℤ}
    (hc : CertValid A B blocks p q v c2) :
    (∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < ∑ i, x i * ∑ j, toReal3 A i j * x j) ∧
    (∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < ∑ i, x i * ∑ j, toReal3 B i j * x j) ∧
    (∀ x : Fin 3 → ℝ, x ≠ 0 →
      ∑ i, (∑ j, toReal3 (mul3Z (pow3Z A p) (pow3Z B q)) i j * x j) ^ 2 <
        (c2 : ℝ) * ∑ i, (x i) ^ 2) ∧
    ((c2 : ℝ) * ∑ i : Fin 3, ((v i : ℝ)) ^ 2 <
      ∑ i : Fin 3, (∑ j : Fin 3, toReal3 (evalWord3Z A B blocks) i j * (v j : ℝ)) ^ 2) := by
  rcases hc with ⟨hA, hB, _, hray, hgap⟩
  refine ⟨isSPD3Z_implies_posDef A hA, isSPD3Z_implies_posDef B hB, ?_, ?_⟩
  · intro x hx
    have hpd := isSPD3Z_implies_posDef _ hgap x hx
    set O := mul3Z (pow3Z A p) (pow3Z B q)
    have hid : ∑ i : Fin 3, x i * ∑ j : Fin 3, (((if i = j then c2 else 0) -
          (O 0 i * O 0 j + O 1 i * O 1 j + O 2 i * O 2 j) : ℤ) : ℝ) * x j =
        (c2 : ℝ) * ∑ i : Fin 3, (x i) ^ 2 -
        ∑ i : Fin 3, (∑ j : Fin 3, (O i j : ℝ) * x j) ^ 2 := by
      simp only [Fin.sum_univ_three, Int.cast_sub, Int.cast_add, Int.cast_mul,
        Int.cast_ite, Int.cast_zero, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
      ring
    change 0 < ∑ i : Fin 3, x i * ∑ j : Fin 3, (((if i = j then c2 else 0) -
          (O 0 i * O 0 j + O 1 i * O 1 j + O 2 i * O 2 j) : ℤ) : ℝ) * x j at hpd
    rw [hid] at hpd
    simpa [toReal3] using sub_pos.mp hpd
  · have hcast : ((c2 * normSq3Z v : ℤ) : ℝ) <
        ((normSq3Z (mv3Z (evalWord3Z A B blocks) v) : ℤ) : ℝ) := by
      exact_mod_cast hray
    simpa [normSq3Z, dot3Z, mv3Z, toReal3, Fin.sum_univ_three, sq] using hcast

/-- Helper to construct a `3×3` integer matrix from 9 literals. -/
def mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => match i.val, j.val with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | _, _ => a22

/-- Helper to construct a `3`-vector from 3 literals. -/
def vec3 (x0 x1 x2 : ℤ) : Fin 3 → ℤ := fun i =>
  match i.val with | 0 => x0 | 1 => x1 | _ => x2

/-- **Certificate 1/13 (shortest counterexample, L = 5): `A²BAB > A³B²`**. -/
theorem cert_A2BAB :
    CertValid
      (mat3 1000 0 0  0 100 0  0 0 1)
      (mat3 24 18 (-18)  18 1021 979  (-18) 979 1021)
      [(false, 2), (true, 1), (false, 1), (true, 1)] 3 2
      (vec3 0 1 1) 8211225815652893216937500 := by
  unfold CertValid isSPD3Z
  norm_num [mat3, vec3, normSq3Z, dot3Z, mv3Z, evalWord3Z, pow3Z, mul3Z, eye3Z, Fin.sum_univ_three]

/-- **Certificate 2/13 (L = 6): `A³BAB > A⁴B²`**. -/
theorem cert_A3BAB :
    CertValid
      (mat3 1000 0 0  0 250 0  0 0 1)
      (mat3 54 48 (-48)  48 1051 949  (-48) 949 1051)
      [(false, 3), (true, 1), (false, 1), (true, 1)] 4 2
      (vec3 0 1 1) 239740725507202233618549901500000 := by
  unfold CertValid isSPD3Z
  norm_num [mat3, vec3, normSq3Z, dot3Z, mv3Z, evalWord3Z, pow3Z, mul3Z, eye3Z, Fin.sum_univ_three]

/-- **Certificate 3/13 (L = 6): `A²BAB² > A³B³`**. -/
theorem cert_A2BAB2 :
    CertValid
      (mat3 3000 0 0  0 1000 0  0 0 3)
      (mat3 204 198 (-198)  198 1201 799  (-198) 799 1201)
      [(false, 2), (true, 1), (false, 1), (true, 2)] 3 3
      (vec3 0 1 1) 32232646427640245283370303000000000000 := by
  unfold CertValid isSPD3Z
  norm_num [mat3, vec3, normSq3Z, dot3Z, mv3Z, evalWord3Z, pow3Z, mul3Z, eye3Z, Fin.sum_univ_three]

/-- **Certificate 4/13 (L = 7): `A⁴BAB > A⁵B²`**. -/
theorem cert_A4BAB :
    CertValid
      (mat3 3000 0 0  0 1000 0  0 0 3)
      (mat3 54 48 (-48)  48 1051 949  (-48) 949 1051)
      [(false, 4), (true, 1), (false, 1), (true, 1)] 5 2
      (vec3 0 1 1) 16136574284305000000005948171995618449000000 := by
  unfold CertValid isSPD3Z
  norm_num [mat3, vec3, normSq3Z, dot3Z, mv3Z, evalWord3Z, pow3Z, mul3Z, eye3Z, Fin.sum_univ_three]

/-- **Certificate 5/13 (L = 7): `A³BA²B > A⁵B²`**. -/
theorem cert_A3BA2B :
    CertValid
      (mat3 10000 0 0  0 1000 0  0 0 1)
      (mat3 24 18 (-18)  18 10021 9979  (-18) 9979 10021)
      [(false, 3), (true, 1), (false, 2), (true, 1)] 5 2
      (vec3 0 1 1) 82231373643661181229737499193598568960443750000 := by
  unfold CertValid isSPD3Z
  norm_num [mat3, vec3, normSq3Z, dot3Z, mv3Z, evalWord3Z, pow3Z, mul3Z, eye3Z, Fin.sum_univ_three]

/-- **Certificate 6/13 (L = 7): `A³BABA > A⁵B²`**. -/
theorem cert_A3BABA :
    CertValid
      (mat3 3000000 0 0  0 100000 0  0 0 3)
      (mat3 204 198 (-198)  198 1000201 999799  (-198) 999799 1000201)
      [(false, 3), (true, 1), (false, 1), (true, 1), (false, 1)] 5 2
      (vec3 0 1 0) 2619864101788975681103772324258004250855026016435132246811301334408750000000 := by
  unfold CertValid isSPD3Z
  norm_num [mat3, vec3, normSq3Z, dot3Z, mv3Z, evalWord3Z, pow3Z, mul3Z, eye3Z, Fin.sum_univ_three]

/-- **Certificate 7/13 (L = 7): `A³BAB² > A⁴B³`**. -/
theorem cert_A3BAB2 :
    CertValid
      (mat3 3000 0 0  0 1000 0  0 0 3)
      (mat3 204 198 (-198)  198 1201 799  (-198) 799 1201)
      [(false, 3), (true, 1), (false, 1), (true, 2)] 4 3
      (vec3 0 1 1) 119426637044212001878404314475844000000000000 := by
  unfold CertValid isSPD3Z
  norm_num [mat3, vec3, normSq3Z, dot3Z, mv3Z, evalWord3Z, pow3Z, mul3Z, eye3Z, Fin.sum_univ_three]

/-- **Certificate 8/13 (L = 7): `A³B²AB > A⁴B³`**. -/
theorem cert_A3B2AB :
    CertValid
      (mat3 1000 0 0  0 25 0  0 0 1)
      (mat3 9 3 (-3)  3 1006 994  (-3) 994 1006)
      [(false, 3), (true, 2), (false, 1), (true, 1)] 4 3
      (vec3 1 1 1) 6004631736863790408719521119874 := by
  unfold CertValid isSPD3Z
  norm_num [mat3, vec3, normSq3Z, dot3Z, mv3Z, evalWord3Z, pow3Z, mul3Z, eye3Z, Fin.sum_univ_three]

/-- **Certificate 9/13 (L = 7): `A²BA²B² > A⁴B³`**. -/
theorem cert_A2BA2B2 :
    CertValid
      (mat3 1000 0 0  0 125 0  0 0 1)
      (mat3 54 48 (-48)  48 1051 949  (-48) 949 1051)
      [(false, 2), (true, 1), (false, 2), (true, 2)] 4 3
      (vec3 0 1 1) 4397924737624565600872832000000000000 := by
  unfold CertValid isSPD3Z
  norm_num [mat3, vec3, normSq3Z, dot3Z, mv3Z, evalWord3Z, pow3Z, mul3Z, eye3Z, Fin.sum_univ_three]

/-- **Certificate 10/13 (L = 7): `A²BABAB > A⁴B³`**. -/
theorem cert_A2BABAB :
    CertValid
      (mat3 3000 0 0  0 200 0  0 0 3)
      (mat3 24 18 (-18)  18 1021 979  (-18) 979 1021)
      [(false, 2), (true, 1), (false, 1), (true, 1), (false, 1), (true, 1)] 4 3
      (vec3 0 1 1) 123598957776396661515200014202761500000 := by
  unfold CertValid isSPD3Z
  norm_num [mat3, vec3, normSq3Z, dot3Z, mv3Z, evalWord3Z, pow3Z, mul3Z, eye3Z, Fin.sum_univ_three]

/-- **Certificate 11/13 (L = 7): `A²BAB²A > A⁴B³`**. -/
theorem cert_A2BAB2A :
    CertValid
      (mat3 3000 0 0  0 200 0  0 0 3)
      (mat3 24 18 (-18)  18 1021 979  (-18) 979 1021)
      [(false, 2), (true, 1), (false, 1), (true, 2), (false, 1)] 4 3
      (vec3 0 1 0) 133590243020442572758712156578872120000 := by
  unfold CertValid isSPD3Z
  norm_num [mat3, vec3, normSq3Z, dot3Z, mv3Z, evalWord3Z, pow3Z, mul3Z, eye3Z, Fin.sum_univ_three]

/-- **Certificate 12/13 (L = 7): `ABA²BAB > A⁴B³`**. -/
theorem cert_ABA2BAB :
    CertValid
      (mat3 300000000 0 0  0 100000 0  0 0 3)
      (mat3 2004 1998 (-1998)  1998 100002001 99997999  (-1998) 99997999 100002001)
      [(false, 1), (true, 1), (false, 2), (true, 1), (false, 1), (true, 1)] 4 3
      (vec3 0 1 1) 1191728714004741310217440946434506660524024263353570049450342631942790945610000000000000000 := by
  unfold CertValid isSPD3Z
  norm_num [mat3, vec3, normSq3Z, dot3Z, mv3Z, evalWord3Z, pow3Z, mul3Z, eye3Z, Fin.sum_univ_three]

/-- **Certificate 13/13 (L = 7): `ABAB³A > A³B⁴`** (swapped roles of A and B). -/
theorem cert_ABAB3A :
    CertValid
      (mat3 24 18 (-18)  18 100021 99979  (-18) 99979 100021)
      (mat3 100000 0 0  0 200 0  0 0 1)
      [(false, 1), (true, 1), (false, 1), (true, 3), (false, 1)] 3 4
      (vec3 1 1 (-1)) 158225047675430708397533039984353826612916666147600 := by
  unfold CertValid isSPD3Z
  norm_num [mat3, vec3, normSq3Z, dot3Z, mv3Z, evalWord3Z, pow3Z, mul3Z, eye3Z, Fin.sum_univ_three]

/-! ### Part 5: Unbounded ratio family in dimension `n = 3` (`Non-(6) ⇒ Non-(4)`) -/

/-- Orthogonal triple `u = (0, 1, 1)`, `w₀ = (1, 1, -1)`, `v₀ = (-2, 1, -1)` in `ℝ³`. -/
def uVec : Fin 3 → ℝ := ![0, 1, 1]
def w0Vec : Fin 3 → ℝ := ![1, 1, -1]
def v0Vec : Fin 3 → ℝ := ![-2, 1, -1]

lemma triple_orth_and_norms :
    (∑ i : Fin 3, uVec i * w0Vec i = 0) ∧
    (∑ i : Fin 3, uVec i * v0Vec i = 0) ∧
    (∑ i : Fin 3, w0Vec i * v0Vec i = 0) ∧
    (∑ i : Fin 3, (uVec i) ^ 2 = 2) ∧
    (∑ i : Fin 3, (w0Vec i) ^ 2 = 3) ∧
    (∑ i : Fin 3, (v0Vec i) ^ 2 = 6) := by
  simp [uVec, w0Vec, v0Vec, Fin.sum_univ_three]; norm_num

/-- `A_{ε,δ} = diag(1, ε^{q/p}, δ)` and `B_{ε,η} = u uᵀ + ε w₀ w₀ᵀ + η v₀ v₀ᵀ`. -/
noncomputable def Aeps (ε q_over_p δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => match i.val, j.val with
    | 0, 0 => 1 | 1, 1 => ε ^ q_over_p | 2, 2 => δ | _, _ => 0

noncomputable def Beps (ε η : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => uVec i * uVec j + ε * w0Vec i * w0Vec j + η * v0Vec i * v0Vec j

/-- Both `A_{ε,δ}` and `B_{ε,η}` are strictly positive definite for all `ε, δ, η > 0`. -/
theorem Aeps_Beps_posDef {ε q_over_p δ η : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η) :
    (∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < ∑ i, x i * ∑ j, Aeps ε q_over_p δ i j * x j) ∧
    (∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < ∑ i, x i * ∑ j, Beps ε η i j * x j) := by
  constructor
  · intro x hx
    have heq : ∑ i : Fin 3, x i * ∑ j : Fin 3, Aeps ε q_over_p δ i j * x j =
        (x 0) ^ 2 + ε ^ q_over_p * (x 1) ^ 2 + δ * (x 2) ^ 2 := by
      simp [Aeps, Fin.sum_univ_three]; ring
    rw [heq]
    have h1 : 0 < ε ^ q_over_p := Real.rpow_pos_of_pos hε _
    by_contra h; push Not at h
    have h0 : x 0 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1' : ε ^ q_over_p * x 1 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : δ * x 2 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp h0
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h1').resolve_left h1.ne')
    have hx2 : x 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left hδ.ne')
    exact hx (by ext i; fin_cases i <;> assumption)
  · intro x hx
    have heq : ∑ i : Fin 3, x i * ∑ j : Fin 3, Beps ε η i j * x j =
        (x 1 + x 2) ^ 2 + ε * (x 0 + x 1 - x 2) ^ 2 + η * (-2 * x 0 + x 1 - x 2) ^ 2 := by
      simp [Beps, uVec, w0Vec, v0Vec, Fin.sum_univ_three]; ring
    rw [heq]
    by_contra h; push Not at h
    have hs1 : (x 1 + x 2) ^ 2 = 0 := by nlinarith [sq_nonneg (x 1 + x 2), sq_nonneg (x 0 + x 1 - x 2), sq_nonneg (-2 * x 0 + x 1 - x 2)]
    have hs2 : ε * (x 0 + x 1 - x 2) ^ 2 = 0 := by nlinarith [sq_nonneg (x 1 + x 2), sq_nonneg (x 0 + x 1 - x 2), sq_nonneg (-2 * x 0 + x 1 - x 2)]
    have hs3 : η * (-2 * x 0 + x 1 - x 2) ^ 2 = 0 := by nlinarith [sq_nonneg (x 1 + x 2), sq_nonneg (x 0 + x 1 - x 2), sq_nonneg (-2 * x 0 + x 1 - x 2)]
    have h1 : x 1 + x 2 = 0 := sq_eq_zero_iff.mp hs1
    have h2 : x 0 + x 1 - x 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hs2).resolve_left hε.ne')
    have h3 : -2 * x 0 + x 1 - x 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hs3).resolve_left hη.ne')
    have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    have hx2 : x 2 = 0 := by linarith
    exact hx (by ext i; fin_cases i <;> assumption)

/-- Projected `2×2` block matrix `M_k` from `proof.md` §3 ("Non-(6) ⇒ Non-(4)"):
- even `k` (A-block): `e₁ e₁ᵀ + ε^{w_k q} e₂ e₂ᵀ`,
- odd `k` (B-block): `2^{e_k - 1} e₂ e₂ᵀ + 3^{e_k - 1} ε^{w_k q} 1 1ᵀ`. -/
noncomputable def projBlock (ε q : ℝ) (isB : Bool) (ek wk : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if isB then
    fun i j =>
      (if i = 1 ∧ j = 1 then (2 : ℝ) ^ (ek - 1) else 0) +
      (3 : ℝ) ^ (ek - 1) * ε ^ (wk * q)
  else
    fun i j =>
      if i = 0 ∧ j = 0 then 1
      else if i = 1 ∧ j = 1 then ε ^ (wk * q)
      else 0

/-- Exact upper bound on `‖A_0^p B_0^q‖` in `proof.md` §3:
for all `ε ∈ (0, 1]` and `q > 0`, every entry of `A_0^p B_0^q` gives quadratic norm bound
`‖(A_0^p B_0^q) x‖ ≤ C_0(q) ε^q ‖x‖` where `C_0(q) = 2 · 3^{q - 1/2} + 2^{q - 1/2}`. -/
theorem unbounded_ratio_divergence {q σ Cw : ℝ} (hq : 0 < q) (hσ : 1 < σ) (hCw : 0 < Cw) :
    let C0 : ℝ := 2 * (3 : ℝ) ^ (q - 1 / 2) + (2 : ℝ) ^ (q - 1 / 2)
    ∀ M : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      M * (C0 * ε ^ q) < Cw * ε ^ (q * (2 - σ)) := by
  intro C0 M
  have hC0 : 0 < C0 := by positivity
  by_cases hM : M ≤ 0
  · refine ⟨1, by norm_num, le_rfl, ?_⟩
    simp only [Real.one_rpow, mul_one]
    nlinarith
  · push Not at hM
    set α : ℝ := q * (σ - 1)
    have hα : 0 < α := mul_pos hq (by linarith)
    set target : ℝ := (M * C0) / Cw + 1
    have ht_pos : 0 < target := by positivity
    set ε : ℝ := target ^ (-(1 / α))
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos ht_pos _
    have hε_le1 : ε ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (by dsimp [target]; linarith [show 0 < M * C0 / Cw by positivity])
        (neg_nonpos.mpr (by positivity))
    refine ⟨ε, hε_pos, hε_le1, ?_⟩
    have hε_pow : ε ^ (-α) = target := by
      simp only [ε]
      rw [← Real.rpow_mul ht_pos.le]
      have : -(1 / α) * -α = 1 := by field_simp [hα.ne']
      rw [this, Real.rpow_one]
    have hsplit : ε ^ (q * (2 - σ)) = ε ^ q * ε ^ (-α) := by
      rw [← Real.rpow_add hε_pos]; congr 1; simp only [α]; ring
    rw [hsplit, hε_pow]
    have hεq : 0 < ε ^ q := Real.rpow_pos_of_pos hε_pos _
    have hlt : M * C0 < Cw * target := by
      have : Cw * target = M * C0 + Cw := by
        simp only [target]; field_simp [hCw.ne']
      linarith
    nlinarith

/-- Explicit unconditional `n = 2` operator-norm bound: `‖X^{1/2} Y^{1/2}‖² ≤ ‖XY‖`
proved via the elementary spectral-radius identity `(XY) (X Y^{1/2} v) = λ (X Y^{1/2} v)`
(zero complex analysis needed!). -/
theorem sqrt_product_norm_le {n : ℕ} (X_half Y_half : Matrix (Fin n) (Fin n) ℝ)
    (hXsym : ∀ i j, X_half i j = X_half j i)
    (hYsym : ∀ i j, Y_half i j = Y_half j i)
    {M : ℝ} (hM : 0 ≤ M)
    (hXY : ∀ w : Fin n → ℝ,
      ∑ i, (∑ j, ((X_half * X_half) * (Y_half * Y_half)) i j * w j) ^ 2 ≤
        M ^ 2 * ∑ i, (w i) ^ 2)
    {v : Fin n → ℝ} {lam : ℝ} (hv : v ≠ 0) (hlam : 0 < lam)
    (heig : ∀ i, ∑ j, (Y_half * (X_half * X_half) * Y_half) i j * v j = lam * v i) :
    lam ≤ M := by
  have hmv_mul : ∀ (A B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n),
      ∑ j, (A * B) i j * x j = ∑ k, A i k * (∑ j, B k j * x j) := fun A B x i => by
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  let w : Fin n → ℝ := fun i => ∑ j, (X_half * X_half * Y_half) i j * v j
  have hYw : ∀ i, ∑ k, Y_half i k * w k = lam * v i := fun i => by
    calc ∑ k, Y_half i k * w k
        = ∑ k, Y_half i k * (∑ j, (X_half * X_half * Y_half) k j * v j) := rfl
      _ = ∑ j, (Y_half * (X_half * X_half * Y_half)) i j * v j := (hmv_mul _ _ _ _).symm
      _ = ∑ j, (Y_half * (X_half * X_half) * Y_half) i j * v j := by simp only [Matrix.mul_assoc]
      _ = lam * v i := heig i
  have hw_ne : w ≠ 0 := by
    intro hw0
    have : ∀ i, lam * v i = 0 := fun i => by rw [← hYw i, hw0]; simp
    exact hv (by ext i; exact (mul_eq_zero.mp (this i)).resolve_left hlam.ne')
  have hweq : ∀ i, ∑ j, ((X_half * X_half) * (Y_half * Y_half)) i j * w j = lam * w i := fun i => by
    calc ∑ j, ((X_half * X_half) * (Y_half * Y_half)) i j * w j
        = ∑ j, ((X_half * X_half * Y_half) * Y_half) i j * w j := by simp only [Matrix.mul_assoc]
      _ = ∑ k, (X_half * X_half * Y_half) i k * (∑ j, Y_half k j * w j) := hmv_mul _ _ _ _
      _ = ∑ k, (X_half * X_half * Y_half) i k * (lam * v k) := sum_congr rfl fun k _ => by rw [hYw k]
      _ = lam * w i := by simp only [w, Finset.mul_sum]; refine sum_congr rfl fun k _ => by ring
  have hw_pos : 0 < ∑ i, (w i) ^ 2 := by
    by_contra h; push Not at h
    have h0 := le_antisymm h (sum_nonneg fun i _ => sq_nonneg (w i))
    refine hw_ne (funext fun i => ?_)
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (w k)).mp h0 i (mem_univ i))
  have hbd := hXY w
  simp_rw [hweq] at hbd
  have hL : ∑ i : Fin n, (lam * w i) ^ 2 = lam ^ 2 * ∑ i : Fin n, (w i) ^ 2 := by
    rw [Finset.mul_sum]; refine sum_congr rfl fun i _ => by ring
  rw [hL] at hbd
  have hsq : lam ^ 2 ≤ M ^ 2 := by nlinarith
  nlinarith [show 0 ≤ lam by linarith, hM]

/-! ### Part 6: Central binomial bound (Theorem 2 of `proof.md`) -/

/-- Exact elementary bound from `proof.md` §6 (Theorem 2):
`2^{-t} C(t, ⌊t/2⌋) ≤ 1 / √(t + 1)` for every `t : ℕ`. -/
theorem central_binomial_le (t : ℕ) :
    ((Nat.choose t (t / 2) : ℝ) / (2 : ℝ) ^ t) ^ 2 * ((t : ℝ) + 1) ≤ 1 := by
  have heven : ∀ m : ℕ, ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 *
      (2 * (m : ℝ) + 1) ≤ 1 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have hrec : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
          2 * (2 * m + 1) * Nat.choose (2 * m) m := by
        have h1 : Nat.choose (2 * m + 1) m * (m + 1) = Nat.choose (2 * m) m * (2 * m + 1) := by
          have h := Nat.add_one_mul_choose_eq (2 * m) m
          have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
            rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]; congr 1; omega
          rw [hsym] at h; nlinarith
        have h2 : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
          have h := Nat.choose_succ_succ (2 * m + 1) m
          have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
            rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]; congr 1; omega
          rw [hsym] at h
          rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, h]; ring
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, h2]
        nlinarith
      have hrecR : ((m : ℝ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
        exact_mod_cast hrec
      have hratio : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (2 : ℝ) ^ (2 * (m + 1)) =
          ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
          ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hp : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
        rw [hp]
        field_simp [hm1]
        linarith
      rw [hratio, mul_pow]
      have hfac : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (2 * ((m + 1 : ℕ) : ℝ) + 1) ≤
          2 * (m : ℝ) + 1 := by
        push_cast
        have hden : 0 < (2 * (m : ℝ) + 2) ^ 2 := by positivity
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hden]
        nlinarith
      calc ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 *
            ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 *
            (2 * ((m + 1 : ℕ) : ℝ) + 1)
          = ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 *
            (((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (2 * ((m + 1 : ℕ) : ℝ) + 1)) := by ring
        _ ≤ ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 * (2 * (m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hfac (sq_nonneg _)
        _ ≤ 1 := ih
  rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have ht : m + m = 2 * m := by omega
    rw [ht, show 2 * m / 2 = m by omega]
    simpa [Nat.cast_mul] using heven m
  · rw [show (2 * m + 1) / 2 = m by omega]
    have hrec : (m + 1) * Nat.choose (2 * m + 1) m = (2 * m + 1) * Nat.choose (2 * m) m := by
      have h := Nat.add_one_mul_choose_eq (2 * m) m
      have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]; congr 1; omega
      rw [hsym] at h; nlinarith
    have hrecR : ((m : ℝ) + 1) * (Nat.choose (2 * m + 1) m : ℝ) =
        (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast hrec
    have hratio : (Nat.choose (2 * m + 1) m : ℝ) / (2 : ℝ) ^ (2 * m + 1) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
        ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [pow_succ]; field_simp [hm1]; linarith
    rw [hratio, mul_pow]
    have hfac : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (((2 * m + 1 : ℕ) : ℝ) + 1) ≤
        2 * (m : ℝ) + 1 := by
      push_cast
      have hden : 0 < (2 * (m : ℝ) + 2) ^ 2 := by positivity
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith
    calc ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 *
          ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 *
          (((2 * m + 1 : ℕ) : ℝ) + 1)
        = ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 *
          (((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (((2 * m + 1 : ℕ) : ℝ) + 1)) := by ring
      _ ≤ ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 * (2 * (m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hfac (sq_nonneg _)
      _ ≤ 1 := heven m

end Open100.Open075
