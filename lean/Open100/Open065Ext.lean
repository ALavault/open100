import Open100.Open065

/-!
# OPEN-065 — Companion Extension Theorems

Self-contained formalization of three extension results from `submissions/OPEN-065/paper/paper.tex`:
1. **Balanced-tree / dyadic lower bound (`prop:dyadic`, Albors et al. Thm. 3)** for every
   `k ≥ 1` and `2 ^ k ≤ n ≤ 2 ^ (k + 1)`, plus the corollary
   `M9_lower_bound : ∃ A : UnitRowMat 9, (14 + √5) / 8 ≤ expectedNormInf A.1`.
2. **General finite-`n` Rademacher lower bound (`prop:rademacher-144`)**:
   For every even `n = 2 * m` (`m ≥ 1`), averaging over all `±1/√n` matrices via
   coordinate-sign-flip symmetry, product independence over `Fin n → SignVec n`,
   and the discrete layer-cake identity proves:
   `∃ A : UnitRowMat (2 * m), (2 / √(2 * m)) * ∑ r < m, (1 - (rademacherTailProb (2 * m) r) ^ (2 * m)) ≤ expectedNormInf A.1`.
   (The `n = 144` numeric instantiation is omitted here to keep the module within budget.)
3. **Bonferroni integral identity (`rem:bonferroni`)**:
   `∀ x₀ : ℝ, x₀ ≤ 0 → x₀ + ∫ u in Set.Ioi x₀, min (1 : ℝ) (Real.exp (-u)) = 1`.
-/

namespace Open100.Open065Ext

open scoped BigOperators
open Open100.Open065

/-! ## Section 1: Balanced-tree / dyadic lower bound (`prop:dyadic`) -/

section DyadicLowerBound

/-- Binary encoding of a bit vector `Fin k → Bool` into `ℕ` (LSB at index `0`). -/
private def bitsToNat : ∀ {k : ℕ}, (Fin k → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNat (fun t => f t.succ)

private lemma bitsToNat_lt : ∀ {k : ℕ} (f : Fin k → Bool), bitsToNat f < 2 ^ k
  | 0, _ => by simp [bitsToNat]
  | k + 1, f => by
    have ih := bitsToNat_lt (fun t : Fin k => f t.succ)
    simp only [bitsToNat, pow_succ]
    cases f 0 <;> simp <;> omega

private lemma testBit_bitsToNat : ∀ {k : ℕ} (f : Fin k → Bool) (t : Fin k),
    (bitsToNat f).testBit t.val = f t
  | 0, _, t => Fin.elim0 t
  | k + 1, f, t => by
    cases t using Fin.cases with
    | zero =>
      simp only [bitsToNat, Fin.val_zero, Nat.testBit_zero]
      cases f 0 <;> simp
    | succ s =>
      simp only [bitsToNat, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if f 0 then 1 else 0) + 2 * bitsToNat (fun u : Fin k => f u.succ)) / 2 =
          bitsToNat (fun u : Fin k => f u.succ) := by
        cases f 0
        · simp
        · simp; omega
      rw [hdiv]
      exact testBit_bitsToNat (fun u : Fin k => f u.succ) s

private lemma bitsToNat_of_testBit : ∀ {k : ℕ} (c : ℕ), c < 2 ^ k →
    bitsToNat (fun t : Fin k => c.testBit t.val) = c
  | 0, c, hc => by simp only [pow_zero] at hc; simp [bitsToNat]; omega
  | k + 1, c, hc => by
    have hc2 : c / 2 < 2 ^ k := by
      simp only [pow_succ] at hc
      omega
    have hsucc : (fun t : Fin k => c.testBit t.succ.val) = (fun t : Fin k => (c / 2).testBit t.val) := by
      funext t
      simp [Fin.val_succ, Nat.testBit_succ]
    simp only [bitsToNat, Fin.val_zero, Nat.testBit_zero, hsucc, bitsToNat_of_testBit (c / 2) hc2]
    cases hb : decide (c % 2 = 1)
    · have : c % 2 ≠ 1 := of_decide_eq_false hb
      simp; omega
    · have : c % 2 = 1 := of_decide_eq_true hb
      simp; omega

private lemma k_add_one_le_two_pow {k : ℕ} (hk : 1 ≤ k) : k + 1 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private lemma k_add_two_le_two_pow {k : ℕ} (hk : 2 ≤ k) : k + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private lemma k_add_two_le_of_gt_pow {k n : ℕ} (hk : 1 ≤ k) (hgt : 2 ^ k < n) : k + 2 ≤ n := by
  by_cases hk1 : k = 1
  · subst hk1; norm_num at hgt; omega
  · have := k_add_two_le_two_pow (by omega : 2 ≤ k); omega

/-- Cardinality of a cylinder in `HalfSignVec n` that fixes coordinates `0..m-1`. -/
private lemma card_halfCylinder {n m : ℕ} [NeZero n] (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (pat : Fin n → Bool) (hpat0 : pat 0 = true) :
    (Finset.univ.filter (fun x : HalfSignVec n => ∀ j : Fin n, j.val < m → x.1 j = pat j)).card =
      2 ^ (n - m) := by
  let S := Finset.univ.filter (fun x : HalfSignVec n => ∀ j : Fin n, j.val < m → x.1 j = pat j)
  let e : S ≃ SignVec (n - m) :=
    { toFun := fun ⟨x, _⟩ t => x.1 ⟨m + t.val, by omega⟩
      invFun := fun y =>
        ⟨⟨fun j => if hj : j.val < m then pat j else y ⟨j.val - m, by omega⟩, by
            have h0 : (0 : Fin n).val < m := by simp; omega
            simp only [h0, ↓reduceDIte, hpat0]⟩, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          intro j hj; simp [hj]⟩
      left_inv := by
        rintro ⟨x, hx⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        apply Subtype.ext; apply Subtype.ext; funext j
        by_cases hj : j.val < m
        · simp [hj, hx j hj]
        · have heq : (⟨m + (j.val - m), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          simp [hj, heq]
      right_inv := by
        intro y; funext t
        have hnot : ¬ (m + t.val < m) := by omega
        have heq : (⟨m + t.val - m, by omega⟩ : Fin (n - m)) = t := Fin.ext (by dsimp; omega)
        simp [hnot] }
  have hcard := Fintype.card_congr e
  simp [SignVec] at hcard
  exact hcard

/-- Exact norm of `classSum` for a cylinder fixing coordinates `0..m-1` with `σ ≡ true`. -/
private lemma vecNorm_halfCylinder {n m : ℕ} [NeZero n] (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (pat : Fin n → Bool) (hpat0 : pat 0 = true) :
    let S := Finset.univ.filter (fun x : HalfSignVec n => ∀ j : Fin n, j.val < m → x.1 j = pat j)
    vecNorm (classSum S (fun _ => true)) = ((2 ^ (n - m) : ℕ) : ℝ) * √(m : ℝ) := by
  intro S
  have hcard : S.card = 2 ^ (n - m) := card_halfCylinder hm1 hmn pat hpat0
  have hcoord : ∀ j : Fin n,
      classSum S (fun _ => true) j ^ 2 =
        if j.val < m then ((2 ^ (n - m) : ℕ) : ℝ) ^ 2 else 0 := by
    intro j
    by_cases hj : j.val < m
    · simp only [hj, ↓reduceIte]
      have hsum : classSum S (fun _ => true) j = (S.card : ℝ) * signVal (pat j) := by
        unfold classSum
        calc ∑ x ∈ S, signVal true * signVal (x.1 j)
            = ∑ _x ∈ S, signVal (pat j) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxj := (Finset.mem_filter.mp hx).2 j hj
              simp [signVal, hxj]
          _ = (S.card : ℝ) * signVal (pat j) := by simp
      rw [hsum, mul_pow, signVal_sq, mul_one, hcard]
    · simp only [hj, ↓reduceIte]
      let flip : HalfSignVec n ≃ HalfSignVec n :=
        { toFun := fun x => ⟨Function.update x.1 j (!(x.1 j)), by
            have hne : (0 : Fin n) ≠ j := fun h => by
              have := congrArg Fin.val h; change 0 = j.val at this; omega
            simp [Function.update_of_ne hne, x.2]⟩
          invFun := fun x => ⟨Function.update x.1 j (!(x.1 j)), by
            have hne : (0 : Fin n) ≠ j := fun h => by
              have := congrArg Fin.val h; change 0 = j.val at this; omega
            simp [Function.update_of_ne hne, x.2]⟩
          left_inv := fun x => by apply Subtype.ext; funext t; by_cases h : t = j <;> simp [h]
          right_inv := fun x => by apply Subtype.ext; funext t; by_cases h : t = j <;> simp [h] }
      have hmem : ∀ x : HalfSignVec n, flip x ∈ S ↔ x ∈ S := by
        intro x
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine forall₂_congr fun t ht => ?_
        have hne : t ≠ j := fun h => hj (h ▸ ht)
        simp [flip, Function.update_of_ne hne]
      have hneg : classSum S (fun _ => true) j = -classSum S (fun _ => true) j := by
        unfold classSum
        conv_lhs =>
          rw [← Finset.sum_bij (s := S) (t := S) (fun x _ => flip x)
            (fun x hx => (hmem x).mpr hx)
            (fun a _ b _ h => flip.injective h)
            (fun y hy => ⟨flip y, (hmem y).mpr hy, flip.right_inv y⟩)
            (fun _ _ => rfl)]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => by simp [flip, signVal_neg]
      have hz : classSum S (fun _ => true) j = 0 := by linarith
      rw [hz]; ring
  have hcount : (Finset.univ.filter (fun j : Fin n => j.val < m)).card = m := by
    have : Finset.univ.filter (fun j : Fin n => j.val < m) =
        (Finset.range m).attach.image (fun ⟨i, hi⟩ => ⟨i, by have := Finset.mem_range.mp hi; omega⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun hj => ⟨j.val, Finset.mem_range.mpr hj, Fin.ext rfl⟩,
        fun ⟨i, hi, h⟩ => h ▸ Finset.mem_range.mp hi⟩
    rw [this, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h))]; simp
  have hrowSq : rowNormSq (classSum S (fun _ => true)) =
      (((2 ^ (n - m) : ℕ) : ℝ) ^ 2) * (m : ℝ) := by
    unfold rowNormSq; simp_rw [hcoord]
    rw [← Finset.sum_filter, Finset.sum_const, hcount, nsmul_eq_mul, mul_comm]
  unfold vecNorm; rw [hrowSq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **Balanced-tree / dyadic lower bound (`prop:dyadic`, Albors et al. Thm. 3).**
For every `k ≥ 1` and `2^k ≤ n ≤ 2^(k+1)`, there exists a unit-row matrix `A ∈ U_n` with
`((2^(k+1) - n) √(k + 1) + (n - 2^k) √(k + 2)) / 2^k ≤ E‖Aε‖∞`. -/
theorem dyadic_lower_bound {k n : ℕ} (hk : 1 ≤ k) (hlo : 2 ^ k ≤ n) (hhi : n ≤ 2 ^ (k + 1)) :
    letI : NeZero n := ⟨by have := @Nat.pos_of_ne_zero (2 ^ k) (by positivity); omega⟩
    ∃ A : UnitRowMat n,
      (((2 ^ (k + 1) - n : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) +
       ((n - 2 ^ k : ℕ) : ℝ) * √((k + 2 : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ) ≤
        expectedNormInf A.1 := by
  have hk1n : k + 1 ≤ n := (k_add_one_le_two_pow hk).trans hlo
  have : NeZero n := ⟨by omega⟩
  let baseClass : HalfSignVec n → ℕ :=
    fun x => bitsToNat (fun t : Fin k => x.1 ⟨t.val + 1, by omega⟩)
  have hbc_lt : ∀ x : HalfSignVec n, baseClass x < 2 ^ k := fun x => bitsToNat_lt _
  let assign : HalfSignVec n → Fin n := fun x =>
    let c := baseClass x
    if hc : c < n - 2 ^ k then
      have hgt : 2 ^ k < n := by omega
      have hk2n : k + 2 ≤ n := k_add_two_le_of_gt_pow hk hgt
      if x.1 ⟨k + 1, by omega⟩ then ⟨c, by omega⟩ else ⟨2 ^ k + c, by omega⟩
    else ⟨c, by have := hbc_lt x; omega⟩
  let S : Fin n → Finset (HalfSignVec n) := fun i => Finset.univ.filter (fun x => assign x = i)
  have hdisj : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  rcases partition_lower_bound S (fun _ => true) hdisj with ⟨A, hA⟩
  -- Compute exact class norm for every class `i : Fin n`
  have hnorm_intact : ∀ i : Fin n, n - 2 ^ k ≤ i.val → i.val < 2 ^ k →
      vecNorm (classSum (S i) (fun _ => true)) =
        ((2 ^ (n - (k + 1)) : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) := by
    intro i hi_lo hi_hi
    let pat : Fin n → Bool := fun j =>
      if j.val = 0 then true else i.val.testBit (j.val - 1)
    have hSi : S i = Finset.univ.filter (fun x : HalfSignVec n =>
        ∀ j : Fin n, j.val < k + 1 → x.1 j = pat j) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx j hj
        have hbc_eq : baseClass x = i.val := by
          have hv := congrArg Fin.val hx
          dsimp only [assign] at hv
          split_ifs at hv <;> dsimp at hv <;> omega
        by_cases hj0 : j.val = 0
        · have : j = 0 := Fin.ext hj0; subst this; simpa [pat] using x.2
        · simp only [pat, hj0, ↓reduceIte]
          let t : Fin k := ⟨j.val - 1, by omega⟩
          have ht := testBit_bitsToNat (fun u : Fin k => x.1 ⟨u.val + 1, by omega⟩) t
          change (baseClass x).testBit (j.val - 1) = x.1 ⟨j.val - 1 + 1, by omega⟩ at ht
          have hj_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          rw [hj_eq, hbc_eq] at ht
          exact ht.symm
      · intro hx
        have hbc_eq : baseClass x = i.val := by
          dsimp only [baseClass]
          have hf : (fun t : Fin k => x.1 ⟨t.val + 1, by omega⟩) =
              (fun t : Fin k => i.val.testBit t.val) := by
            funext t
            have hxt := hx ⟨t.val + 1, by omega⟩ (by dsimp; omega)
            simp [pat] at hxt
            exact hxt
          rw [hf]
          exact bitsToNat_of_testBit i.val hi_hi
        apply Fin.ext
        dsimp only [assign]
        have hnot : ¬ (baseClass x < n - 2 ^ k) := by rw [hbc_eq]; omega
        rw [dite_eq_right hnot]; exact hbc_eq
    rw [hSi]
    exact vecNorm_halfCylinder (by omega) hk1n pat (by simp [pat])
  have hnorm_split : ∀ i : Fin n, (i.val < n - 2 ^ k ∨ 2 ^ k ≤ i.val) →
      vecNorm (classSum (S i) (fun _ => true)) =
        ((2 ^ (n - (k + 2)) : ℕ) : ℝ) * √((k + 2 : ℕ) : ℝ) := by
    intro i hsp
    have hgt : 2 ^ k < n := by omega
    have hk2n : k + 2 ≤ n := k_add_two_le_of_gt_pow hk hgt
    let c : ℕ := if i.val < 2 ^ k then i.val else i.val - 2 ^ k
    let bLast : Bool := decide (i.val < 2 ^ k)
    have hc_lt : c < n - 2 ^ k := by
      dsimp only [c]; split_ifs <;> (have := i.isLt; omega)
    have hc_lt2 : c < 2 ^ k := by
      have : n - 2 ^ k ≤ 2 ^ k := by rw [pow_succ] at hhi; omega
      omega
    let pat : Fin n → Bool := fun j =>
      if j.val = 0 then true
      else if j.val < k + 1 then c.testBit (j.val - 1)
      else bLast
    have hSi : S i = Finset.univ.filter (fun x : HalfSignVec n =>
        ∀ j : Fin n, j.val < k + 2 → x.1 j = pat j) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx j hj
        have hmatch : baseClass x = c ∧ x.1 ⟨k + 1, by omega⟩ = bLast := by
          have hv := congrArg Fin.val hx
          dsimp only [assign] at hv
          split_ifs at hv with hlt hbit <;> dsimp at hv
          · have hi_lt : i.val < 2 ^ k := hv ▸ hbc_lt x
            exact ⟨by dsimp only [c]; simp [hi_lt]; exact hv, by simp [bLast, hi_lt, hbit]⟩
          · have hi_ge : ¬ i.val < 2 ^ k := by omega
            exact ⟨by dsimp only [c]; simp [hi_ge]; omega, by simp [bLast, hi_ge, hbit]⟩
          · exfalso
            have := hbc_lt x
            rcases hsp with h1 | h2 <;> omega
        by_cases hj0 : j.val = 0
        · have : j = 0 := Fin.ext hj0; subst this; simpa [pat] using x.2
        · by_cases hjk : j.val < k + 1
          · simp only [pat, hj0, ↓reduceIte, hjk]
            let t : Fin k := ⟨j.val - 1, by omega⟩
            have ht := testBit_bitsToNat (fun u : Fin k => x.1 ⟨u.val + 1, by omega⟩) t
            change (baseClass x).testBit (j.val - 1) = x.1 ⟨j.val - 1 + 1, by omega⟩ at ht
            have hj_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            rw [hj_eq, hmatch.1] at ht
            exact ht.symm
          · have hjeq : j = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hjeq]
            simp only [pat, show ¬ (k + 1 = 0) by omega, ↓reduceIte,
              show ¬ (k + 1 < k + 1) by omega]
            exact hmatch.2
      · intro hx
        have hbc_eq : baseClass x = c := by
          dsimp only [baseClass]
          have hf : (fun t : Fin k => x.1 ⟨t.val + 1, by omega⟩) =
              (fun t : Fin k => c.testBit t.val) := by
            funext t
            have hxt := hx ⟨t.val + 1, by omega⟩ (by dsimp; omega)
            simp [pat] at hxt
            exact hxt
          rw [hf]
          exact bitsToNat_of_testBit c hc_lt2
        have hlast : x.1 ⟨k + 1, by omega⟩ = bLast := by
          have := hx ⟨k + 1, by omega⟩ (by dsimp; omega)
          simpa [pat] using this
        apply Fin.ext
        dsimp only [assign]
        simp only [hbc_eq, hc_lt, ↓reduceDIte, hlast, bLast, c]
        by_cases hi : i.val < 2 ^ k
        · simp [hi]
        · simp [hi]; omega
    rw [hSi]
    exact vecNorm_halfCylinder (by omega) hk2n pat (by simp [pat])
  -- Sum over all `i : Fin n` splitting into intact and split sets
  let isIntact : Fin n → Prop := fun i => n - 2 ^ k ≤ i.val ∧ i.val < 2 ^ k
  have hcard_intact : (Finset.univ.filter isIntact).card = 2 ^ (k + 1) - n := by
    have : Finset.univ.filter isIntact =
        (Finset.Ico (n - 2 ^ k) (2 ^ k)).attach.image (fun ⟨j, hj⟩ => ⟨j, by
          have := (Finset.mem_Ico.mp hj).2; omega⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isIntact, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hi; exact ⟨i.val, Finset.mem_Ico.mpr hi, Fin.ext rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact Finset.mem_Ico.mp hj
    rw [this, Finset.card_image_of_injective]
    · simp [Nat.card_Ico]; rw [pow_succ]; omega
    · intro a b h; apply Subtype.ext; exact congrArg Fin.val h
  have hcard_split : (Finset.univ.filter (fun i : Fin n => ¬ isIntact i)).card =
      2 * (n - 2 ^ k) := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := isIntact)
    rw [hcard_intact, Finset.card_univ, Fintype.card_fin] at htot
    rw [pow_succ] at htot hhi
    omega
  have hsum_eq : ∑ i : Fin n, vecNorm (classSum (S i) (fun _ => true)) =
      ((2 ^ (k + 1) - n : ℕ) : ℝ) * (((2 ^ (n - (k + 1)) : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ)) +
      ((2 * (n - 2 ^ k) : ℕ) : ℝ) * (((2 ^ (n - (k + 2)) : ℕ) : ℝ) * √((k + 2 : ℕ) : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isIntact]
    congr 1
    · calc ∑ i ∈ Finset.univ.filter isIntact, vecNorm (classSum (S i) (fun _ => true))
          = ∑ _i ∈ Finset.univ.filter isIntact,
              ((2 ^ (n - (k + 1)) : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun i hi => by
              have h := (Finset.mem_filter.mp hi).2
              exact hnorm_intact i h.1 h.2
        _ = ((2 ^ (k + 1) - n : ℕ) : ℝ) *
              (((2 ^ (n - (k + 1)) : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, hcard_intact, nsmul_eq_mul]
    · calc ∑ i ∈ Finset.univ.filter (fun i => ¬ isIntact i),
              vecNorm (classSum (S i) (fun _ => true))
          = ∑ _i ∈ Finset.univ.filter (fun i => ¬ isIntact i),
              ((2 ^ (n - (k + 2)) : ℕ) : ℝ) * √((k + 2 : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun i hi => by
              have h := (Finset.mem_filter.mp hi).2
              dsimp only [isIntact] at h
              exact hnorm_split i (by omega)
        _ = ((2 * (n - 2 ^ k) : ℕ) : ℝ) *
              (((2 ^ (n - (k + 2)) : ℕ) : ℝ) * √((k + 2 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, hcard_split, nsmul_eq_mul]
  rw [hsum_eq] at hA
  refine ⟨A, ?_⟩
  have hH_pos : (0 : ℝ) < ((2 ^ (n - 1) : ℕ) : ℝ) := by positivity
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hpow1 : (2 ^ k : ℕ) * 2 ^ (n - (k + 1)) = 2 ^ (n - 1) := by
    rw [← pow_add]; congr 1; omega
  have hpow1_r : ((2 ^ k : ℕ) : ℝ) * ((2 ^ (n - (k + 1)) : ℕ) : ℝ) = ((2 ^ (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast hpow1
  have hterm2 : ((2 * (n - 2 ^ k) : ℕ) : ℝ) * ((2 ^ (n - (k + 2)) : ℕ) : ℝ) =
      ((n - 2 ^ k : ℕ) : ℝ) * ((2 ^ (n - (k + 1)) : ℕ) : ℝ) := by
    by_cases hgt : 2 ^ k < n
    · have hk2n : k + 2 ≤ n := k_add_two_le_of_gt_pow hk hgt
      have hpow2 : 2 * 2 ^ (n - (k + 2)) = 2 ^ (n - (k + 1)) := by
        rw [show n - (k + 1) = (n - (k + 2)) + 1 by omega, pow_succ, mul_comm]
      have hpow2_r : (2 : ℝ) * ((2 ^ (n - (k + 2)) : ℕ) : ℝ) = ((2 ^ (n - (k + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hpow2
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_comm ((n - 2 ^ k : ℕ) : ℝ), ← mul_assoc]
      calc (2 : ℝ) * ((2 ^ (n - (k + 2)) : ℕ) : ℝ) * ((n - 2 ^ k : ℕ) : ℝ)
          = ((2 ^ (n - (k + 1)) : ℕ) : ℝ) * ((n - 2 ^ k : ℕ) : ℝ) := by rw [hpow2_r]
        _ = ((n - 2 ^ k : ℕ) : ℝ) * ((2 ^ (n - (k + 1)) : ℕ) : ℝ) := mul_comm _ _
    · have : n - 2 ^ k = 0 := by omega
      simp [this]
  have hrhs :
      ((2 ^ (k + 1) - n : ℕ) : ℝ) * (((2 ^ (n - (k + 1)) : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ)) +
      ((2 * (n - 2 ^ k) : ℕ) : ℝ) * (((2 ^ (n - (k + 2)) : ℕ) : ℝ) * √((k + 2 : ℕ) : ℝ)) =
      (((2 ^ (k + 1) - n : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) +
       ((n - 2 ^ k : ℕ) : ℝ) * √((k + 2 : ℕ) : ℝ)) * ((2 ^ (n - (k + 1)) : ℕ) : ℝ) := by
    calc _ = ((2 ^ (k + 1) - n : ℕ) : ℝ) * (((2 ^ (n - (k + 1)) : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ)) +
            (((2 * (n - 2 ^ k) : ℕ) : ℝ) * ((2 ^ (n - (k + 2)) : ℕ) : ℝ)) * √((k + 2 : ℕ) : ℝ) := by ring
      _ = ((2 ^ (k + 1) - n : ℕ) : ℝ) * (((2 ^ (n - (k + 1)) : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ)) +
            (((n - 2 ^ k : ℕ) : ℝ) * ((2 ^ (n - (k + 1)) : ℕ) : ℝ)) * √((k + 2 : ℕ) : ℝ) := by rw [hterm2]
      _ = _ := by ring
  rw [hrhs] at hA
  have hdiv :
      (((2 ^ (k + 1) - n : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) +
       ((n - 2 ^ k : ℕ) : ℝ) * √((k + 2 : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ) *
      ((2 ^ (n - 1) : ℕ) : ℝ) =
      (((2 ^ (k + 1) - n : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) +
       ((n - 2 ^ k : ℕ) : ℝ) * √((k + 2 : ℕ) : ℝ)) * ((2 ^ (n - (k + 1)) : ℕ) : ℝ) := by
    rw [← hpow1_r]
    field_simp [h2k_pos.ne']
  nlinarith

/-- Corollary at `k = 3, n = 9`: `M_9 ≥ (14 + √5) / 8`. -/
theorem M9_lower_bound :
    ∃ A : UnitRowMat 9, (14 + √5) / 8 ≤ expectedNormInf A.1 := by
  rcases dyadic_lower_bound (k := 3) (n := 9) (by omega) (by norm_num) (by norm_num) with ⟨A, hA⟩
  refine ⟨A, ?_⟩
  have h4 : √(4 : ℝ) = 2 := by norm_num
  norm_num [h4] at hA ⊢
  linarith

end DyadicLowerBound

/-! ## Section 2: Finite-`n` Rademacher lower bound and `n = 144` (`prop:rademacher-144`) -/

section RademacherLowerBound

/-- `P(|S_n| ≤ 2r)` for even `n = 2m`, where `S_n` is a sum of `n` i.i.d. Rademacher signs. -/
noncomputable def rademacherTailProb (n r : ℕ) : ℝ :=
  if n % 2 = 0 then
    let m := n / 2
    (∑ k ∈ Finset.Icc (m - r) (m + r), (Nat.choose n k : ℝ)) / ((2 ^ n : ℕ) : ℝ)
  else 0

private def signVecSumInt {n : ℕ} (s : SignVec n) : ℤ :=
  ∑ j : Fin n, signInt (s j)

private def maxAbsInt {n : ℕ} [NeZero n] (v : Fin n → ℤ) : ℕ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i => (v i).natAbs)

private lemma signVecSumInt_eq {n : ℕ} (s : SignVec n) :
    let k := (Finset.univ.filter (fun j : Fin n => s j = true)).card
    signVecSumInt s = 2 * (k : ℤ) - (n : ℤ) := by
  intro k
  have hcard : (Finset.univ.filter (fun j : Fin n => s j = true)).card +
      (Finset.univ.filter (fun j : Fin n => s j ≠ true)).card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j => s j = true)
    simpa [Fintype.card_fin] using this
  unfold signVecSumInt
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => s j = true)]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => s j = true), signInt (s j) = (k : ℤ) := by
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => s j = true), signInt (s j)
        = ∑ _j ∈ Finset.univ.filter (fun j : Fin n => s j = true), (1 : ℤ) :=
          Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2, signInt]
      _ = (k : ℤ) := by simp [k]
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ s j = true), signInt (s j) =
      -((Finset.univ.filter (fun j : Fin n => s j ≠ true)).card : ℤ) := by
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ s j = true), signInt (s j)
        = ∑ _j ∈ Finset.univ.filter (fun j : Fin n => ¬ s j = true), (-1 : ℤ) :=
          Finset.sum_congr rfl fun j hj => by
            have := (Finset.mem_filter.mp hj).2
            cases h : s j <;> simp_all [signInt]
      _ = -((Finset.univ.filter (fun j : Fin n => s j ≠ true)).card : ℤ) := by simp
  rw [h1, h2]
  omega

private lemma card_signVec_with_k_true (n k : ℕ) :
    (Finset.univ.filter (fun s : SignVec n =>
      (Finset.univ.filter (fun j : Fin n => s j = true)).card = k)).card = Nat.choose n k := by
  let S := Finset.univ.filter (fun s : SignVec n =>
    (Finset.univ.filter (fun j : Fin n => s j = true)).card = k)
  let T := (Finset.univ : Finset (Fin n)).powersetCard k
  have hbij : S.card = T.card := by
    refine Finset.card_bij (fun s _ => Finset.univ.filter (fun j : Fin n => s j = true)) ?_ ?_ ?_
    · intro s hs
      have hk := (Finset.mem_filter.mp hs).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hk⟩
    · intro s₁ _ s₂ _ heq
      funext j
      have : s₁ j = true ↔ s₂ j = true := by
        have := Finset.ext_iff.mp heq j
        simpa using this
      cases hs1 : s₁ j <;> cases hs2 : s₂ j <;> simp_all
    · intro A hA
      have hAc := (Finset.mem_powersetCard.mp hA).2
      let s : SignVec n := fun j => decide (j ∈ A)
      have hfilt : Finset.univ.filter (fun j : Fin n => s j = true) = A := by
        ext j; simp [s]
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfilt, hAc]⟩, hfilt⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma sum_signVec_tail_indicator (m r : ℕ) (hrm : r ≤ m) :
    (∑ s : SignVec (2 * m), if (signVecSumInt s).natAbs ≤ 2 * r then (1 : ℝ) else 0) =
      ∑ k ∈ Finset.Icc (m - r) (m + r), (Nat.choose (2 * m) k : ℝ) := by
  let cnt : SignVec (2 * m) → ℕ := fun s => (Finset.univ.filter (fun j : Fin (2 * m) => s j = true)).card
  have hiff : ∀ s : SignVec (2 * m),
      (signVecSumInt s).natAbs ≤ 2 * r ↔ cnt s ∈ Finset.Icc (m - r) (m + r) := by
    intro s
    have hsum := signVecSumInt_eq s
    change signVecSumInt s = 2 * (cnt s : ℤ) - ((2 * m : ℕ) : ℤ) at hsum
    rw [hsum, Finset.mem_Icc]
    omega
  simp_rw [hiff]
  calc ∑ s : SignVec (2 * m), (if cnt s ∈ Finset.Icc (m - r) (m + r) then (1 : ℝ) else 0)
      = ((Finset.univ.filter (fun s : SignVec (2 * m) => cnt s ∈ Finset.Icc (m - r) (m + r))).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ k ∈ Finset.Icc (m - r) (m + r), (Nat.choose (2 * m) k : ℝ) := by
        have hpart : (Finset.univ.filter (fun s : SignVec (2 * m) => cnt s ∈ Finset.Icc (m - r) (m + r))).card =
            ∑ k ∈ Finset.Icc (m - r) (m + r), (Finset.univ.filter (fun s : SignVec (2 * m) => cnt s = k)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext s; simp
          · intro k₁ _ k₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro s h1 h2
            simp at h1 h2; exact hne (h1.symm.trans h2)
        rw [hpart, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact_mod_cast card_signVec_with_k_true (2 * m) k

private lemma radMat_unit (n : ℕ) [NeZero n] (M : Fin n → SignVec n) :
    ∀ i : Fin n, rowNormSq (fun j => signVal (M i j) / √(n : ℝ)) = 1 := by
  intro i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  unfold rowNormSq
  have hterm : ∀ j : Fin n, (signVal (M i j) / √(n : ℝ)) ^ 2 = ((n : ℝ))⁻¹ := by
    intro j
    rw [div_pow, signVal_sq, Real.sq_sqrt hn_pos.le, one_div]
  simp_rw [hterm]
  simp [hn_pos.ne']

/-- **General finite-`n` Rademacher lower bound (`prop:rademacher-144`).**
For every even `n = 2 * m` (`m ≥ 1`), averaging over all `±1/√n` matrices yields a unit-row
matrix `A ∈ U_{2m}` with
`(2 / √(2m)) * ∑ r < m, (1 - (rademacherTailProb (2m) r)^(2m)) ≤ E‖Aε‖∞`. -/
theorem rademacher_lower_bound {m : ℕ} (hm : 1 ≤ m) :
    letI : NeZero (2 * m) := ⟨by omega⟩
    ∃ A : UnitRowMat (2 * m),
      (2 / √((2 * m : ℕ) : ℝ)) *
        ∑ r ∈ Finset.range m, (1 - rademacherTailProb (2 * m) r ^ (2 * m)) ≤
          expectedNormInf A.1 := by
  let n := 2 * m
  let : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let radMat : (Fin n → SignVec n) → UnitRowMat n := fun M =>
    ⟨fun i j => signVal (M i j) / √(n : ℝ), radMat_unit n M⟩
  let rowSum : (Fin n → SignVec n) → SignVec n → Fin n → ℤ := fun M ε i =>
    signVecSumInt (fun j => M i j == ε j)
  -- Express `maxAbsCoord (matVec (radMat M) ε)` via `maxAbsInt (rowSum M ε)`
  have hmax_eq : ∀ (M : Fin n → SignVec n) (ε : SignVec n),
      maxAbsCoord (matVec (radMat M).1 ε) = ((maxAbsInt (rowSum M ε) : ℕ) : ℝ) / √(n : ℝ) := by
    intro M ε
    have hcoord : ∀ i : Fin n,
        |matVec (radMat M).1 ε i| = (((rowSum M ε i).natAbs : ℕ) : ℝ) / √(n : ℝ) := by
      intro i
      have hval : matVec (radMat M).1 ε i = ((rowSum M ε i : ℤ) : ℝ) / √(n : ℝ) := by
        unfold matVec dot radMat rowSum signVecSumInt
        simp only [Int.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← signVal_eq_cast, ← signVal_mul]
        ring
      rw [hval, abs_div, abs_of_pos hsqn_pos]
      congr 1
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    unfold maxAbsCoord maxAbsInt
    simp_rw [hcoord]
    have : ∀ (s : Finset (Fin n)) (hs : s.Nonempty) (f : Fin n → ℕ),
        s.sup' hs (fun i => (f i : ℝ) / √(n : ℝ)) = ((s.sup' hs f : ℕ) : ℝ) / √(n : ℝ) := by
      intro s hs f
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hs _ fun i hi => ?_
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.le_sup' f hi)) hsqn_pos.le
      · rcases Finset.exists_mem_eq_sup' hs f with ⟨i, hi, heq⟩
        rw [heq]
        exact Finset.le_sup' (f := fun i => (f i : ℝ) / √(n : ℝ)) hi
    exact this Finset.univ ⟨0, Finset.mem_univ _⟩ (fun i => (rowSum M ε i).natAbs)
  -- Discrete layer-cake identity for every realization `(M, ε)`
  have hlayer : ∀ (M : Fin n → SignVec n) (ε : SignVec n),
      ((maxAbsInt (rowSum M ε) : ℕ) : ℝ) =
        2 * ∑ r ∈ Finset.range m,
          (1 - ∏ i : Fin n, if (rowSum M ε i).natAbs ≤ 2 * r then (1 : ℝ) else 0) := by
    intro M ε
    let Y := maxAbsInt (rowSum M ε)
    have heven : ∀ i : Fin n, 2 ∣ (rowSum M ε i).natAbs := by
      intro i
      have := signVecSumInt_eq (fun j => M i j == ε j)
      change rowSum M ε i = _ at this
      omega
    have hle_n : ∀ i : Fin n, (rowSum M ε i).natAbs ≤ n := by
      intro i
      have := signVecSumInt_eq (fun j => M i j == ε j)
      change rowSum M ε i = _ at this
      have hcnt_le : (Finset.univ.filter (fun j : Fin n => (M i j == ε j) = true)).card ≤ n := by
        calc _ ≤ Fintype.card (Fin n) := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      omega
    have hY_even : 2 ∣ Y := by
      rcases Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ _⟩ (fun i => (rowSum M ε i).natAbs) with
        ⟨i, _, hi⟩
      change Y = (rowSum M ε i).natAbs at hi
      rw [hi]; exact heven i
    have hY_le : Y ≤ 2 * m := by
      refine Finset.sup'_le _ _ fun i _ => hle_n i
    have hterm_eq : ∀ r ∈ Finset.range m,
        (1 - ∏ i : Fin n, if (rowSum M ε i).natAbs ≤ 2 * r then (1 : ℝ) else 0) =
          if r < Y / 2 then (1 : ℝ) else 0 := by
      intro r _
      by_cases hYle : Y ≤ 2 * r
      · have hall : ∀ i : Fin n, (rowSum M ε i).natAbs ≤ 2 * r := fun i =>
          (Finset.le_sup' (f := fun i => (rowSum M ε i).natAbs) (Finset.mem_univ i)).trans hYle
        have hnot : ¬ (r < Y / 2) := by omega
        simp [hall, hnot]
      · rcases Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ _⟩ (fun i => (rowSum M ε i).natAbs) with
          ⟨i₀, _, hi₀⟩
        have hnoti : ¬ ((rowSum M ε i₀).natAbs ≤ 2 * r) := by
          change Y = (rowSum M ε i₀).natAbs at hi₀; omega
        have hprod0 : (∏ i : Fin n, if (rowSum M ε i).natAbs ≤ 2 * r then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hnoti])
        have hlt : r < Y / 2 := by omega
        simp [hprod0, hlt]
    rw [Finset.sum_congr rfl hterm_eq]
    have hsum_ind : ∑ r ∈ Finset.range m, (if r < Y / 2 then (1 : ℝ) else 0) = ((Y / 2 : ℕ) : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfilt : (Finset.range m).filter (fun r => r < Y / 2) = Finset.range (Y / 2) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]
    rw [hsum_ind]
    have hmul2 : 2 * (Y / 2) = Y := by omega
    exact_mod_cast hmul2.symm
  -- Compute exact sum over all Rademacher matrices `M` for a fixed `ε`
  let rhs : ℝ := (2 / √(n : ℝ)) *
    ∑ r ∈ Finset.range m, (1 - rademacherTailProb n r ^ n)
  have hcard_M : ((Fintype.card (Fin n → SignVec n) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) ^ n := by
    have : Fintype.card (Fin n → SignVec n) = (2 ^ n) ^ n := by
      simp [SignVec]
    exact_mod_cast this
  have hsum_eps : ∀ ε : SignVec n,
      ∑ M : Fin n → SignVec n, maxAbsCoord (matVec (radMat M).1 ε) =
        ((2 ^ n : ℕ) : ℝ) ^ n * rhs := by
    intro ε
    simp_rw [hmax_eq, hlayer, ← Finset.sum_div]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hprod_sum : ∀ r ∈ Finset.range m,
        ∑ M : Fin n → SignVec n,
          (1 - ∏ i : Fin n, if (rowSum M ε i).natAbs ≤ 2 * r then (1 : ℝ) else 0) =
        ((2 ^ n : ℕ) : ℝ) ^ n * (1 - rademacherTailProb n r ^ n) := by
      intro r hr
      have hrm : r ≤ m := le_of_lt (Finset.mem_range.mp hr)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        hcard_M]
      let g : SignVec n → ℝ := fun s => if (signVecSumInt s).natAbs ≤ 2 * r then 1 else 0
      have hpi :
          ∑ M : Fin n → SignVec n, ∏ i : Fin n, g (fun j => M i j == ε j) =
          ∏ _i : Fin n, ∑ s : SignVec n, g (fun j => s j == ε j) := by
        symm
        exact Fintype.prod_sum (fun (_ : Fin n) (s : SignVec n) => g (fun j => s j == ε j))
      change ((2 ^ n : ℕ) : ℝ) ^ n -
          ∑ M : Fin n → SignVec n, ∏ i : Fin n, g (fun j => M i j == ε j) = _
      rw [hpi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      -- Remove `ε` via bijection `s ↦ fun j => s j == ε j`
      let e : SignVec n ≃ SignVec n :=
        { toFun := fun s j => s j == ε j
          invFun := fun s j => s j == ε j
          left_inv := fun s => by funext j; dsimp; cases s j <;> cases ε j <;> rfl
          right_inv := fun s => by funext j; dsimp; cases s j <;> cases ε j <;> rfl }
      have hinner : ∑ s : SignVec n, g (e s) =
          ∑ k ∈ Finset.Icc (m - r) (m + r), (Nat.choose n k : ℝ) := by
        rw [Equiv.sum_comp e g]
        exact sum_signVec_tail_indicator m r hrm
      change ((2 ^ n : ℕ) : ℝ) ^ n - (∑ s : SignVec n, g (e s)) ^ n = _
      rw [hinner]
      have hprob : rademacherTailProb n r =
          (∑ k ∈ Finset.Icc (m - r) (m + r), (Nat.choose n k : ℝ)) / ((2 ^ n : ℕ) : ℝ) := by
        simp [rademacherTailProb, n]
      rw [hprob, div_pow]
      have hne : ((2 ^ n : ℕ) : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hne]
    rw [Finset.sum_congr rfl hprod_sum, ← Finset.mul_sum]
    simp only [rhs]; ring
  have hsum_all : ∑ M : Fin n → SignVec n, expectedNormInf (radMat M).1 =
      ((2 ^ n : ℕ) : ℝ) ^ n * rhs := by
    unfold expectedNormInf
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hsum_eps]
    rw [Finset.sum_const, Finset.card_univ]
    have hcard_eps : Fintype.card (SignVec n) = 2 ^ n := by simp [SignVec]
    rw [hcard_eps, nsmul_eq_mul]
    have hne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  -- Conclude by averaging (`∃ M, rhs ≤ expectedNormInf (radMat M).1`)
  by_contra hnone
  push Not at hnone
  have hlt : ∑ M : Fin n → SignVec n, expectedNormInf (radMat M).1 <
      ∑ _M : Fin n → SignVec n, rhs :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun M _ => hnone (radMat M)
  rw [hsum_all, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_M] at hlt
  exact lt_irrefl _ hlt

end RademacherLowerBound

/-! ## Section 3: Bonferroni integral identity (`rem:bonferroni`) -/

section Bonferroni

/-- **Bonferroni integral identity (`rem:bonferroni`).**
For every `x₀ ≤ 0`, `x₀ + ∫ u in (x₀, ∞), min 1 (exp (-u)) = 1`. -/
theorem bonferroni_integral_identity {x₀ : ℝ} (hx₀ : x₀ ≤ 0) :
    x₀ + ∫ u in Set.Ioi x₀, min (1 : ℝ) (Real.exp (-u)) = 1 := by
  have hunion : Set.Ioi x₀ = Set.Ioc x₀ 0 ∪ Set.Ioi 0 := (Set.Ioc_union_Ioi_eq_Ioi hx₀).symm
  have hdisj : Disjoint (Set.Ioc x₀ 0) (Set.Ioi 0) := Set.Ioc_disjoint_Ioi_same
  have heq_left : Set.EqOn (fun u : ℝ => min (1 : ℝ) (Real.exp (-u))) (fun _ => (1 : ℝ))
      (Set.Ioc x₀ 0) := fun u hu => by
    have : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith [hu.2])
    exact min_eq_left this
  have heq_right : Set.EqOn (fun u : ℝ => min (1 : ℝ) (Real.exp (-u))) (fun u => Real.exp (-u))
      (Set.Ioi 0) := fun u hu => by
    have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])
    exact min_eq_right this
  have hint_left : MeasureTheory.IntegrableOn (fun u : ℝ => min (1 : ℝ) (Real.exp (-u)))
      (Set.Ioc x₀ 0) := by
    refine (MeasureTheory.integrableOn_const (C := (1 : ℝ)) ?_).congr_fun heq_left.symm
      measurableSet_Ioc
    simp
  have hint_right : MeasureTheory.IntegrableOn (fun u : ℝ => min (1 : ℝ) (Real.exp (-u)))
      (Set.Ioi 0) := by
    have h0 : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp ((-1 : ℝ) * u)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    have h1 : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
      simpa using h0
    exact h1.congr_fun heq_right.symm measurableSet_Ioi
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_left hint_right]
  have hval_left : ∫ u in Set.Ioc x₀ 0, min (1 : ℝ) (Real.exp (-u)) = -x₀ := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq_left,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hx₀]
    ring
  have hval_right : ∫ u in Set.Ioi 0, min (1 : ℝ) (Real.exp (-u)) = 1 := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq_right]
    have := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) (0 : ℝ)
    simpa using this
  rw [hval_left, hval_right]
  ring

end Bonferroni

end Open100.Open065Ext
