import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# OPEN-012: Disproof of real-rootedness of descent polynomials of skew shapes

We formalize the complete disproof of OPEN-012 in Lean 4 (standalone on Mathlib `v4.36.0`,
zero `sorry`, zero `native_decide`, standard axioms only):

1. **Exact combinatorial definitions**: skew shape `λ / μ`, standard Young tableaux `SYT s`
   (as a `Fintype`), descent set `SYT.descentSet`, descent number `SYT.des`, descent polynomial
   `descentPoly s : Polynomial ℤ`, and `RealRooted` (`Splits` over `ℝ`).
2. **Laguerre / Turán necessity theorem**: if `p : Polynomial ℝ` splits over `ℝ`, then
   `(p.derivative.eval t)^2 - p.eval t * p.derivative.derivative.eval t ≥ 0` for all `t : ℝ`.
3. **Proposition 1 (exact 2-row formula)** proved directly from `SYT` via:
   - an exact descent-preserving bijection between `SYT (skew2Row a b c)` and valid binary words,
   - André's reflection involution (`reverse ∘ not` after the first hitting time), which preserves
     `AB`-descents identically,
   - an exact Pascal induction counting binary words with `p` zeros, `q` ones, and `k` descents.
4. **Minimal counterexample `(15, 9) / (7)` (`n = 17`)**: exact descent polynomial
   `X * (56 + 1008 X + 4704 X^2 + 8820 X^3 + 7056 X^4 + 2352 X^5 + 288 X^6 + 9 X^7)`,
   exact rational evaluations at `t = -3/7` matching `proof.md`, Turán value
   `-737345935239 / 1977326743 < 0`, and `¬ RealRooted (descentPoly (skew2Row 7 2 6))`.
5. **Infinite counterexample families**:
   - **2-row ribbons (`b = 1`)**: `¬ RealRooted (descentPoly (skew2Row (m - 1) 1 (m - 1)))`
     for **every** integer `m ≥ 11`.
   - **Overlap `b = 2`**: `¬ RealRooted (descentPoly (skew2Row (m - 2) 2 (m - 2)))`
     for **every** integer `m ≥ 9`.
   - **Every fixed overlap `b ≥ 1`**: explicit threshold `M(b)` such that
     `¬ RealRooted (descentPoly (skew2Row (m - b) b (m - b)))` for all `m ≥ M(b)`.
-/

namespace Open100.Open012

open scoped BigOperators
open Polynomial Finset

/-! ## 1. Skew shapes, standard Young tableaux, descents, and real-rootedness -/

/-- A skew shape `λ / μ` in English notation: weakly decreasing row lengths `lam` and `mu`
with `μ_i ≤ λ_i` for every row `i`. -/
structure SkewShape where
  lam : List ℕ
  mu : List ℕ
  lam_anti : lam.Pairwise (· ≥ ·)
  mu_anti : mu.Pairwise (· ≥ ·)
  mu_le_lam : ∀ i, mu.getD i 0 ≤ lam.getD i 0

namespace SkewShape

/-- The finite set of boxes `(r, c)` in `λ / μ` (0-indexed rows top-to-bottom, columns
left-to-right). -/
def cells (s : SkewShape) : Finset (ℕ × ℕ) :=
  ((List.range s.lam.length).flatMap fun r =>
    (List.range (s.lam.getD r 0 - s.mu.getD r 0)).map fun k =>
      (r, s.mu.getD r 0 + k)).toFinset

lemma mem_cells_iff (s : SkewShape) (p : ℕ × ℕ) :
    p ∈ s.cells ↔ s.mu.getD p.1 0 ≤ p.2 ∧ p.2 < s.lam.getD p.1 0 := by
  rcases p with ⟨r, c⟩
  simp only [cells, List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨r', _, k, hk, rfl, rfl⟩
    have hle := s.mu_le_lam r'
    omega
  · rintro ⟨hlo, hhi⟩
    have hr : r < s.lam.length := by
      by_contra h
      push Not at h
      have h0 : s.lam.getD r 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
      omega
    exact ⟨r, hr, c - s.mu.getD r 0, by omega, rfl, by omega⟩

/-- Number of boxes `|λ / μ|`. -/
def size (s : SkewShape) : ℕ := s.cells.card

end SkewShape

/-- A standard Young tableau of skew shape `s`, represented by the position `pos i` of each
entry `i ∈ Fin s.size` (corresponding to label `i + 1`). Entries increase strictly along rows
(left-to-right) and columns (top-to-bottom). -/
@[ext]
structure SYT (s : SkewShape) where
  pos : Fin s.size → ℕ × ℕ
  mem : ∀ i, pos i ∈ s.cells
  inj : Function.Injective pos
  mono_row : ∀ i j, (pos i).1 = (pos j).1 → (pos i).2 < (pos j).2 → i < j
  mono_col : ∀ i j, (pos i).2 = (pos j).2 → (pos i).1 < (pos j).1 → i < j

namespace SYT

/-- Underlying map into the subtype `{p // p ∈ s.cells}`. -/
def toFun {s : SkewShape} (T : SYT s) : Fin s.size → {p // p ∈ s.cells} :=
  fun i => ⟨T.pos i, T.mem i⟩

lemma toFun_injective {s : SkewShape} : Function.Injective (toFun (s := s)) :=
  fun _ _ h => SYT.ext (funext fun i => congrArg Subtype.val (congrFun h i))

instance {s : SkewShape} : DecidableEq (SYT s) :=
  fun T₁ T₂ => decidable_of_iff (T₁.pos = T₂.pos)
    ⟨fun h => SYT.ext h, fun h => congrArg SYT.pos h⟩

noncomputable instance {s : SkewShape} : Fintype (SYT s) :=
  Fintype.ofInjective (toFun (s := s)) toFun_injective

/-- For any `T : SYT s`, `toFun T` is automatically bijective since both sets have size `s.size`. -/
lemma toFun_bijective {s : SkewShape} (T : SYT s) : Function.Bijective T.toFun := by
  have hinj : Function.Injective T.toFun := fun _ _ h => T.inj (congrArg Subtype.val h)
  have hcard : Fintype.card (Fin s.size) = Fintype.card {p // p ∈ s.cells} := by
    rw [Fintype.card_fin, Fintype.card_coe]; rfl
  exact (Fintype.bijective_iff_injective_and_card T.toFun).mpr ⟨hinj, hcard⟩

/-- The entry `i ∈ Fin s.size` occupying cell `p ∈ s.cells`. -/
noncomputable def entry {s : SkewShape} (T : SYT s) (p : {p // p ∈ s.cells}) : Fin s.size :=
  (Equiv.ofBijective T.toFun T.toFun_bijective).symm p

lemma pos_entry {s : SkewShape} (T : SYT s) (p : {p // p ∈ s.cells}) :
    T.pos (T.entry p) = p.1 :=
  congrArg Subtype.val ((Equiv.ofBijective T.toFun T.toFun_bijective).apply_symm_apply p)

lemma entry_strictMono_row {s : SkewShape} (T : SYT s)
    {p q : {p // p ∈ s.cells}} (hr : p.1.1 = q.1.1) (hc : p.1.2 < q.1.2) :
    T.entry p < T.entry q :=
  T.mono_row (T.entry p) (T.entry q) (by rw [T.pos_entry, T.pos_entry, hr])
    (by rw [T.pos_entry, T.pos_entry]; exact hc)

lemma entry_strictMono_col {s : SkewShape} (T : SYT s)
    {p q : {p // p ∈ s.cells}} (hc : p.1.2 = q.1.2) (hr : p.1.1 < q.1.1) :
    T.entry p < T.entry q :=
  T.mono_col (T.entry p) (T.entry q) (by rw [T.pos_entry, T.pos_entry, hc])
    (by rw [T.pos_entry, T.pos_entry]; exact hr)

/-- The ordinary descent set `{i ∈ {0, ..., n-2} | row_T(i+1) > row_T(i)}` (0-indexed). -/
def descentSet {s : SkewShape} (T : SYT s) : Finset ℕ :=
  (Finset.range (s.size - 1)).filter fun i =>
    if h : i + 1 < s.size then (T.pos ⟨i + 1, h⟩).1 > (T.pos ⟨i, by omega⟩).1 else False

/-- Number of ordinary descents of `T`. -/
def des {s : SkewShape} (T : SYT s) : ℕ := (T.descentSet).card

end SYT

/-- The ordinary descent polynomial `W_{λ/μ}(t) = ∑_{T ∈ SYT(λ/μ)} t^{des(T)} ∈ ℤ[t]`. -/
noncomputable def descentPoly (s : SkewShape) : Polynomial ℤ :=
  ∑ T : SYT s, Polynomial.X ^ T.des

/-- A polynomial over `ℤ` is real-rooted if its image in `ℝ[t]` splits completely over `ℝ`. -/
def RealRooted (p : Polynomial ℤ) : Prop :=
  (p.map (Int.castRingHom ℝ)).Splits

/-! ## 2. Self-contained Laguerre / Turán necessity theorem -/

/-- The Turán (Laguerre) expression `p'(t)^2 - p(t) p''(t)`. -/
noncomputable def turan (p : Polynomial ℝ) (t : ℝ) : ℝ :=
  (p.derivative.eval t) ^ 2 - p.eval t * p.derivative.derivative.eval t

lemma turan_mul (p q : Polynomial ℝ) (t : ℝ) :
    turan (p * q) t = (q.eval t) ^ 2 * turan p t + (p.eval t) ^ 2 * turan q t := by
  simp only [turan, derivative_mul, derivative_add, eval_mul, eval_add]
  ring

/-- **Turán / Laguerre necessity theorem**: if `p : Polynomial ℝ` splits over `ℝ`, then
`p'(t)^2 - p(t) p''(t) ≥ 0` for all `t ∈ ℝ` (purely algebraic, valid even at roots of `p`). -/
theorem turan_nonneg_of_splits {p : Polynomial ℝ} (hp : p.Splits) (t : ℝ) :
    0 ≤ turan p t := by
  change p ∈ Submonoid.closure ({C a | a : ℝ} ∪ {X + C a | a : ℝ}) at hp
  induction hp using Submonoid.closure_induction with
  | mem f hf =>
    rcases hf with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simp [turan]
    · simp [turan]
  | one => simp [turan]
  | mul f g _ _ ihf ihg =>
    rw [turan_mul]
    positivity

lemma not_realRooted_of_X_mul_turan_neg {p P : Polynomial ℤ}
    (hp : p = Polynomial.X * P) (t : ℝ)
    (ht : turan (P.map (Int.castRingHom ℝ)) t < 0) :
    ¬ RealRooted p := by
  intro hrr
  have hsp : (Polynomial.X * P.map (Int.castRingHom ℝ)).Splits := by
    rw [RealRooted, hp] at hrr
    simpa [Polynomial.map_mul] using hrr
  have hP := hsp.of_X_mul
  linarith [turan_nonneg_of_splits hP t]

/-! ## 3. Binary words, descent counts, and André's reflection principle -/

/-- Number of ordinary descents (`false` immediately followed by `true`, i.e., `AB`) in a binary
word `w`. -/
def listDes : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if !x && y then 1 else 0) + listDes (y :: rest)

lemma listDes_cons_true (w : List Bool) : listDes (true :: w) = listDes w := by
  cases w <;> simp [listDes]

lemma listDes_replicate_true (n : ℕ) : listDes (List.replicate n true) = 0 := by
  induction n with
  | zero => simp [listDes]
  | succ n ih => simp [List.replicate_succ, listDes_cons_true, ih]

lemma listDes_replicate_false (n : ℕ) : listDes (List.replicate n false) = 0 := by
  induction n with
  | zero => simp [listDes]
  | succ n ih =>
    cases n with
    | zero => simp [listDes]
    | succ m => simpa [List.replicate_succ, listDes] using ih

lemma listDes_map_not_reverse (w : List Bool) :
    listDes (w.map Bool.not).reverse = listDes w := by
  induction w with
  | nil => simp [listDes]
  | cons x xs ih =>
    cases xs with
    | nil => simp [listDes]
    | cons y ys =>
      simp only [List.map_cons, List.reverse_cons] at ih ⊢
      have hstep : ∀ (u : List Bool) (a b : Bool),
          listDes (u ++ [a, b]) = listDes (u ++ [a]) + (if !a && b then 1 else 0) := by
        intro u a b
        induction u with
        | nil => simp [listDes]
        | cons z zs ihz =>
          cases zs with
          | nil => simp [listDes]
          | cons w ws =>
            simp only [List.cons_append, listDes] at ihz ⊢
            omega
      have happ : (ys.map Bool.not).reverse ++ [!y] ++ [!x] =
          (ys.map Bool.not).reverse ++ [!y, !x] := by simp
      rw [happ, hstep, ih]
      simp only [listDes, Bool.not_not]
      have hcomm : (y && !x) = (!x && y) := by cases x <;> cases y <;> rfl
      rw [hcomm]
      omega

lemma listDes_getElem_eq (w : List Bool) :
    listDes w = ((Finset.range (w.length - 1)).filter fun i =>
      if h : i + 1 < w.length then !w[i] && w[i + 1] else false).card := by
  induction w with
  | nil => simp [listDes]
  | cons x xs ih =>
    cases xs with
    | nil => simp [listDes]
    | cons y ys =>
      have hlen : (x :: y :: ys).length - 1 = ys.length + 1 := by simp
      have hlen' : (y :: ys).length - 1 = ys.length := by simp
      rw [hlen, Finset.range_add_one', Finset.filter_insert]
      have hnotmem : 0 ∉ ((Finset.range ys.length).filter
          (fun i => if h : i + 1 < (y :: ys).length then !(y :: ys)[i] && (y :: ys)[i + 1] else false)).image (· + 1) := by
        simp
      have hcard_img : (((Finset.range ys.length).filter fun i =>
            if h : i + 1 < (y :: ys).length then !(y :: ys)[i] && (y :: ys)[i + 1] else false).image (· + 1)).card =
          listDes (y :: ys) := by
        rw [Finset.card_image_of_injective _ Nat.succ_injective, ← hlen', ← ih]
      have hfilt_shift :
          (Finset.map ⟨fun i => i + 1, Nat.succ_injective⟩ (Finset.range ys.length)).filter
            (fun i => if h : i + 1 < (x :: y :: ys).length then !(x :: y :: ys)[i] && (x :: y :: ys)[i + 1] else false) =
          ((Finset.range ys.length).filter
            (fun i => if h : i + 1 < (y :: ys).length then !(y :: ys)[i] && (y :: ys)[i + 1] else false)).image (· + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_image, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨i, hi, rfl⟩, hp⟩
          refine ⟨i, ⟨hi, ?_⟩, rfl⟩
          have h1 : i + 1 < (y :: ys).length := by simp; omega
          have h2 : i + 1 + 1 < (x :: y :: ys).length := by simp; omega
          simpa [h1, h2] using hp
        · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
          refine ⟨⟨i, hi, rfl⟩, ?_⟩
          have h1 : i + 1 < (y :: ys).length := by simp; omega
          have h2 : i + 1 + 1 < (x :: y :: ys).length := by simp; omega
          simpa [h1, h2] using hp
      have h0cond : (if h : 0 + 1 < (x :: y :: ys).length then !(x :: y :: ys)[0] && (x :: y :: ys)[0 + 1] else false) =
          (!x && y) := by simp
      rw [h0cond]
      simp only [listDes]
      by_cases hxy : (!x && y) = true
      · simp only [hxy, ite_true]
        rw [hfilt_shift, Finset.card_insert_of_notMem hnotmem, hcard_img]; omega
      · simp only [hxy, Bool.false_eq_true, ite_false]
        rw [hfilt_shift, hcard_img, zero_add]

/-- Finite set of all binary words with `p` occurrences of `false` (`A`) and `q` occurrences
of `true` (`B`). -/
def words : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | p + 1, 0 => {List.replicate (p + 1) false}
  | 0, q + 1 => {List.replicate (q + 1) true}
  | p + 1, q + 1 =>
    (words p (q + 1)).image (false :: ·) ∪ (words (p + 1) q).image (true :: ·)

lemma mem_words_iff (w : List Bool) :
    ∀ p q : ℕ, w ∈ words p q ↔ w.count false = p ∧ w.count true = q := by
  induction w with
  | nil =>
    intro p q
    cases p <;> cases q <;> simp [words]
  | cons b bs ih =>
    intro p q
    cases p with
    | zero =>
      cases q with
      | zero =>
        simp only [words, Finset.mem_singleton, List.cons_ne_nil, false_iff, not_and,
          List.count_cons]
        cases b <;> simp
      | succ q =>
        simp only [words, Finset.mem_singleton, List.count_cons]
        constructor
        · intro h
          rw [← List.count_cons, ← List.count_cons, h]
          simp [List.count_replicate]
        · rintro ⟨hf, ht⟩
          have hb : b = true := by cases b <;> simp at hf ⊢
          subst hb
          simp only [show (true == false) = false by rfl, Bool.false_eq_true, ↓reduceIte,
            add_zero, beq_self_eq_true] at hf ht
          have := (ih 0 q).mpr ⟨hf, by omega⟩
          cases q with
          | zero => simp [words] at this; subst this; rfl
          | succ q => simp [words] at this; subst this; simp [List.replicate_succ]
    | succ p =>
      cases q with
      | zero =>
        simp only [words, Finset.mem_singleton, List.count_cons]
        constructor
        · intro h
          rw [← List.count_cons, ← List.count_cons, h]
          simp [List.count_replicate]
        · rintro ⟨hf, ht⟩
          have hb : b = false := by cases b <;> simp at ht ⊢
          subst hb
          simp only [show (false == true) = false by rfl, Bool.false_eq_true, ↓reduceIte,
            add_zero, beq_self_eq_true] at hf ht
          have := (ih p 0).mpr ⟨by omega, ht⟩
          cases p with
          | zero => simp [words] at this; subst this; rfl
          | succ p => simp [words] at this; subst this; simp [List.replicate_succ]
      | succ q =>
        simp only [words, Finset.mem_union, Finset.mem_image, List.cons.injEq, List.count_cons]
        cases b with
        | false =>
          constructor
          · rintro (⟨u, hu, _, rfl⟩ | ⟨_, _, h, _⟩)
            · have := (ih p (q + 1)).mp hu; simp; omega
            · cases h
          · rintro ⟨hf, ht⟩
            simp at hf ht
            exact Or.inl ⟨bs, (ih p (q + 1)).mpr ⟨by omega, ht⟩, rfl, rfl⟩
        | true =>
          constructor
          · rintro (⟨_, _, h, _⟩ | ⟨u, hu, _, rfl⟩)
            · cases h
            · have := (ih (p + 1) q).mp hu; simp; omega
          · rintro ⟨hf, ht⟩
            simp at hf ht
            exact Or.inr ⟨bs, (ih (p + 1) q).mpr ⟨hf, by omega⟩, rfl, rfl⟩

lemma listDes_cons_false_eq_zero_imp (u : List Bool) (hu : listDes (false :: u) = 0) :
    u.count true = 0 := by
  induction u with
  | nil => simp
  | cons b bs ih =>
    cases b
    · simp only [listDes, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_add] at hu
      have := ih hu
      simpa [List.count_cons] using this
    · simp [listDes] at hu

/-- Exact count of words in `words p q` with `k` descents, separated by first letter. -/
private lemma card_words_des_AB (n : ℕ) :
    ∀ p q : ℕ, p + q = n →
    (∀ k : ℕ,
      (((words p q).filter fun w => w.head? = some true ∧ listDes w = k).card =
        if q = 0 then 0 else Nat.choose p k * Nat.choose (q - 1) k) ∧
      (((words p q).filter fun w => w.head? = some false ∧ listDes w = k).card =
        if p = 0 then 0
        else if q = 0 then (if k = 0 then 1 else 0)
        else if k = 0 then 0
        else Nat.choose p k * Nat.choose (q - 1) (k - 1))) := by
  induction n with
  | zero =>
    intro p q h k
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp hq
    simp [words]
  | succ n ih =>
    intro p q hpq k
    cases p with
    | zero =>
      have hq : q = n + 1 := by omega
      subst hq
      constructor
      · simp only [words, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Nat.choose_zero_right, Nat.choose_zero_succ]
        rw [Finset.filter_singleton]
        have hh : (List.replicate (n + 1) true).head? = some true := by simp [List.replicate_succ]
        cases k with
        | zero => simp [hh, listDes_replicate_true]
        | succ k => simp [hh, listDes_replicate_true, Nat.choose_eq_zero_of_lt]
      · simp [words, List.replicate_succ]
    | succ p =>
      cases q with
      | zero =>
        constructor
        · simp [words, List.replicate_succ]
        · simp only [words, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [Finset.filter_singleton]
          have hh : (List.replicate (p + 1) false).head? = some false := by simp [List.replicate_succ]
          cases k with
          | zero => simp [hh, listDes_replicate_false]
          | succ k => simp [hh, listDes_replicate_false]
      | succ q =>
        have hB := ih (p + 1) q (by omega)
        have hA := ih p (q + 1) (by omega)
        constructor
        · -- Starting with `true`
          simp only [words, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          rw [Finset.filter_union, Finset.filter_image, Finset.filter_image]
          have hempty : ((words p (q + 1)).filter fun w => (false :: w).head? = some true ∧ listDes (false :: w) = k) = ∅ := by
            ext w; simp
          rw [hempty, Finset.image_empty, Finset.empty_union,
            Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
          have hfilt : ((words (p + 1) q).filter fun w => (true :: w).head? = some true ∧ listDes (true :: w) = k) =
              ((words (p + 1) q).filter fun w => w.head? = some true ∧ listDes w = k) ∪
              ((words (p + 1) q).filter fun w => w.head? = some false ∧ listDes w = k) := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_union, List.head?_cons, true_and, listDes_cons_true]
            constructor
            · rintro ⟨hw, hd⟩
              cases w with
              | nil =>
                have := (mem_words_iff [] (p + 1) q).mp hw; simp at this
              | cons b bs =>
                cases b
                · right; exact ⟨hw, rfl, hd⟩
                · left; exact ⟨hw, rfl, hd⟩
            · rintro (⟨hw, _, hd⟩ | ⟨hw, _, hd⟩) <;> exact ⟨hw, hd⟩
          have hdisj : Disjoint
              ((words (p + 1) q).filter fun w => w.head? = some true ∧ listDes w = k)
              ((words (p + 1) q).filter fun w => w.head? = some false ∧ listDes w = k) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            simp only [Finset.mem_filter] at h1 h2
            rw [h1.2.1] at h2; cases h2.2.1
          rw [hfilt, Finset.card_union_of_disjoint hdisj, (hB k).1, (hB k).2]
          cases q with
          | zero => cases k <;> simp
          | succ q =>
            cases k with
            | zero => simp
            | succ k =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel]
              rw [← Nat.mul_add, add_comm (q.choose (k + 1)) (q.choose k), ← Nat.choose_succ_succ]
        · -- Starting with `false`
          simp only [words, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          rw [Finset.filter_union, Finset.filter_image, Finset.filter_image]
          have hempty : ((words (p + 1) q).filter fun w => (true :: w).head? = some false ∧ listDes (true :: w) = k) = ∅ := by
            ext w; simp
          rw [hempty, Finset.image_empty, Finset.union_empty,
            Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
          cases k with
          | zero =>
            simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro w hw ⟨_, hd⟩
            have hcnt := (mem_words_iff w p (q + 1)).mp hw
            have := listDes_cons_false_eq_zero_imp w hd
            omega
          | succ k =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            have hfilt : ((words p (q + 1)).filter fun w => (false :: w).head? = some false ∧ listDes (false :: w) = k + 1) =
                ((words p (q + 1)).filter fun w => w.head? = some true ∧ listDes w = k) ∪
                ((words p (q + 1)).filter fun w => w.head? = some false ∧ listDes w = k + 1) := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_union, List.head?_cons, true_and]
              constructor
              · rintro ⟨hw, hd⟩
                cases w with
                | nil =>
                  have := (mem_words_iff [] p (q + 1)).mp hw; simp at this
                | cons b bs =>
                  cases b
                  · right
                    simp only [listDes, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_add] at hd
                    exact ⟨hw, rfl, hd⟩
                  · left
                    simp only [listDes, Bool.not_false, Bool.and_true, ↓reduceIte] at hd
                    exact ⟨hw, rfl, by omega⟩
              · rintro (⟨hw, hh, hd⟩ | ⟨hw, hh, hd⟩)
                · cases w with
                  | nil => simp at hh
                  | cons b bs =>
                    simp at hh; subst hh; exact ⟨hw, by simp [listDes, hd]; omega⟩
                · cases w with
                  | nil => simp at hh
                  | cons b bs =>
                    simp at hh; subst hh; exact ⟨hw, by simp [listDes, hd]⟩
            have hdisj : Disjoint
                ((words p (q + 1)).filter fun w => w.head? = some true ∧ listDes w = k)
                ((words p (q + 1)).filter fun w => w.head? = some false ∧ listDes w = k + 1) := by
              rw [Finset.disjoint_left]; intro w h1 h2
              simp only [Finset.mem_filter] at h1 h2
              rw [h1.2.1] at h2; cases h2.2.1
            rw [hfilt, Finset.card_union_of_disjoint hdisj, (hA k).1, (hA (k + 1)).2]
            cases p with
            | zero =>
              cases k with
              | zero => simp [Nat.choose_zero_right]
              | succ k =>
                have hc : Nat.choose 1 (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
                simp [Nat.choose_one_right, Nat.choose_zero_succ, hc]
            | succ p =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel]
              rw [← Nat.add_mul, ← Nat.choose_succ_succ]

/-- **Narayana / weak-composition identity**: the number of binary words with `p` zeros (`A`),
`q` ones (`B`), and `k` descents (`AB`) equals `C(p, k) * C(q, k)`. -/
theorem card_words_des (p q k : ℕ) :
    ((words p q).filter fun w => listDes w = k).card = Nat.choose p k * Nat.choose q k := by
  have h := card_words_des_AB (p + q) p q rfl k
  by_cases hp0 : p = 0
  · subst hp0
    by_cases hq0 : q = 0
    · subst hq0; cases k <;> simp [words, listDes, Finset.filter_singleton]
    · have hfilt : ((words 0 q).filter fun w => listDes w = k) =
          ((words 0 q).filter fun w => w.head? = some true ∧ listDes w = k) := by
        ext w; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hw, hd⟩
          have hc := (mem_words_iff w 0 q).mp hw
          cases w with
          | nil => simp at hc; omega
          | cons b bs =>
            cases b
            · simp at hc
            · exact ⟨hw, rfl, hd⟩
        · rintro ⟨hw, _, hd⟩; exact ⟨hw, hd⟩
      rw [hfilt, h.1]
      cases q with
      | zero => omega
      | succ q =>
        cases k with
        | zero => simp
        | succ k => simp
  · have hfilt : ((words p q).filter fun w => listDes w = k) =
        ((words p q).filter fun w => w.head? = some true ∧ listDes w = k) ∪
        ((words p q).filter fun w => w.head? = some false ∧ listDes w = k) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_union]; constructor
      · rintro ⟨hw, hd⟩
        have hc := (mem_words_iff w p q).mp hw
        cases w with
        | nil => simp at hc; omega
        | cons b bs =>
          cases b
          · right; exact ⟨hw, rfl, hd⟩
          · left; exact ⟨hw, rfl, hd⟩
      · rintro (⟨hw, _, hd⟩ | ⟨hw, _, hd⟩) <;> exact ⟨hw, hd⟩
    have hdisj : Disjoint
        ((words p q).filter fun w => w.head? = some true ∧ listDes w = k)
        ((words p q).filter fun w => w.head? = some false ∧ listDes w = k) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_filter] at h1 h2
      rw [h1.2.1] at h2; cases h2.2.1
    rw [hfilt, Finset.card_union_of_disjoint hdisj, h.1, h.2]
    cases q with
    | zero => cases k <;> simp [hp0]
    | succ q =>
      cases k with
      | zero => simp [hp0]
      | succ k =>
        simp only [hp0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        rw [← Nat.mul_add, add_comm (q.choose (k + 1)) (q.choose k), ← Nat.choose_succ_succ]

/-- Checks whether every prefix of `w` satisfies `count true ≤ bal + count false`. -/
def isValidAux : ℕ → List Bool → Bool
  | _, [] => true
  | bal, false :: rest => isValidAux (bal + 1) rest
  | 0, true :: _ => false
  | bal + 1, true :: rest => isValidAux bal rest

lemma isValidAux_iff (bal : ℕ) (w : List Bool) :
    isValidAux bal w = true ↔
      ∀ i : ℕ, (w.take i).count true ≤ bal + (w.take i).count false := by
  induction w generalizing bal with
  | nil => simp [isValidAux]
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [isValidAux, ih]
      constructor
      · intro h i
        cases i with
        | zero => simp
        | succ i =>
          have hi := h i
          simp only [List.take_succ_cons, List.count_cons,
            show (false == true) = false by rfl, Bool.false_eq_true, ↓reduceIte,
            add_zero, beq_self_eq_true]
          omega
      · intro h i
        have hi := h (i + 1)
        simp only [List.take_succ_cons, List.count_cons,
          show (false == true) = false by rfl, Bool.false_eq_true, ↓reduceIte,
          add_zero, beq_self_eq_true] at hi
        omega
    | true =>
      cases bal with
      | zero =>
        simp only [isValidAux, Bool.false_eq_true, false_iff, not_forall, not_le]
        exact ⟨1, by simp⟩
      | succ bal =>
        simp only [isValidAux, ih]
        constructor
        · intro h i
          cases i with
          | zero => simp
          | succ i =>
            have hi := h i
            simp only [List.take_succ_cons, List.count_cons,
              show (true == false) = false by rfl, Bool.false_eq_true, ↓reduceIte,
              add_zero, beq_self_eq_true]
            omega
        · intro h i
          have hi := h (i + 1)
          simp only [List.take_succ_cons, List.count_cons,
            show (true == false) = false by rfl, Bool.false_eq_true, ↓reduceIte,
            add_zero, beq_self_eq_true] at hi
          omega

/-- André's reflection involution: at the first prefix where `count true = bal + 1 + count false`,
replace the remaining suffix `rest` with `(rest.map Bool.not).reverse`. -/
def reflectFirstAux : ℕ → List Bool → List Bool
  | _, [] => []
  | bal, false :: rest => false :: reflectFirstAux (bal + 1) rest
  | 0, true :: rest => true :: (rest.map Bool.not).reverse
  | bal + 1, true :: rest => true :: reflectFirstAux bal rest

lemma reflectFirstAux_head? (bal : ℕ) (w : List Bool) :
    (reflectFirstAux bal w).head? = w.head? := by
  cases w with
  | nil => rfl
  | cons b bs =>
    cases b with
    | false => rfl
    | true => cases bal <;> rfl

lemma reflectFirstAux_invol (bal : ℕ) (w : List Bool) :
    reflectFirstAux bal (reflectFirstAux bal w) = w := by
  induction w generalizing bal with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => simp [reflectFirstAux, ih]
    | true =>
      cases bal with
      | zero => simp [reflectFirstAux, List.map_reverse, List.map_map, Function.comp_def]
      | succ bal => simp [reflectFirstAux, ih]

lemma listDes_reflectFirstAux (bal : ℕ) (w : List Bool) :
    listDes (reflectFirstAux bal w) = listDes w := by
  induction w generalizing bal with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [reflectFirstAux]
      have hhead := reflectFirstAux_head? (bal + 1) bs
      have hih := ih (bal + 1)
      cases h1 : bs with
      | nil => simp [reflectFirstAux, listDes]
      | cons c cs =>
        rw [h1] at hhead hih
        cases h2 : reflectFirstAux (bal + 1) (c :: cs) with
        | nil => rw [h2] at hhead; simp at hhead
        | cons c' cs' =>
          rw [h2] at hhead hih
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          simp only [listDes, hih]
    | true =>
      cases bal with
      | zero =>
        simp only [reflectFirstAux, listDes_cons_true, listDes_map_not_reverse]
      | succ bal =>
        simp only [reflectFirstAux, listDes_cons_true, ih]

lemma count_false_map_not (w : List Bool) :
    (w.map Bool.not).count false = w.count true := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [List.count_cons, ih]

lemma count_true_map_not (w : List Bool) :
    (w.map Bool.not).count true = w.count false := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [List.count_cons, ih]

lemma reflectFirstAux_counts_of_invalid (bal : ℕ) (w : List Bool)
    (hinv : isValidAux bal w = false) :
    (reflectFirstAux bal w).count false + bal + 1 = w.count true ∧
    (reflectFirstAux bal w).count true = w.count false + bal + 1 := by
  induction w generalizing bal with
  | nil => simp [isValidAux] at hinv
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [isValidAux] at hinv
      obtain ⟨h1, h2⟩ := ih (bal + 1) hinv
      simp only [reflectFirstAux, List.count_cons, beq_self_eq_true, ↓reduceIte,
        show (false == true) = false by rfl, Bool.false_eq_true, add_zero]
      omega
    | true =>
      cases bal with
      | zero =>
        simp only [isValidAux] at hinv
        simp [reflectFirstAux, count_false_map_not, count_true_map_not, add_comm]
      | succ bal =>
        simp only [isValidAux] at hinv
        obtain ⟨h1, h2⟩ := ih bal hinv
        simp only [reflectFirstAux, List.count_cons, beq_self_eq_true, ↓reduceIte,
          show (true == false) = false by rfl, Bool.false_eq_true, add_zero]
        omega

lemma invalid_of_reflectFirstAux_invalid (bal : ℕ) (w : List Bool)
    (hinv : isValidAux bal w = false) :
    isValidAux bal (reflectFirstAux bal w) = false := by
  induction w generalizing bal with
  | nil => simp [isValidAux] at hinv
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [isValidAux] at hinv ⊢
      exact ih (bal + 1) hinv
    | true =>
      cases bal with
      | zero => simp [reflectFirstAux, isValidAux]
      | succ bal =>
        simp only [isValidAux] at hinv ⊢
        exact ih bal hinv

lemma invalid_of_count_gt (bal : ℕ) (w : List Bool) (h : bal + w.count false < w.count true) :
    isValidAux bal w = false := by
  by_contra hne
  have hv : isValidAux bal w = true := Bool.eq_true_of_not_eq_false hne
  have htake := (isValidAux_iff bal w).mp hv w.length
  simp at htake
  omega

/-- Exact count of valid binary words with `p = b + c` zeros, `q = a + b` ones, `isValidAux a w`,
and `listDes w = k`. -/
theorem card_valid_words_des (a b c k : ℕ) (hb : 1 ≤ b) :
    ((words (b + c) (a + b)).filter fun w => isValidAux a w = true ∧ listDes w = k).card =
      Nat.choose (b + c) k * Nat.choose (a + b) k -
      Nat.choose (b - 1) k * Nat.choose (a + b + c + 1) k := by
  let allW := (words (b + c) (a + b)).filter fun w => listDes w = k
  let good := (words (b + c) (a + b)).filter fun w => isValidAux a w = true ∧ listDes w = k
  let bad := (words (b + c) (a + b)).filter fun w => isValidAux a w = false ∧ listDes w = k
  let refl := (words (b - 1) (a + b + c + 1)).filter fun w => listDes w = k
  have hpart : allW = good ∪ bad := by
    ext w
    simp only [allW, good, bad, Finset.mem_filter, Finset.mem_union]
    cases isValidAux a w <;> simp
  have hdisj : Disjoint good bad := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [good, bad, Finset.mem_filter] at h1 h2
    rw [h1.2.1] at h2; cases h2.2.1
  have hcard_bad : bad.card = refl.card := by
    refine Finset.card_bij (fun w _ => reflectFirstAux a w) ?_ ?_ ?_
    · intro w hw
      simp only [bad, refl, Finset.mem_filter] at hw ⊢
      have hcnt := (mem_words_iff w (b + c) (a + b)).mp hw.1
      have hrc := reflectFirstAux_counts_of_invalid a w hw.2.1
      refine ⟨(mem_words_iff _ _ _).mpr ⟨by omega, by omega⟩, ?_⟩
      rw [listDes_reflectFirstAux, hw.2.2]
    · intro w₁ _ w₂ _ h
      have := congrArg (reflectFirstAux a) h
      simpa [reflectFirstAux_invol] using this
    · intro w' hw'
      simp only [refl, bad, Finset.mem_filter] at hw' ⊢
      have hcnt := (mem_words_iff w' (b - 1) (a + b + c + 1)).mp hw'.1
      have hinv' : isValidAux a w' = false :=
        invalid_of_count_gt a w' (by omega)
      have hrc := reflectFirstAux_counts_of_invalid a w' hinv'
      refine ⟨reflectFirstAux a w', ⟨(mem_words_iff _ _ _).mpr ⟨by omega, by omega⟩,
        invalid_of_reflectFirstAux_invalid a w' hinv', ?_⟩, reflectFirstAux_invol a w'⟩
      rw [listDes_reflectFirstAux, hw'.2]
  have hsum : good.card + bad.card = allW.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hall_card : allW.card = Nat.choose (b + c) k * Nat.choose (a + b) k :=
    card_words_des (b + c) (a + b) k
  have hrefl_card : refl.card = Nat.choose (b - 1) k * Nat.choose (a + b + c + 1) k :=
    card_words_des (b - 1) (a + b + c + 1) k
  change good.card = _
  omega

/-! ## 4. Bijection for 2-row skew shapes and Proposition 1 -/

/-- The connected 2-row skew shape `(a + b + c, a + b) / (a)` (size `n = a + 2b + c`). -/
def skew2Row (a b c : ℕ) : SkewShape where
  lam := [a + b + c, a + b]
  mu := [a, 0]
  lam_anti := by simp
  mu_anti := by simp
  mu_le_lam := by
    intro i
    cases i with
    | zero => simp; omega
    | succ i =>
      cases i with
      | zero => simp
      | succ i => simp

lemma mem_cells_skew2Row (a b c : ℕ) (p : ℕ × ℕ) :
    p ∈ (skew2Row a b c).cells ↔
      (p.1 = 0 ∧ a ≤ p.2 ∧ p.2 < a + b + c) ∨ (p.1 = 1 ∧ p.2 < a + b) := by
  rw [SkewShape.mem_cells_iff]
  rcases p with ⟨r, col⟩
  cases r with
  | zero => simp [skew2Row]
  | succ r =>
    cases r with
    | zero => simp [skew2Row]
    | succ r => simp [skew2Row]

lemma size_skew2Row (a b c : ℕ) : (skew2Row a b c).size = a + 2 * b + c := by
  unfold SkewShape.size
  let row0 := (Finset.range (b + c)).image fun k => (0, a + k)
  let row1 := (Finset.range (a + b)).image fun k => (1, k)
  have heq : (skew2Row a b c).cells = row0 ∪ row1 := by
    ext ⟨r, col⟩
    rw [mem_cells_skew2Row]
    simp only [row0, row1, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩)
      · left; exact ⟨col - a, by omega, rfl, by omega⟩
      · right; exact ⟨col, h1, rfl, rfl⟩
    · rintro (⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩)
      · left; exact ⟨rfl, by omega, by omega⟩
      · right; exact ⟨rfl, hk⟩
  have hdisj : Disjoint row0 row1 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [row0, row1, Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, h⟩
    simp at h
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => by simp at h; omega),
    Finset.card_image_of_injective _ (fun _ _ h => by simp at h; omega),
    Finset.card_range, Finset.card_range]
  omega

/-- Convert an SYT of a 2-row skew shape to its row-indicator word (`false` = row 0,
`true` = row 1). -/
def sytToWord {a b c : ℕ} (T : SYT (skew2Row a b c)) : List Bool :=
  List.ofFn fun i : Fin (skew2Row a b c).size => decide ((T.pos i).1 = 1)

lemma count_take_ofFn_eq_card {n : ℕ} (f : Fin n → Bool) (v : Bool) (m : ℕ) (hm : m ≤ n) :
    ((List.ofFn f).take m).count v =
      ((Finset.univ : Finset (Fin n)).filter fun j => j.val < m ∧ f j = v).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have htake : (List.ofFn f).take (m + 1) = (List.ofFn f).take m ++ [f ⟨m, by omega⟩] := by
      have : m < (List.ofFn f).length := by simp; omega
      rw [List.take_succ_eq_append_getElem this]
      simp
    rw [htake, List.count_append, ih (by omega)]
    have hsplit : ((Finset.univ : Finset (Fin n)).filter fun j => j.val < m + 1 ∧ f j = v) =
        ((Finset.univ : Finset (Fin n)).filter fun j => j.val < m ∧ f j = v) ∪
        ((Finset.univ : Finset (Fin n)).filter fun j => j.val = m ∧ f j = v) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro ⟨h1, h2⟩; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with h | h <;> [exact Or.inl ⟨h, h2⟩; exact Or.inr ⟨h, h2⟩]
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin n)).filter fun j => j.val < m ∧ f j = v)
        ((Finset.univ : Finset (Fin n)).filter fun j => j.val = m ∧ f j = v) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hsingle : ((Finset.univ : Finset (Fin n)).filter fun j => j.val = m ∧ f j = v).card =
        [f ⟨m, by omega⟩].count v := by
      by_cases hf : f ⟨m, by omega⟩ = v
      · have heq : ((Finset.univ : Finset (Fin n)).filter fun j => j.val = m ∧ f j = v) = {⟨m, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hj, _⟩; exact Fin.ext hj
          · rintro rfl; exact ⟨rfl, hf⟩
        rw [heq, Finset.card_singleton, List.count_singleton, hf]; simp
      · have heq : ((Finset.univ : Finset (Fin n)).filter fun j => j.val = m ∧ f j = v) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hj, hv⟩
          have hj_eq : j = ⟨m, by omega⟩ := Fin.ext hj
          rw [hj_eq] at hv; exact hf hv
        rw [heq, Finset.card_empty, List.count_singleton]
        have : (f ⟨m, by omega⟩ == v) = false := beq_eq_false_iff_ne.mpr hf
        simp [this]
    rw [hsingle]

lemma sytToWord_col_eq {a b c : ℕ} (T : SYT (skew2Row a b c)) (i : Fin (skew2Row a b c).size) :
    ((T.pos i).1 = 0 → (T.pos i).2 = a + ((sytToWord T).take i.val).count false) ∧
    ((T.pos i).1 = 1 → (T.pos i).2 = ((sytToWord T).take i.val).count true) := by
  let f : Fin (skew2Row a b c).size → Bool := fun j => decide ((T.pos j).1 = 1)
  have hmem_i := (mem_cells_skew2Row a b c (T.pos i)).mp (T.mem i)
  constructor
  · intro hr0
    rw [show sytToWord T = List.ofFn f from rfl, count_take_ofFn_eq_card f false i.val (le_of_lt i.isLt)]
    have hbij : ((Finset.univ : Finset (Fin (skew2Row a b c).size)).filter fun j => j.val < i.val ∧ f j = false).card =
        (Finset.Ico a (T.pos i).2).card := by
      refine Finset.card_bij (fun j _ => (T.pos j).2) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, decide_eq_false_iff_not] at hj
        have hmj := (mem_cells_skew2Row a b c (T.pos j)).mp (T.mem j)
        have hjr0 : (T.pos j).1 = 0 := by rcases hmj with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h; exact absurd h hj.2]
        have hlo : a ≤ (T.pos j).2 := by rcases hmj with ⟨_, h, _⟩ | ⟨h, _⟩ <;> [exact h; omega]
        have hlt : (T.pos j).2 < (T.pos i).2 := by
          by_contra hc; push_neg at hc
          rcases eq_or_lt_of_le hc with heq | hgt
          · have : T.pos i = T.pos j := Prod.ext (by omega) heq
            have := T.inj this; omega
          · have := T.mono_row i j (by omega) hgt; omega
        exact Finset.mem_Ico.mpr ⟨hlo, hlt⟩
      · intro j₁ hj₁ j₂ hj₂ hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, decide_eq_false_iff_not] at hj₁ hj₂
        have hm1 := (mem_cells_skew2Row a b c (T.pos j₁)).mp (T.mem j₁)
        have hm2 := (mem_cells_skew2Row a b c (T.pos j₂)).mp (T.mem j₂)
        have hr1 : (T.pos j₁).1 = 0 := by rcases hm1 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h; exact absurd h hj₁.2]
        have hr2 : (T.pos j₂).1 = 0 := by rcases hm2 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h; exact absurd h hj₂.2]
        exact T.inj (Prod.ext (by omega) hc)
      · intro col hcol
        rw [Finset.mem_Ico] at hcol
        have hc_mem : (0, col) ∈ (skew2Row a b c).cells :=
          (mem_cells_skew2Row a b c (0, col)).mpr (Or.inl ⟨rfl, hcol.1, by rcases hmem_i with ⟨_, _, h⟩ | ⟨h, _⟩ <;> omega⟩)
        let j := T.entry ⟨(0, col), hc_mem⟩
        have hjp : T.pos j = (0, col) := T.pos_entry ⟨(0, col), hc_mem⟩
        have hjlt : j < i := by
          have := T.entry_strictMono_row (p := ⟨(0, col), hc_mem⟩) (q := ⟨T.pos i, T.mem i⟩)
            (by simp [hr0]) (by simp [hcol.2])
          have hpi : T.entry ⟨T.pos i, T.mem i⟩ = i :=
            (Equiv.ofBijective T.toFun T.toFun_bijective).symm_apply_apply i
          rw [hpi] at this; exact this
        exact ⟨j, by simp [f, hjp, hjlt], by simp [hjp]⟩
    rw [hbij, Nat.card_Ico]
    rcases hmem_i with ⟨_, hlo, _⟩ | ⟨h, _⟩
    · omega
    · omega
  · intro hr1
    rw [show sytToWord T = List.ofFn f from rfl, count_take_ofFn_eq_card f true i.val (le_of_lt i.isLt)]
    have hbij : ((Finset.univ : Finset (Fin (skew2Row a b c).size)).filter fun j => j.val < i.val ∧ f j = true).card =
        (Finset.range (T.pos i).2).card := by
      refine Finset.card_bij (fun j _ => (T.pos j).2) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, decide_eq_true_eq] at hj
        have hlt : (T.pos j).2 < (T.pos i).2 := by
          by_contra hc; push_neg at hc
          rcases eq_or_lt_of_le hc with heq | hgt
          · have : T.pos i = T.pos j := Prod.ext (by omega) heq
            have := T.inj this; omega
          · have := T.mono_row i j (by omega) hgt; omega
        exact Finset.mem_range.mpr hlt
      · intro j₁ hj₁ j₂ hj₂ hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, decide_eq_true_eq] at hj₁ hj₂
        exact T.inj (Prod.ext (by omega) hc)
      · intro col hcol
        rw [Finset.mem_range] at hcol
        have hc_mem : (1, col) ∈ (skew2Row a b c).cells :=
          (mem_cells_skew2Row a b c (1, col)).mpr (Or.inr ⟨rfl, by rcases hmem_i with ⟨h, _⟩ | ⟨_, h⟩ <;> omega⟩)
        let j := T.entry ⟨(1, col), hc_mem⟩
        have hjp : T.pos j = (1, col) := T.pos_entry ⟨(1, col), hc_mem⟩
        have hjlt : j < i := by
          have := T.entry_strictMono_row (p := ⟨(1, col), hc_mem⟩) (q := ⟨T.pos i, T.mem i⟩)
            (by simp [hr1]) (by simp [hcol])
          have hpi : T.entry ⟨T.pos i, T.mem i⟩ = i :=
            (Equiv.ofBijective T.toFun T.toFun_bijective).symm_apply_apply i
          rw [hpi] at this; exact this
        exact ⟨j, by simp [f, hjp, hjlt], by simp [hjp]⟩
    rw [hbij, Finset.card_range]

lemma sytToWord_mem {a b c : ℕ} (T : SYT (skew2Row a b c)) :
    sytToWord T ∈ words (b + c) (a + b) ∧ isValidAux a (sytToWord T) = true := by
  let f : Fin (skew2Row a b c).size → Bool := fun j => decide ((T.pos j).1 = 1)
  have hmem_words : sytToWord T ∈ words (b + c) (a + b) := by
    rw [mem_words_iff]
    constructor
    · -- count false = b + c
      have htake : (sytToWord T).take (skew2Row a b c).size = sytToWord T := by simp [sytToWord]
      rw [← htake, show sytToWord T = List.ofFn f from rfl, count_take_ofFn_eq_card f false _ le_rfl]
      have hbij : ((Finset.univ : Finset (Fin (skew2Row a b c).size)).filter fun j => j.val < (skew2Row a b c).size ∧ f j = false).card =
          (Finset.Ico a (a + b + c)).card := by
        refine Finset.card_bij (fun j _ => (T.pos j).2) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, decide_eq_false_iff_not] at hj
          rcases (mem_cells_skew2Row a b c (T.pos j)).mp (T.mem j) with ⟨_, h1, h2⟩ | ⟨h1, _⟩
          · exact Finset.mem_Ico.mpr ⟨h1, h2⟩
          · exact absurd h1 hj.2
        · intro j₁ hj₁ j₂ hj₂ hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, decide_eq_false_iff_not] at hj₁ hj₂
          have hr1 : (T.pos j₁).1 = 0 := by
            rcases (mem_cells_skew2Row a b c (T.pos j₁)).mp (T.mem j₁) with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h; exact absurd h hj₁.2]
          have hr2 : (T.pos j₂).1 = 0 := by
            rcases (mem_cells_skew2Row a b c (T.pos j₂)).mp (T.mem j₂) with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h; exact absurd h hj₂.2]
          exact T.inj (Prod.ext (by omega) hc)
        · intro col hcol
          rw [Finset.mem_Ico] at hcol
          have hmc : (0, col) ∈ (skew2Row a b c).cells :=
            (mem_cells_skew2Row a b c (0, col)).mpr (Or.inl ⟨rfl, hcol.1, hcol.2⟩)
          let j := T.entry ⟨(0, col), hmc⟩
          have hjp : T.pos j = (0, col) := T.pos_entry ⟨(0, col), hmc⟩
          exact ⟨j, by simp [f, hjp, j.isLt], by simp [hjp]⟩
      rw [hbij, Nat.card_Ico]; omega
    · -- count true = a + b
      have htake : (sytToWord T).take (skew2Row a b c).size = sytToWord T := by simp [sytToWord]
      rw [← htake, show sytToWord T = List.ofFn f from rfl, count_take_ofFn_eq_card f true _ le_rfl]
      have hbij : ((Finset.univ : Finset (Fin (skew2Row a b c).size)).filter fun j => j.val < (skew2Row a b c).size ∧ f j = true).card =
          (Finset.range (a + b)).card := by
        refine Finset.card_bij (fun j _ => (T.pos j).2) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, decide_eq_true_eq] at hj
          rcases (mem_cells_skew2Row a b c (T.pos j)).mp (T.mem j) with ⟨h1, _⟩ | ⟨_, h2⟩
          · omega
          · exact Finset.mem_range.mpr h2
        · intro j₁ hj₁ j₂ hj₂ hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, decide_eq_true_eq] at hj₁ hj₂
          exact T.inj (Prod.ext (by omega) hc)
        · intro col hcol
          rw [Finset.mem_range] at hcol
          have hmc : (1, col) ∈ (skew2Row a b c).cells :=
            (mem_cells_skew2Row a b c (1, col)).mpr (Or.inr ⟨rfl, hcol⟩)
          let j := T.entry ⟨(1, col), hmc⟩
          have hjp : T.pos j = (1, col) := T.pos_entry ⟨(1, col), hmc⟩
          exact ⟨j, by simp [f, hjp, j.isLt], by simp [hjp]⟩
      rw [hbij, Finset.card_range]
  have hvalid : isValidAux a (sytToWord T) = true := by
    rw [isValidAux_iff]
    intro m
    by_cases hm : m ≤ (skew2Row a b c).size
    · induction m with
      | zero => simp
      | succ m ih =>
        have hstep : (sytToWord T).take (m + 1) = (sytToWord T).take m ++ [f ⟨m, by omega⟩] := by
          have : m < (sytToWord T).length := by simp [sytToWord]; omega
          rw [List.take_succ_eq_append_getElem this]; simp [sytToWord, f]
        have hprev := ih (by omega)
        rw [hstep, List.count_append, List.count_append]
        by_cases hfm : f ⟨m, by omega⟩ = true
        · simp only [hfm, List.count_singleton, beq_self_eq_true, ↓reduceIte,
            show (true == false) = false by rfl, Bool.false_eq_true, add_zero]
          have hr1 : (T.pos ⟨m, by omega⟩).1 = 1 := by simpa [f] using hfm
          have hcol1 := (sytToWord_col_eq T ⟨m, by omega⟩).2 hr1
          have hm1 := (mem_cells_skew2Row a b c (T.pos ⟨m, by omega⟩)).mp (T.mem ⟨m, by omega⟩)
          have hcol_lt : (T.pos ⟨m, by omega⟩).2 < a + b := by
            rcases hm1 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
          by_cases hlt_a : (T.pos ⟨m, by omega⟩).2 < a
          · rw [← hcol1]; omega
          · push_neg at hlt_a
            have hc0_mem : (0, (T.pos ⟨m, by omega⟩).2) ∈ (skew2Row a b c).cells :=
              (mem_cells_skew2Row a b c _).mpr (Or.inl ⟨rfl, hlt_a, by omega⟩)
            have hcol_eq_prev : ((sytToWord T).take m).count true = (T.pos ⟨m, by omega⟩).2 := hcol1.symm
            -- The box (0, col) above (1, col) must have entry < m!
            let j0 := T.entry ⟨(0, (T.pos ⟨m, by omega⟩).2), hc0_mem⟩
            have hj0p : T.pos j0 = (0, (T.pos ⟨m, by omega⟩).2) := T.pos_entry ⟨_, hc0_mem⟩
            have hj0lt : j0.val < m := by
              have := T.entry_strictMono_col (p := ⟨(0, (T.pos ⟨m, by omega⟩).2), hc0_mem⟩)
                (q := ⟨T.pos ⟨m, by omega⟩, T.mem ⟨m, by omega⟩⟩) (by simp) (by simp [hr1])
              have hpm : T.entry ⟨T.pos ⟨m, by omega⟩, T.mem ⟨m, by omega⟩⟩ = ⟨m, by omega⟩ :=
                (Equiv.ofBijective T.toFun T.toFun_bijective).symm_apply_apply ⟨m, by omega⟩
              rw [hpm] at this; exact this
            have hcol0 := (sytToWord_col_eq T j0).1 (by simp [hj0p])
            rw [hj0p] at hcol0
            have hmono : ((sytToWord T).take j0.val).count false < ((sytToWord T).take m).count false := by
              rw [show sytToWord T = List.ofFn f from rfl,
                count_take_ofFn_eq_card f false j0.val (by omega),
                count_take_ofFn_eq_card f false m (by omega)]
              refine Finset.card_lt_card ?_
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨?_, ?_⟩
              · intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                exact ⟨by omega, hx.2⟩
              · intro heq
                have hmem_m : j0 ∈ (Finset.univ : Finset (Fin (skew2Row a b c).size)).filter (fun x => x.val < m ∧ f x = false) := by
                  simp [hj0lt, f, hj0p]
                rw [← heq] at hmem_m
                simp at hmem_m
            omega
        · have hff : f ⟨m, by omega⟩ = false := Bool.eq_false_iff.mpr hfm
          simp only [hff, List.count_singleton, beq_self_eq_true, ↓reduceIte,
            show (false == true) = false by rfl, Bool.false_eq_true, add_zero]
          omega
    · have hlen : (sytToWord T).length = (skew2Row a b c).size := by simp [sytToWord]
      have heq_t : (sytToWord T).take m = sytToWord T := List.take_of_length_le (by omega)
      have heq_c := (mem_words_iff (sytToWord T) (b + c) (a + b)).mp hmem_words
      rw [heq_t, heq_c.1, heq_c.2]
      omega
  exact ⟨hmem_words, hvalid⟩

/-- Build an SYT of `skew2Row a b c` from a valid binary word `w ∈ words (b + c) (a + b)`. -/
private lemma list_bool_len_eq_count_add (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with
  | nil => simp
  | cons b bs ih => cases b <;> simp [List.count_cons] <;> omega

def wordToSYT {a b c : ℕ} (w : List Bool)
    (hw : w ∈ words (b + c) (a + b)) (hv : isValidAux a w = true) :
    SYT (skew2Row a b c) :=
  let hcnt := (mem_words_iff w (b + c) (a + b)).mp hw
  let hlen : w.length = (skew2Row a b c).size := by
    have := list_bool_len_eq_count_add w
    rw [size_skew2Row]; omega
  let posFn : Fin (skew2Row a b c).size → ℕ × ℕ := fun i =>
    if w[i.val]'(by omega) = false then
      (0, a + (w.take i.val).count false)
    else
      (1, (w.take i.val).count true)
    have hcount_mono : ∀ (v : Bool) (i j : ℕ) (hi : i < w.length) (hij : i < j), w[i] = v →
        (w.take i).count v < (w.take j).count v := by
      intro v i j hi hij hv'
      have h1 : (w.take (i + 1)).count v = (w.take i).count v + 1 := by
        rw [List.take_succ_eq_append_getElem hi, List.count_append, hv']; simp
      have h2 : (w.take (i + 1)).count v ≤ (w.take j).count v := by
        have : w.take (i + 1) = (w.take j).take (i + 1) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [this]
        exact List.Sublist.count_le v (List.take_sublist _ _)
      omega
  have hcount_le : ∀ (v : Bool) (i j : ℕ), i ≤ j →
      (w.take i).count v ≤ (w.take j).count v := by
    intro v i j hij
    have : w.take i = (w.take j).take i := by rw [List.take_take, Nat.min_eq_left hij]
    rw [this]; exact List.Sublist.count_le v (List.take_sublist _ _)
  { pos := posFn
    mem := fun i => by
      rw [mem_cells_skew2Row]
      dsimp only [posFn]
      by_cases hi : w[i.val]'(by omega) = false
      · simp only [hi, ite_true]; left
        refine ⟨trivial, by omega, ?_⟩
        have h1 : (w.take (i.val + 1)).count false = (w.take i.val).count false + 1 := by
          rw [List.take_succ_eq_append_getElem (by omega), List.count_append, hi]; simp
        have h2 : (w.take (i.val + 1)).count false ≤ w.count false :=
          List.Sublist.count_le false (List.take_sublist _ _)
        have hwf : w.count false = b + c := hcnt.1
        omega
      · simp only [hi, ite_false]; right
        refine ⟨rfl, ?_⟩
        have hit : w[i.val]'(by omega) = true := Bool.eq_true_of_not_eq_false hi
        have h1 : (w.take (i.val + 1)).count true = (w.take i.val).count true + 1 := by
          rw [List.take_succ_eq_append_getElem (by omega), List.count_append, hit]; simp
        have h2 : (w.take (i.val + 1)).count true ≤ w.count true :=
          List.Sublist.count_le true (List.take_sublist _ _)
        have hlt1 : (w.take i.val).count true < w.count true := by omega
        exact hlt1.trans_eq hcnt.2
    inj := by
      intro i j heq
      dsimp only [posFn] at heq
      by_cases hi : w[i.val]'(by omega) = false <;> by_cases hj : w[j.val]'(by omega) = false
      · simp only [hi, hj, ite_true, Prod.mk.injEq, true_and] at heq
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hm := hcount_mono false i.val j.val (by omega) hlt hi; omega
        · have hm := hcount_mono false j.val i.val (by omega) hgt hj; omega
      · simp [hi, hj] at heq
      · simp [hi, hj] at heq
      · simp only [hi, hj, ite_false, Prod.mk.injEq, true_and] at heq
        have hit : w[i.val]'(by omega) = true := Bool.eq_true_of_not_eq_false hi
        have hjt : w[j.val]'(by omega) = true := Bool.eq_true_of_not_eq_false hj
        by_contra hne
        have heq' : (w.take i.val).count true = (w.take j.val).count true := by
          simpa [hi, hj] using heq
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact absurd heq' (ne_of_lt (hcount_mono true i.val j.val (by omega) hlt hit))
        · exact absurd heq' (ne_of_gt (hcount_mono true j.val i.val (by omega) hgt hjt))
    mono_row := by
      intro i j hr hc
      dsimp only [posFn] at hr hc
      by_cases hi : w[i.val]'(by omega) = false <;> by_cases hj : w[j.val]'(by omega) = false
      · simp only [hi, hj, ite_true] at hc
        by_contra h; push Not at h
        have hle := hcount_le false j.val i.val h
        exact absurd hc (not_lt_of_ge (Nat.add_le_add_left hle a))
      · simp [hi, hj] at hr
      · simp [hi, hj] at hr
      · simp only [hi, hj, ite_false] at hc
        by_contra h; push Not at h
        have hle := hcount_le true j.val i.val h
        exact absurd hc (not_lt_of_ge hle)
    mono_col := by
      intro i j hc hr
      dsimp only [posFn] at hc hr
      by_cases hi : w[i.val]'(by omega) = false <;> by_cases hj : w[j.val]'(by omega) = false
      · simp [hi, hj] at hr
      · simp only [hi, hj, ite_true, ite_false] at hc
        have hjt : w[j.val]'(by omega) = true := Bool.eq_true_of_not_eq_false hj
        have hval := (isValidAux_iff a w).mp hv (j.val + 1)
        rw [List.take_succ_eq_append_getElem (by omega), List.count_append, List.count_append, hjt] at hval
        simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte,
          show (true == false) = false by rfl, Bool.false_eq_true, add_zero] at hval
        by_contra h; push Not at h
        have hle := hcount_le false j.val i.val h
        exact absurd hval (not_le_of_gt (by
          calc a + (w.take j.val).count false
              ≤ a + (w.take i.val).count false := Nat.add_le_add_left hle a
            _ = (w.take j.val).count true := hc
            _ < (w.take j.val).count true + 1 := Nat.lt_succ_self _))
      · simp [hi, hj] at hr
      · simp [hi, hj] at hr }

lemma sytToWord_des_eq {a b c : ℕ} (T : SYT (skew2Row a b c)) :
    listDes (sytToWord T) = T.des := by
  rw [listDes_getElem_eq]
  unfold SYT.des SYT.descentSet
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, sytToWord, List.length_ofFn,
    List.getElem_ofFn]
  refine and_congr_right fun hi => ?_
  by_cases hlt : i + 1 < (skew2Row a b c).size
  · simp only [hlt, dite_true]
    have h1 := (mem_cells_skew2Row a b c (T.pos ⟨i, by omega⟩)).mp (T.mem ⟨i, by omega⟩)
    have h2 := (mem_cells_skew2Row a b c (T.pos ⟨i + 1, hlt⟩)).mp (T.mem ⟨i + 1, hlt⟩)
    rcases h1 with ⟨hr1, _⟩ | ⟨hr1, _⟩ <;> rcases h2 with ⟨hr2, _⟩ | ⟨hr2, _⟩ <;>
      simp [hr1, hr2]
  · simp [hlt]

/-- Exact descent-preserving bijection between `SYT (skew2Row a b c)` and valid binary words. -/
def syt2RowEquiv (a b c : ℕ) :
    SYT (skew2Row a b c) ≃
      {w // w ∈ (words (b + c) (a + b)).filter fun w => isValidAux a w = true} where
  toFun T := ⟨sytToWord T, Finset.mem_filter.mpr (sytToWord_mem T)⟩
  invFun w := wordToSYT w.1 (Finset.mem_filter.mp w.2).1 (Finset.mem_filter.mp w.2).2
  left_inv T := by
    apply SYT.ext; funext i
    dsimp only [wordToSYT]
    have hlen : (sytToWord T).length = (skew2Row a b c).size := by simp [sytToWord]
    have hget : (sytToWord T)[i.val]'(by omega) = decide ((T.pos i).1 = 1) := by
      simp [sytToWord]
    have hm := (mem_cells_skew2Row a b c (T.pos i)).mp (T.mem i)
    rcases hm with ⟨hr0, _⟩ | ⟨hr1, _⟩
    · have hc := (sytToWord_col_eq T i).1 hr0
      rw [hget]; simp only [hr0, decide_false, ite_true, ← hc]
      exact Prod.ext hr0.symm rfl
    · have hc := (sytToWord_col_eq T i).2 hr1
      rw [hget]; simp only [hr1, decide_true, Bool.true_eq_false, ite_false, ← hc]
      exact Prod.ext hr1.symm rfl
  right_inv w := by
    apply Subtype.ext
    have hcnt := (mem_words_iff w.1 (b + c) (a + b)).mp (Finset.mem_filter.mp w.2).1
    have hlen : w.1.length = (skew2Row a b c).size := by
      have := list_bool_len_eq_count_add w.1
      rw [size_skew2Row]; omega
    apply List.ext_getElem
    · simp [sytToWord, hlen]
    · intro i hi1 hi2
      simp only [sytToWord, List.getElem_ofFn, wordToSYT]
      cases hb : w.1[i]'(by omega) <;> simp

/-- **Proposition 1 (exact 2-row formula)**: for all `a, c ≥ 0`, `b ≥ 1`, and `k : ℕ`,
`[t^k] W_{(a+b+c, a+b)/(a)}(t) = C(b + c, k) C(a + b, k) - C(b - 1, k) C(a + b + c + 1, k)`. -/
theorem coeff_descentPoly_skew2Row (a b c k : ℕ) (hb : 1 ≤ b) :
    (descentPoly (skew2Row a b c)).coeff k =
      ((Nat.choose (b + c) k * Nat.choose (a + b) k : ℕ) : ℤ) -
      ((Nat.choose (b - 1) k * Nat.choose (a + b + c + 1) k : ℕ) : ℤ) := by
  unfold descentPoly
  change (Polynomial.lcoeff ℤ k) (∑ T : SYT (skew2Row a b c), Polynomial.X ^ T.des) = _
  rw [map_sum]
  change ∑ T : SYT (skew2Row a b c), (Polynomial.X ^ T.des : Polynomial ℤ).coeff k = _
  have hsum : ∑ T : SYT (skew2Row a b c), (Polynomial.X ^ T.des : Polynomial ℤ).coeff k =
      (((Finset.univ : Finset (SYT (skew2Row a b c))).filter fun T => T.des = k).card : ℤ) := by
    simp [Polynomial.coeff_X_pow, eq_comm, Finset.sum_boole]
  rw [hsum]
  have hbij : ((Finset.univ : Finset (SYT (skew2Row a b c))).filter fun T => T.des = k).card =
      ((words (b + c) (a + b)).filter fun w => isValidAux a w = true ∧ listDes w = k).card := by
    refine Finset.card_bij (fun T _ => sytToWord T) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      exact ⟨(sytToWord_mem T).1, (sytToWord_mem T).2, by rw [sytToWord_des_eq, hT]⟩
    · intro T₁ _ T₂ _ h
      have heq : syt2RowEquiv a b c T₁ = syt2RowEquiv a b c T₂ := Subtype.ext h
      exact (syt2RowEquiv a b c).injective heq
    · intro w hw
      simp only [Finset.mem_filter] at hw
      let T := wordToSYT w hw.1 hw.2.1
      have hsw : sytToWord T = w :=
        congrArg Subtype.val ((syt2RowEquiv a b c).apply_symm_apply ⟨w, Finset.mem_filter.mpr ⟨hw.1, hw.2.1⟩⟩)
      exact ⟨T, by simp [← sytToWord_des_eq, hsw, hw.2.2], hsw⟩
  rw [hbij, card_valid_words_des a b c k hb]
  have hle : Nat.choose (b - 1) k * Nat.choose (a + b + c + 1) k ≤
      Nat.choose (b + c) k * Nat.choose (a + b) k := by
    have hcard_le := card_valid_words_des a b c k hb
    -- Directly from `bad.card ≤ allW.card`:
    by_contra hlt
    push_neg at hlt
    have h1 : Nat.choose (b - 1) k * Nat.choose (a + b + c + 1) k =
        ((words (b - 1) (a + b + c + 1)).filter fun w => listDes w = k).card :=
      (card_words_des _ _ k).symm
    have h2 : Nat.choose (b + c) k * Nat.choose (a + b) k =
        ((words (b + c) (a + b)).filter fun w => listDes w = k).card :=
      (card_words_des _ _ k).symm
    have hinj : ((words (b - 1) (a + b + c + 1)).filter fun w => listDes w = k).card ≤
        ((words (b + c) (a + b)).filter fun w => listDes w = k).card := by
      refine Finset.card_le_card_of_injOn (reflectFirstAux a) ?_ ?_
      · intro w' hw'
        simp only [Finset.mem_coe, Finset.mem_filter] at hw' ⊢
        have hcnt := (mem_words_iff w' (b - 1) (a + b + c + 1)).mp hw'.1
        have hinv' := invalid_of_count_gt a w' (by omega)
        have hrc := reflectFirstAux_counts_of_invalid a w' hinv'
        exact ⟨(mem_words_iff _ _ _).mpr ⟨by omega, by omega⟩, by rw [listDes_reflectFirstAux, hw'.2]⟩
      · intro w₁ _ w₂ _ h
        have := congrArg (reflectFirstAux a) h
        simpa [reflectFirstAux_invol] using this
    omega
  exact Int.ofNat_sub hle

/-- Explicit polynomial form of Proposition 1. -/
theorem descentPoly_skew2Row_eq (a b c : ℕ) (hb : 1 ≤ b) :
    descentPoly (skew2Row a b c) =
      ∑ k ∈ Finset.range (b + c + 1),
        Polynomial.C ((((Nat.choose (b + c) k * Nat.choose (a + b) k : ℕ) : ℤ) -
          ((Nat.choose (b - 1) k * Nat.choose (a + b + c + 1) k : ℕ) : ℤ))) *
        Polynomial.X ^ k := by
  ext k
  rw [coeff_descentPoly_skew2Row a b c k hb]
  change _ = (Polynomial.lcoeff ℤ k) (∑ j ∈ Finset.range (b + c + 1), _)
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hk : k < b + c + 1
  · simp [hk]
  · rw [Finset.sum_eq_zero (fun j hj => by
      rw [Finset.mem_range] at hj
      simp [show k ≠ j by omega])]
    have hc1 : Nat.choose (b + c) k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hc2 : Nat.choose (b - 1) k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hc1, hc2]

/-- Exact formula for symmetric 2-row ribbons `(2m - 1, m) / (m - 1)` (`b = 1`). -/
noncomputable def P_ribbon (m : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range m, Polynomial.C ((Nat.choose m (k + 1) : ℤ) ^ 2) * Polynomial.X ^ k

theorem descentPoly_ribbon (m : ℕ) (hm : 1 ≤ m) :
    descentPoly (skew2Row (m - 1) 1 (m - 1)) = Polynomial.X * P_ribbon m := by
  rw [descentPoly_skew2Row_eq (m - 1) 1 (m - 1) le_rfl]
  have h1 : (m - 1) + 1 = m := by omega
  rw [show 1 + (m - 1) = m by omega, h1, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, mul_one, sub_self, map_zero, zero_mul, add_zero]
  unfold P_ribbon
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : Nat.choose 0 (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp only [hc, zero_mul, Nat.cast_zero, sub_zero, Nat.cast_mul, map_mul, pow_succ', pow_zero, map_one, mul_one]
  ring

/-- Exact formula for symmetric `b = 2` skew shapes `(2m - 2, m) / (m - 2)`. -/
noncomputable def P_b2 (m : ℕ) : Polynomial ℤ :=
  Polynomial.C (((m - 1 : ℕ) : ℤ) ^ 2) +
  ∑ k ∈ Finset.Ico 1 m, Polynomial.C ((Nat.choose m (k + 1) : ℤ) ^ 2) * Polynomial.X ^ k

theorem descentPoly_b2 (m : ℕ) (hm : 2 ≤ m) :
    descentPoly (skew2Row (m - 2) 2 (m - 2)) = Polynomial.X * P_b2 m := by
  rw [descentPoly_skew2Row_eq (m - 2) 2 (m - 2) (by omega)]
  have hm1 : 2 + (m - 2) = m := by omega
  have hm2 : (m - 2) + 2 = m := by omega
  have hm3 : m + (m - 2) + 1 = 2 * m - 1 := by omega
  rw [hm1, hm2, hm3, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, mul_one, sub_self, map_zero, zero_mul, add_zero]
  rw [show Finset.range m = insert 0 (Finset.Ico 1 m) by ext k; simp; omega,
    Finset.sum_insert (by simp)]
  unfold P_b2
  rw [mul_add, Finset.mul_sum]
  congr 1
  · simp only [zero_add, Nat.choose_one_right, show 2 - 1 = 1 by rfl, one_mul, pow_one]
    have heq : (m : ℤ) * (m : ℤ) - ((2 * m - 1 : ℕ) : ℤ) = ((m - 1 : ℕ) : ℤ) ^ 2 := by
      have h1 : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
      have h2 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      rw [h1, h2]; ring
    rw [show ((m * m : ℕ) : ℤ) = (m : ℤ) * (m : ℤ) by push_cast; rfl, heq]; ring
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hc : Nat.choose 1 (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [show 2 - 1 = 1 by rfl, hc, zero_mul, Nat.cast_zero, sub_zero,
      Nat.cast_mul, map_mul, pow_succ', pow_zero, map_one, mul_one]
    ring

/-! ## 5. Minimal counterexample: `(15, 9) / (7)` (`n = 17`) -/

/-- The degree-7 factor `P(t) = W_{(15,9)/(7)}(t) / t`. -/
noncomputable def P_15_9_7 : Polynomial ℤ :=
  C 56 + C 1008 * X + C 4704 * X ^ 2 + C 8820 * X ^ 3 +
  C 7056 * X ^ 4 + C 2352 * X ^ 5 + C 288 * X ^ 6 + C 9 * X ^ 7

theorem skew_15_9_7_lam : (skew2Row 7 2 6).lam = [15, 9] := rfl
theorem skew_15_9_7_mu : (skew2Row 7 2 6).mu = [7, 0] := rfl
theorem skew_15_9_7_size : (skew2Row 7 2 6).size = 17 := by rw [size_skew2Row]

/-- Exact descent polynomial of `(15, 9) / (7)`, linked 100% to `∑_{T ∈ SYT} X^{des(T)}`. -/
theorem descentPoly_15_9_7 :
    descentPoly (skew2Row 7 2 6) = Polynomial.X * P_15_9_7 := by
  ext k
  rw [coeff_descentPoly_skew2Row 7 2 6 k (by omega)]
  unfold P_15_9_7
  match k with
  | 0 => simp [Polynomial.coeff_X_mul_zero]
  | 1 => simp [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  | 2 => simp [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]; decide
  | 3 => simp [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]; decide
  | 4 => simp [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]; decide
  | 5 => simp [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]; decide
  | 6 => simp [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]; decide
  | 7 => simp [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]; decide
  | 8 => simp [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]; decide
  | k + 9 =>
    have hc1 : Nat.choose 8 (k + 9) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hc2 : Nat.choose 1 (k + 9) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hc1, hc2, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]

/-- Exact rational evaluations of `P_15_9_7` at `t = -3/7` (matching `proof.md`). -/
theorem P_15_9_7_eval_neg_3_7 :
    (P_15_9_7.map (Int.castRingHom ℝ)).eval (-3 / 7 : ℝ) = -403591 / 7 ^ 7 := by
  unfold P_15_9_7
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, eval_add, eval_mul, eval_pow, eval_C, eval_X, Int.coe_castRingHom]
  norm_num

theorem P_15_9_7_deriv_eval_neg_3_7 :
    (P_15_9_7.map (Int.castRingHom ℝ)).derivative.eval (-3 / 7 : ℝ) = -32589 / 7 ^ 4 := by
  unfold P_15_9_7
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, derivative_add, derivative_mul, derivative_C, derivative_X,
    derivative_pow, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero,
    zero_mul, zero_add, mul_one, Int.coe_castRingHom]
  norm_num

theorem P_15_9_7_deriv2_eval_neg_3_7 :
    (P_15_9_7.map (Int.castRingHom ℝ)).derivative.derivative.eval (-3 / 7 : ℝ) = -2729562 / 7 ^ 4 := by
  unfold P_15_9_7
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, derivative_add, derivative_mul, derivative_C, derivative_X,
    derivative_pow, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero,
    zero_mul, zero_add, mul_one, derivative_one, derivative_zero, Int.coe_castRingHom]
  norm_num

theorem turan_15_9_7_eq :
    turan (P_15_9_7.map (Int.castRingHom ℝ)) (-3 / 7 : ℝ) = -737345935239 / 1977326743 := by
  unfold turan
  rw [P_15_9_7_eval_neg_3_7, P_15_9_7_deriv_eval_neg_3_7, P_15_9_7_deriv2_eval_neg_3_7]
  norm_num

/-- **Theorem 1 (OPEN-012 disproved)**: `W_{(15,9)/(7)}(t)` is NOT real-rooted. -/
theorem not_realRooted_15_9_7 : ¬ RealRooted (descentPoly (skew2Row 7 2 6)) :=
  not_realRooted_of_X_mul_turan_neg descentPoly_15_9_7 (-3 / 7 : ℝ) (by
    rw [turan_15_9_7_eq]; norm_num)

/-! ## 6. Infinite counterexample families (`b = 1, m ≥ 11`, `b = 2, m ≥ 9`, fixed `b ≥ 1`) -/

/-! ### 6A. Fast exact integer Turán check at `t = -1 / d` for finite ranges -/

private lemma int_cast_ediv_of_dvd {a b : ℤ} (h : b ∣ a) :
    ((a / b : ℤ) : ℝ) = (a : ℝ) / (b : ℝ) := by
  by_cases hb : b = 0
  · subst hb; simp at h; subst h; simp
  · obtain ⟨q, rfl⟩ := h
    rw [Int.mul_ediv_cancel_left q hb, Int.cast_mul, mul_div_cancel_left₀ _ (by exact_mod_cast hb)]

private lemma int_lt_ediv_add_one_mul (a b : ℤ) (hb : 0 < b) :
    a < (a / b + 1) * b := by
  have h1 : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
  have h2 := Int.emod_lt_of_pos a hb
  linarith

private lemma eval_sum_C_mul_X_pow (s : Finset ℕ) (c : ℕ → ℤ) (t : ℝ) :
    ((∑ k ∈ s, C (c k) * X ^ k : Polynomial ℤ).map (Int.castRingHom ℝ)).eval t =
      ∑ k ∈ s, (c k : ℝ) * t ^ k := by
  rw [Polynomial.map_sum]
  change (Polynomial.evalRingHom t) (∑ k ∈ s, (C (c k) * X ^ k).map (Int.castRingHom ℝ)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => by simp

private lemma eval_deriv_sum_C_mul_X_pow (s : Finset ℕ) (c : ℕ → ℤ) (t : ℝ) :
    ((∑ k ∈ s, C (c k) * X ^ k : Polynomial ℤ).map (Int.castRingHom ℝ)).derivative.eval t =
      ∑ k ∈ s, (c k : ℝ) * ((k : ℝ) * t ^ (k - 1)) := by
  rw [Polynomial.map_sum, derivative_sum]
  change (Polynomial.evalRingHom t) (∑ k ∈ s, ((C (c k) * X ^ k).map (Int.castRingHom ℝ)).derivative) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => by
    simp [derivative_mul, derivative_pow, mul_assoc]

private lemma eval_deriv2_sum_C_mul_X_pow (s : Finset ℕ) (c : ℕ → ℤ) (t : ℝ) :
    ((∑ k ∈ s, C (c k) * X ^ k : Polynomial ℤ).map (Int.castRingHom ℝ)).derivative.derivative.eval t =
      ∑ k ∈ s, (c k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * t ^ (k - 2)) := by
  rw [Polynomial.map_sum, derivative_sum, derivative_sum]
  change (Polynomial.evalRingHom t) (∑ k ∈ s, ((C (c k) * X ^ k).map (Int.castRingHom ℝ)).derivative.derivative) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => by
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ k =>
        simp [derivative_mul, derivative_pow, mul_assoc]

/-- Pure-`Nat` O(m) Horner check of `P'(t)^2 - P(t) P''(t) < 0` at `t = -1 / d` (zero recursion
depth issues, zero `d^k` calls, kernel-checked with zero extra axioms!). -/
def turanLoopNat (m d subConst : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, vp0, vn0, vp1, vn1, vp2, vn2, _ =>
    let v0 : ℤ := (vp0 : ℤ) - (vn0 : ℤ)
    let v1 : ℤ := (vp1 : ℤ) - (vn1 : ℤ)
    let v2 : ℤ := (vp2 : ℤ) - (vn2 : ℤ)
    decide (v1 * v1 - v0 * v2 < 0)
  | rem + 1, vp0, vn0, vp1, vn1, vp2, vn2, cb =>
    let k := m - (rem + 1)
    let cb' := (cb * (rem + 1)) / (k + 1)
    let ck := if k = 0 then cb' * cb' - subConst else cb' * cb'
    if k % 2 = 0 then
      turanLoopNat m d subConst rem
        (vp0 * d + ck) (vn0 * d)
        (vp1 * d) (vn1 * d + k * ck)
        (vp2 * d + k * (k - 1) * ck) (vn2 * d)
        cb'
    else
      turanLoopNat m d subConst rem
        (vp0 * d) (vn0 * d + ck)
        (vp1 * d + k * ck) (vn1 * d)
        (vp2 * d) (vn2 * d + k * (k - 1) * ck)
        cb'

def turanCheckNat (m d subConst : ℕ) : Bool :=
  turanLoopNat m d subConst m 0 0 0 0 0 0 1

lemma turanCheckNat_sound (m d subConst : ℕ) (hm : 3 ≤ m) (hd : 1 ≤ d)
    (hsub_le : subConst ≤ m ^ 2)
    (h : turanCheckNat m d subConst = true) :
    let P : Polynomial ℤ :=
      ∑ k ∈ Finset.range m,
        C (if k = 0 then (Nat.choose m (k + 1) : ℤ) ^ 2 - (subConst : ℤ)
           else (Nat.choose m (k + 1) : ℤ) ^ 2) * X ^ k
    turan (P.map (Int.castRingHom ℝ)) (-(1 : ℝ) / (d : ℝ)) < 0 := by
  intro P
  set cZ : ℕ → ℤ := fun k =>
    if k = 0 then (Nat.choose m (k + 1) : ℤ) ^ 2 - (subConst : ℤ)
    else (Nat.choose m (k + 1) : ℤ) ^ 2
  set dZ : ℤ := (d : ℤ)
  have hcb_step : ∀ rem : ℕ, rem < m →
      (Nat.choose m (m - (rem + 1)) * (rem + 1)) / (m - (rem + 1) + 1) =
      Nat.choose m (m - rem) := by
    intro rem hrem
    set k := m - (rem + 1)
    have h1 : m - k = rem + 1 := by omega
    have h2 : k + 1 = m - rem := by omega
    have hnat : Nat.choose m (k + 1) * (k + 1) = Nat.choose m k * (m - k) :=
      Nat.choose_succ_right_eq m k
    rw [← h1, ← hnat, Nat.mul_div_cancel _ (by omega), h2]
  have hloop : ∀ (rem vp0 vn0 vp1 vn1 vp2 vn2 cb : ℕ),
      rem ≤ m →
      cb = Nat.choose m (m - rem) →
      turanLoopNat m d subConst rem vp0 vn0 vp1 vn1 vp2 vn2 cb = true →
      let i := m - rem
      let v0f : ℤ := ((vp0 : ℤ) - (vn0 : ℤ)) * dZ ^ rem +
        ∑ k ∈ Finset.Ico i m, cZ k * ((-1 : ℤ) ^ k) * dZ ^ (m - 1 - k)
      let v1f : ℤ := ((vp1 : ℤ) - (vn1 : ℤ)) * dZ ^ rem +
        ∑ k ∈ Finset.Ico i m, (k : ℤ) * cZ k * (-((-1 : ℤ) ^ k)) * dZ ^ (m - 1 - k)
      let v2f : ℤ := ((vp2 : ℤ) - (vn2 : ℤ)) * dZ ^ rem +
        ∑ k ∈ Finset.Ico i m, ((k * (k - 1) : ℕ) : ℤ) * cZ k * ((-1 : ℤ) ^ k) * dZ ^ (m - 1 - k)
      v1f * v1f - v0f * v2f < 0 := by
    intro rem
    induction rem with
    | zero =>
      intro vp0 vn0 vp1 vn1 vp2 vn2 cb _ _ ht
      simp only [turanLoopNat, decide_eq_true_eq] at ht
      simpa using ht
    | succ rem ih =>
      intro vp0 vn0 vp1 vn1 vp2 vn2 cb hrem hcb ht
      set k := m - (rem + 1)
      have hkm : k < m := by omega
      have hcb' : (cb * (rem + 1)) / (k + 1) = Nat.choose m (m - rem) := by
        rw [hcb]; exact hcb_step rem (by omega)
      have hck_cast : ((if k = 0 then Nat.choose m (m - rem) * Nat.choose m (m - rem) - subConst
          else Nat.choose m (m - rem) * Nat.choose m (m - rem) : ℕ) : ℤ) = cZ k := by
        have hk1 : m - rem = k + 1 := by omega
        rw [hk1]
        dsimp [cZ]
        split_ifs with hk0
        · rw [hk0]
          simp only [zero_add, Nat.choose_one_right, sq]
          have hle : subConst ≤ m * m := by simpa [sq] using hsub_le
          rw [Nat.cast_sub hle, Nat.cast_mul]
        · simp [sq, Nat.cast_mul]
      have hico : Finset.Ico (m - (rem + 1)) m = insert k (Finset.Ico (m - rem) m) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : k ∉ Finset.Ico (m - rem) m := by simp; omega
      have hpow : dZ ^ (rem + 1) = dZ * dZ ^ rem := by rw [pow_succ']
      have hkm1 : m - 1 - k = rem := by omega
      simp only [turanLoopNat] at ht
      by_cases hpar : k % 2 = 0
      · have hs : (-1 : ℤ) ^ k = 1 := (Nat.even_iff.mpr hpar).neg_one_pow
        rw [if_pos hpar] at ht
        have hres := ih _ _ _ _ _ _ _ (by omega) hcb' ht
        have hck_nat : ((cb * (rem + 1)) / (k + 1)) = Nat.choose m (k + 1) := by
          rw [hcb]; have := hcb_step rem (by omega); simpa [show m - rem = k + 1 by omega] using this
        have hck_z : (((if k = 0 then (cb * (rem + 1)) / (k + 1) * ((cb * (rem + 1)) / (k + 1)) - subConst
            else (cb * (rem + 1)) / (k + 1) * ((cb * (rem + 1)) / (k + 1))) : ℕ) : ℤ) = cZ k := by
          rw [hck_nat]
          have : m - rem = k + 1 := by omega
          simpa [this] using hck_cast
        have hres' :
            let v0' : ℤ := ((vp0 : ℤ) * dZ + cZ k - (vn0 : ℤ) * dZ) * dZ ^ rem +
              ∑ x ∈ Finset.Ico (m - rem) m, cZ x * (-1 : ℤ) ^ x * dZ ^ (m - 1 - x)
            let v1' : ℤ := ((vp1 : ℤ) * dZ - ((vn1 : ℤ) * dZ + (k : ℤ) * cZ k)) * dZ ^ rem +
              ∑ x ∈ Finset.Ico (m - rem) m, (x : ℤ) * cZ x * -((-1 : ℤ) ^ x) * dZ ^ (m - 1 - x)
            let v2' : ℤ := ((vp2 : ℤ) * dZ + ((k * (k - 1) : ℕ) : ℤ) * cZ k - (vn2 : ℤ) * dZ) * dZ ^ rem +
              ∑ x ∈ Finset.Ico (m - rem) m, ((x * (x - 1) : ℕ) : ℤ) * cZ x * (-1 : ℤ) ^ x * dZ ^ (m - 1 - x)
            v1' * v1' - v0' * v2' < 0 := by
          dsimp only at hres ⊢
          have heq0 : ((vp0 * d + (if k = 0 then cb * (rem + 1) / (k + 1) * (cb * (rem + 1) / (k + 1)) - subConst
              else cb * (rem + 1) / (k + 1) * (cb * (rem + 1) / (k + 1))) : ℕ) : ℤ) - ((vn0 * d : ℕ) : ℤ) =
            (vp0 : ℤ) * dZ + cZ k - (vn0 : ℤ) * dZ := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hck_z]
          have heq1 : ((vp1 * d : ℕ) : ℤ) - ((vn1 * d + k * (if k = 0 then cb * (rem + 1) / (k + 1) * (cb * (rem + 1) / (k + 1)) - subConst
              else cb * (rem + 1) / (k + 1) * (cb * (rem + 1) / (k + 1))) : ℕ) : ℤ) =
            (vp1 : ℤ) * dZ - ((vn1 : ℤ) * dZ + (k : ℤ) * cZ k) := by
            rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hck_z]
          have heq2 : ((vp2 * d + k * (k - 1) * (if k = 0 then cb * (rem + 1) / (k + 1) * (cb * (rem + 1) / (k + 1)) - subConst
              else cb * (rem + 1) / (k + 1) * (cb * (rem + 1) / (k + 1))) : ℕ) : ℤ) - ((vn2 * d : ℕ) : ℤ) =
            (vp2 : ℤ) * dZ + ((k * (k - 1) : ℕ) : ℤ) * cZ k - (vn2 : ℤ) * dZ := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul (k * (k - 1)), Nat.cast_mul vn2 d, hck_z]
          change _ at hres
          rw [show m - (rem + 1) = k from rfl] at hres
          rw [heq0, heq1, heq2] at hres
          exact hres
        dsimp only at hres' ⊢
        rw [hico, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
        simp only [hs, hkm1, mul_one]
        have hres0 : ((vp0 : ℤ) - (vn0 : ℤ)) * dZ ^ (rem + 1) +
            (cZ k * dZ ^ rem + ∑ x ∈ Finset.Ico (m - rem) m, cZ x * (-1 : ℤ) ^ x * dZ ^ (m - 1 - x)) =
          ((vp0 : ℤ) * dZ + cZ k - (vn0 : ℤ) * dZ) * dZ ^ rem +
            ∑ x ∈ Finset.Ico (m - rem) m, cZ x * (-1 : ℤ) ^ x * dZ ^ (m - 1 - x) := by rw [hpow]; ring
        have hres1 : ((vp1 : ℤ) - (vn1 : ℤ)) * dZ ^ (rem + 1) +
            ((k : ℤ) * cZ k * -1 * dZ ^ rem + ∑ x ∈ Finset.Ico (m - rem) m, (x : ℤ) * cZ x * -((-1 : ℤ) ^ x) * dZ ^ (m - 1 - x)) =
          ((vp1 : ℤ) * dZ - ((vn1 : ℤ) * dZ + (k : ℤ) * cZ k)) * dZ ^ rem +
            ∑ x ∈ Finset.Ico (m - rem) m, (x : ℤ) * cZ x * -((-1 : ℤ) ^ x) * dZ ^ (m - 1 - x) := by rw [hpow]; ring
        have hres2 : ((vp2 : ℤ) - (vn2 : ℤ)) * dZ ^ (rem + 1) +
            (((k * (k - 1) : ℕ) : ℤ) * cZ k * dZ ^ rem + ∑ x ∈ Finset.Ico (m - rem) m, ((x * (x - 1) : ℕ) : ℤ) * cZ x * (-1 : ℤ) ^ x * dZ ^ (m - 1 - x)) =
          ((vp2 : ℤ) * dZ + ((k * (k - 1) : ℕ) : ℤ) * cZ k - (vn2 : ℤ) * dZ) * dZ ^ rem +
            ∑ x ∈ Finset.Ico (m - rem) m, ((x * (x - 1) : ℕ) : ℤ) * cZ x * (-1 : ℤ) ^ x * dZ ^ (m - 1 - x) := by rw [hpow]; ring
        rw [hres0, hres1, hres2]; exact hres'
      · have hs : (-1 : ℤ) ^ k = -1 := (Nat.not_even_iff_odd.mp (by rwa [Nat.even_iff])).neg_one_pow
        rw [if_neg hpar] at ht
        have hres := ih _ _ _ _ _ _ _ (by omega) hcb' ht
        have hck_nat : ((cb * (rem + 1)) / (k + 1)) = Nat.choose m (k + 1) := by
          rw [hcb]; have := hcb_step rem (by omega); simpa [show m - rem = k + 1 by omega] using this
        have hck_z : (((if k = 0 then (cb * (rem + 1)) / (k + 1) * ((cb * (rem + 1)) / (k + 1)) - subConst
            else (cb * (rem + 1)) / (k + 1) * ((cb * (rem + 1)) / (k + 1))) : ℕ) : ℤ) = cZ k := by
          rw [hck_nat]
          have : m - rem = k + 1 := by omega
          simpa [this] using hck_cast
        have hres' :
            let v0' : ℤ := ((vp0 : ℤ) * dZ - ((vn0 : ℤ) * dZ + cZ k)) * dZ ^ rem +
              ∑ x ∈ Finset.Ico (m - rem) m, cZ x * (-1 : ℤ) ^ x * dZ ^ (m - 1 - x)
            let v1' : ℤ := ((vp1 : ℤ) * dZ + (k : ℤ) * cZ k - (vn1 : ℤ) * dZ) * dZ ^ rem +
              ∑ x ∈ Finset.Ico (m - rem) m, (x : ℤ) * cZ x * -((-1 : ℤ) ^ x) * dZ ^ (m - 1 - x)
            let v2' : ℤ := ((vp2 : ℤ) * dZ - ((vn2 : ℤ) * dZ + ((k * (k - 1) : ℕ) : ℤ) * cZ k)) * dZ ^ rem +
              ∑ x ∈ Finset.Ico (m - rem) m, ((x * (x - 1) : ℕ) : ℤ) * cZ x * (-1 : ℤ) ^ x * dZ ^ (m - 1 - x)
            v1' * v1' - v0' * v2' < 0 := by
          dsimp only at hres ⊢
          have heq0 : ((vp0 * d : ℕ) : ℤ) - ((vn0 * d + (if k = 0 then cb * (rem + 1) / (k + 1) * (cb * (rem + 1) / (k + 1)) - subConst
              else cb * (rem + 1) / (k + 1) * (cb * (rem + 1) / (k + 1))) : ℕ) : ℤ) =
            (vp0 : ℤ) * dZ - ((vn0 : ℤ) * dZ + cZ k) := by
            rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hck_z]
          have heq1 : ((vp1 * d + k * (if k = 0 then cb * (rem + 1) / (k + 1) * (cb * (rem + 1) / (k + 1)) - subConst
              else cb * (rem + 1) / (k + 1) * (cb * (rem + 1) / (k + 1))) : ℕ) : ℤ) - ((vn1 * d : ℕ) : ℤ) =
            (vp1 : ℤ) * dZ + (k : ℤ) * cZ k - (vn1 : ℤ) * dZ := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hck_z]
          have heq2 : ((vp2 * d : ℕ) : ℤ) - ((vn2 * d + k * (k - 1) * (if k = 0 then cb * (rem + 1) / (k + 1) * (cb * (rem + 1) / (k + 1)) - subConst
              else cb * (rem + 1) / (k + 1) * (cb * (rem + 1) / (k + 1))) : ℕ) : ℤ) =
            (vp2 : ℤ) * dZ - ((vn2 : ℤ) * dZ + ((k * (k - 1) : ℕ) : ℤ) * cZ k) := by
            rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul vn2 d, Nat.cast_mul (k * (k - 1)), hck_z]
          change _ at hres
          rw [show m - (rem + 1) = k from rfl] at hres
          rw [heq0, heq1, heq2] at hres
          exact hres
        dsimp only at hres' ⊢
        rw [hico, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
        simp only [hs, hkm1, mul_neg, mul_one, neg_neg, neg_mul]
        have hres0 : ((vp0 : ℤ) - (vn0 : ℤ)) * dZ ^ (rem + 1) +
            (-(cZ k * dZ ^ rem) + ∑ x ∈ Finset.Ico (m - rem) m, cZ x * (-1 : ℤ) ^ x * dZ ^ (m - 1 - x)) =
          ((vp0 : ℤ) * dZ - ((vn0 : ℤ) * dZ + cZ k)) * dZ ^ rem +
            ∑ x ∈ Finset.Ico (m - rem) m, cZ x * (-1 : ℤ) ^ x * dZ ^ (m - 1 - x) := by rw [hpow]; ring
        have hres1 : ((vp1 : ℤ) - (vn1 : ℤ)) * dZ ^ (rem + 1) +
            ((k : ℤ) * cZ k * dZ ^ rem + ∑ x ∈ Finset.Ico (m - rem) m, -((x : ℤ) * cZ x * (-1 : ℤ) ^ x * dZ ^ (m - 1 - x))) =
          ((vp1 : ℤ) * dZ + (k : ℤ) * cZ k - (vn1 : ℤ) * dZ) * dZ ^ rem +
            ∑ x ∈ Finset.Ico (m - rem) m, -((x : ℤ) * cZ x * (-1 : ℤ) ^ x * dZ ^ (m - 1 - x)) := by rw [hpow]; ring
        have hres2 : ((vp2 : ℤ) - (vn2 : ℤ)) * dZ ^ (rem + 1) +
            (-(((k * (k - 1) : ℕ) : ℤ) * cZ k * dZ ^ rem) + ∑ x ∈ Finset.Ico (m - rem) m, ((x * (x - 1) : ℕ) : ℤ) * cZ x * (-1 : ℤ) ^ x * dZ ^ (m - 1 - x)) =
          ((vp2 : ℤ) * dZ - ((vn2 : ℤ) * dZ + ((k * (k - 1) : ℕ) : ℤ) * cZ k)) * dZ ^ rem +
            ∑ x ∈ Finset.Ico (m - rem) m, ((x * (x - 1) : ℕ) : ℤ) * cZ x * (-1 : ℤ) ^ x * dZ ^ (m - 1 - x) := by rw [hpow]; ring
        rw [hres0, hres1, hres2]
        simpa only [mul_neg, neg_mul] using hres'
  have hmain := hloop m 0 0 0 0 0 0 1 le_rfl (by simp) h
  dsimp only at hmain
  rw [show m - m = 0 by omega, show Finset.Ico 0 m = Finset.range m by simp] at hmain
  simp only [Nat.cast_zero, sub_self, zero_mul, zero_add] at hmain
  set v0 : ℤ := ∑ k ∈ Finset.range m, cZ k * (-1 : ℤ) ^ k * dZ ^ (m - 1 - k)
  set v1 : ℤ := ∑ k ∈ Finset.range m, (k : ℤ) * cZ k * -((-1 : ℤ) ^ k) * dZ ^ (m - 1 - k)
  set v2 : ℤ := ∑ k ∈ Finset.range m, ((k * (k - 1) : ℕ) : ℤ) * cZ k * (-1 : ℤ) ^ k * dZ ^ (m - 1 - k)
  have hlt_R : (v1 : ℝ) ^ 2 - (v0 : ℝ) * (v2 : ℝ) < 0 := by
    have : v1 ^ 2 - v0 * v2 < 0 := by simpa [sq] using hmain
    exact_mod_cast this
  set dR : ℝ := (d : ℝ)
  have hd_pos : (0 : ℝ) < dR := by dsimp [dR]; exact_mod_cast (by omega : 0 < d)
  have hd_ne : dR ≠ 0 := hd_pos.ne'
  have hP0 : (P.map (Int.castRingHom ℝ)).eval (-(1 : ℝ) / dR) * dR ^ (m - 1) = (v0 : ℝ) := by
    change ((∑ k ∈ Finset.range m, C (cZ k) * X ^ k : Polynomial ℤ).map (Int.castRingHom ℝ)).eval _ * _ = _
    rw [eval_sum_C_mul_X_pow, Finset.sum_mul]
    simp only [v0, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    change _ = ∑ k ∈ Finset.range m, (cZ k : ℝ) * (-1 : ℝ) ^ k * dR ^ (m - 1 - k)
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hpow : dR ^ (m - 1) = dR ^ k * dR ^ (m - 1 - k) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [div_pow, hpow]; field_simp [pow_ne_zero k hd_ne]
  have hP1 : (P.map (Int.castRingHom ℝ)).derivative.eval (-(1 : ℝ) / dR) * dR ^ (m - 2) = (v1 : ℝ) := by
    change ((∑ k ∈ Finset.range m, C (cZ k) * X ^ k : Polynomial ℤ).map (Int.castRingHom ℝ)).derivative.eval _ * _ = _
    rw [eval_deriv_sum_C_mul_X_pow, Finset.sum_mul]
    simp only [v1, Int.cast_sum, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_one,
      Int.cast_natCast, show (dZ : ℝ) = dR by simp [dZ, dR]]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    cases k with
    | zero => simp
    | succ k =>
      have hs : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
      have hpow : dR ^ (m - 2) = dR ^ k * dR ^ (m - 1 - (k + 1)) := by
        rw [← pow_add]; congr 1; omega
      simp only [Nat.add_sub_cancel, hs, neg_neg]
      rw [div_pow, hpow]; field_simp [pow_ne_zero k hd_ne]
  have hP2 : (P.map (Int.castRingHom ℝ)).derivative.derivative.eval (-(1 : ℝ) / dR) * dR ^ (m - 3) = (v2 : ℝ) := by
    change ((∑ k ∈ Finset.range m, C (cZ k) * X ^ k : Polynomial ℤ).map (Int.castRingHom ℝ)).derivative.derivative.eval _ * _ = _
    rw [eval_deriv2_sum_C_mul_X_pow, Finset.sum_mul]
    simp only [v2, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, show (dZ : ℝ) = dR by simp [dZ, dR]]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hs : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by rw [pow_add]; norm_num
      have hpow : dR ^ (m - 3) = dR ^ k * dR ^ (m - 1 - (k + 2)) := by
        rw [← pow_add]; congr 1; omega
      simp only [Nat.add_sub_cancel, hs, Nat.cast_mul]
      rw [div_pow, hpow]; field_simp [pow_ne_zero k hd_ne]
  have hscale : turan (P.map (Int.castRingHom ℝ)) (-(1 : ℝ) / dR) * dR ^ (2 * m - 4) =
      (v1 : ℝ) ^ 2 - (v0 : ℝ) * (v2 : ℝ) := by
    unfold turan
    have h1 : (dR ^ (m - 2)) ^ 2 = dR ^ (2 * m - 4) := by rw [← pow_mul]; congr 1; omega
    have h2 : dR ^ (m - 1) * dR ^ (m - 3) = dR ^ (2 * m - 4) := by rw [← pow_add]; congr 1; omega
    calc _ = ((P.map (Int.castRingHom ℝ)).derivative.eval (-(1 : ℝ) / dR) * dR ^ (m - 2)) ^ 2 -
          ((P.map (Int.castRingHom ℝ)).eval (-(1 : ℝ) / dR) * dR ^ (m - 1)) *
          ((P.map (Int.castRingHom ℝ)).derivative.derivative.eval (-(1 : ℝ) / dR) * dR ^ (m - 3)) := by
            rw [sub_mul, mul_pow, h1]
            have hr : (P.map (Int.castRingHom ℝ)).eval (-(1 : ℝ) / dR) *
                (P.map (Int.castRingHom ℝ)).derivative.derivative.eval (-(1 : ℝ) / dR) * dR ^ (2 * m - 4) =
              ((P.map (Int.castRingHom ℝ)).eval (-(1 : ℝ) / dR) * dR ^ (m - 1)) *
                ((P.map (Int.castRingHom ℝ)).derivative.derivative.eval (-(1 : ℝ) / dR) * dR ^ (m - 3)) := by
              rw [← h2]; ring
            linarith
      _ = (v1 : ℝ) ^ 2 - (v0 : ℝ) * (v2 : ℝ) := by rw [hP0, hP1, hP2]
  have hd_pow_pos : (0 : ℝ) < dR ^ (2 * m - 4) := pow_pos hd_pos _
  nlinarith

/-- Witness denominators `d` such that `P_{m,1}(-1/d)` violates Turán for `11 ≤ m ≤ 64`. -/
def b1Witnesses : List (ℕ × ℕ) :=
  List.zip (List.range' 11 54)
    [9, 10, 11, 13, 15, 16, 18, 20, 22, 25, 27, 30, 32, 35, 38, 41, 44, 47, 51,
     19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 35, 36, 38, 40, 41, 43, 45, 47, 48, 50, 52, 54, 56, 58, 60,
     33, 34, 35, 36, 37, 38, 39, 40]

/-! ### 6B. Uniform quadratic product bound (zero `Real.exp`!) and geometric tail bound -/

/-- Purely algebraic 2nd-order product inequality: for `0 ≤ y_i ≤ 1`,
`1 - s₁ + (s₁² - s₂)/2 - s₁³/6 ≤ ∏ (1 - y_i) ≤ 1 - s₁ + (s₁² - s₂)/2`. -/
lemma prod_one_sub_quad_bounds (n : ℕ) (y : ℕ → ℝ) (hy0 : ∀ i < n, 0 ≤ y i) (hy1 : ∀ i < n, y i ≤ 1) :
    let s1 := ∑ i ∈ Finset.range n, y i
    let s2 := ∑ i ∈ Finset.range n, (y i) ^ 2
    1 - s1 + (s1 ^ 2 - s2) / 2 - s1 ^ 3 / 6 ≤ ∏ i ∈ Finset.range n, (1 - y i) ∧
    ∏ i ∈ Finset.range n, (1 - y i) ≤ 1 - s1 + (s1 ^ 2 - s2) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro s1 s2
    obtain ⟨hlo, hhi⟩ := ih (fun i hi => hy0 i (by omega)) (fun i hi => hy1 i (by omega))
    set a := ∑ i ∈ Finset.range n, y i
    set b := ∑ i ∈ Finset.range n, (y i) ^ 2
    set P := ∏ i ∈ Finset.range n, (1 - y i)
    set t := y n
    have ht0 : 0 ≤ t := hy0 n (by omega)
    have ht1 : t ≤ 1 := hy1 n (by omega)
    have ha0 : 0 ≤ a := Finset.sum_nonneg fun i hi => hy0 i (by rw [Finset.mem_range] at hi; omega)
    have hb0 : 0 ≤ b := Finset.sum_nonneg fun i hi => sq_nonneg (y i)
    have hab : b ≤ a ^ 2 := by
      have hgen : ∀ k : ℕ, (∀ i < k, 0 ≤ y i) → ∑ i ∈ Finset.range k, (y i) ^ 2 ≤ (∑ i ∈ Finset.range k, y i) ^ 2 := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          have h0 : 0 ≤ ∑ i ∈ Finset.range k, y i :=
            Finset.sum_nonneg fun i hi => hk i (by rw [Finset.mem_range] at hi; omega)
          have hyk : 0 ≤ y k := hk k (by omega)
          have := ihk (fun i hi => hk i (by omega))
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          nlinarith
      exact hgen n (fun i hi => hy0 i (by omega))
    have hs1 : s1 = a + t := Finset.sum_range_succ y n
    have hs2 : s2 = b + t ^ 2 := Finset.sum_range_succ (fun i => (y i) ^ 2) n
    rw [Finset.prod_range_succ, hs1, hs2]
    have h1mt : 0 ≤ 1 - t := by linarith
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hlo h1mt, mul_nonneg ht0 hb0,
        mul_nonneg ht0 (mul_nonneg ha0 ht0), mul_nonneg ht0 (sq_nonneg t),
        mul_nonneg ht0 (pow_nonneg ha0 3)]
    · nlinarith [mul_le_mul_of_nonneg_right hhi h1mt, mul_nonneg ht0 (sub_nonneg.mpr hab)]

/-- Sum of `j` for `1 ≤ j ≤ k`: `2 * ∑ j = k * (k + 1)`. -/
lemma two_mul_sum_Icc (k : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add, ih]
    push_cast; ring

/-- Sum of `j^2` for `1 ≤ j ≤ k`: `6 * ∑ j^2 = k * (k + 1) * (2k + 1)`. -/
lemma six_mul_sum_sq_Icc (k : ℕ) :
    6 * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ 2 = (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add, ih]
    push_cast; ring

/-- Quadratic product bound specialized to `∏_{j=1}^k (1 - j/m)^2` for `k < m`. -/
lemma prod_sq_falling_quad_bounds (k m : ℕ) (hkm : k < m) :
    let x : ℝ := 1 / (m : ℝ)
    let c1 : ℝ := (k : ℝ) * ((k : ℝ) + 1)
    let c2 : ℝ := (c1 ^ 2 - (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 3) / 2
    let c3 : ℝ := c1 ^ 3 / 6
    let P : ℝ := ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ)) ^ 2
    1 - c1 * x + c2 * x ^ 2 - c3 * x ^ 3 ≤ P ∧ P ≤ 1 - c1 * x + c2 * x ^ 2 := by
  intro x c1 c2 c3 P
  let y : ℕ → ℝ := fun i => ((i / 2 + 1 : ℕ) : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hy0 : ∀ i < 2 * k, 0 ≤ y i := fun i _ => by dsimp [y]; positivity
  have hy1 : ∀ i < 2 * k, y i ≤ 1 := fun i hi => by
    dsimp [y]
    rw [div_le_one hm_pos]
    have : i / 2 + 1 ≤ k := by omega
    exact_mod_cast (le_of_lt (lt_of_le_of_lt this hkm))
  obtain ⟨hlo, hhi⟩ := prod_one_sub_quad_bounds (2 * k) y hy0 hy1
  have hP : ∏ i ∈ Finset.range (2 * k), (1 - y i) = P := by
    have hgen : ∀ n : ℕ, ∏ i ∈ Finset.range (2 * n), (1 - y i) =
        ∏ j ∈ Finset.Icc 1 n, (1 - (j : ℝ) / (m : ℝ)) ^ 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        rw [hstep, Finset.prod_range_succ, Finset.prod_range_succ, ih,
          Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
        have h1 : (2 * n) / 2 + 1 = n + 1 := by omega
        have h2 : (2 * n + 1) / 2 + 1 = n + 1 := by omega
        dsimp only [y]; rw [h1, h2]; ring
    exact hgen k
  have hs1 : ∑ i ∈ Finset.range (2 * k), y i = c1 * x := by
    have hsum : ∑ i ∈ Finset.range (2 * k), y i = 2 * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) / (m : ℝ) := by
      have hgen : ∀ n : ℕ, ∑ i ∈ Finset.range (2 * n), y i =
          2 * ∑ j ∈ Finset.Icc 1 n, (j : ℝ) / (m : ℝ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hstep : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
          rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, ih,
            Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
          have h1 : (2 * n) / 2 + 1 = n + 1 := by omega
          have h2 : (2 * n + 1) / 2 + 1 = n + 1 := by omega
          dsimp only [y]; rw [h1, h2]; ring
      exact hgen k
    rw [hsum, ← Finset.sum_div, mul_div_assoc', two_mul_sum_Icc]
    simp [c1, x]; ring
  have hs2 : ∑ i ∈ Finset.range (2 * k), (y i) ^ 2 =
      ((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 3) * x ^ 2 := by
    have hsum : ∑ i ∈ Finset.range (2 * k), (y i) ^ 2 =
        2 * ∑ j ∈ Finset.Icc 1 k, ((j : ℝ) / (m : ℝ)) ^ 2 := by
      have hgen : ∀ n : ℕ, ∑ i ∈ Finset.range (2 * n), (y i) ^ 2 =
          2 * ∑ j ∈ Finset.Icc 1 n, ((j : ℝ) / (m : ℝ)) ^ 2 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hstep : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
          rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, ih,
            Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
          have h1 : (2 * n) / 2 + 1 = n + 1 := by omega
          have h2 : (2 * n + 1) / 2 + 1 = n + 1 := by omega
          dsimp only [y]; rw [h1, h2]; ring
      exact hgen k
    rw [hsum]
    simp only [div_pow, ← Finset.sum_div]
    have h6 := six_mul_sum_sq_Icc k
    simp only [x, div_pow, one_pow]
    have : 2 * (∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ 2 / (m : ℝ) ^ 2) =
        (6 * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ 2) / (3 * (m : ℝ) ^ 2) := by
      rw [← Finset.sum_div]; ring
    have heq2 : 2 * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ 2 / (m : ℝ) ^ 2 =
        (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 3 * (1 / (m : ℝ) ^ 2) := by
      rw [this, h6]; ring
    simpa [div_pow, ← Finset.sum_div] using heq2
  rw [hP, hs1, hs2] at hlo hhi
  constructor
  · convert hlo using 1; dsimp [c2, c3]; ring
  · convert hhi using 1; dsimp [c2]; ring

/-- Relation between `(C(m, k+1))^2 / m^{2(k+1)}` and `∏_{j=1}^k (1 - j/m)^2 / ((k+1)!)^2`. -/
lemma choose_sq_div_pow_eq (m k : ℕ) (hm : 1 ≤ m) (hk : k < m) :
    ((Nat.choose m (k + 1) : ℝ) ^ 2) / ((m : ℝ) ^ (2 * (k + 1))) =
      (∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ)) ^ 2) / ((Nat.factorial (k + 1) : ℝ) ^ 2) := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hf_ne : (Nat.factorial (k + 1) : ℝ) ≠ 0 := by positivity
  have hdesc : (Nat.choose m (k + 1) : ℝ) * (Nat.factorial (k + 1) : ℝ) =
      ∏ j ∈ Finset.range (k + 1), ((m : ℝ) - (j : ℝ)) := by
    have hnat : Nat.choose m (k + 1) * Nat.factorial (k + 1) = Nat.descFactorial m (k + 1) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have : (Nat.descFactorial m (k + 1) : ℝ) = ∏ j ∈ Finset.range (k + 1), ((m : ℝ) - (j : ℝ)) := by
      clear hnat hk hm hm_ne hf_ne
      induction (k + 1) with
      | zero => simp
      | succ r ih =>
        rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
        by_cases hrm : r ≤ m
        · rw [Nat.cast_sub hrm, mul_comm]
        · push Not at hrm
          rw [Nat.sub_eq_zero_of_le (le_of_lt hrm), Nat.cast_zero, zero_mul]
          symm
          exact mul_eq_zero_of_left
            (Finset.prod_eq_zero (f := fun j : ℕ => (m : ℝ) - (j : ℝ)) (i := m)
              (Finset.mem_range.mpr hrm) (sub_self _)) _
    exact_mod_cast hnat.symm ▸ this
  have hprod_eq : ∏ j ∈ Finset.range (k + 1), ((m : ℝ) - (j : ℝ)) =
      (m : ℝ) ^ (k + 1) * ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero]
    have hshift : ∏ j ∈ Finset.range k, ((m : ℝ) - ((j + 1 : ℕ) : ℝ)) =
        ∏ j ∈ Finset.Icc 1 k, ((m : ℝ) - (j : ℝ)) := by
      rw [show Finset.Icc 1 k = (Finset.range k).image (· + 1) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hj; exact ⟨j - 1, by omega, by omega⟩
        · rintro ⟨a, ha, rfl⟩; omega,
        Finset.prod_image (fun _ _ _ _ h => by omega)]
    rw [hshift]
    have : ∏ j ∈ Finset.Icc 1 k, ((m : ℝ) - (j : ℝ)) =
        ∏ j ∈ Finset.Icc 1 k, ((m : ℝ) * (1 - (j : ℝ) / (m : ℝ))) :=
      Finset.prod_congr rfl fun j _ => by field_simp [hm_ne]
    rw [this, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      show k + 1 - 1 = k by omega, pow_succ]
    ring
  have hch : (Nat.choose m (k + 1) : ℝ) / (m : ℝ) ^ (k + 1) =
      (∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ))) / (Nat.factorial (k + 1) : ℝ) := by
    rw [div_eq_div_iff (pow_ne_zero (k + 1) hm_ne) hf_ne, hdesc, hprod_eq]; ring
  have hsq := congrArg (· ^ 2) hch
  rw [div_pow, div_pow, ← pow_mul, mul_comm (k + 1) 2, ← Finset.prod_pow] at hsq
  exact hsq

/-- Geometric tail bound: if `0 ≤ f k` and `10 * f (k + 1) ≤ f k` for all `k ≥ k0`, then
`∑ k ∈ Ico k0 n, f k ≤ (10 / 9) * f k0`. -/
lemma sum_Ico_geom_ten_nine (f : ℕ → ℝ) (k0 n : ℕ)
    (hf0 : ∀ k, k0 ≤ k → 0 ≤ f k)
    (hstep : ∀ k, k0 ≤ k → 10 * f (k + 1) ≤ f k) :
    ∑ k ∈ Finset.Ico k0 n, f k ≤ (10 / 9 : ℝ) * f k0 := by
  by_cases hn : n ≤ k0
  · simp [Finset.Ico_eq_empty_of_le hn]
    have := hf0 k0 le_rfl; linarith
  · push_neg at hn
    suffices h : ∀ t : ℕ, ∑ k ∈ Finset.Ico k0 (k0 + t), f k + (10 / 9 : ℝ) * f (k0 + t) ≤ (10 / 9 : ℝ) * f k0 by
      have := h (n - k0)
      rw [Nat.add_sub_cancel' (le_of_lt hn)] at this
      linarith [hf0 n (le_of_lt hn)]
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show k0 + (t + 1) = (k0 + t) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : k0 ≤ k0 + t)]
      have hs := hstep (k0 + t) (by omega)
      linarith

/-- Falling factorial `k * (k - 1) * ... * (k - r + 1)`. -/
def fallFac (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => (k - r) * fallFac k r

/-- Per-`r` integer-scaled lower/upper bounds `(lo, hi)` for `gRibbonDeriv m r 8` with
denominator `6 * F * M0^3`. -/
def quadRBounds (F : ℤ) (M0 r : ℕ) : ℤ × ℤ :=
  let M : ℤ := (M0 : ℤ)
  let init : ℤ × ℤ × ℤ × ℤ × ℤ := (0, 0, 0, 0, 0)
  let (A, B, C, De, Do) := (List.range 15).foldl (fun (acc : ℤ × ℤ × ℤ × ℤ × ℤ) k =>
    if k < r then acc
    else
      let aF : ℤ := (F / ((Nat.factorial (k + 1) : ℤ) ^ 2)) * (fallFac k r : ℤ) * (8 : ℤ) ^ (k - r)
      let c1 : ℤ := (k : ℤ) * ((k : ℤ) + 1)
      let c2 : ℤ := (c1 * c1 - (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1) / 3) / 2
      let c3 : ℤ := c1 * c1 * c1
      if k % 2 = 0 then
        (acc.1 + 6 * aF, acc.2.1 - 6 * aF * c1, acc.2.2.1 + 6 * aF * c2, acc.2.2.2.1 + aF * c3, acc.2.2.2.2)
      else
        (acc.1 - 6 * aF, acc.2.1 + 6 * aF * c1, acc.2.2.1 - 6 * aF * c2, acc.2.2.2.1, acc.2.2.2.2 + aF * c3)) init
  let tNum : ℤ := (12 * M ^ 3 * (fallFac 15 r : ℤ) * (8 : ℤ) ^ (15 - r)) / 256 + 1
  let lo := A * M ^ 3 + min 0 (B * M ^ 2) + min 0 (C * M) - De - tNum
  let hi := A * M ^ 3 + max 0 (B * M ^ 2) + max 0 (C * M) + Do + tNum
  (lo, hi)

/-- Exact integer-scaled bounds `(lo0, u1, lo2, D)` for `r ∈ {0, 1, 2}`, `K = 14`, `u = 8`,
with denominator `D := 6 * (15!)^2 * M0^3`. -/
def quadCertBounds (M0 : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let F : ℤ := (Nat.factorial 15 : ℤ) ^ 2
  let D : ℤ := 6 * F * (M0 : ℤ) ^ 3
  let (lo0, _) := quadRBounds F M0 0
  let (lo1, hi1) := quadRBounds F M0 1
  let (lo2, _) := quadRBounds F M0 2
  (lo0, max (-lo1) hi1, lo2, D)

/-- Scaled `r`-th derivative of `g_{m,1}(u) = m^{-2} P_{m,1}(-u/m^2)` evaluated at `u`. -/
noncomputable def gRibbonDeriv (m r : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico r m,
    ((-1 : ℝ) ^ k) * (fallFac k r : ℝ) * u ^ (k - r) *
      ((Nat.choose m (k + 1) : ℝ) ^ 2 / (m : ℝ) ^ (2 * (k + 1)))

private lemma prod_le_one_of_unit (s : Finset ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ j ∈ s, 0 ≤ f j) (hf1 : ∀ j ∈ s, f j ≤ 1) :
    ∏ j ∈ s, f j ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have h2 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have h3 : ∏ j ∈ s, f j ≤ 1 :=
      ih (fun j hj => hf0 j (Finset.mem_insert_of_mem hj))
         (fun j hj => hf1 j (Finset.mem_insert_of_mem hj))
    calc f a * ∏ j ∈ s, f j ≤ 1 * 1 := mul_le_mul h2 h3 (Finset.prod_nonneg fun j hj => hf0 j (Finset.mem_insert_of_mem hj)) (by norm_num)
      _ = 1 := one_mul 1

private lemma P_ribbon_eval_neg (m : ℕ) (hm : 1 ≤ m) (u : ℝ) :
    ((P_ribbon m).map (Int.castRingHom ℝ)).eval (-u / (m : ℝ) ^ 2) =
      (m : ℝ) ^ 2 * gRibbonDeriv m 0 u := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold P_ribbon gRibbonDeriv
  rw [eval_sum_C_mul_X_pow, Finset.mul_sum, show Finset.Ico 0 m = Finset.range m by simp]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [fallFac, Nat.cast_one, Nat.sub_zero, Int.cast_pow, Int.cast_natCast, one_mul]
  rw [show (-u / (m : ℝ) ^ 2) ^ k = (-1 : ℝ) ^ k * u ^ k / (m : ℝ) ^ (2 * k) by
    rw [div_pow, show (-u : ℝ) ^ k = (-1 : ℝ) ^ k * u ^ k by rw [neg_eq_neg_one_mul, mul_pow], ← pow_mul]]
  rw [show 2 * (k + 1) = 2 + 2 * k by ring, pow_add]
  field_simp [pow_ne_zero 2 hm_ne, pow_ne_zero (2 * k) hm_ne]

private lemma P_ribbon_deriv_eval_neg (m : ℕ) (hm : 1 ≤ m) (u : ℝ) :
    ((P_ribbon m).map (Int.castRingHom ℝ)).derivative.eval (-u / (m : ℝ) ^ 2) =
      -(m : ℝ) ^ 4 * gRibbonDeriv m 1 u := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold P_ribbon gRibbonDeriv
  rw [eval_deriv_sum_C_mul_X_pow, Finset.mul_sum]
  rw [show Finset.range m = insert 0 (Finset.Ico 1 m) by ext k; simp; omega,
    Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Ico] at hk
  simp only [fallFac, Nat.sub_zero, mul_one, Int.cast_pow, Int.cast_natCast]
  have hs : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ]
    ring
  have hpow : (-u / (m : ℝ) ^ 2) ^ (k - 1) =
      (-1 : ℝ) ^ (k - 1) * u ^ (k - 1) / (m : ℝ) ^ (2 * (k - 1)) := by
    rw [div_pow, show (-u : ℝ) ^ (k - 1) = (-1 : ℝ) ^ (k - 1) * u ^ (k - 1) by
      rw [neg_eq_neg_one_mul, mul_pow], ← pow_mul]
  rw [hs, hpow, show 2 * (k + 1) = 4 + 2 * (k - 1) by omega, pow_add]
  field_simp [pow_ne_zero 4 hm_ne, pow_ne_zero (2 * (k - 1)) hm_ne]

private lemma P_ribbon_deriv2_eval_neg (m : ℕ) (hm : 1 ≤ m) (u : ℝ) :
    ((P_ribbon m).map (Int.castRingHom ℝ)).derivative.derivative.eval (-u / (m : ℝ) ^ 2) =
      (m : ℝ) ^ 6 * gRibbonDeriv m 2 u := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold P_ribbon gRibbonDeriv
  rw [eval_deriv2_sum_C_mul_X_pow, Finset.mul_sum]
  by_cases hm2 : 2 ≤ m
  · rw [show Finset.range m = insert 0 (insert 1 (Finset.Ico 2 m)) by ext k; simp; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.sub_self, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    simp only [fallFac, Nat.sub_zero, mul_one, Int.cast_pow, Int.cast_natCast]
    have hs : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k - 2) := by
      have hk2 : k = (k - 2) + 2 := by omega
      conv_lhs => rw [hk2, pow_add]
      ring
    have hpow : (-u / (m : ℝ) ^ 2) ^ (k - 2) =
        (-1 : ℝ) ^ (k - 2) * u ^ (k - 2) / (m : ℝ) ^ (2 * (k - 2)) := by
      rw [div_pow, show (-u : ℝ) ^ (k - 2) = (-1 : ℝ) ^ (k - 2) * u ^ (k - 2) by
        rw [neg_eq_neg_one_mul, mul_pow], ← pow_mul]
    rw [hs, hpow, show 2 * (k + 1) = 6 + 2 * (k - 2) by omega, pow_add]
    field_simp [pow_ne_zero 6 hm_ne, pow_ne_zero (2 * (k - 2)) hm_ne]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
    ring
  · have : m = 1 := by omega
    subst this; simp

lemma turan_P_ribbon_eq_g (m : ℕ) (hm : 1 ≤ m) (u : ℝ) :
    turan ((P_ribbon m).map (Int.castRingHom ℝ)) (-u / (m : ℝ) ^ 2) =
      (m : ℝ) ^ 8 * ((gRibbonDeriv m 1 u) ^ 2 - gRibbonDeriv m 0 u * gRibbonDeriv m 2 u) := by
  unfold turan
  rw [P_ribbon_eval_neg m hm u, P_ribbon_deriv_eval_neg m hm u, P_ribbon_deriv2_eval_neg m hm u]
  ring

/-- Per-`r` soundness lemma with `F : ℤ` generalized so `whnf` never unfolds `15!`. -/
private lemma gRibbonDeriv_r_bound (F : ℤ) (hF_pos_Z : 0 < F)
    (hdiv_fac : ∀ k : ℕ, k < 15 → ((Nat.factorial (k + 1) : ℤ) ^ 2) ∣ F)
    (hF16 : (Nat.factorial 16 : ℤ) ^ 2 = 256 * F)
    (M0 m r : ℕ) (hM0 : 16 ≤ M0) (hm : M0 ≤ m) (hr : r ≤ 2) :
    let D : ℤ := 6 * F * (M0 : ℤ) ^ 3
    ((quadRBounds F M0 r).1 : ℝ) / (D : ℝ) ≤ gRibbonDeriv m r 8 ∧
    gRibbonDeriv m r 8 ≤ ((quadRBounds F M0 r).2 : ℝ) / (D : ℝ) := by
  unfold quadRBounds
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hM_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast (by omega : 0 < M0)
  set D : ℤ := 6 * F * (M0 : ℤ) ^ 3
  have hF_pos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF_pos_Z
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : 0 < D := by dsimp [D]; positivity
    exact_mod_cast this
  have hx0 : 0 ≤ (1 : ℝ) / (m : ℝ) := by positivity
  have hx_le : (1 : ℝ) / (m : ℝ) ≤ 1 / (M0 : ℝ) :=
    one_div_le_one_div_of_le hM_pos (by exact_mod_cast hm)
  intro _D
  set rF := fun (acc : ℤ × ℤ × ℤ × ℤ × ℤ) k =>
    if k < r then acc
    else
      let aF : ℤ := (F / ((Nat.factorial (k + 1) : ℤ) ^ 2)) * (fallFac k r : ℤ) * (8 : ℤ) ^ (k - r)
      let c1 : ℤ := (k : ℤ) * ((k : ℤ) + 1)
      let c2 : ℤ := (c1 * c1 - (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1) / 3) / 2
      let c3 : ℤ := c1 * c1 * c1
      if k % 2 = 0 then
        (acc.1 + 6 * aF, acc.2.1 - 6 * aF * c1, acc.2.2.1 + 6 * aF * c2, acc.2.2.2.1 + aF * c3, acc.2.2.2.2)
      else
        (acc.1 - 6 * aF, acc.2.1 + 6 * aF * c1, acc.2.2.1 - 6 * aF * c2, acc.2.2.2.1, acc.2.2.2.2 + aF * c3)
  set aR : ℕ → ℝ := fun k => (fallFac k r : ℝ) * (8 : ℝ) ^ (k - r) / ((Nat.factorial (k + 1) : ℝ) ^ 2)
  set c1R : ℕ → ℝ := fun k => (k : ℝ) * ((k : ℝ) + 1)
  set c2R : ℕ → ℝ := fun k => ((c1R k) ^ 2 - (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 3) / 2
  set c3R : ℕ → ℝ := fun k => (c1R k) ^ 3 / 6
  have hdiv_c2_exact : ∀ k : ℕ,
      let c1 : ℤ := (k : ℤ) * ((k : ℤ) + 1)
      let c2 : ℤ := (c1 * c1 - (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1) / 3) / 2
      (c2 : ℝ) = c2R k := by
    intro k c1 c2
    have h3 : (3 : ℤ) ∣ (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1) := by
      have h3N : 3 ∣ k * (k + 1) * (2 * k + 1) := by
        rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _) _
        · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _
      exact_mod_cast h3N
    have h3_cast : (((k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1) / 3 : ℤ) : ℝ) =
        (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 3 := by
      rw [int_cast_ediv_of_dvd h3]; push_cast; rfl
    have h2 : (2 : ℤ) ∣ c1 * c1 - (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1) / 3 := by
      obtain ⟨q, hq⟩ := h3
      have hc1_even : (2 : ℤ) ∣ c1 := by
        dsimp [c1]
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact dvd_mul_of_dvd_left ⟨(t : ℤ), by push_cast; ring⟩ _
        · exact dvd_mul_of_dvd_right ⟨(t : ℤ) + 1, by push_cast; ring⟩ _
      have hq_even : (2 : ℤ) ∣ q := by
        have h2p : (2 : ℤ) ∣ (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1) :=
          dvd_mul_of_dvd_left hc1_even _
        rw [hq] at h2p; omega
      rw [hq, Int.mul_ediv_cancel_left q (by omega)]
      exact dvd_sub (dvd_mul_of_dvd_left hc1_even _) hq_even
    rw [show (c2 : ℝ) = (((c1 * c1 - (k : ℤ) * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1) / 3) : ℤ) : ℝ) / 2 from
      int_cast_ediv_of_dvd h2]
    rw [Int.cast_sub, Int.cast_mul, h3_cast]
    dsimp only [c1, c2R, c1R]
    rw [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast]
    ring
  have hfold_eq : ∀ n ≤ 15,
      let (A, B, C, De, Do) := (List.range n).foldl rF (0, 0, 0, 0, 0)
      (A : ℝ) = 6 * (F : ℝ) * ∑ k ∈ Finset.Ico r n, (-1 : ℝ) ^ k * aR k ∧
      (B : ℝ) = 6 * (F : ℝ) * ∑ k ∈ Finset.Ico r n, -((-1 : ℝ) ^ k) * aR k * c1R k ∧
      (C : ℝ) = 6 * (F : ℝ) * ∑ k ∈ Finset.Ico r n, (-1 : ℝ) ^ k * aR k * c2R k ∧
      (De : ℝ) = 6 * (F : ℝ) * ∑ k ∈ Finset.Ico r n, (if k % 2 = 0 then aR k * c3R k else 0) ∧
      (Do : ℝ) = 6 * (F : ℝ) * ∑ k ∈ Finset.Ico r n, (if k % 2 = 0 then 0 else aR k * c3R k) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨hA, hB, hC, hDe, hDo⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range n).foldl rF (0, 0, 0, 0, 0)
      by_cases hnr : n < r
      · have hIco : Finset.Ico r (n + 1) = Finset.Ico r n := by
          rw [Finset.Ico_eq_empty_of_le (by omega), Finset.Ico_eq_empty_of_le (by omega)]
        simp only [rF, hnr, ite_true, hIco]
        exact ⟨hA, hB, hC, hDe, hDo⟩
      · push Not at hnr
        have haF : ((F / ((Nat.factorial (n + 1) : ℤ) ^ 2) * (fallFac n r : ℤ) * (8 : ℤ) ^ (n - r) : ℤ) : ℝ) =
            (F : ℝ) * aR n := by
          rw [Int.cast_mul, Int.cast_mul, int_cast_ediv_of_dvd (hdiv_fac n (by omega))]
          push_cast; dsimp [aR]; ring
        have hc2n := hdiv_c2_exact n
        by_cases hpar : n % 2 = 0
        · have hs1 : (-1 : ℝ) ^ n = 1 := (Nat.even_iff.mpr hpar).neg_one_pow
          simp only [rF, not_lt.mpr hnr, ite_false, hpar, ite_true]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [Finset.sum_Ico_succ_top hnr]; simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, hA, haF, hs1]; ring
          · rw [Finset.sum_Ico_succ_top hnr]; simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hB, haF, hs1]; dsimp [c1R]; push_cast; ring
          · rw [Finset.sum_Ico_succ_top hnr]; simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, hC, haF, hc2n, hs1]; rw [one_mul]; ring
          · rw [Finset.sum_Ico_succ_top hnr]; simp only [Int.cast_add, Int.cast_mul, hDe, haF, hpar, ite_true]; dsimp [c3R, c1R]; push_cast; ring
          · rw [Finset.sum_Ico_succ_top hnr]; simp only [hDo, hpar, ite_true, add_zero]
        · have hs1 : (-1 : ℝ) ^ n = -1 := (Nat.not_even_iff_odd.mp (by rwa [Nat.even_iff])).neg_one_pow
          simp only [rF, not_lt.mpr hnr, ite_false, hpar, ite_false]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [Finset.sum_Ico_succ_top hnr]; simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hA, haF, hs1]; ring
          · rw [Finset.sum_Ico_succ_top hnr]; simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, hB, haF, hs1]; dsimp [c1R]; push_cast; ring
          · rw [Finset.sum_Ico_succ_top hnr]; simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hC, haF, hc2n, hs1]; ring
          · rw [Finset.sum_Ico_succ_top hnr]; simp only [hDe, hpar, ite_false, add_zero]
          · rw [Finset.sum_Ico_succ_top hnr]; simp only [Int.cast_add, Int.cast_mul, hDo, haF, hpar, ite_false]; dsimp [c3R, c1R]; push_cast; ring
  have hfold15 := hfold_eq 15 le_rfl
  generalize hacc : (List.range 15).foldl rF (0, 0, 0, 0, 0) = acc at hfold15
  rcases acc with ⟨A, B, C, De, Do⟩
  obtain ⟨hA, hB, hC, hDe, hDo⟩ := hfold15
  dsimp only
  -- Split `gRibbonDeriv m r 8` into head (`Ico r 15`) and tail (`Ico 15 m`)!
  have hsplit : gRibbonDeriv m r 8 =
      (∑ k ∈ Finset.Ico r 15, (-1 : ℝ) ^ k * aR k * ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ)) ^ 2) +
      (∑ k ∈ Finset.Ico 15 m, (-1 : ℝ) ^ k * aR k * ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ)) ^ 2) := by
    unfold gRibbonDeriv
    rw [← Finset.sum_Ico_consecutive _ (by omega : r ≤ 15) (by omega : 15 ≤ m)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => ?_) (Finset.sum_congr rfl fun k hk => ?_) <;>
    · rw [Finset.mem_Ico] at hk
      rw [choose_sq_div_pow_eq m k (by omega) (by omega)]
      dsimp [aR]; ring
  -- Bound the tail by `tNum / D`.
  set tNum : ℤ := (12 * (M0 : ℤ) ^ 3 * (fallFac 15 r : ℤ) * (8 : ℤ) ^ (15 - r)) / 256 + 1
  have htail_le :
      |∑ k ∈ Finset.Ico 15 m, (-1 : ℝ) ^ k * aR k * ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ)) ^ 2| ≤
        (tNum : ℝ) / (D : ℝ) := by
    have habs_sum :
        |∑ k ∈ Finset.Ico 15 m, (-1 : ℝ) ^ k * aR k * ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ)) ^ 2| ≤
        ∑ k ∈ Finset.Ico 15 m, aR k := by
      calc _ ≤ ∑ k ∈ Finset.Ico 15 m, |(-1 : ℝ) ^ k * aR k * ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ)) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico 15 m, aR k := Finset.sum_le_sum fun k hk => by
            rw [Finset.mem_Ico] at hk
            have ha0 : 0 ≤ aR k := by dsimp [aR]; positivity
            have hp0 : 0 ≤ ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ)) ^ 2 :=
              Finset.prod_nonneg fun j _ => sq_nonneg _
            have hp1 : ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ)) ^ 2 ≤ 1 := by
              refine prod_le_one_of_unit _ _ (fun j _ => sq_nonneg _) fun j hj => ?_
              rw [Finset.mem_Icc] at hj
              have h0 : 0 ≤ 1 - (j : ℝ) / (m : ℝ) := by
                rw [sub_nonneg, div_le_one hm_pos]
                exact_mod_cast (le_of_lt (lt_of_le_of_lt hj.2 hk.2))
              have h1 : 1 - (j : ℝ) / (m : ℝ) ≤ 1 :=
                sub_le_self 1 (div_nonneg (Nat.cast_nonneg j) (le_of_lt hm_pos))
              calc (1 - (j : ℝ) / (m : ℝ)) ^ 2
                  = (1 - (j : ℝ) / (m : ℝ)) * (1 - (j : ℝ) / (m : ℝ)) := sq _
                _ ≤ 1 * 1 := mul_le_mul h1 h1 h0 (by norm_num)
                _ = 1 := one_mul 1
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg ha0, abs_of_nonneg hp0]
            exact mul_le_of_le_one_right ha0 hp1
    have hgeom : ∑ k ∈ Finset.Ico 15 m, aR k ≤ (10 / 9 : ℝ) * aR 15 := by
      refine sum_Ico_geom_ten_nine aR 15 m (fun k _ => by dsimp [aR]; positivity) fun k hk => ?_
      dsimp [aR]
      have hfall_ratio : (fallFac (k + 1) r : ℝ) * ((k + 1 - r : ℕ) : ℝ) =
          (fallFac k r : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        match r with
        | 0 => simp [fallFac]
        | 1 => simp [fallFac]; ring
        | 2 =>
          simp only [fallFac, Nat.sub_zero]
          push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ k + 1),
            Nat.cast_sub (by omega : 2 ≤ k + 1)]
          ring
      have hfac : (Nat.factorial (k + 2) : ℝ) = ((k + 2 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
        exact_mod_cast Nat.factorial_succ (k + 1)
      have hpow8 : (8 : ℝ) ^ (k + 1 - r) = 8 * (8 : ℝ) ^ (k - r) := by
        rw [show k + 1 - r = (k - r) + 1 by omega, pow_succ]; ring
      have hne1 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := by positivity
      have hne2 : ((k + 1 - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k + 1 - r ≠ 0)
      have hineq : 80 * ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 - r : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ^ 2 := by
        have hnat : 80 * (k + 1) ≤ (k + 1 - r) * (k + 2) ^ 2 := by
          have h14 : 14 ≤ k + 1 - r := by omega
          have h6 : 6 * (k + 1) ≤ (k + 2) ^ 2 := by
            calc 6 * (k + 1) ≤ (k + 2) * (k + 2) := Nat.mul_le_mul (by omega) (by omega)
              _ = (k + 2) ^ 2 := (sq _).symm
          calc 80 * (k + 1) ≤ 84 * (k + 1) := Nat.mul_le_mul_right _ (by omega)
            _ = 14 * (6 * (k + 1)) := by ring
            _ ≤ (k + 1 - r) * (k + 2) ^ 2 := Nat.mul_le_mul h14 h6
        exact_mod_cast hnat
      rw [hfac, hpow8, mul_pow]
      have hlhs : 10 * ((fallFac (k + 1) r : ℝ) * (8 * (8 : ℝ) ^ (k - r)) /
          (((k + 2 : ℕ) : ℝ) ^ 2 * (Nat.factorial (k + 1) : ℝ) ^ 2)) =
          (80 * ((k + 1 : ℕ) : ℝ) / (((k + 1 - r : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ^ 2)) *
          ((fallFac k r : ℝ) * (8 : ℝ) ^ (k - r) / (Nat.factorial (k + 1) : ℝ) ^ 2) := by
        field_simp [hne1, hne2]
        linear_combination 80 * hfall_ratio
      rw [hlhs]
      have hfrac_le : 80 * ((k + 1 : ℕ) : ℝ) / (((k + 1 - r : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact hineq
      exact mul_le_of_le_one_left (by positivity) hfrac_le
    have h2_le : (10 / 9 : ℝ) * aR 15 ≤ (tNum : ℝ) / (D : ℝ) := by
      have h16 : (Nat.factorial 16 : ℝ) ^ 2 = 256 * (F : ℝ) := by
        exact_mod_cast hF16
      have ha15 : 2 * aR 15 =
          (12 * (M0 : ℝ) ^ 3 * (fallFac 15 r : ℝ) * (8 : ℝ) ^ (15 - r)) / 256 / (D : ℝ) := by
        dsimp [aR, D]; rw [h16]; field_simp [hF_pos.ne', hM_pos.ne']; push_cast; ring
      have hfloor : (12 * (M0 : ℝ) ^ 3 * (fallFac 15 r : ℝ) * (8 : ℝ) ^ (15 - r)) / 256 ≤ (tNum : ℝ) := by
        let N : ℤ := 12 * (M0 : ℤ) ^ 3 * (fallFac 15 r : ℤ) * (8 : ℤ) ^ (15 - r)
        have hN : N < (N / 256 + 1) * 256 := int_lt_ediv_add_one_mul N 256 (by omega)
        have hNR : (N : ℝ) < ((N / 256 + 1 : ℤ) : ℝ) * 256 := by exact_mod_cast hN
        have hcastN : (N : ℝ) = 12 * (M0 : ℝ) ^ 3 * (fallFac 15 r : ℝ) * (8 : ℝ) ^ (15 - r) := by
          dsimp [N]; push_cast; rfl
        rw [hcastN] at hNR
        exact le_of_lt ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr hNR)
      have h109 : (10 / 9 : ℝ) * aR 15 ≤ 2 * aR 15 := by
        have : 0 ≤ aR 15 := by dsimp [aR]; positivity
        exact mul_le_mul_of_nonneg_right (by norm_num) this
      calc (10 / 9 : ℝ) * aR 15 ≤ 2 * aR 15 := h109
        _ = _ := ha15
        _ ≤ (tNum : ℝ) / (D : ℝ) := div_le_div_of_nonneg_right hfloor (le_of_lt hD_pos)
    exact le_trans habs_sum (le_trans hgeom h2_le)
  -- Bound the head using `prod_sq_falling_quad_bounds`.
  set x : ℝ := 1 / (m : ℝ)
  set x0 : ℝ := 1 / (M0 : ℝ)
  have hhead_lo :
      (A : ℝ) / (6 * (F : ℝ)) + (B : ℝ) / (6 * (F : ℝ)) * x + (C : ℝ) / (6 * (F : ℝ)) * x ^ 2 -
        (De : ℝ) / (6 * (F : ℝ)) * x ^ 3 ≤
      ∑ k ∈ Finset.Ico r 15, (-1 : ℝ) ^ k * aR k * ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ)) ^ 2 := by
    have hterm_lo : ∀ k ∈ Finset.Ico r 15,
        (-1 : ℝ) ^ k * aR k * (1 - c1R k * x + c2R k * x ^ 2) -
          (if k % 2 = 0 then aR k * c3R k else 0) * x ^ 3 ≤
        (-1 : ℝ) ^ k * aR k * ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ)) ^ 2 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      obtain ⟨hpl, hph⟩ := prod_sq_falling_quad_bounds k m (by omega)
      have ha0 : 0 ≤ aR k := by dsimp [aR]; positivity
      by_cases hpar : k % 2 = 0
      · rw [(Nat.even_iff.mpr hpar).neg_one_pow, ite_eq_left hpar]
        have hm1 := mul_le_mul_of_nonneg_left hpl ha0
        change aR k * (1 - c1R k * x + c2R k * x ^ 2 - c3R k * x ^ 3) ≤ _ at hm1
        linarith
      · rw [(Nat.not_even_iff_odd.mp (by rwa [Nat.even_iff])).neg_one_pow, ite_eq_right hpar]
        have hm1 := mul_le_mul_of_nonneg_left hph ha0
        change aR k * ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ)) ^ 2 ≤
          aR k * (1 - c1R k * x + c2R k * x ^ 2) at hm1
        linarith
    calc _ = ∑ k ∈ Finset.Ico r 15,
          ((-1 : ℝ) ^ k * aR k * (1 - c1R k * x + c2R k * x ^ 2) -
            (if k % 2 = 0 then aR k * c3R k else 0) * x ^ 3) := by
          rw [hA, hB, hC, hDe]
          field_simp [hF_pos.ne']
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ _ := Finset.sum_le_sum hterm_lo
  have hhead_hi :
      ∑ k ∈ Finset.Ico r 15, (-1 : ℝ) ^ k * aR k * ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ)) ^ 2 ≤
      (A : ℝ) / (6 * (F : ℝ)) + (B : ℝ) / (6 * (F : ℝ)) * x + (C : ℝ) / (6 * (F : ℝ)) * x ^ 2 +
        (Do : ℝ) / (6 * (F : ℝ)) * x ^ 3 := by
    have hterm_hi : ∀ k ∈ Finset.Ico r 15,
        (-1 : ℝ) ^ k * aR k * ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ)) ^ 2 ≤
        (-1 : ℝ) ^ k * aR k * (1 - c1R k * x + c2R k * x ^ 2) +
          (if k % 2 = 0 then 0 else aR k * c3R k) * x ^ 3 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      obtain ⟨hpl, hph⟩ := prod_sq_falling_quad_bounds k m (by omega)
      have ha0 : 0 ≤ aR k := by dsimp [aR]; positivity
      by_cases hpar : k % 2 = 0
      · rw [(Nat.even_iff.mpr hpar).neg_one_pow, ite_eq_left hpar]
        have hm1 := mul_le_mul_of_nonneg_left hph ha0
        change aR k * ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) / (m : ℝ)) ^ 2 ≤
          aR k * (1 - c1R k * x + c2R k * x ^ 2) at hm1
        linarith
      · rw [(Nat.not_even_iff_odd.mp (by rwa [Nat.even_iff])).neg_one_pow, ite_eq_right hpar]
        have hm1 := mul_le_mul_of_nonneg_left hpl ha0
        change aR k * (1 - c1R k * x + c2R k * x ^ 2 - c3R k * x ^ 3) ≤ _ at hm1
        linarith
    calc _ ≤ ∑ k ∈ Finset.Ico r 15,
          ((-1 : ℝ) ^ k * aR k * (1 - c1R k * x + c2R k * x ^ 2) +
            (if k % 2 = 0 then 0 else aR k * c3R k) * x ^ 3) := Finset.sum_le_sum hterm_hi
      _ = _ := by
          rw [hA, hB, hC, hDo]
          field_simp [hF_pos.ne']
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
  have hDe0 : 0 ≤ (De : ℝ) := by
    rw [hDe]; refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
    split_ifs
    · dsimp [aR, c3R, c1R]; positivity
    · exact le_rfl
  have hDo0 : 0 ≤ (Do : ℝ) := by
    rw [hDo]; refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
    split_ifs
    · exact le_rfl
    · dsimp [aR, c3R, c1R]; positivity
  have hx2 : x ^ 2 ≤ x0 ^ 2 := pow_le_pow_left₀ hx0 hx_le 2
  have hx3 : x ^ 3 ≤ x0 ^ 3 := pow_le_pow_left₀ hx0 hx_le 3
  have hB_lo : min 0 ((B : ℝ) * x0) ≤ (B : ℝ) * x := by
    rcases le_or_gt (B : ℝ) 0 with hB | hB
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hx_le hB)
    · exact le_trans (min_le_left _ _) (mul_nonneg (le_of_lt hB) hx0)
  have hB_hi : (B : ℝ) * x ≤ max 0 ((B : ℝ) * x0) := by
    rcases le_or_gt (B : ℝ) 0 with hB | hB
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hB hx0) (le_max_left _ _)
    · exact le_trans (mul_le_mul_of_nonneg_left hx_le (le_of_lt hB)) (le_max_right _ _)
  have hC_lo : min 0 ((C : ℝ) * x0 ^ 2) ≤ (C : ℝ) * x ^ 2 := by
    rcases le_or_gt (C : ℝ) 0 with hC | hC
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hx2 hC)
    · exact le_trans (min_le_left _ _) (mul_nonneg (le_of_lt hC) (sq_nonneg x))
  have hC_hi : (C : ℝ) * x ^ 2 ≤ max 0 ((C : ℝ) * x0 ^ 2) := by
    rcases le_or_gt (C : ℝ) 0 with hC | hC
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hC (sq_nonneg x)) (le_max_left _ _)
    · exact le_trans (mul_le_mul_of_nonneg_left hx2 (le_of_lt hC)) (le_max_right _ _)
  have ht_bounds := abs_le.mp htail_le
  rw [hsplit]
  constructor
  · have hlo_eq : ((A * (M0 : ℤ) ^ 3 + min 0 (B * (M0 : ℤ) ^ 2) + min 0 (C * (M0 : ℤ)) - De - tNum : ℤ) : ℝ) / (D : ℝ) =
        (A : ℝ) / (6 * (F : ℝ)) + min 0 ((B : ℝ) * x0) / (6 * (F : ℝ)) +
        min 0 ((C : ℝ) * x0 ^ 2) / (6 * (F : ℝ)) - (De : ℝ) / (6 * (F : ℝ)) * x0 ^ 3 - (tNum : ℝ) / (D : ℝ) := by
      dsimp [D, x0]
      push_cast [Int.cast_min]
      have hM2 : (0 : ℝ) < (M0 : ℝ) ^ 2 := by positivity
      have hM3 : (0 : ℝ) < (M0 : ℝ) ^ 3 := by positivity
      have hminB : min 0 ((B : ℝ) * (M0 : ℝ) ^ 2) = min 0 ((B : ℝ) * (1 / (M0 : ℝ))) * (M0 : ℝ) ^ 3 := by
        rw [min_mul_of_nonneg _ _ (le_of_lt hM3)]; congr 1; ring; field_simp [hM_pos.ne']
      have hminC : min 0 ((C : ℝ) * (M0 : ℝ)) = min 0 ((C : ℝ) * (1 / (M0 : ℝ)) ^ 2) * (M0 : ℝ) ^ 3 := by
        rw [min_mul_of_nonneg _ _ (le_of_lt hM3)]; congr 1; ring; field_simp [hM_pos.ne']
      rw [hminB, hminC]; field_simp [hF_pos.ne', hM_pos.ne']
    rw [show (List.foldl rF (0, 0, 0, 0, 0) (List.range 15)) = (A, B, C, De, Do) from hacc]
    rw [show (↑_D : ℝ) = (D : ℝ) from rfl]
    dsimp only
    rw [hlo_eq]
    have hDe_term : (De : ℝ) / (6 * (F : ℝ)) * x ^ 3 ≤ (De : ℝ) / (6 * (F : ℝ)) * x0 ^ 3 :=
      mul_le_mul_of_nonneg_left hx3 (by positivity)
    have hB_term : min 0 ((B : ℝ) * x0) / (6 * (F : ℝ)) ≤ (B : ℝ) / (6 * (F : ℝ)) * x := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hB_lo (by positivity)
    have hC_term : min 0 ((C : ℝ) * x0 ^ 2) / (6 * (F : ℝ)) ≤ (C : ℝ) / (6 * (F : ℝ)) * x ^ 2 := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hC_lo (by positivity)
    linarith
  · have hhi_eq : ((A * (M0 : ℤ) ^ 3 + max 0 (B * (M0 : ℤ) ^ 2) + max 0 (C * (M0 : ℤ)) + Do + tNum : ℤ) : ℝ) / (D : ℝ) =
        (A : ℝ) / (6 * (F : ℝ)) + max 0 ((B : ℝ) * x0) / (6 * (F : ℝ)) +
        max 0 ((C : ℝ) * x0 ^ 2) / (6 * (F : ℝ)) + (Do : ℝ) / (6 * (F : ℝ)) * x0 ^ 3 + (tNum : ℝ) / (D : ℝ) := by
      dsimp [D, x0]
      push_cast [Int.cast_max]
      have hM3 : (0 : ℝ) < (M0 : ℝ) ^ 3 := by positivity
      have hmaxB : max 0 ((B : ℝ) * (M0 : ℝ) ^ 2) = max 0 ((B : ℝ) * (1 / (M0 : ℝ))) * (M0 : ℝ) ^ 3 := by
        rw [max_mul_of_nonneg _ _ (le_of_lt hM3)]; congr 1; ring; field_simp [hM_pos.ne']
      have hmaxC : max 0 ((C : ℝ) * (M0 : ℝ)) = max 0 ((C : ℝ) * (1 / (M0 : ℝ)) ^ 2) * (M0 : ℝ) ^ 3 := by
        rw [max_mul_of_nonneg _ _ (le_of_lt hM3)]; congr 1; ring; field_simp [hM_pos.ne']
      rw [hmaxB, hmaxC]; field_simp [hF_pos.ne', hM_pos.ne']
    rw [show (List.foldl rF (0, 0, 0, 0, 0) (List.range 15)) = (A, B, C, De, Do) from hacc]
    rw [show (↑_D : ℝ) = (D : ℝ) from rfl]
    dsimp only
    rw [hhi_eq]
    have hDo_term : (Do : ℝ) / (6 * (F : ℝ)) * x ^ 3 ≤ (Do : ℝ) / (6 * (F : ℝ)) * x0 ^ 3 :=
      mul_le_mul_of_nonneg_left hx3 (by positivity)
    have hB_term : (B : ℝ) / (6 * (F : ℝ)) * x ≤ max 0 ((B : ℝ) * x0) / (6 * (F : ℝ)) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hB_hi (by positivity)
    have hC_term : (C : ℝ) / (6 * (F : ℝ)) * x ^ 2 ≤ max 0 ((C : ℝ) * x0 ^ 2) / (6 * (F : ℝ)) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hC_hi (by positivity)
    linarith
/-- Uniform soundness theorem for `quadCertBounds`: for EVERY `m ≥ M0` (with `M0 ≥ 16`),
`gRibbonDeriv m 0 8 ≥ lo0 / D`, `|gRibbonDeriv m 1 8| ≤ u1 / D`, and `gRibbonDeriv m 2 8 ≥ lo2 / D`. -/
theorem gRibbonDeriv_quad_bounds (M0 m : ℕ) (hM0 : 16 ≤ M0) (hm : M0 ≤ m) :
    let (lo0, u1, lo2, D) := quadCertBounds M0
    (lo0 : ℝ) / (D : ℝ) ≤ gRibbonDeriv m 0 8 ∧
    |gRibbonDeriv m 1 8| ≤ (u1 : ℝ) / (D : ℝ) ∧
    (lo2 : ℝ) / (D : ℝ) ≤ gRibbonDeriv m 2 8 := by
  let F : ℤ := (Nat.factorial 15 : ℤ) ^ 2
  have hF_pos : 0 < F := by positivity
  have hF_dvd : ∀ k : ℕ, k < 15 → ((Nat.factorial (k + 1) : ℤ) ^ 2) ∣ F := by
    intro k hk
    have : Nat.factorial (k + 1) ∣ Nat.factorial 15 := Nat.factorial_dvd_factorial (by omega)
    exact pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr this) 2
  have hF16 : (Nat.factorial 16 : ℤ) ^ 2 = 256 * F := by
    have : Nat.factorial 16 = 16 * Nat.factorial 15 := Nat.factorial_succ 15
    dsimp [F]; exact_mod_cast (by rw [this]; ring : (Nat.factorial 16) ^ 2 = 256 * (Nat.factorial 15) ^ 2)
  have hD_pos : (0 : ℝ) < ((6 * F * (M0 : ℤ) ^ 3 : ℤ) : ℝ) := by
    have : 0 < 6 * F * (M0 : ℤ) ^ 3 := by positivity
    exact_mod_cast this
  have h0 := gRibbonDeriv_r_bound F hF_pos hF_dvd hF16 M0 m 0 hM0 hm (by omega)
  have h1 := gRibbonDeriv_r_bound F hF_pos hF_dvd hF16 M0 m 1 hM0 hm (by omega)
  have h2 := gRibbonDeriv_r_bound F hF_pos hF_dvd hF16 M0 m 2 hM0 hm (by omega)
  dsimp only [quadCertBounds]
  refine ⟨h0.1, ?_, h2.1⟩
  rw [abs_le]
  constructor
  · have hstep : -(max (-(quadRBounds F M0 1).1) (quadRBounds F M0 1).2) ≤ (quadRBounds F M0 1).1 := by
      have := le_max_left (-(quadRBounds F M0 1).1) (quadRBounds F M0 1).2; omega
    exact le_trans (by
      rw [← neg_div, ← Int.cast_neg]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hstep) (le_of_lt hD_pos)) h1.1
  · exact le_trans h1.2 (div_le_div_of_nonneg_right
      (by exact_mod_cast le_max_right (-(quadRBounds F M0 1).1) (quadRBounds F M0 1).2) (le_of_lt hD_pos))

/-- Kernel-decided `K = 14, u = 8` certificate for `b = 1, m ≥ 65` (with margin for general `b`). -/
private lemma cert_b1_65_ok :
    let (lo0, u1, lo2, D) := quadCertBounds 65
    (114 : ℤ) * D ≤ 1000 * lo0 ∧
    10000 * u1 ≤ (322 : ℤ) * D ∧
    (93 : ℤ) * D ≤ 10000 * lo2 := by
  decide

/-- Kernel-decided `K = 14, u = 8` certificate for `b = 2, m ≥ 110`. -/
private lemma cert_b2_110_ok :
    let (lo0, u1, lo2, D) := quadCertBounds 110
    let lo0_b2 := lo0 - 2 * (D / 110 + 1)
    0 < lo0_b2 ∧ 0 < lo2 ∧ u1 * u1 < lo0_b2 * lo2 := by
  decide

set_option maxRecDepth 4000 in
/-- Kernel-decided finite check for `b = 1, 11 ≤ m ≤ 64` (54 tiny Turán evaluations at `-1/d`). -/
private lemma finite_b1_ok :
    b1Witnesses.all (fun p => turanCheckNat p.1 p.2 0) = true := by
  decide

/-- Kernel-decided finite check for `b = 2, 9 ≤ m ≤ 109`. -/
def b2Witnesses109 : List (ℕ × ℕ) :=
  List.zip (List.range' 9 101)
    [3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14,
     6, 7, 7, 8, 8, 9, 10, 10, 11, 12, 13, 13, 14, 15, 16, 17,
     10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 16, 16, 17, 18, 18, 19, 20, 21, 21, 22,
     15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 24, 24, 25, 26, 26, 27, 28,
     20, 29, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 29, 29, 30,
     30, 31, 31, 32, 33, 33, 34, 35, 35, 27]

set_option maxRecDepth 4000 in
private lemma finite_b2_ok :
    b2Witnesses109.all (fun p => turanCheckNat p.1 p.2 (2 * p.1 - 1)) = true := by
  decide

private lemma quadCertBounds_D_pos (M0 : ℕ) (hM0 : 1 ≤ M0) :
    0 < (quadCertBounds M0).2.2.2 := by
  show 0 < 6 * (Nat.factorial 15 : ℤ) ^ 2 * (M0 : ℤ) ^ 3
  positivity

lemma gRibbonDeriv_65_bounds (m : ℕ) (hm : 65 ≤ m) :
    (114 / 1000 : ℝ) ≤ gRibbonDeriv m 0 8 ∧
    |gRibbonDeriv m 1 8| ≤ (322 / 10000 : ℝ) ∧
    (93 / 10000 : ℝ) ≤ gRibbonDeriv m 2 8 := by
  have hb := gRibbonDeriv_quad_bounds 65 m (by omega) hm
  have hc := cert_b1_65_ok
  have hDp := quadCertBounds_D_pos 65 (by omega)
  generalize quadCertBounds 65 = q at hb hc hDp
  rcases q with ⟨lo0, u1, lo2, D⟩
  dsimp only at hb hc hDp
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDp
  have h0 : (114 : ℝ) * D ≤ 1000 * lo0 := by exact_mod_cast hc.1
  have h1 : 10000 * (u1 : ℝ) ≤ 322 * D := by exact_mod_cast hc.2.1
  have h2 : (93 : ℝ) * D ≤ 10000 * lo2 := by exact_mod_cast hc.2.2
  refine ⟨le_trans ?_ hb.1, le_trans hb.2.1 ?_, le_trans ?_ hb.2.2⟩
  · rw [le_div_iff₀ hD_pos]; linarith
  · rw [div_le_iff₀ hD_pos]; linarith
  · rw [le_div_iff₀ hD_pos]; linarith

/-- **Theorem 3 (Infinite 2-row ribbon counterexample family, `b = 1`)**:
for EVERY integer `m ≥ 11`, the descent polynomial `W_{(2m-1, m)/(m-1)}(t)` is NOT real-rooted. -/
theorem not_realRooted_ribbon (m : ℕ) (hm : 11 ≤ m) :
    ¬ RealRooted (descentPoly (skew2Row (m - 1) 1 (m - 1))) := by
  by_cases hlt : m ≤ 64
  · have hmem : ∃ d, (m, d) ∈ b1Witnesses ∧ 1 ≤ d := by
      have hall : ∀ p ∈ b1Witnesses, 1 ≤ p.2 := by decide
      have hfst : b1Witnesses.map Prod.fst = List.range' 11 54 := by decide
      have : m ∈ b1Witnesses.map Prod.fst := by
        rw [hfst, List.mem_range']; exact ⟨m - 11, by omega, by omega⟩
      rw [List.mem_map] at this
      obtain ⟨⟨m', d⟩, hmd, rfl⟩ := this
      exact ⟨d, hmd, hall (m', d) hmd⟩
    obtain ⟨d, hmd, hd⟩ := hmem
    have hchk : turanCheckNat m d 0 = true :=
      List.all_eq_true.mp finite_b1_ok (m, d) hmd
    have hPeq : P_ribbon m =
        ∑ k ∈ Finset.range m,
          C (if k = 0 then (Nat.choose m (k + 1) : ℤ) ^ 2 - ((0 : ℕ) : ℤ)
             else (Nat.choose m (k + 1) : ℤ) ^ 2) * X ^ k := by
      unfold P_ribbon; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    refine not_realRooted_of_X_mul_turan_neg (descentPoly_ribbon m (by omega)) (-(1 : ℝ) / (d : ℝ)) ?_
    rw [hPeq]
    exact turanCheckNat_sound m d 0 (by omega) hd (Nat.zero_le _) hchk
  · push Not at hlt
    obtain ⟨h0, h1, h2⟩ := gRibbonDeriv_65_bounds m (by omega)
    refine not_realRooted_of_X_mul_turan_neg (descentPoly_ribbon m (by omega)) (-8 / (m : ℝ) ^ 2) ?_
    rw [turan_P_ribbon_eq_g m (by omega) 8]
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 8 := by positivity
    have hsq1 : (gRibbonDeriv m 1 8) ^ 2 ≤ (322 / 10000 : ℝ) ^ 2 := by
      have := abs_le.mp h1; nlinarith
    have hprod : (114 / 1000 : ℝ) * (93 / 10000 : ℝ) ≤ gRibbonDeriv m 0 8 * gRibbonDeriv m 2 8 :=
      mul_le_mul h0 h2 (by norm_num) (by linarith)
    nlinarith

/-- **Theorem 4 (Infinite `b = 2` counterexample family)**:
for EVERY integer `m ≥ 9`, the descent polynomial `W_{(2m-2, m)/(m-2)}(t)` is NOT real-rooted. -/
theorem not_realRooted_b2 (m : ℕ) (hm : 9 ≤ m) :
    ¬ RealRooted (descentPoly (skew2Row (m - 2) 2 (m - 2))) := by
  by_cases hlt : m ≤ 109
  · have hmem : ∃ d, (m, d) ∈ b2Witnesses109 ∧ 1 ≤ d := by
      have hall : ∀ p ∈ b2Witnesses109, 1 ≤ p.2 := by decide
      have hfst : b2Witnesses109.map Prod.fst = List.range' 9 101 := by decide
      have : m ∈ b2Witnesses109.map Prod.fst := by
        rw [hfst, List.mem_range']; exact ⟨m - 9, by omega, by omega⟩
      rw [List.mem_map] at this
      obtain ⟨⟨m', d⟩, hmd, rfl⟩ := this
      exact ⟨d, hmd, hall (m', d) hmd⟩
    obtain ⟨d, hmd, hd⟩ := hmem
    have hchk : turanCheckNat m d (2 * m - 1) = true :=
      List.all_eq_true.mp finite_b2_ok (m, d) hmd
    have hPeq : P_b2 m =
        ∑ k ∈ Finset.range m,
          C (if k = 0 then (Nat.choose m (k + 1) : ℤ) ^ 2 - ((2 * m - 1 : ℕ) : ℤ)
             else (Nat.choose m (k + 1) : ℤ) ^ 2) * X ^ k := by
      unfold P_b2
      rw [show Finset.range m = insert 0 (Finset.Ico 1 m) by ext k; simp; omega,
        Finset.sum_insert (by simp)]
      congr 1
      · simp only [zero_add, ite_true, Nat.choose_one_right, pow_zero, mul_one]
        have h1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
        have h2 : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
        congr 1; rw [h1, h2]; ring
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        simp [show k ≠ 0 by omega]
    refine not_realRooted_of_X_mul_turan_neg (descentPoly_b2 m (by omega)) (-(1 : ℝ) / (d : ℝ)) ?_
    rw [hPeq]
    exact turanCheckNat_sound m d (2 * m - 1) (by omega) hd (by
      have : 2 * m - 1 ≤ m * m := by
        have h2 : 2 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
        omega
      rw [sq]; exact this) hchk
  · push_neg at hlt
    have hm110 : 110 ≤ m := by omega
    have hb := gRibbonDeriv_quad_bounds 110 m (by omega) hm110
    have hc := cert_b2_110_ok
    have hDp := quadCertBounds_D_pos 110 (by omega)
    generalize quadCertBounds 110 = q at hb hc hDp
    rcases q with ⟨lo0, u1, lo2, D⟩
    dsimp only at hb hc hDp
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDp
    have hP_rel : P_b2 m = P_ribbon m - C (2 * (m : ℤ) - 1) := by
      unfold P_b2 P_ribbon
      rw [show Finset.range m = insert 0 (Finset.Ico 1 m) by ext k; simp; omega,
        Finset.sum_insert (by simp)]
      simp only [zero_add, Nat.choose_one_right, pow_zero, mul_one]
      have heq : ((m - 1 : ℕ) : ℤ) ^ 2 = (m : ℤ) ^ 2 - (2 * (m : ℤ) - 1) := by
        have h1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
        rw [h1]; ring
      rw [heq, map_sub]; ring
    refine not_realRooted_of_X_mul_turan_neg (descentPoly_b2 m (by omega)) (-8 / (m : ℝ) ^ 2) ?_
    rw [hP_rel]
    have hsub_eval : ((P_ribbon m - C (2 * (m : ℤ) - 1)).map (Int.castRingHom ℝ)).eval (-8 / (m : ℝ) ^ 2) =
        (m : ℝ) ^ 2 * (gRibbonDeriv m 0 8 - (2 * (m : ℝ) - 1) / (m : ℝ) ^ 2) := by
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      rw [Polynomial.map_sub, eval_sub, Polynomial.map_C, eval_C,
        P_ribbon_eval_neg m (by omega) 8]
      simp only [Int.coe_castRingHom, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, Int.cast_one]
      field_simp [hm_ne]
    have hderiv_eq : ((P_ribbon m - C (2 * (m : ℤ) - 1)).map (Int.castRingHom ℝ)).derivative =
        ((P_ribbon m).map (Int.castRingHom ℝ)).derivative := by
      simp [Polynomial.map_sub]
    unfold turan
    rw [hsub_eval, hderiv_eq]
    have hlo0_b2 : ((lo0 - 2 * (D / 110 + 1) : ℤ) : ℝ) / (D : ℝ) ≤
        gRibbonDeriv m 0 8 - (2 * (m : ℝ) - 1) / (m : ℝ) ^ 2 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h2m : (2 * (m : ℝ) - 1) / (m : ℝ) ^ 2 ≤ 2 / 110 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (110 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm110
        nlinarith
      have hD_floor : (2 / 110 : ℝ) ≤ ((2 * (D / 110 + 1) : ℤ) : ℝ) / (D : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hD_pos]
        have := int_lt_ediv_add_one_mul D 110 (by omega)
        have hR : (D : ℝ) < (((D / 110 + 1) * 110 : ℤ) : ℝ) := by exact_mod_cast this
        push_cast at hR ⊢; linarith
      rw [Int.cast_sub, sub_div]
      linarith [hb.1, h2m, hD_floor]
    have hc1 : (0 : ℝ) < ((lo0 - 2 * (D / 110 + 1) : ℤ) : ℝ) := by exact_mod_cast hc.1
    have hc2 : (0 : ℝ) < (lo2 : ℝ) := by exact_mod_cast hc.2.1
    have hc3 : (u1 : ℝ) ^ 2 < ((lo0 - 2 * (D / 110 + 1) : ℤ) : ℝ) * (lo2 : ℝ) := by
      exact_mod_cast (by simpa [sq] using hc.2.2 : u1 ^ 2 < _)
    have h1 := hb.2.1
    have h2 := hb.2.2
    rw [P_ribbon_deriv_eval_neg m (by omega) 8, P_ribbon_deriv2_eval_neg m (by omega) 8]
    have hsq1 : (gRibbonDeriv m 1 8) ^ 2 ≤ ((u1 : ℝ) / (D : ℝ)) ^ 2 := by
      have := abs_le.mp h1; nlinarith
    have hprod : ((lo0 - 2 * (D / 110 + 1) : ℤ) : ℝ) / (D : ℝ) * ((lo2 : ℝ) / (D : ℝ)) ≤
        (gRibbonDeriv m 0 8 - (2 * (m : ℝ) - 1) / (m : ℝ) ^ 2) * gRibbonDeriv m 2 8 :=
      mul_le_mul hlo0_b2 h2 (by positivity) (le_trans (by positivity) hlo0_b2)
    have hgap : ((u1 : ℝ) / (D : ℝ)) ^ 2 <
        ((lo0 - 2 * (D / 110 + 1) : ℤ) : ℝ) / (D : ℝ) * ((lo2 : ℝ) / (D : ℝ)) := by
      rw [div_pow, div_mul_div_comm, ← sq]
      exact div_lt_div_of_pos_right hc3 (by positivity)
    have hm8 : (0 : ℝ) < (m : ℝ) ^ 8 := by positivity
    nlinarith

private lemma turan_pert_neg (g0 g1 g2 δ0 δ1 δ2 : ℝ)
    (h0 : (114 / 1000 : ℝ) ≤ g0) (h1 : |g1| ≤ (322 / 10000 : ℝ)) (h2 : (93 / 10000 : ℝ) ≤ g2)
    (hd0 : |δ0| ≤ 1 / 10 ^ 6) (hd1 : |δ1| ≤ 1 / 10 ^ 6) (hd2 : |δ2| ≤ 1 / 10 ^ 6) :
    (-g1 - δ1) ^ 2 - (g0 - δ0) * (g2 - δ2) < 0 := by
  have hL0 : (114 / 1000 - 1 / 10 ^ 6 : ℝ) ≤ g0 - δ0 := by linarith [(abs_le.mp hd0).2]
  have hL2 : (93 / 10000 - 1 / 10 ^ 6 : ℝ) ≤ g2 - δ2 := by linarith [(abs_le.mp hd2).2]
  have hU1 : |-g1 - δ1| ≤ (322 / 10000 + 1 / 10 ^ 6 : ℝ) := by
    have h1' := abs_le.mp h1; have hd1' := abs_le.mp hd1
    rw [abs_le]; constructor <;> linarith
  have hsq1 : (-g1 - δ1) ^ 2 ≤ (322 / 10000 + 1 / 10 ^ 6 : ℝ) ^ 2 := by
    have := abs_le.mp hU1; nlinarith
  have hprod : (114 / 1000 - 1 / 10 ^ 6 : ℝ) * (93 / 10000 - 1 / 10 ^ 6 : ℝ) ≤
      (g0 - δ0) * (g2 - δ2) :=
    mul_le_mul hL0 hL2 (by norm_num) (by linarith)
  have hgap : (322 / 10000 + 1 / 10 ^ 6 : ℝ) ^ 2 <
      (114 / 1000 - 1 / 10 ^ 6) * (93 / 10000 - 1 / 10 ^ 6) := by norm_num
  linarith

/-- **Corollary (Every fixed overlap width `b ≥ 1`)**: for every fixed `b ≥ 1`, there exists
an explicit `M : ℕ` such that `W_{(2m-b, m)/(m-b)}(t)` is NOT real-rooted for all `m ≥ M`. -/
theorem not_realRooted_fixed_b (b : ℕ) (hb : 1 ≤ b) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ¬ RealRooted (descentPoly (skew2Row (m - b) b (m - b))) := by
  refine ⟨max 65 (10 ^ 6 * b ^ 3 * 32 ^ b), fun m hm => ?_⟩
  have hm65 : 65 ≤ m := le_trans (le_max_left _ _) hm
  have hm_big : 10 ^ 6 * b ^ 3 * 32 ^ b ≤ m := le_trans (le_max_right _ _) hm
  have hbm : b ≤ m := by
    have : b ≤ 10 ^ 6 * b ^ 3 * 32 ^ b := by
      calc b = 1 * b * 1 := by ring
        _ ≤ 10 ^ 6 * (b * b * b) * 32 ^ b := by
            have h1 : 1 ≤ 10 ^ 6 := by norm_num
            have h2 : b ≤ b * b * b := by nlinarith
            have h3 : 1 ≤ 32 ^ b := Nat.one_le_pow b 32 (by omega)
            gcongr
        _ = 10 ^ 6 * b ^ 3 * 32 ^ b := by ring
    omega
  let subP : Polynomial ℤ :=
    ∑ k ∈ Finset.range (b - 1),
      C ((Nat.choose (b - 1) (k + 1) * Nat.choose (2 * m - b + 1) (k + 1) : ℕ) : ℤ) * X ^ k
  have hfac : descentPoly (skew2Row (m - b) b (m - b)) = X * (P_ribbon m - subP) := by
    rw [descentPoly_skew2Row_eq (m - b) b (m - b) hb]
    have hm1 : b + (m - b) = m := by omega
    have hm2 : (m - b) + b = m := by omega
    have hm3 : m + (m - b) + 1 = 2 * m - b + 1 := by omega
    rw [hm1, hm2, hm3, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, mul_one, sub_self, map_zero, zero_mul, add_zero]
    have hsplit :
        ∑ k ∈ Finset.range m,
          C (((Nat.choose m (k + 1) * Nat.choose m (k + 1) : ℕ) : ℤ) -
             ((Nat.choose (b - 1) (k + 1) * Nat.choose (2 * m - b + 1) (k + 1) : ℕ) : ℤ)) *
          X ^ (k + 1) =
        X * (P_ribbon m - subP) := by
      rw [mul_sub]; unfold P_ribbon subP
      rw [Finset.mul_sum, Finset.mul_sum]
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, Nat.cast_mul, map_mul, pow_succ']
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by
          simp only [pow_zero, map_one, mul_one]; ring
      · have hle : b - 1 ≤ m := by omega
        rw [← Finset.sum_subset (Finset.range_mono hle)]
        · refine Finset.sum_congr rfl fun k _ => by ring
        · intro k _ hk
          rw [Finset.mem_range] at hk
          have hc : Nat.choose (b - 1) (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hc]
    exact hsplit
  refine not_realRooted_of_X_mul_turan_neg hfac (-8 / (m : ℝ) ^ 2) ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hchoose_le : ∀ n k : ℕ, (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k := by
    intro n k
    have : Nat.choose n k ≤ n ^ k := by
      calc Nat.choose n k ≤ Nat.descFactorial n k := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
        _ ≤ n ^ k := Nat.descFactorial_le_pow n k
    exact_mod_cast this
  have hsub_bound : ∀ r : ℕ, r ≤ 2 →
      |(∑ k ∈ Finset.range (b - 1),
          (Nat.choose (b - 1) (k + 1) : ℝ) * (Nat.choose (2 * m - b + 1) (k + 1) : ℝ) *
          (fallFac k r : ℝ) * ((-8 / (m : ℝ) ^ 2) ^ (k - r))) / ((m : ℝ) ^ (2 * r + 2))| ≤
        (1 : ℝ) / 10 ^ 6 := by
    intro r hr
    have hterm : ∀ k ∈ Finset.range (b - 1),
        |(Nat.choose (b - 1) (k + 1) : ℝ) * (Nat.choose (2 * m - b + 1) (k + 1) : ℝ) *
          (fallFac k r : ℝ) * ((-8 / (m : ℝ) ^ 2) ^ (k - r))| / ((m : ℝ) ^ (2 * r + 2)) ≤
          ((b : ℝ) ^ 2 * (32 : ℝ) ^ b) / (m : ℝ) := by
      intro k hk
      rw [Finset.mem_range] at hk
      by_cases hkr : k < r
      · have hf0 : fallFac k r = 0 := by
          match r with
          | 0 => omega
          | 1 =>
            have hk0 : k = 0 := by omega
            rw [hk0]; rfl
          | 2 =>
            rcases (show k = 0 ∨ k = 1 by omega) with hk0 | hk1
            · rw [hk0]; rfl
            · rw [hk1]; rfl
        simp [hf0]; positivity
      · push Not at hkr
        have hc1 : (Nat.choose (b - 1) (k + 1) : ℝ) ≤ (2 : ℝ) ^ b := by
          have : Nat.choose (b - 1) (k + 1) ≤ 2 ^ (b - 1) := by
            have := Nat.sum_range_choose (b - 1)
            by_cases hle : k + 1 ≤ b - 1
            · exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finset.mem_range.mpr (by omega))) (le_of_eq this)
            · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
          exact_mod_cast le_trans this (Nat.pow_le_pow_right (by omega) (by omega))
        have hc2 : (Nat.choose (2 * m - b + 1) (k + 1) : ℝ) ≤ (2 * (m : ℝ)) ^ (k + 1) := by
          have h1 := hchoose_le (2 * m - b + 1) (k + 1)
          have h2 : ((2 * m - b + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
            have : 2 * m - b + 1 ≤ 2 * m := by omega
            exact_mod_cast this
          exact le_trans h1 (pow_le_pow_left₀ (by positivity) h2 _)
        have hfall : (fallFac k r : ℝ) ≤ (b : ℝ) ^ 2 := by
          have hkb : k ≤ b := by omega
          have hff : fallFac k r ≤ b * b := by
            match r with
            | 0 => simpa [fallFac] using Nat.mul_le_mul hb hb
            | 1 =>
              simpa [fallFac] using le_trans hkb (Nat.le_mul_self b)
            | 2 =>
              simpa [fallFac] using Nat.mul_le_mul (le_trans (Nat.sub_le k 1) hkb) hkb
          exact_mod_cast (by simpa [sq] using hff : fallFac k r ≤ b ^ 2)
        have hpow8 : |(-8 / (m : ℝ) ^ 2) ^ (k - r)| = (8 : ℝ) ^ (k - r) / ((m : ℝ) ^ (2 * (k - r))) := by
          rw [abs_pow, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8),
            abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) ^ 2), div_pow, ← pow_mul]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity), hpow8]
        have hm_pow : (m : ℝ) ^ (2 * (k - r)) * (m : ℝ) ^ (2 * r + 2) = (m : ℝ) ^ (k + 1) * (m : ℝ) ^ (k + 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hlhs_eq :
            (Nat.choose (b - 1) (k + 1) : ℝ) * (Nat.choose (2 * m - b + 1) (k + 1) : ℝ) *
              (fallFac k r : ℝ) * (8 ^ (k - r) / (m : ℝ) ^ (2 * (k - r))) / (m : ℝ) ^ (2 * r + 2) =
            (Nat.choose (b - 1) (k + 1) : ℝ) * (fallFac k r : ℝ) *
              ((Nat.choose (2 * m - b + 1) (k + 1) : ℝ) / (m : ℝ) ^ (k + 1)) *
              (8 ^ (k - r) / (m : ℝ) ^ (k + 1)) := by
          have hne1 : (m : ℝ) ^ (2 * (k - r)) ≠ 0 := pow_ne_zero _ hm_pos.ne'
          have hne2 : (m : ℝ) ^ (2 * r + 2) ≠ 0 := pow_ne_zero _ hm_pos.ne'
          have hne3 : (m : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hm_pos.ne'
          rw [mul_div_assoc, div_div, hm_pow]
          field_simp [hne3]
        rw [hlhs_eq]
        have hq1 : (Nat.choose (2 * m - b + 1) (k + 1) : ℝ) / (m : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) := by
          rw [div_le_iff₀ (by positivity)]
          calc _ ≤ (2 * (m : ℝ)) ^ (k + 1) := hc2
            _ = (2 : ℝ) ^ (k + 1) * (m : ℝ) ^ (k + 1) := mul_pow _ _ _
        have hq2 : (8 : ℝ) ^ (k - r) / (m : ℝ) ^ (k + 1) ≤ (8 : ℝ) ^ b / (m : ℝ) := by
          have h8 : (8 : ℝ) ^ (k - r) ≤ (8 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) (by omega)
          have hmp : (m : ℝ) ≤ (m : ℝ) ^ (k + 1) := le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by omega)
          exact div_le_div₀ (by positivity) h8 hm_pos hmp
        have h2pow : (2 : ℝ) ^ b * (2 : ℝ) ^ (k + 1) * (8 : ℝ) ^ b ≤ (32 : ℝ) ^ b := by
          have h2k : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) (by omega)
          calc (2 : ℝ) ^ b * (2 : ℝ) ^ (k + 1) * (8 : ℝ) ^ b
              ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ b * (8 : ℝ) ^ b := by gcongr
            _ = (2 * 2 * 8 : ℝ) ^ b := by rw [← mul_pow, ← mul_pow]
            _ = (32 : ℝ) ^ b := by norm_num
        calc _ ≤ (2 : ℝ) ^ b * (b : ℝ) ^ 2 * (2 : ℝ) ^ (k + 1) * ((8 : ℝ) ^ b / (m : ℝ)) := by
              have := mul_le_mul (mul_le_mul (mul_le_mul hc1 hfall (by positivity) (by positivity))
                hq1 (by positivity) (by positivity)) hq2 (by positivity) (by positivity)
              linarith
          _ = (b : ℝ) ^ 2 * ((2 : ℝ) ^ b * (2 : ℝ) ^ (k + 1) * (8 : ℝ) ^ b) / (m : ℝ) := by ring
          _ ≤ (b : ℝ) ^ 2 * (32 : ℝ) ^ b / (m : ℝ) := by gcongr
    calc _ = |∑ k ∈ Finset.range (b - 1),
            (Nat.choose (b - 1) (k + 1) : ℝ) * (Nat.choose (2 * m - b + 1) (k + 1) : ℝ) *
            (fallFac k r : ℝ) * ((-8 / (m : ℝ) ^ 2) ^ (k - r))| / (m : ℝ) ^ (2 * r + 2) := by
          rw [abs_div, abs_of_pos (pow_pos hm_pos _)]
      _ ≤ (∑ k ∈ Finset.range (b - 1),
            |(Nat.choose (b - 1) (k + 1) : ℝ) * (Nat.choose (2 * m - b + 1) (k + 1) : ℝ) *
              (fallFac k r : ℝ) * ((-8 / (m : ℝ) ^ 2) ^ (k - r))|) / (m : ℝ) ^ (2 * r + 2) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ k ∈ Finset.range (b - 1),
            |(Nat.choose (b - 1) (k + 1) : ℝ) * (Nat.choose (2 * m - b + 1) (k + 1) : ℝ) *
              (fallFac k r : ℝ) * ((-8 / (m : ℝ) ^ 2) ^ (k - r))| / (m : ℝ) ^ (2 * r + 2) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _k ∈ Finset.range (b - 1), ((b : ℝ) ^ 2 * (32 : ℝ) ^ b) / (m : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((b - 1 : ℕ) : ℝ) * (((b : ℝ) ^ 2 * (32 : ℝ) ^ b) / (m : ℝ)) := by simp
      _ ≤ (b : ℝ) * (((b : ℝ) ^ 2 * (32 : ℝ) ^ b) / (m : ℝ)) := by
          gcongr; exact_mod_cast Nat.sub_le b 1
      _ = ((b : ℝ) ^ 3 * (32 : ℝ) ^ b) / (m : ℝ) := by ring
      _ ≤ 1 / 10 ^ 6 := by
          rw [div_le_div_iff₀ hm_pos (by norm_num)]
          have : (10 ^ 6 * b ^ 3 * 32 ^ b : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_big
          linarith
  obtain ⟨h0, h1, h2⟩ := gRibbonDeriv_65_bounds m hm65
  set δ0 := (subP.map (Int.castRingHom ℝ)).eval (-8 / (m : ℝ) ^ 2) / (m : ℝ) ^ 2
  set δ1 := (subP.map (Int.castRingHom ℝ)).derivative.eval (-8 / (m : ℝ) ^ 2) / (m : ℝ) ^ 4
  set δ2 := (subP.map (Int.castRingHom ℝ)).derivative.derivative.eval (-8 / (m : ℝ) ^ 2) / (m : ℝ) ^ 6
  have hδ0 : |δ0| ≤ 1 / 10 ^ 6 := by
    have heq : δ0 = (∑ k ∈ Finset.range (b - 1),
        (Nat.choose (b - 1) (k + 1) : ℝ) * (Nat.choose (2 * m - b + 1) (k + 1) : ℝ) *
        (fallFac k 0 : ℝ) * ((-8 / (m : ℝ) ^ 2) ^ (k - 0))) / (m : ℝ) ^ (2 * 0 + 2) := by
      dsimp [δ0, subP]
      rw [eval_sum_C_mul_X_pow]
      congr 1; refine Finset.sum_congr rfl fun k _ => by simp [fallFac]
    rw [heq]; exact hsub_bound 0 (by omega)
  have hδ1 : |δ1| ≤ 1 / 10 ^ 6 := by
    have heq : δ1 = (∑ k ∈ Finset.range (b - 1),
        (Nat.choose (b - 1) (k + 1) : ℝ) * (Nat.choose (2 * m - b + 1) (k + 1) : ℝ) *
        (fallFac k 1 : ℝ) * ((-8 / (m : ℝ) ^ 2) ^ (k - 1))) / (m : ℝ) ^ (2 * 1 + 2) := by
      dsimp [δ1, subP]
      rw [eval_deriv_sum_C_mul_X_pow]
      congr 1; refine Finset.sum_congr rfl fun k _ => by simp [fallFac]; ring
    rw [heq]; exact hsub_bound 1 (by omega)
  have hδ2 : |δ2| ≤ 1 / 10 ^ 6 := by
    have heq : δ2 = (∑ k ∈ Finset.range (b - 1),
        (Nat.choose (b - 1) (k + 1) : ℝ) * (Nat.choose (2 * m - b + 1) (k + 1) : ℝ) *
        (fallFac k 2 : ℝ) * ((-8 / (m : ℝ) ^ 2) ^ (k - 2))) / (m : ℝ) ^ (2 * 2 + 2) := by
      dsimp [δ2, subP]
      rw [eval_deriv2_sum_C_mul_X_pow]
      congr 1; refine Finset.sum_congr rfl fun k _ => by
        simp only [fallFac, Nat.cast_mul, mul_one, Int.cast_mul, Int.cast_natCast, Nat.sub_zero]
        ring
    rw [heq]; exact hsub_bound 2 (by omega)
  unfold turan
  rw [Polynomial.map_sub, derivative_sub, derivative_sub, eval_sub, eval_sub, eval_sub,
    P_ribbon_eval_neg m (by omega) 8, P_ribbon_deriv_eval_neg m (by omega) 8,
    P_ribbon_deriv2_eval_neg m (by omega) 8]
  have hd0 : (subP.map (Int.castRingHom ℝ)).eval (-8 / (m : ℝ) ^ 2) = (m : ℝ) ^ 2 * δ0 :=
    (mul_div_cancel₀ _ (pow_ne_zero 2 hm_pos.ne')).symm
  have hd1 : (subP.map (Int.castRingHom ℝ)).derivative.eval (-8 / (m : ℝ) ^ 2) = (m : ℝ) ^ 4 * δ1 :=
    (mul_div_cancel₀ _ (pow_ne_zero 4 hm_pos.ne')).symm
  have hd2 : (subP.map (Int.castRingHom ℝ)).derivative.derivative.eval (-8 / (m : ℝ) ^ 2) = (m : ℝ) ^ 6 * δ2 :=
    (mul_div_cancel₀ _ (pow_ne_zero 6 hm_pos.ne')).symm
  rw [hd0, hd1, hd2]
  have hm8 : (0 : ℝ) < (m : ℝ) ^ 8 := by positivity
  have heq_fac :
      (-(m : ℝ) ^ 4 * gRibbonDeriv m 1 8 - (m : ℝ) ^ 4 * δ1) ^ 2 -
        ((m : ℝ) ^ 2 * gRibbonDeriv m 0 8 - (m : ℝ) ^ 2 * δ0) *
          ((m : ℝ) ^ 6 * gRibbonDeriv m 2 8 - (m : ℝ) ^ 6 * δ2) =
      (m : ℝ) ^ 8 * ((-(gRibbonDeriv m 1 8) - δ1) ^ 2 -
        (gRibbonDeriv m 0 8 - δ0) * (gRibbonDeriv m 2 8 - δ2)) := by ring
  rw [heq_fac]
  exact mul_neg_of_pos_of_neg hm8 (turan_pert_neg _ _ _ _ _ _ h0 h1 h2 hδ0 hδ1 hδ2)

/-! ## 7. Axiom audit -/

#print axioms turan_nonneg_of_splits
#print axioms coeff_descentPoly_skew2Row
#print axioms descentPoly_15_9_7
#print axioms turan_15_9_7_eq
#print axioms not_realRooted_15_9_7
#print axioms not_realRooted_ribbon
#print axioms not_realRooted_b2
#print axioms not_realRooted_fixed_b

end Open100.Open012

