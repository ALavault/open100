import Open100.Open012
import Open100.Open012Ext

/-!
# OPEN-012 Extension: Exact 3-Row `SYT` Bridge for `W3Formula`

We formalize the exact combinatorial bridge proving that the ordinary descent polynomial of the
3-row skew shape
`skew3Row p q b := (p + q - b, p + q - b, q) / (p + q - b - 1, q - b)` (`1 ≤ b ≤ min p q`)
equals `Open100.Open012Ext.W3Formula p q b`, directly from the `SYT` definition in
`Open100.Open012`, with zero `sorry`, zero `admit`, zero `native_decide`, and standard axioms only.

## Proof architecture

1. **Top-cell stripping (`syt3RowEquiv`)**: Row `0` of `skew3Row p q b` consists of the single box
   `(0, p + q - b - 1)` sitting directly above the rightmost box `(1, p + q - b - 1)` of Row `1`.
   Deleting `(0, p + q - b - 1)` and shifting rows down by `1` gives an exact bijection between
   `SYT (skew3Row p q b)` and pairs `(T₂, m)` where `T₂ : SYT (skew2Row (q - b) b (p - b))` and
   `m ≤ (T₂.entry lastRow0).val`, with
   `T.des = if m = 0 then T₂.des + 1 else if m - 1 ∈ T₂.descentSet then T₂.des else T₂.des + 1`.
2. **Last-`false` decomposition**: Via `syt2RowEquiv`, each `T₂` corresponds to a valid binary
   word `u ∈ words p q` (`isValidAux (q - b) u = true`), uniquely decomposing at its last `false`
   as `u = v ++ false :: List.replicate t true` (`0 ≤ t ≤ q`, `v ∈ words (p - 1) (q - t)`), with
   `isValidAux (q - b) u = isValidAux (q - b) v` (since `b ≤ p`).
3. **2-row count & unified binomial identity**: Reusing `Open012.card_valid_words_des` and
   `Open012.card_words_des`, both the positive and negative parts of the resulting sum over `t`
   match the same single binomial identity
   `F_term P Q k = if 1 ≤ k then P * C(P, k - 1) * C(Q + 1, k) else 0`,
   yielding `descentPoly (skew3Row p q b hp hq hb) = W3Formula p q b`.
4. **`SYT`-linked 3-row counterexamples**: Immediate corollaries transport
   `not_realRooted_W3_17_17_11` (`n = 21`), `not_realRooted_W3_7_3`, and `not_realRooted_W3_6_3`
   from `W3Formula` directly to `descentPoly (skew3Row ...)`.
-/

namespace Open100.Open012Extensions

open scoped BigOperators
open Polynomial Finset Open100.Open012 Open100.Open012Ext

/-! ## 1. The 3-row skew shape `skew3Row p q b` -/

/-- The 3-row skew shape `(p + q - b, p + q - b, q) / (p + q - b - 1, q - b)` of size `1 + p + q`,
for parameters `1 ≤ b`, `b ≤ p`, `b ≤ q`. -/
def skew3Row (p q b : ℕ) (hp : b ≤ p) (hq : b ≤ q) (hb : 1 ≤ b) : SkewShape where
  lam := [p + q - b, p + q - b, q]
  mu := [p + q - b - 1, q - b, 0]
  lam_anti := by simp; omega
  mu_anti := by simp; omega
  mu_le_lam := by
    intro i
    match i with
    | 0 => simp
    | 1 => simp; omega
    | 2 => simp
    | _ + 3 => simp

lemma mem_cells_skew3Row (p q b : ℕ) (hp : b ≤ p) (hq : b ≤ q) (hb : 1 ≤ b) (c : ℕ × ℕ) :
    c ∈ (skew3Row p q b hp hq hb).cells ↔
      (c.1 = 0 ∧ c.2 = p + q - b - 1) ∨
      (c.1 = 1 ∧ q - b ≤ c.2 ∧ c.2 < p + q - b) ∨
      (c.1 = 2 ∧ c.2 < q) := by
  rw [SkewShape.mem_cells_iff]
  rcases c with ⟨r, col⟩
  match r with
  | 0 => simp [skew3Row]; omega
  | 1 => simp [skew3Row]
  | 2 => simp [skew3Row]
  | _ + 3 => simp [skew3Row]

lemma size_skew3Row (p q b : ℕ) (hp : b ≤ p) (hq : b ≤ q) (hb : 1 ≤ b) :
    (skew3Row p q b hp hq hb).size = 1 + p + q := by
  unfold SkewShape.size
  let row0 : Finset (ℕ × ℕ) := {(0, p + q - b - 1)}
  let row1 : Finset (ℕ × ℕ) := (Finset.range p).image fun k ↦ (1, q - b + k)
  let row2 : Finset (ℕ × ℕ) := (Finset.range q).image fun k ↦ (2, k)
  have heq : (skew3Row p q b hp hq hb).cells = row0 ∪ (row1 ∪ row2) := by
    ext ⟨r, col⟩
    rw [mem_cells_skew3Row]
    simp only [row0, row1, row2, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨col - (q - b), by omega, rfl, by omega⟩)
      · exact Or.inr (Or.inr ⟨col, h1, rfl, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨rfl, hk⟩)
  have hd12 : Disjoint row1 row2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [row1, row2, Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, h⟩
    simp at h
  have hd0 : Disjoint row0 (row1 ∪ row2) := by
    rw [Finset.disjoint_left]
    intro x h0 h12
    simp only [row0, row1, row2, Finset.mem_singleton, Finset.mem_union, Finset.mem_image] at h0 h12
    subst h0
    rcases h12 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp at h
  rw [heq, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12,
    Finset.card_singleton,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simp at h; omega),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simp at h; omega),
    Finset.card_range, Finset.card_range]
  omega

/-! ## 2. Top-cell stripping bijection `SYT (skew3Row p q b)` ↔ `(T₂, m)` -/

private def topCell (p q b : ℕ) (hp : b ≤ p) (hq : b ≤ q) (hb : 1 ≤ b) :
    {c // c ∈ (skew3Row p q b hp hq hb).cells} :=
  ⟨(0, p + q - b - 1), (mem_cells_skew3Row p q b hp hq hb _).mpr (Or.inl ⟨rfl, rfl⟩)⟩

private def lastRow0Cell (p q b : ℕ) (hp : b ≤ p) (hq : b ≤ q) (hb : 1 ≤ b) :
    {c // c ∈ (skew2Row (q - b) b (p - b)).cells} :=
  ⟨(0, p + q - b - 1),
    (mem_cells_skew2Row (q - b) b (p - b) _).mpr (Or.inl ⟨rfl, by omega, by omega⟩)⟩

section TopCellStrip

variable {p q b : ℕ} {hp : b ≤ p} {hq : b ≤ q} {hb : 1 ≤ b}

private lemma size_skew3Row_eq_succ :
    (skew3Row p q b hp hq hb).size = (skew2Row (q - b) b (p - b)).size + 1 := by
  rw [size_skew3Row, size_skew2Row]; omega

private lemma entry_pos_eq_self {s : SkewShape} (T : SYT s) (i : Fin s.size) :
    T.entry ⟨T.pos i, T.mem i⟩ = i :=
  (Equiv.ofBijective T.toFun T.toFun_bijective).symm_apply_apply i

private lemma fin_succAbove_val_lt_iff {n : ℕ} (m : Fin (n + 1)) (j : Fin n) :
    m < m.succAbove j ↔ m.val ≤ j.val := by
  rw [Fin.succAbove]
  split_ifs with h
  · constructor
    · intro hlt
      exact absurd (lt_trans h hlt) (lt_irrefl _)
    · intro hle
      have : j.val < m.val := h
      omega
  · constructor
    · intro _
      have : ¬ j.val < m.val := h
      omega
    · intro hle
      change m.val < j.val + 1
      omega

/-- Restrict a 3-row tableau `T : SYT (skew3Row p q b)` to the 2-row tableau on rows `1, 2`. -/
private noncomputable def restrictSYT (T : SYT (skew3Row p q b hp hq hb)) :
    SYT (skew2Row (q - b) b (p - b)) :=
  let hsize : (skew3Row p q b hp hq hb).size = (skew2Row (q - b) b (p - b)).size + 1 :=
    size_skew3Row_eq_succ
  let m : Fin ((skew2Row (q - b) b (p - b)).size + 1) :=
    Fin.cast hsize (T.entry (topCell p q b hp hq hb))
  let lift : Fin (skew2Row (q - b) b (p - b)).size → Fin (skew3Row p q b hp hq hb).size :=
    fun j ↦ Fin.cast hsize.symm (m.succAbove j)
  have hne : ∀ j, lift j ≠ T.entry (topCell p q b hp hq hb) := by
    intro j heq
    have hcast : m.succAbove j = m := by
      have := congrArg (Fin.cast hsize) heq
      simp [lift, m] at this
    exact Fin.succAbove_ne m j hcast
  have hrow_pos : ∀ j, 1 ≤ (T.pos (lift j)).1 := by
    intro j
    have hm := (mem_cells_skew3Row p q b hp hq hb (T.pos (lift j))).mp (T.mem (lift j))
    rcases hm with ⟨hr0, hc0⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
    · exfalso
      have hpe : T.pos (lift j) = T.pos (T.entry (topCell p q b hp hq hb)) := by
        rw [T.pos_entry]; exact Prod.ext hr0 hc0
      exact hne j (T.inj hpe)
    · omega
    · omega
  have hlift_strict : StrictMono lift := by
    intro j₁ j₂ hj
    change (m.succAbove j₁).val < (m.succAbove j₂).val
    exact Fin.succAbove_lt_succAbove_iff.mpr hj
  { pos := fun j ↦ ((T.pos (lift j)).1 - 1, (T.pos (lift j)).2)
    mem := fun j ↦ by
      rw [mem_cells_skew2Row]
      have hm := (mem_cells_skew3Row p q b hp hq hb (T.pos (lift j))).mp (T.mem (lift j))
      have hrp := hrow_pos j
      rcases hm with ⟨hr0, _⟩ | ⟨hr1, h1, h2⟩ | ⟨hr2, h1⟩
      · omega
      · left; exact ⟨by omega, h1, by omega⟩
      · right; exact ⟨by omega, by omega⟩
    inj := fun j₁ j₂ heq ↦ by
      have hr1 := hrow_pos j₁
      have hr2 := hrow_pos j₂
      have hprod : T.pos (lift j₁) = T.pos (lift j₂) := by
        dsimp at heq
        apply Prod.ext
        · have h1 := congrArg Prod.fst heq; dsimp at h1; omega
        · have h2 := congrArg Prod.snd heq; exact h2
      have hl : lift j₁ = lift j₂ := T.inj hprod
      have hs : m.succAbove j₁ = m.succAbove j₂ := by
        have := congrArg (Fin.cast hsize) hl
        simpa [lift] using this
      exact Fin.succAbove_right_injective hs
    mono_row := fun j₁ j₂ hr hc ↦ by
      have hr1 := hrow_pos j₁
      have hr2 := hrow_pos j₂
      have hl : lift j₁ < lift j₂ := T.mono_row (lift j₁) (lift j₂) (by dsimp at hr; omega) hc
      exact hlift_strict.lt_iff_lt.mp hl
    mono_col := fun j₁ j₂ hc hr ↦ by
      have hr1 := hrow_pos j₁
      have hr2 := hrow_pos j₂
      have hl : lift j₁ < lift j₂ := T.mono_col (lift j₁) (lift j₂) hc (by dsimp at hr; omega)
      exact hlift_strict.lt_iff_lt.mp hl }

private lemma topEntry_le_restrict_lastRow0 (T : SYT (skew3Row p q b hp hq hb)) :
    (T.entry (topCell p q b hp hq hb)).val ≤
      ((restrictSYT T).entry (lastRow0Cell p q b hp hq hb)).val := by
  let hsize : (skew3Row p q b hp hq hb).size = (skew2Row (q - b) b (p - b)).size + 1 :=
    size_skew3Row_eq_succ
  let m : Fin ((skew2Row (q - b) b (p - b)).size + 1) :=
    Fin.cast hsize (T.entry (topCell p q b hp hq hb))
  let jLast := (restrictSYT T).entry (lastRow0Cell p q b hp hq hb)
  let liftLast : Fin (skew3Row p q b hp hq hb).size := Fin.cast hsize.symm (m.succAbove jLast)
  have hpos_last : (restrictSYT T).pos jLast = (0, p + q - b - 1) :=
    (restrictSYT T).pos_entry (lastRow0Cell p q b hp hq hb)
  have hne : liftLast ≠ T.entry (topCell p q b hp hq hb) := by
    intro heq
    have hcast : m.succAbove jLast = m := by
      have := congrArg (Fin.cast hsize) heq
      simp [liftLast, m] at this
    exact Fin.succAbove_ne m jLast hcast
  have hrow_pos : 1 ≤ (T.pos liftLast).1 := by
    have hm := (mem_cells_skew3Row p q b hp hq hb (T.pos liftLast)).mp (T.mem liftLast)
    rcases hm with ⟨hr0, hc0⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
    · exfalso
      have hpe : T.pos liftLast = T.pos (T.entry (topCell p q b hp hq hb)) := by
        rw [T.pos_entry]; exact Prod.ext hr0 hc0
      exact hne (T.inj hpe)
    · omega
    · omega
  have hT_liftLast : T.pos liftLast = (1, p + q - b - 1) := by
    have hf : (T.pos liftLast).1 - 1 = 0 := congrArg Prod.fst hpos_last
    have hs : (T.pos liftLast).2 = p + q - b - 1 := congrArg Prod.snd hpos_last
    exact Prod.ext (by omega) hs
  have hT_top : T.pos (T.entry (topCell p q b hp hq hb)) = (0, p + q - b - 1) :=
    T.pos_entry (topCell p q b hp hq hb)
  have hlt : T.entry (topCell p q b hp hq hb) < liftLast :=
    T.mono_col _ _ (by rw [hT_top, hT_liftLast]) (by rw [hT_top, hT_liftLast]; omega)
  have hlt' : m < m.succAbove jLast := hlt
  exact (fin_succAbove_val_lt_iff m jLast).mp hlt'

/-- Extend a 2-row tableau `T₂` and insertion index `m ≤ (T₂.entry lastRow0).val` to a 3-row
tableau in `SYT (skew3Row p q b)`. -/
private def extendSYT (T₂ : SYT (skew2Row (q - b) b (p - b))) (m : ℕ)
    (hm : m ≤ (T₂.entry (lastRow0Cell p q b hp hq hb)).val) :
    SYT (skew3Row p q b hp hq hb) :=
  let hsize : (skew3Row p q b hp hq hb).size = (skew2Row (q - b) b (p - b)).size + 1 :=
    size_skew3Row_eq_succ
  let unlift (i : Fin (skew3Row p q b hp hq hb).size) (hi : i.val ≠ m) :
      Fin (skew2Row (q - b) b (p - b)).size :=
    if hlt : i.val < m then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩
  let posFn : Fin (skew3Row p q b hp hq hb).size → ℕ × ℕ := fun i ↦
    if hi : i.val = m then (0, p + q - b - 1)
    else let c := T₂.pos (unlift i hi); (c.1 + 1, c.2)
  have hunlift_lt : ∀ i j (hi : i.val ≠ m) (hj : j.val ≠ m),
      unlift i hi < unlift j hj → i < j := by
    intro i j hi hj hlt
    change (unlift i hi).val < (unlift j hj).val at hlt
    change i.val < j.val
    dsimp only [unlift] at hlt
    split_ifs at hlt <;> dsimp at hlt <;> omega
  have hunlift_eq : ∀ i j (hi : i.val ≠ m) (hj : j.val ≠ m),
      unlift i hi = unlift j hj → i = j := by
    intro i j hi hj heq
    have hval := congrArg Fin.val heq
    dsimp only [unlift] at hval
    apply Fin.ext
    split_ifs at hval <;> dsimp at hval <;> omega
  { pos := posFn
    mem := fun i ↦ by
      rw [mem_cells_skew3Row]
      dsimp only [posFn]
      split_ifs with hi
      · exact Or.inl ⟨rfl, rfl⟩
      · have h2 := (mem_cells_skew2Row (q - b) b (p - b) (T₂.pos (unlift i hi))).mp
          (T₂.mem (unlift i hi))
        rcases h2 with ⟨hr0, h1, h2⟩ | ⟨hr1, h1⟩
        · exact Or.inr (Or.inl ⟨by omega, h1, by omega⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    inj := fun i j heq ↦ by
      dsimp only [posFn] at heq
      split_ifs at heq with hi hj hj
      · exact Fin.ext (by omega)
      · have := congrArg Prod.fst heq; dsimp at this; omega
      · have := congrArg Prod.fst heq; dsimp at this; omega
      · have h2 : T₂.pos (unlift i hi) = T₂.pos (unlift j hj) := by
          apply Prod.ext
          · have h1 := congrArg Prod.fst heq; dsimp at h1; omega
          · have h2 := congrArg Prod.snd heq; exact h2
        exact hunlift_eq i j hi hj (T₂.inj h2)
    mono_row := fun i j hr hc ↦ by
      dsimp only [posFn] at hr hc
      by_cases hi : i.val = m <;> by_cases hj : j.val = m
      · simp only [hi, hj, ↓reduceDIte] at hc; exact absurd hc (lt_irrefl _)
      · simp only [hi, hj, ↓reduceDIte] at hr; omega
      · simp only [hi, hj, ↓reduceDIte] at hr; omega
      · simp only [hi, hj, ↓reduceDIte] at hr hc
        exact hunlift_lt i j hi hj
          (T₂.mono_row (unlift i hi) (unlift j hj) (by omega) hc)
    mono_col := fun i j hc hr ↦ by
      dsimp only [posFn] at hc hr
      by_cases hi : i.val = m <;> by_cases hj : j.val = m
      · simp only [hi, hj, ↓reduceDIte] at hr; exact absurd hr (lt_irrefl _)
      · simp only [hi, hj, ↓reduceDIte] at hc hr
        have h2 := (mem_cells_skew2Row (q - b) b (p - b) (T₂.pos (unlift j hj))).mp
          (T₂.mem (unlift j hj))
        have hle : m ≤ (unlift j hj).val := by
          rcases h2 with ⟨hr0, _⟩ | ⟨hr1, _⟩
          · have heq_last : T₂.pos (unlift j hj) =
                T₂.pos (T₂.entry (lastRow0Cell p q b hp hq hb)) := by
              rw [T₂.pos_entry]; exact Prod.ext hr0 hc.symm
            rw [T₂.inj heq_last]; exact hm
          · have hlt_last : T₂.entry (lastRow0Cell p q b hp hq hb) < unlift j hj :=
              T₂.mono_col _ _ (by rw [T₂.pos_entry]; exact hc)
                (by rw [T₂.pos_entry]; change 0 < (T₂.pos (unlift j hj)).1; omega)
            have : (T₂.entry (lastRow0Cell p q b hp hq hb)).val < (unlift j hj).val := hlt_last
            omega
        change i.val < j.val
        dsimp only [unlift] at hle
        split_ifs at hle <;> dsimp at hle <;> omega
      · simp only [hi, hj, ↓reduceDIte] at hr; omega
      · simp only [hi, hj, ↓reduceDIte] at hc hr
        exact hunlift_lt i j hi hj
          (T₂.mono_col (unlift i hi) (unlift j hj) hc (by omega)) }

private lemma extendSYT_entry_top (T₂ : SYT (skew2Row (q - b) b (p - b))) (m : ℕ)
    (hm : m ≤ (T₂.entry (lastRow0Cell p q b hp hq hb)).val) :
    ((extendSYT T₂ m hm).entry (topCell p q b hp hq hb)).val = m := by
  have hsize : (skew3Row p q b hp hq hb).size = (skew2Row (q - b) b (p - b)).size + 1 :=
    size_skew3Row_eq_succ
  have hm_lt : m < (skew3Row p q b hp hq hb).size := by
    have := (T₂.entry (lastRow0Cell p q b hp hq hb)).isLt; omega
  have hpos : (extendSYT T₂ m hm).pos ⟨m, hm_lt⟩ = (0, p + q - b - 1) := by
    simp [extendSYT]
  have heq : (extendSYT T₂ m hm).pos ((extendSYT T₂ m hm).entry (topCell p q b hp hq hb)) =
      (extendSYT T₂ m hm).pos ⟨m, hm_lt⟩ := by
    rw [SYT.pos_entry, hpos]; rfl
  exact congrArg Fin.val ((extendSYT T₂ m hm).inj heq)

private lemma restrictSYT_extendSYT (T₂ : SYT (skew2Row (q - b) b (p - b))) (m : ℕ)
    (hm : m ≤ (T₂.entry (lastRow0Cell p q b hp hq hb)).val) :
    restrictSYT (extendSYT T₂ m hm) = T₂ := by
  apply SYT.ext; funext j
  have hsize : (skew3Row p q b hp hq hb).size = (skew2Row (q - b) b (p - b)).size + 1 :=
    size_skew3Row_eq_succ
  have htop : ((extendSYT T₂ m hm).entry (topCell p q b hp hq hb)).val = m :=
    extendSYT_entry_top T₂ m hm
  let mFin : Fin ((skew2Row (q - b) b (p - b)).size + 1) :=
    Fin.cast hsize ((extendSYT T₂ m hm).entry (topCell p q b hp hq hb))
  have hmFin_val : mFin.val = m := htop
  change (((extendSYT T₂ m hm).pos (Fin.cast hsize.symm (mFin.succAbove j))).1 - 1,
      ((extendSYT T₂ m hm).pos (Fin.cast hsize.symm (mFin.succAbove j))).2) = T₂.pos j
  have hsucc_ne : (Fin.cast hsize.symm (mFin.succAbove j)).val ≠ m := by
    intro heq
    have : mFin.succAbove j = mFin := Fin.ext (by simpa [hmFin_val] using heq)
    exact Fin.succAbove_ne mFin j this
  dsimp only [extendSYT]
  rw [dite_eq_right hsucc_ne]
  by_cases hlt : j.val < m
  · have hcast_lt : j.castSucc < mFin := by
      change j.val < mFin.val; omega
    have hsa : (mFin.succAbove j).val = j.val := by
      rw [Fin.succAbove_of_castSucc_lt mFin j hcast_lt]; rfl
    have hlt' : (Fin.cast hsize.symm (mFin.succAbove j)).val < m := by
      simpa [hsa] using hlt
    rw [dite_eq_left hlt']
    have hj_eq : (⟨(Fin.cast hsize.symm (mFin.succAbove j)).val, by omega⟩ :
        Fin (skew2Row (q - b) b (p - b)).size) = j := Fin.ext (by simpa using hsa)
    rw [hj_eq]
    exact Prod.ext (by simp) rfl
  · have hle : mFin ≤ j.castSucc := by
      change mFin.val ≤ j.val; omega
    have hsa : (mFin.succAbove j).val = j.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc mFin j hle]; rfl
    have hlt' : ¬ (Fin.cast hsize.symm (mFin.succAbove j)).val < m := by
      rw [Fin.val_cast, hsa]; omega
    rw [dite_eq_right hlt']
    have hj_eq : (⟨(Fin.cast hsize.symm (mFin.succAbove j)).val - 1, by omega⟩ :
        Fin (skew2Row (q - b) b (p - b)).size) = j := Fin.ext (by simp [hsa])
    rw [hj_eq]
    exact Prod.ext (by simp) rfl

private lemma extendSYT_restrictSYT (T : SYT (skew3Row p q b hp hq hb)) :
    extendSYT (restrictSYT T) (T.entry (topCell p q b hp hq hb)).val
      (topEntry_le_restrict_lastRow0 T) = T := by
  apply SYT.ext; funext i
  have hsize : (skew3Row p q b hp hq hb).size = (skew2Row (q - b) b (p - b)).size + 1 :=
    size_skew3Row_eq_succ
  let m : Fin ((skew2Row (q - b) b (p - b)).size + 1) :=
    Fin.cast hsize (T.entry (topCell p q b hp hq hb))
  dsimp only [extendSYT]
  by_cases hi : i.val = (T.entry (topCell p q b hp hq hb)).val
  · rw [dite_eq_left hi]
    have heq : i = T.entry (topCell p q b hp hq hb) := Fin.ext hi
    rw [heq, T.pos_entry]; rfl
  · rw [dite_eq_right hi]
    have hrow_pos : 1 ≤ (T.pos i).1 := by
      have hm := (mem_cells_skew3Row p q b hp hq hb (T.pos i)).mp (T.mem i)
      rcases hm with ⟨hr0, hc0⟩ | ⟨hr1, _⟩ | ⟨hr2, _⟩
      · exfalso
        have hpe : T.pos i = T.pos (T.entry (topCell p q b hp hq hb)) := by
          rw [T.pos_entry]; exact Prod.ext hr0 hc0
        exact hi (congrArg Fin.val (T.inj hpe))
      · omega
      · omega
    by_cases hlt : i.val < (T.entry (topCell p q b hp hq hb)).val
    · rw [dite_eq_left hlt]
      dsimp only [restrictSYT]
      have hcast_lt : (⟨i.val, by omega⟩ : Fin (skew2Row (q - b) b (p - b)).size).castSucc < m :=
        hlt
      have hlift : Fin.cast hsize.symm (m.succAbove ⟨i.val, by omega⟩) = i := by
        apply Fin.ext
        change (m.succAbove ⟨i.val, by omega⟩).val = i.val
        rw [Fin.succAbove_of_castSucc_lt m _ hcast_lt]; rfl
      rw [hlift]
      exact Prod.ext (by omega) rfl
    · rw [dite_eq_right hlt]
      dsimp only [restrictSYT]
      have hle : m ≤ (⟨i.val - 1, by omega⟩ : Fin (skew2Row (q - b) b (p - b)).size).castSucc := by
        change (T.entry (topCell p q b hp hq hb)).val ≤ i.val - 1; omega
      have hlift : Fin.cast hsize.symm (m.succAbove ⟨i.val - 1, by omega⟩) = i := by
        apply Fin.ext
        change (m.succAbove ⟨i.val - 1, by omega⟩).val = i.val
        rw [Fin.succAbove_of_le_castSucc m _ hle]
        change (i.val - 1) + 1 = i.val; omega
      rw [hlift]
      exact Prod.ext (by omega) rfl

/-- Exact bijection between `SYT (skew3Row p q b)` and pairs `(T₂, m)` with
`T₂ : SYT (skew2Row (q - b) b (p - b))` and `m : Fin ((T₂.entry lastRow0).val + 1)`. -/
private noncomputable def syt3RowEquiv (p q b : ℕ) (hp : b ≤ p) (hq : b ≤ q) (hb : 1 ≤ b) :
    SYT (skew3Row p q b hp hq hb) ≃
      Σ T₂ : SYT (skew2Row (q - b) b (p - b)),
        Fin ((T₂.entry (lastRow0Cell p q b hp hq hb)).val + 1) where
  toFun T :=
    ⟨restrictSYT T,
      ⟨(T.entry (topCell p q b hp hq hb)).val,
        Nat.lt_succ_of_le (topEntry_le_restrict_lastRow0 T)⟩⟩
  invFun x := extendSYT x.1 x.2.val (Nat.le_of_lt_succ x.2.isLt)
  left_inv T := extendSYT_restrictSYT T
  right_inv x := by
    rcases x with ⟨T₂, ⟨m, hm⟩⟩
    refine Sigma.ext (restrictSYT_extendSYT T₂ m (Nat.le_of_lt_succ hm)) ?_
    dsimp only
    refine Fin.heq_ext_iff (by rw [restrictSYT_extendSYT]) |>.mpr ?_
    exact extendSYT_entry_top T₂ m (Nat.le_of_lt_succ hm)

/-- Exact descent count of `extendSYT T₂ m hm` in terms of `T₂.des` and `T₂.descentSet`. -/
private lemma extendSYT_des (T₂ : SYT (skew2Row (q - b) b (p - b))) (m : ℕ)
    (hm : m ≤ (T₂.entry (lastRow0Cell p q b hp hq hb)).val) :
    (extendSYT T₂ m hm).des =
      if 0 < m ∧ m - 1 ∈ T₂.descentSet then T₂.des else T₂.des + 1 := by
  have hsize : (skew3Row p q b hp hq hb).size = (skew2Row (q - b) b (p - b)).size + 1 :=
    size_skew3Row_eq_succ
  have hm_lt : m < (skew2Row (q - b) b (p - b)).size :=
    lt_of_le_of_lt hm (T₂.entry (lastRow0Cell p q b hp hq hb)).isLt
  have hrow_eq : ∀ (k : ℕ) (hk : k < (skew3Row p q b hp hq hb).size),
      ((extendSYT T₂ m hm).pos ⟨k, hk⟩).1 =
        if k = m then 0
        else if hlt : k < m then (T₂.pos ⟨k, by omega⟩).1 + 1
        else (T₂.pos ⟨k - 1, by omega⟩).1 + 1 := by
    intro k hk
    dsimp only [extendSYT]
    split_ifs <;> rfl
  have hmem_D3 : ∀ i, i ∈ (extendSYT T₂ m hm).descentSet ↔
      ∃ hi : i < (skew2Row (q - b) b (p - b)).size,
        ((extendSYT T₂ m hm).pos ⟨i + 1, by omega⟩).1 >
          ((extendSYT T₂ m hm).pos ⟨i, by omega⟩).1 := by
    intro i
    simp only [SYT.descentSet, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hpred⟩
      have hi' : i < (skew2Row (q - b) b (p - b)).size := by omega
      have h1 : i + 1 < (skew3Row p q b hp hq hb).size := by omega
      rw [dite_eq_left h1] at hpred
      exact ⟨hi', hpred⟩
    · rintro ⟨hi', hpred⟩
      refine ⟨by omega, ?_⟩
      have h1 : i + 1 < (skew3Row p q b hp hq hb).size := by omega
      rw [dite_eq_left h1]; exact hpred
  have hmem_D2 : ∀ j, j ∈ T₂.descentSet ↔
      ∃ hj : j + 1 < (skew2Row (q - b) b (p - b)).size,
        (T₂.pos ⟨j + 1, hj⟩).1 > (T₂.pos ⟨j, by omega⟩).1 := by
    intro j
    simp only [SYT.descentSet, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, hpred⟩
      by_cases h1 : j + 1 < (skew2Row (q - b) b (p - b)).size
      · rw [dite_eq_left h1] at hpred; exact ⟨h1, hpred⟩
      · rw [dite_eq_right h1] at hpred; exact False.elim hpred
    · rintro ⟨h1, hpred⟩
      refine ⟨by omega, ?_⟩
      rw [dite_eq_left h1]; exact hpred
  have hm_in_D3 : m ∈ (extendSYT T₂ m hm).descentSet := by
    rw [hmem_D3]
    refine ⟨hm_lt, ?_⟩
    rw [hrow_eq (m + 1) (by omega), hrow_eq m (by omega)]
    simp only [show m + 1 ≠ m by omega, ↓reduceIte, show ¬ (m + 1 < m) by omega, ↓reduceDIte]
    omega
  unfold SYT.des
  by_cases hm0 : m = 0
  · subst hm0
    simp only [lt_irrefl, false_and, ↓reduceIte]
    have hD3_eq : (extendSYT T₂ 0 hm).descentSet = insert 0 (T₂.descentSet.image (· + 1)) := by
      ext i
      rw [hmem_D3, Finset.mem_insert, Finset.mem_image]
      cases i with
      | zero =>
        simp only [true_or, iff_true]
        refine ⟨hm_lt, ?_⟩
        rw [hrow_eq 1 (by omega), hrow_eq 0 (by omega)]
        simp
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, Nat.add_right_cancel_iff,
          exists_eq_right, hmem_D2]
        constructor
        · rintro ⟨hj, hgt⟩
          refine ⟨by omega, ?_⟩
          rw [hrow_eq (j + 2) (by omega), hrow_eq (j + 1) (by omega)] at hgt
          simp only [show j + 2 ≠ 0 by omega, show j + 1 ≠ 0 by omega, ↓reduceIte,
            Nat.not_lt_zero, ↓reduceDIte, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega] at hgt
          omega
        · rintro ⟨hj, hgt⟩
          refine ⟨by omega, ?_⟩
          rw [hrow_eq (j + 2) (by omega), hrow_eq (j + 1) (by omega)]
          simp only [show j + 2 ≠ 0 by omega, show j + 1 ≠ 0 by omega, ↓reduceIte,
            Nat.not_lt_zero, ↓reduceDIte, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]
          omega
    rw [hD3_eq, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Nat.succ_injective]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    let shift : ℕ → ℕ := fun j ↦ if j < m - 1 then j else j + 1
    have hshift_inj : Function.Injective shift := by
      intro j₁ j₂ h
      dsimp only [shift] at h
      split_ifs at h <;> omega
    have hD3_erase : (extendSYT T₂ m hm).descentSet.erase m =
        (T₂.descentSet.erase (m - 1)).image shift := by
      ext i
      rw [Finset.mem_erase, hmem_D3, Finset.mem_image]
      constructor
      · rintro ⟨hine, hi_lt, hgt⟩
        by_cases hilt : i + 1 < m
        · refine ⟨i, ?_, by simp [shift, show i < m - 1 by omega]⟩
          rw [Finset.mem_erase, hmem_D2]
          refine ⟨by omega, by omega, ?_⟩
          rw [hrow_eq (i + 1) (by omega), hrow_eq i (by omega)] at hgt
          simp only [show i + 1 ≠ m by omega, show i ≠ m by omega, ↓reduceIte, hilt,
            show i < m by omega, ↓reduceDIte] at hgt
          omega
        · by_cases him1 : i + 1 = m
          · exfalso
            rw [hrow_eq (i + 1) (by omega), hrow_eq i (by omega)] at hgt
            simp only [him1, ↓reduceIte, show i ≠ m by omega, show i < m by omega, ↓reduceDIte] at hgt
            omega
          · have higt : m < i := by omega
            refine ⟨i - 1, ?_, by simp [shift, show ¬ (i - 1 < m - 1) by omega]; omega⟩
            rw [Finset.mem_erase, hmem_D2]
            refine ⟨by omega, by omega, ?_⟩
            rw [hrow_eq (i + 1) (by omega), hrow_eq i (by omega)] at hgt
            simp only [show i + 1 ≠ m by omega, show i ≠ m by omega, ↓reduceIte,
              show ¬ (i + 1 < m) by omega, show ¬ (i < m) by omega, ↓reduceDIte,
              Nat.add_sub_cancel] at hgt
            have h1 : (⟨i - 1 + 1, by omega⟩ : Fin (skew2Row (q - b) b (p - b)).size) =
                ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1]; omega
      · rintro ⟨j, hj, rfl⟩
        rw [Finset.mem_erase, hmem_D2] at hj
        rcases hj with ⟨hj_ne, hj_lt, hgt⟩
        dsimp only [shift]
        split_ifs with hlt
        · refine ⟨by omega, by omega, ?_⟩
          rw [hrow_eq (j + 1) (by omega), hrow_eq j (by omega)]
          simp only [show j + 1 ≠ m by omega, show j ≠ m by omega, ↓reduceIte,
            show j + 1 < m by omega, show j < m by omega, ↓reduceDIte]
          omega
        · have hjgt : m - 1 < j := by omega
          refine ⟨by omega, by omega, ?_⟩
          rw [hrow_eq (j + 1 + 1) (by omega), hrow_eq (j + 1) (by omega)]
          simp only [show j + 1 + 1 ≠ m by omega, show j + 1 ≠ m by omega, ↓reduceIte,
            show ¬ (j + 1 + 1 < m) by omega, show ¬ (j + 1 < m) by omega, ↓reduceDIte,
            Nat.add_sub_cancel]
          omega
    have hcard : (extendSYT T₂ m hm).descentSet.card =
        (T₂.descentSet.erase (m - 1)).card + 1 := by
      have h1 := Finset.card_erase_add_one hm_in_D3
      rw [hD3_erase, Finset.card_image_of_injective _ hshift_inj] at h1
      omega
    rw [hcard]
    by_cases hmem : m - 1 ∈ T₂.descentSet
    · simp only [hm_pos, hmem, and_self, ↓reduceIte]
      exact Finset.card_erase_add_one hmem
    · simp only [hm_pos, hmem, and_false, ↓reduceIte, Finset.erase_eq_of_notMem hmem]

end TopCellStrip

/-! ## 3. Last-`false` decomposition of valid 2-row binary words -/

private lemma list_bool_len_eq_count_add (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with
  | nil => simp
  | cons x xs ih => cases x <;> simp <;> omega

private lemma listDes_le_length (w : List Bool) : listDes w ≤ w.length := by
  induction w with
  | nil => simp [listDes]
  | cons x xs ih =>
    cases xs with
    | nil => simp [listDes]
    | cons y ys =>
      simp only [listDes, List.length_cons] at ih ⊢
      split_ifs <;> omega

private lemma listDes_append_false_replicate_true (v : List Bool) (t : ℕ) :
    listDes (v ++ false :: List.replicate t true) = listDes v + if t = 0 then 0 else 1 := by
  induction v with
  | nil =>
    cases t with
    | zero => simp [listDes]
    | succ t => simp [listDes, List.replicate_succ, listDes_cons_true, listDes_replicate_true]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x <;> cases t <;>
        simp [listDes, List.replicate_succ, listDes_cons_true, listDes_replicate_true]
    | cons y ys =>
      simp only [List.cons_append, listDes] at ih ⊢
      omega

private lemma isValidAux_append_false_replicate_true {p q b t : ℕ}
    (hp : b ≤ p) (hq : b ≤ q) (hb : 1 ≤ b) (ht : t ≤ q)
    {v : List Bool} (hv : v ∈ words (p - 1) (q - t)) :
    isValidAux (q - b) (v ++ false :: List.replicate t true) = isValidAux (q - b) v := by
  have hcnt := (mem_words_iff v (p - 1) (q - t)).mp hv
  apply Bool.eq_iff_iff.mpr
  rw [isValidAux_iff, isValidAux_iff]
  constructor
  · intro h i
    by_cases hi : i ≤ v.length
    · have htke := h i
      rw [List.take_append_of_le_length hi] at htke
      exact htke
    · have hv_eq : v.take i = v := List.take_of_length_le (by omega)
      have htke := h v.length
      rw [List.take_append_of_le_length le_rfl, List.take_length] at htke
      rw [hv_eq]; exact htke
  · intro h i
    by_cases hi : i ≤ v.length
    · rw [List.take_append_of_le_length hi]
      exact h i
    · have htake : (v ++ false :: List.replicate t true).take i =
          v ++ false :: (List.replicate t true).take (i - v.length - 1) := by
        rw [List.take_append]
        have h1 : v.take i = v := List.take_of_length_le (by omega)
        have h2 : i - v.length = (i - v.length - 1) + 1 := by omega
        rw [h1, h2, List.take_succ_cons]
        simp only [Nat.add_sub_cancel]
      rw [htake, List.count_append, List.count_append, List.count_cons, List.count_cons]
      have hc_t : ((List.replicate t true).take (i - v.length - 1)).count true ≤ t := by
        calc ((List.replicate t true).take (i - v.length - 1)).count true
            ≤ (List.replicate t true).count true := List.Sublist.count_le true (List.take_sublist _ _)
          _ = t := by simp
      simp only [show (false == true) = false by rfl, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, add_zero]
      omega

private lemma sytToWord_lastRow0_spec {p q b : ℕ} {hp : b ≤ p} {hq : b ≤ q} {hb : 1 ≤ b}
    (T₂ : SYT (skew2Row (q - b) b (p - b))) :
    let u := sytToWord T₂
    let r := (T₂.entry (lastRow0Cell p q b hp hq hb)).val
    let v := u.take r
    let t := u.length - 1 - r
    u = v ++ false :: List.replicate t true ∧
    t ≤ q ∧
    v ∈ words (p - 1) (q - t) ∧
    isValidAux (q - b) v = true ∧
    (T₂.descentSet.filter (· < r)).card = listDes v := by
  intro u r v t
  have hlen : u.length = (skew2Row (q - b) b (p - b)).size := by simp [u, sytToWord]
  have hsize2 : (skew2Row (q - b) b (p - b)).size = p + q := by rw [size_skew2Row]; omega
  have hr_lt : r < u.length := by rw [hlen]; exact (T₂.entry (lastRow0Cell p q b hp hq hb)).isLt
  have hu_get : ∀ (i : ℕ) (hi : i < u.length),
      u[i] = decide ((T₂.pos ⟨i, by omega⟩).1 = 1) := by
    intro i hi; simp [u, sytToWord]
  have hu_r : u[r]'hr_lt = false := by
    rw [hu_get r hr_lt]
    have hpos : T₂.pos ⟨r, by omega⟩ = (0, p + q - b - 1) :=
      T₂.pos_entry (lastRow0Cell p q b hp hq hb)
    simp [hpos]
  have hu_gt : ∀ (i : ℕ) (hi : i < u.length), r < i → u[i] = true := by
    intro i hi hgt
    rw [hu_get i hi]
    have hm := (mem_cells_skew2Row (q - b) b (p - b) (T₂.pos ⟨i, by omega⟩)).mp
      (T₂.mem ⟨i, by omega⟩)
    rcases hm with ⟨hr0, _, hcol_lt⟩ | ⟨hr1, _⟩
    · exfalso
      have hcol_le : (T₂.pos ⟨i, by omega⟩).2 ≤ p + q - b - 1 := by omega
      rcases eq_or_lt_of_le hcol_le with hcol_eq | hcol_lt'
      · have hpe : T₂.pos ⟨i, by omega⟩ = T₂.pos (T₂.entry (lastRow0Cell p q b hp hq hb)) := by
          rw [T₂.pos_entry]; exact Prod.ext hr0 hcol_eq
        have hval := congrArg Fin.val (T₂.inj hpe)
        exact absurd hval (ne_of_gt hgt)
      · have hlt := T₂.mono_row ⟨i, by omega⟩ (T₂.entry (lastRow0Cell p q b hp hq hb))
          (by rw [T₂.pos_entry]; exact hr0) (by rw [T₂.pos_entry]; exact hcol_lt')
        change i < r at hlt
        omega
    · simp [hr1]
  have hu_decomp : u = v ++ false :: List.replicate t true := by
    apply List.ext_getElem
    · simp [v, t, List.length_take]; omega
    · intro i hi1 hi2
      by_cases hilt : i < r
      · have hlv : v.length = r := by simp [v, List.length_take]; omega
        rw [List.getElem_append_left (by omega)]
        simp [v]
      · by_cases hieq : i = r
        · subst hieq
          have hlv : v.length = r := by simp [v, List.length_take]; omega
          rw [List.getElem_append_right (by omega)]
          simp [hlv, hu_r]
        · have hlv : v.length = r := by simp [v, List.length_take]; omega
          rw [List.getElem_append_right (by omega)]
          have hsub : i - v.length = (i - r - 1) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_replicate]
          exact hu_gt i hi1 (by omega)
  have hu_mem := sytToWord_mem T₂
  have hu_cnt := (mem_words_iff u (b + (p - b)) ((q - b) + b)).mp hu_mem.1
  have hu_cnt_f : u.count false = p := by omega
  have hu_cnt_t : u.count true = q := by omega
  have hv_cnt_f : v.count false = p - 1 := by
    have h := congrArg (List.count false) hu_decomp
    simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
      List.count_replicate, show (true == false) = false by rfl, Bool.false_eq_true] at h
    omega
  have hv_cnt_t : v.count true + t = q := by
    have h := congrArg (List.count true) hu_decomp
    simp only [List.count_append, List.count_cons, show (false == true) = false by rfl,
      Bool.false_eq_true, ↓reduceIte, add_zero, List.count_replicate, beq_self_eq_true] at h
    omega
  have ht_le : t ≤ q := by omega
  have hv_mem : v ∈ words (p - 1) (q - t) :=
    (mem_words_iff v (p - 1) (q - t)).mpr ⟨hv_cnt_f, by omega⟩
  have hv_val : isValidAux (q - b) v = true := by
    rw [← isValidAux_append_false_replicate_true hp hq hb ht_le hv_mem, ← hu_decomp]
    exact hu_mem.2
  have hdes_lt : (T₂.descentSet.filter (· < r)).card = listDes v := by
    rw [listDes_getElem_eq v]
    congr 1
    ext j
    have hlv : v.length = r := by simp [v, List.length_take]; omega
    simp only [Finset.mem_filter, SYT.descentSet, Finset.mem_range]
    constructor
    · rintro ⟨⟨hj_range, hcond⟩, hj_lt⟩
      have hj1 : j + 1 < (skew2Row (q - b) b (p - b)).size := by omega
      rw [dite_eq_left hj1] at hcond
      have hj_lt_m1 : j < r - 1 := by
        by_contra hge
        have hj_eq : j + 1 = r := by omega
        have hpos_r : T₂.pos ⟨j + 1, hj1⟩ = (0, p + q - b - 1) := by
          have : (⟨j + 1, hj1⟩ : Fin (skew2Row (q - b) b (p - b)).size) =
              T₂.entry (lastRow0Cell p q b hp hq hb) := Fin.ext hj_eq
          rw [this, T₂.pos_entry]; rfl
        rw [hpos_r] at hcond
        simp at hcond
      refine ⟨by omega, ?_⟩
      have hj1v : j + 1 < v.length := by omega
      rw [dite_eq_left hj1v]
      have hvj : v[j]'(by omega) = u[j]'(by omega) := by simp [v]
      have hvj1 : v[j + 1]'hj1v = u[j + 1]'(by omega) := by simp [v]
      rw [hvj, hvj1, hu_get j (by omega), hu_get (j + 1) (by omega)]
      have hm1 := (mem_cells_skew2Row (q - b) b (p - b) (T₂.pos ⟨j, by omega⟩)).mp
        (T₂.mem ⟨j, by omega⟩)
      have hm2 := (mem_cells_skew2Row (q - b) b (p - b) (T₂.pos ⟨j + 1, hj1⟩)).mp
        (T₂.mem ⟨j + 1, hj1⟩)
      rcases hm1 with ⟨hr1, _⟩ | ⟨hr1, _⟩ <;> rcases hm2 with ⟨hr2, _⟩ | ⟨hr2, _⟩ <;>
        simp [hr1, hr2] at hcond ⊢
    · rintro ⟨hj_range, hcond⟩
      have hj1v : j + 1 < v.length := by omega
      rw [dite_eq_left hj1v] at hcond
      have hvj : v[j]'(by omega) = u[j]'(by omega) := by simp [v]
      have hvj1 : v[j + 1]'hj1v = u[j + 1]'(by omega) := by simp [v]
      rw [hvj, hvj1, hu_get j (by omega), hu_get (j + 1) (by omega)] at hcond
      have hj1 : j + 1 < (skew2Row (q - b) b (p - b)).size := by omega
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [dite_eq_left hj1]
      have hm1 := (mem_cells_skew2Row (q - b) b (p - b) (T₂.pos ⟨j, by omega⟩)).mp
        (T₂.mem ⟨j, by omega⟩)
      have hm2 := (mem_cells_skew2Row (q - b) b (p - b) (T₂.pos ⟨j + 1, hj1⟩)).mp
        (T₂.mem ⟨j + 1, hj1⟩)
      rcases hm1 with ⟨hr1, _⟩ | ⟨hr1, _⟩ <;> rcases hm2 with ⟨hr2, _⟩ | ⟨hr2, _⟩ <;>
        simp [hr1, hr2] at hcond ⊢
  exact ⟨hu_decomp, ht_le, hv_mem, hv_val, hdes_lt⟩

/-- For a fixed `T₂ : SYT (skew2Row (q - b) b (p - b))`, count how many valid insertion positions
`m ∈ Fin ((T₂.entry lastRow0).val + 1)` give `k` descents in `extendSYT T₂ m hm`. -/
private lemma card_m_extendSYT_des {p q b : ℕ} {hp : b ≤ p} {hq : b ≤ q} {hb : 1 ≤ b}
    (T₂ : SYT (skew2Row (q - b) b (p - b))) (k : ℕ) :
    let r := (T₂.entry (lastRow0Cell p q b hp hq hb)).val
    let v := (sytToWord T₂).take r
    let t := (sytToWord T₂).length - 1 - r
    let d := listDes v
    let d₂ := d + if t = 0 then 0 else 1
    ((Finset.univ : Finset (Fin (r + 1))).filter fun m ↦
        (extendSYT T₂ m.val (Nat.le_of_lt_succ m.isLt)).des = k).card =
      (if d₂ = k then d else 0) +
      (if d₂ + 1 = k then (p + q - t - d) else 0) := by
  intro r v t d d₂
  obtain ⟨hu_decomp, ht_le, hv_mem, _, hdes_lt⟩ := sytToWord_lastRow0_spec T₂
  have hlen_u : (sytToWord T₂).length = p + q := by
    rw [show (sytToWord T₂).length = (skew2Row (q - b) b (p - b)).size by simp [sytToWord],
      size_skew2Row]; omega
  have hr_lt : r < p + q := by
    have hlt := (T₂.entry (lastRow0Cell p q b hp hq hb)).isLt
    have hsz : (skew2Row (q - b) b (p - b)).size = p + q := by rw [size_skew2Row]; omega
    omega
  have hr_eq : r + 1 = p + q - t := by omega
  have hlen_v : v.length = r := by simp [v, List.length_take]; omega
  have hd_le : d ≤ r := by
    simpa [hlen_v] using listDes_le_length v
  have hT2_des : T₂.des = d₂ := by
    rw [← sytToWord_des_eq T₂, hu_decomp, listDes_append_false_replicate_true]
  let S_same : Finset (Fin (r + 1)) :=
    Finset.univ.filter fun m ↦ 0 < m.val ∧ m.val - 1 ∈ T₂.descentSet
  let S_inc : Finset (Fin (r + 1)) :=
    Finset.univ.filter fun m ↦ ¬ (0 < m.val ∧ m.val - 1 ∈ T₂.descentSet)
  have hcard_same : S_same.card = d := by
    change S_same.card = listDes v
    rw [← hdes_lt]
    refine Finset.card_bij (fun m _ ↦ m.val - 1) ?_ ?_ ?_
    · intro m hm
      simp only [S_same, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact ⟨hm.2, by omega⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [S_same, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter] at hj
      refine ⟨⟨j + 1, by omega⟩, ?_, by simp⟩
      simp only [S_same, Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_sub_cancel]
      exact ⟨Nat.succ_pos j, hj.1⟩
  have hcard_inc : S_inc.card = p + q - t - d := by
    have hunion : S_same ∪ S_inc = Finset.univ := by
      ext m; simp only [S_same, S_inc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    have hdisj : Disjoint S_same S_inc := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [S_same, S_inc, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_same] at hsum
    omega
  have hsplit : ((Finset.univ : Finset (Fin (r + 1))).filter fun m ↦
      (extendSYT T₂ m.val (Nat.le_of_lt_succ m.isLt)).des = k) =
      (if d₂ = k then S_same else ∅) ∪ (if d₂ + 1 = k then S_inc else ∅) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [extendSYT_des, hT2_des]
    have hmem_same : m ∈ S_same ↔ 0 < m.val ∧ m.val - 1 ∈ T₂.descentSet := by
      simp only [S_same, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmem_inc : m ∈ S_inc ↔ ¬ (0 < m.val ∧ m.val - 1 ∈ T₂.descentSet) := by
      simp only [S_inc, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hcond : 0 < m.val ∧ m.val - 1 ∈ T₂.descentSet
    · rw [ite_eq_left hcond]
      by_cases h1 : d₂ = k
      · have h2 : d₂ + 1 ≠ k := by omega
        rw [ite_eq_left h1, ite_eq_right h2]
        exact ⟨fun _ ↦ Or.inl (hmem_same.mpr hcond), fun _ ↦ h1⟩
      · by_cases h2 : d₂ + 1 = k
        · rw [ite_eq_right h1, ite_eq_left h2]
          exact ⟨fun h ↦ absurd h h1, fun h ↦ by
            rcases h with h | h
            · exact False.elim (Finset.notMem_empty m h)
            · exact absurd hcond (hmem_inc.mp h)⟩
        · rw [ite_eq_right h1, ite_eq_right h2]
          exact ⟨fun h ↦ absurd h h1, fun h ↦ by
            rcases h with h | h <;> exact False.elim (Finset.notMem_empty m h)⟩
    · rw [ite_eq_right hcond]
      by_cases h2 : d₂ + 1 = k
      · have h1 : d₂ ≠ k := by omega
        rw [ite_eq_right h1, ite_eq_left h2]
        exact ⟨fun _ ↦ Or.inr (hmem_inc.mpr hcond), fun _ ↦ h2⟩
      · by_cases h1 : d₂ = k
        · rw [ite_eq_left h1, ite_eq_right h2]
          exact ⟨fun h ↦ absurd h h2, fun h ↦ by
            rcases h with h | h
            · exact absurd (hmem_same.mp h) hcond
            · exact False.elim (Finset.notMem_empty m h)⟩
        · rw [ite_eq_right h1, ite_eq_right h2]
          exact ⟨fun h ↦ absurd h h2, fun h ↦ by
            rcases h with h | h <;> exact False.elim (Finset.notMem_empty m h)⟩
  have hdisj' : Disjoint (if d₂ = k then S_same else ∅) (if d₂ + 1 = k then S_inc else ∅) := by
    split_ifs
    · rw [Finset.disjoint_left]; intro m h1 h2
      simp only [S_same, S_inc, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  rw [hsplit, Finset.card_union_of_disjoint hdisj']
  split_ifs <;> simp [hcard_same, hcard_inc]

/-! ## 4. Exact count of valid `v` words and unified binomial identity -/

private lemma coeff_descentPoly_nonneg (s : SkewShape) (k : ℕ) :
    0 ≤ (descentPoly s).coeff k := by
  unfold descentPoly
  change 0 ≤ (Polynomial.lcoeff ℤ k) (∑ T : SYT s, Polynomial.X ^ T.des)
  rw [map_sum]
  exact Finset.sum_nonneg fun T _ ↦ by
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    split_ifs <;> omega

/-- Exact count (in `ℤ`) of valid prefix words `v ∈ words (p - 1) (q - t)` with
`isValidAux (q - b) v = true` and `listDes v = d`. -/
private lemma card_valid_v_des_int {p q b t : ℕ} (hp : b ≤ p) (hq : b ≤ q) (hb : 1 ≤ b)
    (ht : t ≤ q) (d : ℕ) :
    (((words (p - 1) (q - t)).filter fun v ↦
        isValidAux (q - b) v = true ∧ listDes v = d).card : ℤ) =
      ((Nat.choose (p - 1) d * Nat.choose (q - t) d : ℕ) : ℤ) -
      if t < b then ((Nat.choose (b - 1 - t) d * Nat.choose (p + q - b) d : ℕ) : ℤ) else 0 := by
  by_cases htb : t < b
  · simp only [htb, ↓reduceIte]
    by_cases hpb : b - t ≤ p - 1
    · have hcard := card_valid_words_des (q - b) (b - t) (p - 1 - (b - t)) d (by omega)
      have heq1 : (b - t) + (p - 1 - (b - t)) = p - 1 := by omega
      have heq2 : (q - b) + (b - t) = q - t := by omega
      have heq3 : (b - t) - 1 = b - 1 - t := by omega
      have heq4 : (q - t) + (p - 1 - (b - t)) + 1 = p + q - b := by omega
      rw [heq1, heq2, heq3, heq4] at hcard
      have hnn := coeff_descentPoly_nonneg (skew2Row (q - b) (b - t) (p - 1 - (b - t))) d
      rw [coeff_descentPoly_skew2Row (q - b) (b - t) (p - 1 - (b - t)) d (by omega),
        heq1, heq2, heq3, heq4] at hnn
      have hle : Nat.choose (b - 1 - t) d * Nat.choose (p + q - b) d ≤
          Nat.choose (p - 1) d * Nat.choose (q - t) d := by omega
      rw [hcard, Int.ofNat_sub hle]
    · -- Only possible when `p = b` and `t = 0`: every word in `words (b - 1) q` is invalid!
      have hpb_eq : p = b := by omega
      have ht0 : t = 0 := by omega
      subst ht0
      have hempty : ((words (p - 1) (q - 0)).filter fun v ↦
          isValidAux (q - b) v = true ∧ listDes v = d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv hcond
        have hcnt := (mem_words_iff v (p - 1) (q - 0)).mp hv
        have hinv := invalid_of_count_gt (q - b) v (by omega)
        rw [hinv] at hcond
        exact Bool.false_ne_true hcond.1
      rw [hempty, Finset.card_empty]
      have h1 : b - 1 - 0 = p - 1 := by omega
      have h2 : p + q - b = q - 0 := by omega
      rw [h1, h2]
      simp
  · simp only [htb, ↓reduceIte, sub_zero]
    have hfilt : ((words (p - 1) (q - t)).filter fun v ↦
        isValidAux (q - b) v = true ∧ listDes v = d) =
        ((words (p - 1) (q - t)).filter fun v ↦ listDes v = d) := by
      ext v
      simp only [Finset.mem_filter]
      refine and_congr_right fun hv ↦ ?_
      have hcnt := (mem_words_iff v (p - 1) (q - t)).mp hv
      have hval : isValidAux (q - b) v = true := by
        rw [isValidAux_iff]
        intro i
        have hle : (v.take i).count true ≤ v.count true :=
          List.Sublist.count_le true (List.take_sublist _ _)
        omega
      simp [hval]
    rw [hfilt, card_words_des]

private lemma sum_range_choose_eq (n r : ℕ) :
    ∑ s ∈ Finset.range n, Nat.choose s r = Nat.choose n (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma succ_mul_choose_eq (n r : ℕ) :
    (n + 1) * Nat.choose n r = Nat.choose (n + 1) (r + 1) * (r + 1) := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < r + 2)]
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r =>
      have h1 : (n + 1) * n.choose r = (n + 1).choose (r + 1) * (r + 1) := ih r
      have h2 : (n + 1) * n.choose (r + 1) = (n + 1).choose (r + 2) * (r + 2) := ih (r + 1)
      have hP : (n + 1).choose (r + 1) = n.choose r + n.choose (r + 1) :=
        Nat.choose_succ_succ n r
      have hQ : (n + 2).choose (r + 2) = (n + 1).choose (r + 1) + (n + 1).choose (r + 2) :=
        Nat.choose_succ_succ (n + 1) (r + 1)
      calc (n + 1 + 1) * (n + 1).choose (r + 1)
          = (n + 1).choose (r + 1) + (n + 1) * (n.choose r + n.choose (r + 1)) := by
            rw [← hP]; ring
        _ = (n + 1).choose (r + 1) + (n + 1) * n.choose r + (n + 1) * n.choose (r + 1) := by ring
        _ = (n + 1).choose (r + 1) + (n + 1).choose (r + 1) * (r + 1) +
            (n + 1).choose (r + 2) * (r + 2) := by rw [h1, h2]
        _ = ((n + 1).choose (r + 1) + (n + 1).choose (r + 2)) * (r + 2) := by ring
        _ = (n + 1 + 1).choose (r + 1 + 1) * (r + 1 + 1) := by rw [← hQ]

private lemma sum_range_succ_mul_choose (n r : ℕ) :
    ∑ s ∈ Finset.range n, (s + 1) * Nat.choose s r = (r + 1) * Nat.choose (n + 1) (r + 2) := by
  have hterm : ∀ s, (s + 1) * Nat.choose s r = (r + 1) * Nat.choose (s + 1) (r + 1) := by
    intro s
    have h := succ_mul_choose_eq s r
    linarith
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hshift : ∑ s ∈ Finset.range n, Nat.choose (s + 1) (r + 1) =
      ∑ j ∈ Finset.range (n + 1), Nat.choose j (r + 1) := by
    rw [Finset.sum_range_succ']
    simp
  rw [hshift, sum_range_choose_eq]

private lemma choose_absorb_int (n r : ℕ) :
    ((n : ℤ) - (r : ℤ)) * (Nat.choose n r : ℤ) =
      ((r : ℤ) + 1) * (Nat.choose n (r + 1) : ℤ) := by
  by_cases h : r ≤ n
  · have hnat := Nat.choose_succ_right_eq n r
    have hint : ((n.choose r * (n - r) : ℕ) : ℤ) = ((n.choose (r + 1) * (r + 1) : ℕ) : ℤ) := by
      exact_mod_cast hnat.symm
    push_cast [Nat.cast_sub h] at hint
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < r),
      Nat.choose_eq_zero_of_lt (by omega : n < r + 1)]
    simp

private lemma choose_upper_absorb_int (n r : ℕ) :
    ((n : ℤ) + 1) * (Nat.choose n r : ℤ) =
      ((r : ℤ) + 1) * (Nat.choose (n + 1) (r + 1) : ℤ) := by
  have hnat := succ_mul_choose_eq n r
  have hint : (((n + 1) * n.choose r : ℕ) : ℤ) = (((n + 1).choose (r + 1) * (r + 1) : ℕ) : ℤ) := by
    exact_mod_cast hnat
  push_cast at hint
  linarith

/-- Unified binomial sum arising identically from both the positive (`P = p, Q = q`) and negative
(`P = p + q - b + 1, Q = b - 1`) parts of the 3-row decomposition. -/
private def F_term (P Q k : ℕ) : ℤ :=
  (k : ℤ) * ((Nat.choose (P - 1) k * Nat.choose Q k : ℕ) : ℤ) +
  (if 1 ≤ k then
    (((P : ℤ) + (Q : ℤ) - ((k - 1 : ℕ) : ℤ)) *
      ((Nat.choose (P - 1) (k - 1) * Nat.choose Q (k - 1) : ℕ) : ℤ))
   else 0) +
  ∑ s ∈ Finset.range Q,
    ((if 1 ≤ k then
        (((k - 1 : ℕ) : ℤ) * ((Nat.choose (P - 1) (k - 1) * Nat.choose s (k - 1) : ℕ) : ℤ))
      else 0) +
     (if 2 ≤ k then
        (((P : ℤ) + (s : ℤ) - ((k - 2 : ℕ) : ℤ)) *
          ((Nat.choose (P - 1) (k - 2) * Nat.choose s (k - 2) : ℕ) : ℤ))
      else 0))

/-- Exact closed form for `F_term P Q k`: equals `P * C(P, k - 1) * C(Q + 1, k)` for `k ≥ 1`,
and `0` for `k = 0`. -/
private lemma F_term_eq (P Q k : ℕ) (hP : 1 ≤ P) :
    F_term P Q k =
      if 1 ≤ k then ((P * Nat.choose P (k - 1) * Nat.choose (Q + 1) k : ℕ) : ℤ) else 0 := by
  cases k with
  | zero =>
    simp [F_term]
  | succ k =>
    cases k with
    | zero =>
      simp only [F_term, Nat.zero_add, le_refl, ↓reduceIte, Nat.sub_self, Nat.cast_zero, sub_zero,
        Nat.choose_zero_right, mul_one, show ¬ (2 ≤ 1) by omega, add_zero,
        Finset.sum_const_zero, Nat.choose_one_right, Nat.cast_mul, Nat.cast_one, one_mul]
      have hPsub : ((P - 1 : ℕ) : ℤ) = (P : ℤ) - 1 := Nat.cast_sub hP
      push_cast [hPsub]; ring
    | succ m =>
      have hm1 : m + 1 + 1 - 1 = m + 1 := by omega
      have hm2 : m + 1 + 1 - 2 = m := by omega
      simp only [F_term, show 1 ≤ m + 1 + 1 by omega, show 2 ≤ m + 1 + 1 by omega, ↓reduceIte,
        hm1, hm2]
      rw [Finset.sum_add_distrib]
      have hsum1 : ∑ s ∈ Finset.range Q,
          (((m + 1 : ℕ) : ℤ) * ((Nat.choose (P - 1) (m + 1) * Nat.choose s (m + 1) : ℕ) : ℤ)) =
          ((m + 1 : ℕ) : ℤ) * (Nat.choose (P - 1) (m + 1) : ℤ) * (Nat.choose Q (m + 2) : ℤ) := by
        have hfact : ∀ s : ℕ,
            (((m + 1 : ℕ) : ℤ) * ((Nat.choose (P - 1) (m + 1) * Nat.choose s (m + 1) : ℕ) : ℤ)) =
            (((m + 1 : ℕ) : ℤ) * (Nat.choose (P - 1) (m + 1) : ℤ)) * (Nat.choose s (m + 1) : ℤ) :=
          fun s ↦ by push_cast; ring
        simp_rw [hfact, ← Finset.mul_sum]
        have hs : (∑ s ∈ Finset.range Q, (Nat.choose s (m + 1) : ℤ)) =
            (Nat.choose Q (m + 2) : ℤ) := by
          exact_mod_cast sum_range_choose_eq Q (m + 1)
        rw [hs]
      have hsum2 : ∑ s ∈ Finset.range Q,
          (((P : ℤ) + (s : ℤ) - (m : ℤ)) * ((Nat.choose (P - 1) m * Nat.choose s m : ℕ) : ℤ)) =
          ((P : ℤ) - (m : ℤ) - 1) * (Nat.choose (P - 1) m : ℤ) * (Nat.choose Q (m + 1) : ℤ) +
          ((m : ℤ) + 1) * (Nat.choose (P - 1) m : ℤ) * (Nat.choose (Q + 1) (m + 2) : ℤ) := by
        have hsplit : ∀ s : ℕ,
            (((P : ℤ) + (s : ℤ) - (m : ℤ)) * ((Nat.choose (P - 1) m * Nat.choose s m : ℕ) : ℤ)) =
            (((P : ℤ) - (m : ℤ) - 1) * (Nat.choose (P - 1) m : ℤ)) * (Nat.choose s m : ℤ) +
            (Nat.choose (P - 1) m : ℤ) * (((s + 1) * Nat.choose s m : ℕ) : ℤ) := by
          intro s; push_cast; ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hs1 : (∑ s ∈ Finset.range Q, (Nat.choose s m : ℤ)) = (Nat.choose Q (m + 1) : ℤ) := by
          exact_mod_cast sum_range_choose_eq Q m
        have hs2 : (∑ s ∈ Finset.range Q, (((s + 1) * Nat.choose s m : ℕ) : ℤ)) =
            (((m + 1) * Nat.choose (Q + 1) (m + 2) : ℕ) : ℤ) := by
          exact_mod_cast sum_range_succ_mul_choose Q m
        rw [hs1, hs2]; push_cast; ring
      rw [hsum1, hsum2]
      have hP1 : (Nat.choose P (m + 1) : ℤ) =
          (Nat.choose (P - 1) (m + 1) : ℤ) + (Nat.choose (P - 1) m : ℤ) := by
        have hPeq : P = (P - 1) + 1 := by omega
        conv_lhs => rw [hPeq]
        rw [Nat.choose_succ_succ]
        push_cast; ring
      have hQ1 : (Nat.choose (Q + 1) (m + 2) : ℤ) =
          (Nat.choose Q (m + 2) : ℤ) + (Nat.choose Q (m + 1) : ℤ) := by
        rw [Nat.choose_succ_succ]
        push_cast; ring
      have hPsub : ((P - 1 : ℕ) : ℤ) = (P : ℤ) - 1 := Nat.cast_sub hP
      have hR1 : (((m : ℤ) + 2) * (Nat.choose (P - 1) (m + 2) : ℤ)) =
          ((P : ℤ) - 2 - (m : ℤ)) * (Nat.choose (P - 1) (m + 1) : ℤ) := by
        have h := choose_absorb_int (P - 1) (m + 1)
        rw [hPsub] at h; push_cast at h; linarith
      have hR2 : (((m : ℤ) + 1) * (Nat.choose (P - 1) (m + 1) : ℤ)) =
          ((P : ℤ) - 1 - (m : ℤ)) * (Nat.choose (P - 1) m : ℤ) := by
        have h := choose_absorb_int (P - 1) m
        rw [hPsub] at h; linarith
      have hR3 : ((Q : ℤ) + 1) * (Nat.choose Q (m + 1) : ℤ) =
          ((m : ℤ) + 2) * ((Nat.choose Q (m + 2) : ℤ) + (Nat.choose Q (m + 1) : ℤ)) := by
        have h := choose_upper_absorb_int Q (m + 1)
        rw [hQ1, Nat.cast_add, Nat.cast_one] at h; linarith
      push_cast
      rw [hP1, hQ1]
      linear_combination
        (Nat.choose Q (m + 2) : ℤ) * hR1 +
        (Nat.choose Q (m + 2) : ℤ) * hR2 +
        (Nat.choose (P - 1) (m + 1) : ℤ) * hR3

/-! ## 5. Main theorem: `descentPoly (skew3Row p q b) = W3Formula p q b` -/

/-- Exact coefficient formula for `descentPoly (skew3Row p q b hp hq hb)`. -/
theorem coeff_descentPoly_skew3Row (p q b : ℕ) (hp : b ≤ p) (hq : b ≤ q) (hb : 1 ≤ b) (k : ℕ) :
    (descentPoly (skew3Row p q b hp hq hb)).coeff k =
      if 1 ≤ k then
        (((p * Nat.choose p (k - 1) * Nat.choose (q + 1) k : ℕ) : ℤ) -
          (((p + q - b + 1) * Nat.choose (p + q - b + 1) (k - 1) * Nat.choose b k : ℕ) : ℤ))
      else 0 := by
  -- Step 1: Express the coefficient as the cardinality of `{T : SYT (skew3Row ...) | T.des = k}`.
  unfold descentPoly
  change (Polynomial.lcoeff ℤ k) (∑ T : SYT (skew3Row p q b hp hq hb), Polynomial.X ^ T.des) = _
  rw [map_sum]
  change ∑ T : SYT (skew3Row p q b hp hq hb), (Polynomial.X ^ T.des : Polynomial ℤ).coeff k = _
  have hsum_card : ∑ T : SYT (skew3Row p q b hp hq hb),
      (Polynomial.X ^ T.des : Polynomial ℤ).coeff k =
      (((Finset.univ : Finset (SYT (skew3Row p q b hp hq hb))).filter
        fun T ↦ T.des = k).card : ℤ) := by
    simp [Polynomial.coeff_X_pow, eq_comm, Finset.sum_boole]
  rw [hsum_card]
  -- Step 2: Transport along `syt3RowEquiv` and sum over `T₂ : SYT (skew2Row (q - b) b (p - b))`.
  have hcard_sigma :
      ((Finset.univ : Finset (SYT (skew3Row p q b hp hq hb))).filter fun T ↦ T.des = k).card =
      ∑ T₂ : SYT (skew2Row (q - b) b (p - b)),
        ((Finset.univ : Finset (Fin ((T₂.entry (lastRow0Cell p q b hp hq hb)).val + 1))).filter
          fun m ↦ (extendSYT T₂ m.val (Nat.le_of_lt_succ m.isLt)).des = k).card := by
    have hbij :
        ((Finset.univ : Finset (SYT (skew3Row p q b hp hq hb))).filter fun T ↦ T.des = k).card =
        ((Finset.univ : Finset (Σ T₂ : SYT (skew2Row (q - b) b (p - b)),
            Fin ((T₂.entry (lastRow0Cell p q b hp hq hb)).val + 1))).filter
          fun x ↦ (extendSYT x.1 x.2.val (Nat.le_of_lt_succ x.2.isLt)).des = k).card := by
      refine Finset.card_bij (fun T _ ↦ syt3RowEquiv p q b hp hq hb T) ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        have hinv : extendSYT (syt3RowEquiv p q b hp hq hb T).1
            (syt3RowEquiv p q b hp hq hb T).2.val
            (Nat.le_of_lt_succ (syt3RowEquiv p q b hp hq hb T).2.isLt) = T :=
          (syt3RowEquiv p q b hp hq hb).left_inv T
        rw [hinv]; exact hT
      · intro T₁ _ T₂ _ h
        exact (syt3RowEquiv p q b hp hq hb).injective h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨(syt3RowEquiv p q b hp hq hb).symm x, by simp [syt3RowEquiv, hx],
          (syt3RowEquiv p q b hp hq hb).apply_symm_apply x⟩
    rw [hbij]
    rw [← Finset.univ_sigma_univ, Finset.filter_sigma, Finset.card_sigma]
  rw [hcard_sigma]
  -- Step 3: Substitute `card_m_extendSYT_des` and re-index over valid `(t, v)` pairs.
  let validV (t : ℕ) : Finset (List Bool) :=
    (words (p - 1) (q - t)).filter fun v ↦ isValidAux (q - b) v = true
  let contrib (t : ℕ) (v : List Bool) : ℕ :=
    let d := listDes v
    let d₂ := d + if t = 0 then 0 else 1
    (if d₂ = k then d else 0) + (if d₂ + 1 = k then p + q - t - d else 0)
  have hsum_T2 :
      (∑ T₂ : SYT (skew2Row (q - b) b (p - b)),
        ((Finset.univ : Finset (Fin ((T₂.entry (lastRow0Cell p q b hp hq hb)).val + 1))).filter
          fun m ↦ (extendSYT T₂ m.val (Nat.le_of_lt_succ m.isLt)).des = k).card) =
      ∑ t ∈ Finset.range (q + 1), ∑ v ∈ validV t, contrib t v := by
    rw [← Finset.sum_sigma (Finset.range (q + 1)) validV (fun x ↦ contrib x.1 x.2)]
    refine Finset.sum_bij
      (fun T₂ _ ↦
        let r := (T₂.entry (lastRow0Cell p q b hp hq hb)).val
        ⟨(sytToWord T₂).length - 1 - r, (sytToWord T₂).take r⟩)
      ?_ ?_ ?_ ?_
    · intro T₂ _
      obtain ⟨_, ht_le, hv_mem, hv_val, _⟩ := sytToWord_lastRow0_spec T₂
      simp only [Finset.mem_sigma, Finset.mem_range, validV, Finset.mem_filter]
      exact ⟨by omega, hv_mem, hv_val⟩
    · intro T₁ _ T₂ _ heq
      obtain ⟨hu1, _, _, _, _⟩ := sytToWord_lastRow0_spec T₁
      obtain ⟨hu2, _, _, _, _⟩ := sytToWord_lastRow0_spec T₂
      have ht_eq : (sytToWord T₁).length - 1 - (T₁.entry (lastRow0Cell p q b hp hq hb)).val =
          (sytToWord T₂).length - 1 - (T₂.entry (lastRow0Cell p q b hp hq hb)).val :=
        congrArg Sigma.fst heq
      have hv_eq : (sytToWord T₁).take (T₁.entry (lastRow0Cell p q b hp hq hb)).val =
          (sytToWord T₂).take (T₂.entry (lastRow0Cell p q b hp hq hb)).val := by
        simpa using (Sigma.mk.inj_iff.mp heq).2
      have hu_eq : sytToWord T₁ = sytToWord T₂ := by rw [hu1, hu2, ht_eq, hv_eq]
      exact (syt2RowEquiv (q - b) b (p - b)).injective (Subtype.ext hu_eq)
    · intro x hx
      rcases x with ⟨t, v⟩
      simp only [Finset.mem_sigma, Finset.mem_range, validV, Finset.mem_filter] at hx
      rcases hx with ⟨ht_lt, hv_mem, hv_val⟩
      have ht_le : t ≤ q := by omega
      let u := v ++ false :: List.replicate t true
      have hv_cnt := (mem_words_iff v (p - 1) (q - t)).mp hv_mem
      have hu_mem : u ∈ words (b + (p - b)) ((q - b) + b) := by
        rw [mem_words_iff]
        simp only [u, List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
          show (false == true) = false by rfl, Bool.false_eq_true, add_zero,
          List.count_replicate, show (true == false) = false by rfl]
        omega
      have hu_val : isValidAux (q - b) u = true := by
        rw [isValidAux_append_false_replicate_true hp hq hb ht_le hv_mem]; exact hv_val
      let T₂ := wordToSYT u hu_mem hu_val
      have hsw : sytToWord T₂ = u :=
        congrArg Subtype.val ((syt2RowEquiv (q - b) b (p - b)).apply_symm_apply
          ⟨u, Finset.mem_filter.mpr ⟨hu_mem, hu_val⟩⟩)
      obtain ⟨hu_decomp, _, _, _, _⟩ := sytToWord_lastRow0_spec T₂
      rw [hsw] at hu_decomp
      have hlen_u : u.length = v.length + 1 + t := by simp [u]; omega
      let r := (T₂.entry (lastRow0Cell p q b hp hq hb)).val
      have hr_lt : r < u.length := by
        have := (T₂.entry (lastRow0Cell p q b hp hq hb)).isLt
        have hu_l : u.length = (skew2Row (q - b) b (p - b)).size := by
          rw [← hsw]; simp [sytToWord]
        omega
      have hr_eq : r = v.length := by
        have hu_at_r : u[r]? = some false := by
          have h := congrArg (fun l : List Bool ↦ l[r]?) hu_decomp
          have hl_take : (u.take r).length = r := by simp [List.length_take]; omega
          have h2 : (u.take r ++ false :: List.replicate (u.length - 1 - r) true)[r]? =
              some false := by
            rw [List.getElem?_append_right (by omega), hl_take, Nat.sub_self]; rfl
          rw [h, h2]
        have hr_le : r ≤ v.length := by
          by_contra hgt
          push Not at hgt
          have hget : u[r]? = some true := by
            dsimp only [u]
            rw [List.getElem?_append_right (by omega),
              show r - v.length = (r - v.length - 1) + 1 by omega]
            simp only [List.getElem?_cons_succ, List.getElem?_replicate,
              show r - v.length - 1 < t by omega, ↓reduceIte]
          rw [hu_at_r] at hget; cases hget
        have hv_le : v.length ≤ r := by
          by_contra hgt
          push Not at hgt
          have hu_at_vl : u[v.length]? = some false := by
            dsimp only [u]
            rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
          have h := congrArg (fun l : List Bool ↦ l[v.length]?) hu_decomp
          have hl_take : (u.take r).length = r := by simp [List.length_take]; omega
          have h2 : (u.take r ++ false :: List.replicate (u.length - 1 - r) true)[v.length]? =
              some true := by
            rw [List.getElem?_append_right (by omega), hl_take,
              show v.length - r = (v.length - r - 1) + 1 by omega]
            simp only [List.getElem?_cons_succ, List.getElem?_replicate,
              show v.length - r - 1 < u.length - 1 - r by omega, ↓reduceIte]
          rw [hu_at_vl, h2] at h; cases h
        omega
      refine ⟨T₂, Finset.mem_univ T₂, ?_⟩
      apply Sigma.ext
      · dsimp only
        rw [hsw]; change u.length - 1 - r = t; omega
      · refine heq_of_eq ?_
        dsimp only
        rw [hsw]; change u.take r = v
        rw [hr_eq]; simp [u]
    · intro T₂ _
      exact card_m_extendSYT_des T₂ k
  rw [hsum_T2]
  -- Step 4: Evaluate the inner sum over `v ∈ validV t` using `card_valid_v_des_int`.
  have hinner : ∀ t ∈ Finset.range (q + 1),
      ((∑ v ∈ validV t, contrib t v : ℕ) : ℤ) =
        if t = 0 then
          (k : ℤ) * (((validV 0).filter fun v ↦ listDes v = k).card : ℤ) +
          if 1 ≤ k then
            (((p : ℤ) + (q : ℤ) - ((k - 1 : ℕ) : ℤ)) *
              (((validV 0).filter fun v ↦ listDes v = k - 1).card : ℤ))
          else 0
        else
          (if 1 ≤ k then
            (((k - 1 : ℕ) : ℤ) * (((validV t).filter fun v ↦ listDes v = k - 1).card : ℤ))
          else 0) +
          (if 2 ≤ k then
            (((p : ℤ) + ((q - t : ℕ) : ℤ) - ((k - 2 : ℕ) : ℤ)) *
              (((validV t).filter fun v ↦ listDes v = k - 2).card : ℤ))
          else 0) := by
    intro t ht
    have ht_le : t ≤ q := by rw [Finset.mem_range] at ht; omega
    have hsplit : ∑ v ∈ validV t, contrib t v =
        (∑ v ∈ validV t, if (listDes v + if t = 0 then 0 else 1) = k then listDes v else 0) +
        (∑ v ∈ validV t,
          if (listDes v + if t = 0 then 0 else 1) + 1 = k then p + q - t - listDes v else 0) := by
      simp only [contrib, Finset.sum_add_distrib]
    have hd_le_v : ∀ v ∈ validV t, listDes v ≤ p + q - t := by
      intro v hv
      have hcnt := (mem_words_iff v (p - 1) (q - t)).mp (Finset.mem_filter.mp hv).1
      have hlen := list_bool_len_eq_count_add v
      have hdl := listDes_le_length v
      omega
    rw [hsplit]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [↓reduceIte, add_zero, Nat.sub_zero]
      have h1 : (∑ v ∈ validV 0, if listDes v = k then listDes v else 0) =
          k * ((validV 0).filter fun v ↦ listDes v = k).card := by
        rw [← Finset.sum_filter]
        calc ∑ v ∈ (validV 0).filter (fun v ↦ listDes v = k), listDes v
            = ∑ _v ∈ (validV 0).filter (fun v ↦ listDes v = k), k :=
              Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
          _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : ((∑ v ∈ validV 0, if listDes v + 1 = k then p + q - listDes v else 0 : ℕ) : ℤ) =
          if 1 ≤ k then
            ((p : ℤ) + (q : ℤ) - ((k - 1 : ℕ) : ℤ)) *
              (((validV 0).filter fun v ↦ listDes v = k - 1).card : ℤ)
          else 0 := by
        by_cases hk1 : 1 ≤ k
        · simp only [hk1, ↓reduceIte]
          have hfilt_eq : ((validV 0).filter fun v ↦ listDes v + 1 = k) =
              ((validV 0).filter fun v ↦ listDes v = k - 1) := by
            ext v; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hv, h⟩ <;> exact ⟨hv, by omega⟩
          rw [← Finset.sum_filter, hfilt_eq]
          by_cases hne : ((validV 0).filter fun v ↦ listDes v = k - 1) = ∅
          · simp [hne]
          · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            have hle_k : k - 1 ≤ p + q := by
              have h1 := hd_le_v v₀ (Finset.mem_filter.mp hv₀).1
              have h2 := (Finset.mem_filter.mp hv₀).2
              omega
            have hsum_eq : ∑ v ∈ (validV 0).filter (fun v ↦ listDes v = k - 1), (p + q - listDes v) =
                (p + q - (k - 1)) * ((validV 0).filter fun v ↦ listDes v = k - 1).card := by
              calc ∑ v ∈ (validV 0).filter (fun v ↦ listDes v = k - 1), (p + q - listDes v)
                  = ∑ _v ∈ (validV 0).filter (fun v ↦ listDes v = k - 1), (p + q - (k - 1)) :=
                    Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
                _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            rw [hsum_eq]; push_cast [Nat.cast_sub hle_k]; ring
        · simp only [hk1, ↓reduceIte]
          have h0 : ∑ v ∈ validV 0, (if listDes v + 1 = k then p + q - listDes v else 0) = 0 :=
            Finset.sum_eq_zero fun v _ ↦ by simp [show listDes v + 1 ≠ k by omega]
          simp [h0]
      rw [Nat.cast_add, h1, h2]; push_cast; ring
    · simp only [ht0, ↓reduceIte]
      have h1 : ((∑ v ∈ validV t, if listDes v + 1 = k then listDes v else 0 : ℕ) : ℤ) =
          if 1 ≤ k then
            ((k - 1 : ℕ) : ℤ) * (((validV t).filter fun v ↦ listDes v = k - 1).card : ℤ)
          else 0 := by
        by_cases hk1 : 1 ≤ k
        · simp only [hk1, ↓reduceIte]
          have hfilt_eq : ((validV t).filter fun v ↦ listDes v + 1 = k) =
              ((validV t).filter fun v ↦ listDes v = k - 1) := by
            ext v; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hv, h⟩ <;> exact ⟨hv, by omega⟩
          rw [← Finset.sum_filter, hfilt_eq]
          have hsum_eq : ∑ v ∈ (validV t).filter (fun v ↦ listDes v = k - 1), listDes v =
              (k - 1) * ((validV t).filter fun v ↦ listDes v = k - 1).card := by
            calc ∑ v ∈ (validV t).filter (fun v ↦ listDes v = k - 1), listDes v
                = ∑ _v ∈ (validV t).filter (fun v ↦ listDes v = k - 1), (k - 1) :=
                  Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
              _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          rw [hsum_eq]; push_cast; ring
        · simp only [hk1, ↓reduceIte]
          have h0 : ∑ v ∈ validV t, (if listDes v + 1 = k then listDes v else 0) = 0 :=
            Finset.sum_eq_zero fun v _ ↦ by simp [show listDes v + 1 ≠ k by omega]
          simp [h0]
      have h2 : ((∑ v ∈ validV t, if listDes v + 1 + 1 = k then p + q - t - listDes v else 0 : ℕ) : ℤ) =
          if 2 ≤ k then
            ((p : ℤ) + ((q - t : ℕ) : ℤ) - ((k - 2 : ℕ) : ℤ)) *
              (((validV t).filter fun v ↦ listDes v = k - 2).card : ℤ)
          else 0 := by
        by_cases hk2 : 2 ≤ k
        · simp only [hk2, ↓reduceIte]
          have hfilt_eq : ((validV t).filter fun v ↦ listDes v + 1 + 1 = k) =
              ((validV t).filter fun v ↦ listDes v = k - 2) := by
            ext v; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hv, h⟩ <;> exact ⟨hv, by omega⟩
          rw [← Finset.sum_filter, hfilt_eq]
          by_cases hne : ((validV t).filter fun v ↦ listDes v = k - 2) = ∅
          · simp [hne]
          · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            have hle_k : k - 2 ≤ p + q - t := by
              have h1 := hd_le_v v₀ (Finset.mem_filter.mp hv₀).1
              have h2 := (Finset.mem_filter.mp hv₀).2
              omega
            have hsum_eq : ∑ v ∈ (validV t).filter (fun v ↦ listDes v = k - 2),
                (p + q - t - listDes v) =
                (p + q - t - (k - 2)) * ((validV t).filter fun v ↦ listDes v = k - 2).card := by
              calc ∑ v ∈ (validV t).filter (fun v ↦ listDes v = k - 2), (p + q - t - listDes v)
                  = ∑ _v ∈ (validV t).filter (fun v ↦ listDes v = k - 2), (p + q - t - (k - 2)) :=
                    Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
                _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            rw [hsum_eq]
            have hpqt : p + q - t = p + (q - t) := by omega
            rw [hpqt]
            have hle_k' : k - 2 ≤ p + (q - t) := by omega
            push_cast [Nat.cast_sub hle_k']; ring
        · simp only [hk2, ↓reduceIte]
          have h0 : ∑ v ∈ validV t, (if listDes v + 1 + 1 = k then p + q - t - listDes v else 0) = 0 :=
            Finset.sum_eq_zero fun v _ ↦ by simp [show listDes v + 1 + 1 ≠ k by omega]
          simp [h0]
      rw [Nat.cast_add, h1, h2]
  -- Step 5: Split the `t ∈ range (q + 1)` sum into `F_term p q k - F_term (p + q - b + 1) (b - 1) k`.
  rw [Nat.cast_sum, Finset.sum_congr rfl hinner]
  have hfilter_eq : ∀ t d,
      ((validV t).filter fun v ↦ listDes v = d) =
      ((words (p - 1) (q - t)).filter fun v ↦ isValidAux (q - b) v = true ∧ listDes v = d) := by
    intro t d; ext v; simp [validV, and_assoc]
  rw [Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.succ_ne_zero, hfilter_eq]
  rw [card_valid_v_des_int hp hq hb (Nat.zero_le q) k,
    card_valid_v_des_int hp hq hb (Nat.zero_le q) (k - 1)]
  simp only [show 0 < b by omega, ↓reduceIte, Nat.sub_zero]
  have htail :
      ∑ t ∈ Finset.range q,
        ((if 1 ≤ k then
            ((k - 1 : ℕ) : ℤ) *
              (((words (p - 1) (q - (t + 1))).filter fun v ↦
                  isValidAux (q - b) v = true ∧ listDes v = k - 1).card : ℤ)
          else 0) +
         (if 2 ≤ k then
            ((p : ℤ) + ((q - (t + 1) : ℕ) : ℤ) - ((k - 2 : ℕ) : ℤ)) *
              (((words (p - 1) (q - (t + 1))).filter fun v ↦
                  isValidAux (q - b) v = true ∧ listDes v = k - 2).card : ℤ)
          else 0)) =
      (∑ s ∈ Finset.range q,
        ((if 1 ≤ k then
            ((k - 1 : ℕ) : ℤ) * ((Nat.choose (p - 1) (k - 1) * Nat.choose s (k - 1) : ℕ) : ℤ)
          else 0) +
         (if 2 ≤ k then
            ((p : ℤ) + (s : ℤ) - ((k - 2 : ℕ) : ℤ)) *
              ((Nat.choose (p - 1) (k - 2) * Nat.choose s (k - 2) : ℕ) : ℤ)
          else 0))) -
      (∑ s ∈ Finset.range (b - 1),
        ((if 1 ≤ k then
            ((k - 1 : ℕ) : ℤ) *
              ((Nat.choose (p + q - b) (k - 1) * Nat.choose s (k - 1) : ℕ) : ℤ)
          else 0) +
         (if 2 ≤ k then
            (((p + q - b + 1 : ℕ) : ℤ) + (s : ℤ) - ((k - 2 : ℕ) : ℤ)) *
              ((Nat.choose (p + q - b) (k - 2) * Nat.choose s (k - 2) : ℕ) : ℤ)
          else 0))) := by
    have hstep : ∀ t ∈ Finset.range q,
        ((if 1 ≤ k then
            ((k - 1 : ℕ) : ℤ) *
              (((words (p - 1) (q - (t + 1))).filter fun v ↦
                  isValidAux (q - b) v = true ∧ listDes v = k - 1).card : ℤ)
          else 0) +
         (if 2 ≤ k then
            ((p : ℤ) + ((q - (t + 1) : ℕ) : ℤ) - ((k - 2 : ℕ) : ℤ)) *
              (((words (p - 1) (q - (t + 1))).filter fun v ↦
                  isValidAux (q - b) v = true ∧ listDes v = k - 2).card : ℤ)
          else 0)) =
        ((if 1 ≤ k then
            ((k - 1 : ℕ) : ℤ) *
              ((Nat.choose (p - 1) (k - 1) * Nat.choose (q - 1 - t) (k - 1) : ℕ) : ℤ)
          else 0) +
         (if 2 ≤ k then
            ((p : ℤ) + ((q - 1 - t : ℕ) : ℤ) - ((k - 2 : ℕ) : ℤ)) *
              ((Nat.choose (p - 1) (k - 2) * Nat.choose (q - 1 - t) (k - 2) : ℕ) : ℤ)
          else 0)) -
        if t < b - 1 then
          ((if 1 ≤ k then
              ((k - 1 : ℕ) : ℤ) *
                ((Nat.choose (p + q - b) (k - 1) * Nat.choose (b - 2 - t) (k - 1) : ℕ) : ℤ)
            else 0) +
           (if 2 ≤ k then
              (((p + q - b + 1 : ℕ) : ℤ) + ((b - 2 - t : ℕ) : ℤ) - ((k - 2 : ℕ) : ℤ)) *
                ((Nat.choose (p + q - b) (k - 2) * Nat.choose (b - 2 - t) (k - 2) : ℕ) : ℤ)
            else 0))
        else 0 := by
      intro t ht
      rw [Finset.mem_range] at ht
      rw [card_valid_v_des_int hp hq hb (by omega) (k - 1),
        card_valid_v_des_int hp hq hb (by omega) (k - 2)]
      have hqt : q - (t + 1) = q - 1 - t := by omega
      have hbt : b - 1 - (t + 1) = b - 2 - t := by omega
      have hiff : (t + 1 < b) ↔ (t < b - 1) := by omega
      rw [hqt, hbt]
      by_cases hlt : t < b - 1
      · have hlt' : t + 1 < b := hiff.mpr hlt
        simp only [hlt, hlt', ↓reduceIte]
        have hcoef : (p : ℤ) + ((q - 1 - t : ℕ) : ℤ) =
            ((p + q - b + 1 : ℕ) : ℤ) + ((b - 2 - t : ℕ) : ℤ) := by omega
        rw [hcoef]
        by_cases hk1 : 1 ≤ k <;> by_cases hk2 : 2 ≤ k <;> simp [hk1, hk2] <;> ring
      · have hlt' : ¬ (t + 1 < b) := by omega
        simp only [hlt, hlt', ↓reduceIte, sub_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_bij (fun t _ ↦ q - 1 - t)
        (fun t ht ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at ht; omega))
        (fun t₁ ht₁ t₂ ht₂ h ↦ by rw [Finset.mem_range] at ht₁ ht₂; omega)
        (fun s hs ↦ ⟨q - 1 - s, Finset.mem_range.mpr (by rw [Finset.mem_range] at hs; omega),
          by rw [Finset.mem_range] at hs; omega⟩)
        (fun _ _ ↦ rfl)
    · rw [← Finset.sum_filter]
      have hfilt_b : (Finset.range q).filter (· < b - 1) = Finset.range (b - 1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt_b]
      exact Finset.sum_bij (fun t _ ↦ b - 2 - t)
        (fun t ht ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at ht; omega))
        (fun t₁ ht₁ t₂ ht₂ h ↦ by rw [Finset.mem_range] at ht₁ ht₂; omega)
        (fun s hs ↦ ⟨b - 2 - s, Finset.mem_range.mpr (by rw [Finset.mem_range] at hs; omega),
          by rw [Finset.mem_range] at hs; omega⟩)
        (fun _ _ ↦ rfl)
  rw [htail]
  have hF_diff :
      (∑ s ∈ Finset.range q,
          ((if 1 ≤ k then
              ((k - 1 : ℕ) : ℤ) * ((Nat.choose (p - 1) (k - 1) * Nat.choose s (k - 1) : ℕ) : ℤ)
            else 0) +
           (if 2 ≤ k then
              ((p : ℤ) + (s : ℤ) - ((k - 2 : ℕ) : ℤ)) *
                ((Nat.choose (p - 1) (k - 2) * Nat.choose s (k - 2) : ℕ) : ℤ)
            else 0))) -
        (∑ s ∈ Finset.range (b - 1),
          ((if 1 ≤ k then
              ((k - 1 : ℕ) : ℤ) *
                ((Nat.choose (p + q - b) (k - 1) * Nat.choose s (k - 1) : ℕ) : ℤ)
            else 0) +
           (if 2 ≤ k then
              (((p + q - b + 1 : ℕ) : ℤ) + (s : ℤ) - ((k - 2 : ℕ) : ℤ)) *
                ((Nat.choose (p + q - b) (k - 2) * Nat.choose s (k - 2) : ℕ) : ℤ)
            else 0))) +
        ((k : ℤ) *
            (((Nat.choose (p - 1) k * Nat.choose q k : ℕ) : ℤ) -
              ((Nat.choose (b - 1) k * Nat.choose (p + q - b) k : ℕ) : ℤ)) +
          if 1 ≤ k then
            ((p : ℤ) + (q : ℤ) - ((k - 1 : ℕ) : ℤ)) *
              (((Nat.choose (p - 1) (k - 1) * Nat.choose q (k - 1) : ℕ) : ℤ) -
                ((Nat.choose (b - 1) (k - 1) * Nat.choose (p + q - b) (k - 1) : ℕ) : ℤ))
          else 0) =
      F_term p q k - F_term (p + q - b + 1) (b - 1) k := by
    unfold F_term
    have hL1 : p + q - b + 1 - 1 = p + q - b := by omega
    have hPQ : (p : ℤ) + (q : ℤ) = ((p + q - b + 1 : ℕ) : ℤ) + ((b - 1 : ℕ) : ℤ) := by omega
    rw [hL1, ← hPQ]
    by_cases hk1 : 1 ≤ k
    · simp only [hk1, ↓reduceIte]
      have hc1 : ((Nat.choose (b - 1) k * Nat.choose (p + q - b) k : ℕ) : ℤ) =
          ((Nat.choose (p + q - b) k * Nat.choose (b - 1) k : ℕ) : ℤ) := by
        rw [mul_comm]
      have hc2 : ((Nat.choose (b - 1) (k - 1) * Nat.choose (p + q - b) (k - 1) : ℕ) : ℤ) =
          ((Nat.choose (p + q - b) (k - 1) * Nat.choose (b - 1) (k - 1) : ℕ) : ℤ) := by
        rw [mul_comm]
      rw [hc1, hc2]; ring
    · simp only [hk1, ↓reduceIte, add_zero]
      have hc1 : ((Nat.choose (b - 1) k * Nat.choose (p + q - b) k : ℕ) : ℤ) =
          ((Nat.choose (p + q - b) k * Nat.choose (b - 1) k : ℕ) : ℤ) := by
        rw [mul_comm]
      rw [hc1]; ring
  rw [hF_diff, F_term_eq p q k (by omega), F_term_eq (p + q - b + 1) (b - 1) k (by omega)]
  have hb1 : b - 1 + 1 = b := by omega
  rw [hb1]
  by_cases hk1 : 1 ≤ k <;> simp [hk1]

/-- **Exact 3-row `SYT` bridge (`prop:3row-formula`)**: for all `1 ≤ b ≤ min p q`, the ordinary
descent polynomial of `skew3Row p q b hp hq hb` equals `Open100.Open012Ext.W3Formula p q b`. -/
theorem descentPoly_skew3Row_eq (p q b : ℕ) (hp : b ≤ p) (hq : b ≤ q) (hb : 1 ≤ b) :
    Open100.Open012.descentPoly (skew3Row p q b hp hq hb) =
      Open100.Open012Ext.W3Formula p q b := by
  ext k
  rw [coeff_descentPoly_skew3Row p q b hp hq hb k]
  unfold W3Formula
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hk : k ∈ Finset.Icc 1 (p + 1)
  · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Finset.sum_ite_eq (Finset.Icc 1 (p + 1)) k]
    simp [hk, hk1]
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      simp [show k ≠ j from fun h ↦ hk (h ▸ hj)]]
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hlt1 | hgt
    · simp [show ¬ (1 ≤ k) by omega]
    · simp only [show 1 ≤ k by omega, ↓reduceIte]
      have hc1 : Nat.choose p (k - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hc2 : Nat.choose b k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc1, hc2]

/-! ## 6. `SYT`-linked 3-row counterexamples to real-rootedness -/

theorem skew3Row_17_17_11_lam :
    (skew3Row 9 11 3 (by omega) (by omega) (by omega)).lam = [17, 17, 11] := rfl

theorem skew3Row_17_17_11_mu :
    (skew3Row 9 11 3 (by omega) (by omega) (by omega)).mu = [16, 8, 0] := rfl

theorem skew3Row_17_17_11_size :
    (skew3Row 9 11 3 (by omega) (by omega) (by omega)).size = 21 := by
  rw [size_skew3Row]

/-- **`SYT`-linked `n = 21` 3-row counterexample**:
`¬ RealRooted (descentPoly (skew3Row 9 11 3 ...))`, where
`skew3Row 9 11 3 = (17, 17, 11) / (16, 8)`. -/
theorem not_realRooted_skew3Row_17_17_11 :
    ¬ RealRooted (descentPoly (skew3Row 9 11 3 (by omega) (by omega) (by omega))) := by
  rw [descentPoly_skew3Row_eq]
  exact not_realRooted_W3_17_17_11

/-- **`SYT`-linked infinite 3-row family (`p = 7, b = 3`, `q ≥ 42`)**. -/
theorem not_realRooted_skew3Row_7_3 (q : ℕ) (hq : 42 ≤ q) :
    ¬ RealRooted (descentPoly (skew3Row 7 q 3 (by omega) (by omega) (by omega))) := by
  rw [descentPoly_skew3Row_eq]
  exact not_realRooted_W3_7_3 q hq

/-- **`SYT`-linked infinite 3-row family (`p = 6, b = 3`, `q ≥ 47`)**. -/
theorem not_realRooted_skew3Row_6_3 (q : ℕ) (hq : 47 ≤ q) :
    ¬ RealRooted (descentPoly (skew3Row 6 q 3 (by omega) (by omega) (by omega))) := by
  rw [descentPoly_skew3Row_eq]
  exact not_realRooted_W3_6_3 q hq

end Open100.Open012Extensions
