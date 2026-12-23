import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# OPEN-065 — Maximum exact en dimensions 2 à 8 et terme de second ordre

Formalisation fidèle de `problems/OPEN-065/exact.md`, `certificate.py` et `bounds.md` :
1. Partition antipodale du cube `{±1}ⁿ` (`HalfSignVec n`), bornes supérieure et
   inférieure exactes, orthogonalité des coordonnées, borne `‖∑_{x∈S} x‖₂ ≤ √(Hm)`
   et corollaire `M_n ≤ √n`.
2. Maxima exacts `M_2 = √2` et `M_3 = (√3 + √2) / 2`.
3. Théorie de la domination (sommation par parties, caractérisation par sous-ensembles,
   récurrence sur la dimension du cube) et certificat entier vérifié **dans le noyau
   Lean par `decide`** (zéro `native_decide`, zéro `axiom`, zéro `sorry`) pour le
   cube de dimension 7 jusqu'à `m = 23`.
4. Borne affine `L_7(m) = 2(16 - m) + 2√3(m - 8)` sur `[0, ∞)` (exactitude à `m ≤ 23`
   par certificat + concavité `8√m ≤ L_7(m)` pour `m ≥ 24`), réduction aux dimensions
   `n = 4, 5, 6, 7`, construction optimale pour `4 ≤ n ≤ 8`, et théorèmes exacts
   `M_4 = √3`, `M_5 = (3√3 + 2)/4`, `M_6 = (√3 + 2)/2`, `M_7 = (√3 + 6)/4`.
   *Note d'honnêteté scientifique sur `n = 8`* : la note `exact.md` affirme que la
   borne `M_n ≤ √n` suffit pour `n = 2, 8`, ce qui est une coquille (`√8 = 2√2 > 2`).
   Nous prouvons inconditionnellement `M_8 ≥ 2` (matrice témoin explicite),
   `M_8 ≤ 2√2` (borne générale `M_n ≤ √n`), et le théorème conditionnel `M_8 = 2`
   sous l'hypothèse de la borne affine en dimension 8 (`‖∑_{x∈S} x‖₂ ≤ 2(32-m) + 2√3(m-16)`).
5. Terme de second ordre (`bounds.md`) : inégalités de translation de la queue gaussienne
   `Q(b + u/b) ≤ e^{-u} Q(b)` et `Q(b - u/b) ≥ e^{u - u²/(2b²)} Q(b)`, borne intégrale
   `∫₀^∞ n Q(b + u/b) du ≤ 1`, développement asymptotique `b_n² = 2 log n - log log n - log π + o(1)`
   (depuis Mills), corollaire pour `M_n²`, borne supérieure conditionnelle sous Pinelis,
   exposant de Chernoff du chi-deux `(1 - 2t)^{-n/2} e^{-tns} = e^{-n(s-1-log s)/2}`,
   étape de Cauchy–Schwarz pour la minoration, et majoration exponentielle de la queue gauche.
-/

namespace Open100.Open065

open scoped BigOperators

section CubeBasics

/-- Vecteur de signes `ε ∈ {±1}ⁿ`, encodé par `Fin n → Bool`. -/
abbrev SignVec (n : ℕ) := Fin n → Bool

def signVal (b : Bool) : ℝ := if b then 1 else -1

def signInt (b : Bool) : ℤ := if b then 1 else -1

lemma signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by cases b <;> norm_num [signVal]

lemma signVal_neg (b : Bool) : signVal (!b) = -signVal b := by cases b <;> simp [signVal]

lemma signVal_eq_cast (b : Bool) : signVal b = (signInt b : ℝ) := by cases b <;> simp [signVal, signInt]

lemma signVal_mul (a b : Bool) : signVal a * signVal b = signVal (a == b) := by
  cases a <;> cases b <;> norm_num [signVal]

def dot {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ j, a j * b j

def rowNormSq {n : ℕ} (a : Fin n → ℝ) : ℝ := ∑ j, a j ^ 2

noncomputable def vecNorm {n : ℕ} (a : Fin n → ℝ) : ℝ := √(rowNormSq a)

lemma rowNormSq_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ rowNormSq a :=
  Finset.sum_nonneg fun j _ => sq_nonneg (a j)

lemma vecNorm_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ vecNorm a := Real.sqrt_nonneg _

lemma vecNorm_sq {n : ℕ} (a : Fin n → ℝ) : vecNorm a ^ 2 = rowNormSq a :=
  Real.sq_sqrt (rowNormSq_nonneg a)

lemma dot_comm {n : ℕ} (a b : Fin n → ℝ) : dot a b = dot b a := by
  simp only [dot, mul_comm]

lemma dot_self {n : ℕ} (a : Fin n → ℝ) : dot a a = rowNormSq a := by
  simp only [dot, rowNormSq, sq]

lemma dot_le_vecNorm_mul {n : ℕ} (a b : Fin n → ℝ) : dot a b ≤ vecNorm a * vecNorm b := by
  have hcs : dot a b ^ 2 ≤ rowNormSq a * rowNormSq b :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hmul : (vecNorm a * vecNorm b) ^ 2 = rowNormSq a * rowNormSq b := by
    rw [mul_pow, vecNorm_sq, vecNorm_sq]
  have hnn : 0 ≤ vecNorm a * vecNorm b := mul_nonneg (vecNorm_nonneg a) (vecNorm_nonneg b)
  nlinarith [sq_nonneg (dot a b - vecNorm a * vecNorm b)]

lemma dot_le_vecNorm_of_unit {n : ℕ} {a b : Fin n → ℝ} (ha : rowNormSq a = 1) :
    dot a b ≤ vecNorm b := by
  have h := dot_le_vecNorm_mul a b
  rw [vecNorm, ha, Real.sqrt_one, one_mul] at h
  exact h

/-- Matrice réelle carrée `n × n` à lignes unitaires. -/
def UnitRowMat (n : ℕ) := { A : Fin n → Fin n → ℝ // ∀ i, rowNormSq (A i) = 1 }

/-- Produit matrice-vecteur `A ε`. -/
def matVec {n : ℕ} (A : Fin n → Fin n → ℝ) (ε : SignVec n) (i : Fin n) : ℝ :=
  dot (A i) (fun j => signVal (ε j))

/-- Norme `ℓ∞` d'un vecteur de `ℝⁿ` (`n ≥ 1`). -/
def maxAbsCoord {n : ℕ} [NeZero n] (v : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i => |v i|)

lemma abs_le_maxAbsCoord {n : ℕ} [NeZero n] (v : Fin n → ℝ) (i : Fin n) :
    |v i| ≤ maxAbsCoord v :=
  Finset.le_sup' (f := fun i => |v i|) (Finset.mem_univ i)

lemma exists_maxAbsCoord {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    ∃ i : Fin n, |v i| = maxAbsCoord v := by
  rcases Finset.exists_mem_eq_sup' (s := Finset.univ) ⟨0, Finset.mem_univ _⟩ (fun i => |v i|) with
    ⟨i, _, hi⟩
  exact ⟨i, hi.symm⟩

lemma maxAbsCoord_neg {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    maxAbsCoord (-v) = maxAbsCoord v := by
  simp [maxAbsCoord]

/-- Espérance `E‖A ε‖∞` pour `ε` uniforme sur `{±1}ⁿ`. -/
noncomputable def expectedNormInf {n : ℕ} [NeZero n] (A : Fin n → Fin n → ℝ) : ℝ :=
  ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ ε : SignVec n, maxAbsCoord (matVec A ε)

/-- Représentants d'une moitié du cube : `ε 0 = true` (cardinal `H = 2^{n-1}`). -/
abbrev HalfSignVec (n : ℕ) [NeZero n] := { ε : SignVec n // ε 0 = true }

lemma card_halfSignVec (n : ℕ) [NeZero n] :
    Fintype.card (HalfSignVec n) = 2 ^ (n - 1) := by
  have hcard_full : Fintype.card (SignVec n) = 2 ^ n := by
    simp [SignVec]
  let f : SignVec n ≃ HalfSignVec n ⊕ HalfSignVec n :=
    { toFun := fun ε =>
        if h : ε 0 = true then Sum.inl ⟨ε, h⟩
        else Sum.inr ⟨fun j => !(ε j), by cases h0 : ε 0 <;> simp_all⟩
      invFun := fun s =>
        match s with
        | Sum.inl x => x.1
        | Sum.inr x => fun j => !(x.1 j)
      left_inv := by
        intro ε
        by_cases h : ε 0 = true
        · simp [h]
        · simp [h]
      right_inv := by
        rintro (⟨ε, h⟩ | ⟨ε, h⟩)
        · simp [h]
        · simp [h] }
  have hsum : Fintype.card (HalfSignVec n) + Fintype.card (HalfSignVec n) = 2 ^ n := by
    have := Fintype.card_congr f
    simp [hcard_full] at this
    exact this.symm
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    omega
  omega

/-- Symétrie antipodale : `E‖A ε‖∞` est la moyenne sur les `H = 2^{n-1}` représentants. -/
lemma expectedNormInf_eq_half {n : ℕ} [NeZero n] (A : Fin n → Fin n → ℝ) :
    expectedNormInf A =
      ((2 ^ (n - 1) : ℕ) : ℝ)⁻¹ * ∑ x : HalfSignVec n, maxAbsCoord (matVec A x.1) := by
  let g : HalfSignVec n → SignVec n := fun x => fun j => !(x.1 j)
  have hsplit : ∑ ε : SignVec n, maxAbsCoord (matVec A ε) =
      2 * ∑ x : HalfSignVec n, maxAbsCoord (matVec A x.1) := by
    let e : HalfSignVec n ⊕ HalfSignVec n ≃ SignVec n :=
      { toFun := fun s => match s with | Sum.inl x => x.1 | Sum.inr x => g x
        invFun := fun ε =>
          if h : ε 0 = true then Sum.inl ⟨ε, h⟩
          else Sum.inr ⟨fun j => !(ε j), by cases h0 : ε 0 <;> simp_all⟩
        left_inv := by
          rintro (⟨ε, h⟩ | ⟨ε, h⟩)
          · simp [h]
          · simp [g, h]
        right_inv := by
          intro ε
          by_cases h : ε 0 = true
          · simp [h]
          · simp [g, h] }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hneg : ∀ x : HalfSignVec n, maxAbsCoord (matVec A (e (Sum.inr x))) = maxAbsCoord (matVec A x.1) := by
      intro x
      have : matVec A (g x) = -matVec A x.1 := by
        ext i; simp [matVec, dot, g, signVal_neg]
      change maxAbsCoord (matVec A (g x)) = maxAbsCoord (matVec A x.1)
      rw [this, maxAbsCoord_neg]
    have hpos : ∀ x : HalfSignVec n, maxAbsCoord (matVec A (e (Sum.inl x))) = maxAbsCoord (matVec A x.1) :=
      fun _ => rfl
    simp_rw [hpos, hneg]
    ring
  unfold expectedNormInf
  rw [hsplit]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hpow : (2 ^ n : ℕ) = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    exact Nat.mul_comm _ _
  rw [hpow, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

/-- Somme vectorielle orientée d'une classe `S ⊆ HalfSignVec n`. -/
def classSum {n : ℕ} [NeZero n] (S : Finset (HalfSignVec n)) (σ : HalfSignVec n → Bool)
    (j : Fin n) : ℝ :=
  ∑ x ∈ S, signVal (σ x) * signVal (x.1 j)

/-- Borne supérieure par partition orientée du demi-cube. -/
theorem partition_upper_bound {n : ℕ} [NeZero n] (A : UnitRowMat n) :
    ∃ (S : Fin n → Finset (HalfSignVec n)) (σ : HalfSignVec n → Bool),
      (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂)) ∧
      (∀ x : HalfSignVec n, ∃ i, x ∈ S i) ∧
      ((2 ^ (n - 1) : ℕ) : ℝ) * expectedNormInf A.1 ≤ ∑ i : Fin n, vecNorm (classSum (S i) σ) := by
  classical
  let assign : HalfSignVec n → Fin n := fun x => (exists_maxAbsCoord (matVec A.1 x.1)).choose
  have hassign : ∀ x : HalfSignVec n, |matVec A.1 x.1 (assign x)| = maxAbsCoord (matVec A.1 x.1) :=
    fun x => (exists_maxAbsCoord (matVec A.1 x.1)).choose_spec
  let S : Fin n → Finset (HalfSignVec n) := fun i => Finset.univ.filter (fun x => assign x = i)
  let σ : HalfSignVec n → Bool := fun x => decide (0 ≤ matVec A.1 x.1 (assign x))
  refine ⟨S, σ, ?_, ?_, ?_⟩
  · intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp [S] at h1 h2
    exact hne (h1.symm.trans h2)
  · intro x; exact ⟨assign x, by simp [S]⟩
  · have hHne : ((2 ^ (n - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [expectedNormInf_eq_half, ← mul_assoc, mul_inv_cancel₀ hHne, one_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := assign) (t := Finset.univ)
      (fun x _ => Finset.mem_univ (assign x))]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ∑ x ∈ S i, maxAbsCoord (matVec A.1 x.1)
        = ∑ x ∈ S i, signVal (σ x) * matVec A.1 x.1 i := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxi : assign x = i := (Finset.mem_filter.mp hx).2
          rw [← hassign x, hxi]
          have hσ : σ x = decide (0 ≤ matVec A.1 x.1 i) := by simp [σ, hxi]
          by_cases hnn : 0 ≤ matVec A.1 x.1 i
          · simp [hσ, hnn, signVal, abs_of_nonneg hnn]
          · simp [hσ, hnn, signVal, abs_of_neg (lt_of_not_ge hnn)]
      _ = dot (A.1 i) (classSum (S i) σ) := by
          simp only [dot, matVec, classSum, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ vecNorm (classSum (S i) σ) := dot_le_vecNorm_of_unit (A.2 i)

/-- Borne inférieure réciproque : toute partition orientée donne une matrice atteignant la somme. -/
theorem partition_lower_bound {n : ℕ} [NeZero n]
    (S : Fin n → Finset (HalfSignVec n)) (σ : HalfSignVec n → Bool)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂)) :
    ∃ A : UnitRowMat n,
      ∑ i : Fin n, vecNorm (classSum (S i) σ) ≤
        ((2 ^ (n - 1) : ℕ) : ℝ) * expectedNormInf A.1 := by
  classical
  let e0 : Fin n → ℝ := fun j => if j = 0 then 1 else 0
  let row : Fin n → Fin n → ℝ := fun i =>
    let v := classSum (S i) σ
    if rowNormSq v = 0 then e0 else (vecNorm v)⁻¹ • v
  have hunit : ∀ i, rowNormSq (row i) = 1 := by
    intro i
    dsimp only [row]
    split_ifs with hz
    · simp [rowNormSq, e0]
    · have hpos : 0 < rowNormSq (classSum (S i) σ) :=
        lt_of_le_of_ne (rowNormSq_nonneg _) (Ne.symm hz)
      have hv_sq : (vecNorm (classSum (S i) σ))⁻¹ ^ 2 = (rowNormSq (classSum (S i) σ))⁻¹ := by
        rw [inv_pow, vecNorm_sq]
      simp only [rowNormSq, Pi.smul_apply, smul_eq_mul]
      calc ∑ j, ((vecNorm (classSum (S i) σ))⁻¹ * classSum (S i) σ j) ^ 2
          = (vecNorm (classSum (S i) σ))⁻¹ ^ 2 * rowNormSq (classSum (S i) σ) := by
            simp only [rowNormSq, Finset.mul_sum]; congr 1; ext j; ring
        _ = 1 := by rw [hv_sq, inv_mul_cancel₀ hz]
  refine ⟨⟨row, hunit⟩, ?_⟩
  have hHne : ((2 ^ (n - 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [expectedNormInf_eq_half, ← mul_assoc, mul_inv_cancel₀ hHne, one_mul]
  let U := Finset.univ.biUnion S
  calc ∑ i : Fin n, vecNorm (classSum (S i) σ)
      = ∑ i : Fin n, dot (row i) (classSum (S i) σ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [row]
        split_ifs with hz
        · simp [vecNorm, hz, dot]
          have hv0 : ∀ j, classSum (S i) σ j = 0 := fun j =>
            pow_eq_zero_iff two_ne_zero |>.mp <|
              (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hz j (Finset.mem_univ j)
          simp [hv0]
        · have hpos : 0 < vecNorm (classSum (S i) σ) :=
            Real.sqrt_pos.mpr (lt_of_le_of_ne (rowNormSq_nonneg _) (Ne.symm hz))
          simp only [dot, Pi.smul_apply, smul_eq_mul]
          calc vecNorm (classSum (S i) σ)
              = (vecNorm (classSum (S i) σ))⁻¹ * rowNormSq (classSum (S i) σ) := by
                rw [← vecNorm_sq]; field_simp [hpos.ne']
            _ = ∑ j, (vecNorm (classSum (S i) σ))⁻¹ * classSum (S i) σ j * classSum (S i) σ j := by
                simp only [rowNormSq, Finset.mul_sum]; congr 1; ext j; ring
    _ = ∑ i : Fin n, ∑ x ∈ S i, signVal (σ x) * matVec row x.1 i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [dot, matVec, classSum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i : Fin n, ∑ x ∈ S i, maxAbsCoord (matVec row x.1) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
        have h1 : signVal (σ x) * matVec row x.1 i ≤ |matVec row x.1 i| := by
          cases σ x <;> simp [signVal, neg_le_abs, le_abs_self]
        exact h1.trans (abs_le_maxAbsCoord _ i)
    _ = ∑ x ∈ U, maxAbsCoord (matVec row x.1) := by
        symm
        exact Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne)
    _ ≤ ∑ x : HalfSignVec n, maxAbsCoord (matVec row x.1) :=
        Finset.sum_le_univ_sum_of_nonneg fun x => (abs_nonneg _).trans (abs_le_maxAbsCoord _ 0)

/-- Orthogonalité des coordonnées sur le demi-cube. -/
lemma orthogonality_half_cube {n : ℕ} [NeZero n] (u : Fin n → ℝ) :
    ∑ x : HalfSignVec n, dot u (fun j => signVal (x.1 j)) ^ 2 =
      ((2 ^ (n - 1) : ℕ) : ℝ) * rowNormSq u := by
  have hfull : ∑ ε : SignVec n, dot u (fun j => signVal (ε j)) ^ 2 =
      ((2 ^ n : ℕ) : ℝ) * rowNormSq u := by
    have hexp : ∀ ε : SignVec n, dot u (fun j => signVal (ε j)) ^ 2 =
        ∑ j : Fin n, ∑ k : Fin n, u j * u k * (signVal (ε j) * signVal (ε k)) := by
      intro ε
      simp only [dot, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc ∑ j : Fin n, ∑ ε : SignVec n, ∑ k : Fin n, u j * u k * (signVal (ε j) * signVal (ε k))
        = ∑ j : Fin n, ∑ k : Fin n, u j * u k * ∑ ε : SignVec n, signVal (ε j) * signVal (ε k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
      _ = ∑ j : Fin n, u j ^ 2 * ((2 ^ n : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · have h1 : ∑ ε : SignVec n, signVal (ε j) * signVal (ε j) = ((2 ^ n : ℕ) : ℝ) := by
              have : ∀ ε : SignVec n, signVal (ε j) * signVal (ε j) = 1 := fun ε => by
                rw [← sq]; exact signVal_sq _
              simp [this]
            rw [h1]; ring
          · intro k _ hkj
            have h0 : ∑ ε : SignVec n, signVal (ε j) * signVal (ε k) = 0 := by
              let flip : SignVec n ≃ SignVec n :=
                { toFun := fun ε => Function.update ε k (!(ε k))
                  invFun := fun ε => Function.update ε k (!(ε k))
                  left_inv := fun ε => by ext t; by_cases h : t = k <;> simp [h]
                  right_inv := fun ε => by ext t; by_cases h : t = k <;> simp [h] }
              have hneg : ∑ ε : SignVec n, signVal (ε j) * signVal (ε k) =
                  -∑ ε : SignVec n, signVal (ε j) * signVal (ε k) := by
                conv_lhs => rw [← Equiv.sum_comp flip]
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun ε _ => ?_
                have hj : flip ε j = ε j := by simp [flip, Function.update_of_ne hkj.symm]
                have hk : flip ε k = !(ε k) := by simp [flip]
                rw [hj, hk, signVal_neg]; ring
              linarith
            rw [h0, mul_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
      _ = ((2 ^ n : ℕ) : ℝ) * rowNormSq u := by
          rw [rowNormSq, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  let g : HalfSignVec n → SignVec n := fun x => fun j => !(x.1 j)
  let e : HalfSignVec n ⊕ HalfSignVec n ≃ SignVec n :=
    { toFun := fun s => match s with | Sum.inl x => x.1 | Sum.inr x => g x
      invFun := fun ε =>
        if h : ε 0 = true then Sum.inl ⟨ε, h⟩
        else Sum.inr ⟨fun j => !(ε j), by cases h0 : ε 0 <;> simp_all⟩
      left_inv := by
        rintro (⟨ε, h⟩ | ⟨ε, h⟩) <;> simp [g, h]
      right_inv := by
        intro ε; by_cases h : ε 0 = true <;> simp [g, h] }
  have h2 : ∑ ε : SignVec n, dot u (fun j => signVal (ε j)) ^ 2 =
      2 * ∑ x : HalfSignVec n, dot u (fun j => signVal (x.1 j)) ^ 2 := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hneg : ∀ x : HalfSignVec n,
        dot u (fun j => signVal (e (Sum.inr x) j)) ^ 2 = dot u (fun j => signVal (x.1 j)) ^ 2 := by
      intro x
      have : dot u (fun j => signVal (g x j)) = -dot u (fun j => signVal (x.1 j)) := by
        simp [dot, g, signVal_neg]
      change dot u (fun j => signVal (g x j)) ^ 2 = dot u (fun j => signVal (x.1 j)) ^ 2
      rw [this, neg_sq]
    have hpos : ∀ x : HalfSignVec n,
        dot u (fun j => signVal (e (Sum.inl x) j)) ^ 2 = dot u (fun j => signVal (x.1 j)) ^ 2 :=
      fun _ => rfl
    simp_rw [hpos, hneg]; ring
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hpow : ((2 ^ n : ℕ) : ℝ) = 2 * ((2 ^ (n - 1) : ℕ) : ℝ) := by
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      exact Nat.mul_comm _ _
    exact_mod_cast this
  rw [hpow] at hfull
  linarith

/-- Borne sur la norme de chaque classe : `‖∑_{x∈S} σ_x x‖₂ ≤ √(H · |S|)`. -/
theorem class_normSq_le {n : ℕ} [NeZero n] (S : Finset (HalfSignVec n)) (σ : HalfSignVec n → Bool) :
    rowNormSq (classSum S σ) ≤ ((2 ^ (n - 1) : ℕ) : ℝ) * (S.card : ℝ) := by
  let s := classSum S σ
  have hsq : rowNormSq s ^ 2 ≤
      (S.card : ℝ) * ((2 ^ (n - 1) : ℕ) : ℝ) * rowNormSq s := by
    have hdot : rowNormSq s = ∑ x ∈ S, signVal (σ x) * dot s (fun j => signVal (x.1 j)) := by
      rw [← dot_self s]
      simp only [dot, s, classSum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
    calc rowNormSq s ^ 2
        = (∑ x ∈ S, (1 : ℝ) * (signVal (σ x) * dot s (fun j => signVal (x.1 j)))) ^ 2 := by
          simp [hdot]
      _ ≤ (∑ _x ∈ S, (1 : ℝ) ^ 2) *
            ∑ x ∈ S, (signVal (σ x) * dot s (fun j => signVal (x.1 j))) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq S _ _
      _ = (S.card : ℝ) * ∑ x ∈ S, dot s (fun j => signVal (x.1 j)) ^ 2 := by
          simp [mul_pow, signVal_sq]
      _ ≤ (S.card : ℝ) * ∑ x : HalfSignVec n, dot s (fun j => signVal (x.1 j)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
      _ = (S.card : ℝ) * (((2 ^ (n - 1) : ℕ) : ℝ) * rowNormSq s) := by
          rw [orthogonality_half_cube s]
      _ = (S.card : ℝ) * ((2 ^ (n - 1) : ℕ) : ℝ) * rowNormSq s := by ring
  by_cases hz : rowNormSq s = 0
  · rw [hz]; positivity
  · have hpos : 0 < rowNormSq s := lt_of_le_of_ne (rowNormSq_nonneg s) (Ne.symm hz)
    nlinarith

lemma class_vecNorm_le {n : ℕ} [NeZero n] (S : Finset (HalfSignVec n)) (σ : HalfSignVec n → Bool) :
    vecNorm (classSum S σ) ≤ √(((2 ^ (n - 1) : ℕ) : ℝ) * (S.card : ℝ)) :=
  Real.sqrt_le_sqrt (class_normSq_le S σ)

/-- Borne universelle `M_n ≤ √n` par double application de Cauchy–Schwarz. -/
theorem expectedNormInf_le_sqrt {n : ℕ} [NeZero n] (A : UnitRowMat n) :
    expectedNormInf A.1 ≤ √(n : ℝ) := by
  rcases partition_upper_bound A with ⟨S, σ, hdisj, hcov, hub⟩
  have hcard : ∑ i : Fin n, (S i).card = 2 ^ (n - 1) := by
    have hunion : Finset.univ.biUnion S = Finset.univ := by
      ext x; simp [hcov x]
    have h1 := Finset.card_biUnion (s := Finset.univ) (t := S) (fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne)
    rw [hunion, Finset.card_univ, card_halfSignVec] at h1
    exact h1.symm
  have hcs : (∑ i : Fin n, vecNorm (classSum (S i) σ)) ^ 2 ≤
      (n : ℝ) * ((2 ^ (n - 1) : ℕ) : ℝ) ^ 2 := by
    calc (∑ i : Fin n, vecNorm (classSum (S i) σ)) ^ 2
        = (∑ i : Fin n, (1 : ℝ) * vecNorm (classSum (S i) σ)) ^ 2 := by simp
      _ ≤ (∑ _i : Fin n, (1 : ℝ) ^ 2) * ∑ i : Fin n, vecNorm (classSum (S i) σ) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (n : ℝ) * ∑ i : Fin n, rowNormSq (classSum (S i) σ) := by
          simp [vecNorm_sq]
      _ ≤ (n : ℝ) * ∑ i : Fin n, ((2 ^ (n - 1) : ℕ) : ℝ) * ((S i).card : ℝ) := by
          gcongr with i _; exact class_normSq_le (S i) σ
      _ = (n : ℝ) * ((2 ^ (n - 1) : ℕ) : ℝ) ^ 2 := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, hcard]; ring
  have hHpos : (0 : ℝ) < ((2 ^ (n - 1) : ℕ) : ℝ) := by positivity
  have hsq : expectedNormInf A.1 ^ 2 ≤ (n : ℝ) := by
    have h1 : (((2 ^ (n - 1) : ℕ) : ℝ) * expectedNormInf A.1) ^ 2 ≤
        (n : ℝ) * ((2 ^ (n - 1) : ℕ) : ℝ) ^ 2 := by
      have hnn : 0 ≤ ((2 ^ (n - 1) : ℕ) : ℝ) * expectedNormInf A.1 :=
        mul_nonneg hHpos.le (by
          unfold expectedNormInf
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
            (abs_nonneg _).trans (abs_le_maxAbsCoord _ 0)))
      calc (((2 ^ (n - 1) : ℕ) : ℝ) * expectedNormInf A.1) ^ 2
          ≤ (∑ i : Fin n, vecNorm (classSum (S i) σ)) ^ 2 := by nlinarith
        _ ≤ (n : ℝ) * ((2 ^ (n - 1) : ℕ) : ℝ) ^ 2 := hcs
    nlinarith [sq_pos_of_pos hHpos]
  exact Real.le_sqrt_of_sq_le hsq

end CubeBasics

section Dim2And3

/-- Maximum exact en dimension 2 : `M_2 = √2`. -/
theorem M2_exact :
    IsGreatest { v : ℝ | ∃ A : UnitRowMat 2, expectedNormInf A.1 = v } (√2) := by
  constructor
  · let S : Fin 2 → Finset (HalfSignVec 2) := fun i =>
      Finset.univ.filter (fun x => x.1 1 = decide (i = 0))
    have hdisj : ∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂) := by
      intro i₁ i₂ hne
      rw [Finset.disjoint_left]; intro x h1 h2
      simp [S] at h1 h2
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all
    rcases partition_lower_bound S (fun _ => true) hdisj with ⟨A, hA⟩
    have hnorm : ∀ i : Fin 2, vecNorm (classSum (S i) (fun _ => true)) = √2 := by
      intro i
      have hsum : rowNormSq (classSum (S i) (fun _ => true)) = 2 := by
        let x0 : HalfSignVec 2 := ⟨fun j => if j = 0 then true else decide (i = 0), by simp⟩
        have hSi : S i = {x0} := by
          ext x
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hx; apply Subtype.ext; ext j; fin_cases j
            · exact x.2
            · exact hx
          · rintro rfl; simp [x0]
        simp only [classSum, hSi, Finset.sum_singleton, rowNormSq, Fin.sum_univ_two, signVal]
        fin_cases i <;> norm_num [x0]
      rw [vecNorm, hsum]
    have hlb : √2 ≤ expectedNormInf A.1 := by
      have : (∑ i : Fin 2, vecNorm (classSum (S i) (fun _ => true))) = 2 * √2 := by
        simp [hnorm]
      rw [this] at hA
      norm_num at hA
      linarith
    have hub : expectedNormInf A.1 ≤ √2 := by
      simpa using expectedNormInf_le_sqrt A
    exact ⟨A, le_antisymm hub hlb⟩
  · rintro _ ⟨A, rfl⟩
    simpa using expectedNormInf_le_sqrt A

/-- Pour deux représentants distincts en dimension 3, la somme a norme `≤ 2√2`. -/
lemma dim3_pair_norm_le {x y : HalfSignVec 3} (hxy : x ≠ y) (σ : HalfSignVec 3 → Bool) :
    vecNorm (classSum {x, y} σ) ≤ 2 * √2 := by
  have hsq : rowNormSq (classSum {x, y} σ) ≤ 8 := by
    have hx0 : x.1 0 = true := x.2
    have hy0 : y.1 0 = true := y.2
    have hne : x.1 1 ≠ y.1 1 ∨ x.1 2 ≠ y.1 2 := by
      by_contra hall
      push Not at hall
      apply hxy; apply Subtype.ext; ext j
      fin_cases j
      · exact hx0.trans hy0.symm
      · exact hall.1
      · exact hall.2
    simp only [rowNormSq, classSum, Finset.sum_pair hxy, Fin.sum_univ_three, hx0, hy0]
    cases σ x <;> cases σ y <;> cases hx1 : x.1 1 <;> cases hy1 : y.1 1 <;>
      cases hx2 : x.1 2 <;> cases hy2 : y.1 2 <;>
      simp_all [signVal] <;> norm_num
  calc vecNorm (classSum {x, y} σ)
      ≤ √8 := Real.sqrt_le_sqrt hsq
    _ = 2 * √2 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Pour un singleton en dimension 3, la norme vaut `√3`. -/
lemma dim3_single_norm (x : HalfSignVec 3) (σ : HalfSignVec 3 → Bool) :
    vecNorm (classSum {x} σ) = √3 := by
  have hsq : rowNormSq (classSum {x} σ) = 3 := by
    simp only [rowNormSq, classSum, Finset.sum_singleton, Fin.sum_univ_three]
    rw [show (signVal (σ x) * signVal (x.1 0)) ^ 2 = 1 by rw [mul_pow, signVal_sq, signVal_sq]; ring]
    rw [show (signVal (σ x) * signVal (x.1 1)) ^ 2 = 1 by rw [mul_pow, signVal_sq, signVal_sq]; ring]
    rw [show (signVal (σ x) * signVal (x.1 2)) ^ 2 = 1 by rw [mul_pow, signVal_sq, signVal_sq]; ring]
    norm_num
  rw [vecNorm, hsq]

lemma vecNorm_triangle_classSum {n : ℕ} [NeZero n] (S₁ S₂ : Finset (HalfSignVec n))
    (hdisj : Disjoint S₁ S₂) (σ : HalfSignVec n → Bool) :
    vecNorm (classSum (S₁ ∪ S₂) σ) ≤ vecNorm (classSum S₁ σ) + vecNorm (classSum S₂ σ) := by
  have hadd : ∀ j, classSum (S₁ ∪ S₂) σ j = classSum S₁ σ j + classSum S₂ σ j := fun j =>
    Finset.sum_union hdisj
  have hsq : rowNormSq (classSum (S₁ ∪ S₂) σ) ≤
      (vecNorm (classSum S₁ σ) + vecNorm (classSum S₂ σ)) ^ 2 := by
    have hexp : rowNormSq (classSum (S₁ ∪ S₂) σ) =
        rowNormSq (classSum S₁ σ) + 2 * dot (classSum S₁ σ) (classSum S₂ σ) +
        rowNormSq (classSum S₂ σ) := by
      simp only [rowNormSq, dot, hadd]
      have : ∀ j : Fin n, (classSum S₁ σ j + classSum S₂ σ j) ^ 2 =
          classSum S₁ σ j ^ 2 + 2 * (classSum S₁ σ j * classSum S₂ σ j) + classSum S₂ σ j ^ 2 :=
        fun j => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, add_sq, vecNorm_sq, vecNorm_sq]
    linarith [dot_le_vecNorm_mul (classSum S₁ σ) (classSum S₂ σ)]
  calc vecNorm (classSum (S₁ ∪ S₂) σ)
      = √(rowNormSq (classSum (S₁ ∪ S₂) σ)) := rfl
    _ ≤ √((vecNorm (classSum S₁ σ) + vecNorm (classSum S₂ σ)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = vecNorm (classSum S₁ σ) + vecNorm (classSum S₂ σ) :=
        Real.sqrt_sq (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))

/-- Maximum exact en dimension 3 : `M_3 = (√3 + √2) / 2`. -/
theorem M3_exact :
    IsGreatest { v : ℝ | ∃ A : UnitRowMat 3, expectedNormInf A.1 = v } ((√3 + √2) / 2) := by
  have hub_all : ∀ A : UnitRowMat 3, expectedNormInf A.1 ≤ (√3 + √2) / 2 := by
    intro A
    rcases partition_upper_bound A with ⟨S, σ, hdisj, hcov, hub⟩
    have hcard : (S 0).card + (S 1).card + (S 2).card = 4 := by
      have hunion : Finset.univ.biUnion S = Finset.univ := by ext x; simp [hcov x]
      have h1 := Finset.card_biUnion (s := Finset.univ) (t := S) (fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne)
      rw [hunion, Finset.card_univ, card_halfSignVec] at h1
      simp [Fin.sum_univ_three] at h1
      omega
    -- Par inégalité triangulaire, toute classe de taille m vérifie :
    -- m=0 → 0, m=1 → √3, m=2 → 2√2, m=3 → 2√2+√3, m=4 → 2√2+2√3.
    have hle_single : ∀ (T : Finset (HalfSignVec 3)),
        vecNorm (classSum T σ) ≤
          if T.card = 0 then 0
          else if T.card = 1 then √3
          else if T.card = 2 then 2 * √2
          else if T.card = 3 then 2 * √2 + √3
          else 2 * √2 + 2 * √3 := by
      intro T
      have hle4 : T.card ≤ 4 := by
        calc T.card ≤ Fintype.card (HalfSignVec 3) := Finset.card_le_univ T
          _ = 4 := by rw [card_halfSignVec]; norm_num
      match hc : T.card with
      | 0 =>
        have hT : T = ∅ := Finset.card_eq_zero.mp hc
        simp [hT, vecNorm, rowNormSq, classSum]
      | 1 =>
        rcases Finset.card_eq_one.mp hc with ⟨x, rfl⟩
        simp [dim3_single_norm]
      | 2 =>
        rcases Finset.card_eq_two.mp hc with ⟨x, y, hxy, rfl⟩
        simp [dim3_pair_norm_le hxy]
      | 3 =>
        rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨z, hz⟩
        have hT : T = (T.erase z) ∪ {z} := by ext w; by_cases h : w = z <;> simp [h, hz]
        have hcard2 : (T.erase z).card = 2 := by rw [Finset.card_erase_of_mem hz, hc]
        rcases Finset.card_eq_two.mp hcard2 with ⟨x, y, hxy, heq⟩
        have hdisj' : Disjoint ({x, y} : Finset _) {z} := by
          rw [← heq]; simp
        have := vecNorm_triangle_classSum {x, y} {z} hdisj' σ
        rw [← heq, ← hT] at this
        simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
          ↓reduceIte]
        have h2 : vecNorm (classSum {x, y} σ) ≤ 2 * √2 := dim3_pair_norm_le hxy σ
        have h1 : vecNorm (classSum {z} σ) = √3 := dim3_single_norm z σ
        rw [heq] at this
        linarith
      | 4 =>
        rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨z, hz⟩
        have hT : T = (T.erase z) ∪ {z} := by ext w; by_cases h : w = z <;> simp [h, hz]
        have hcard3 : (T.erase z).card = 3 := by rw [Finset.card_erase_of_mem hz, hc]
        rcases Finset.card_pos.mp (by omega : 0 < (T.erase z).card) with ⟨w, hw⟩
        have hTe : T.erase z = ((T.erase z).erase w) ∪ {w} := by
          ext u; by_cases h : u = w <;> simp [h, hw]
        have hcard2 : ((T.erase z).erase w).card = 2 := by
          rw [Finset.card_erase_of_mem hw, hcard3]
        rcases Finset.card_eq_two.mp hcard2 with ⟨x, y, hxy, heq⟩
        have t1 := vecNorm_triangle_classSum (T.erase z) {z} (by simp) σ
        rw [← hT] at t1
        have t2 := vecNorm_triangle_classSum ((T.erase z).erase w) {w} (by simp) σ
        rw [← hTe, heq] at t2
        have h2 := dim3_pair_norm_le hxy σ
        have h1z := dim3_single_norm z σ
        have h1w := dim3_single_norm w σ
        simp only [show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
          show (4 : ℕ) ≠ 3 by omega, ↓reduceIte]
        linarith
      | n + 5 => omega
    have hsum_le : ∑ i : Fin 3, vecNorm (classSum (S i) σ) ≤ 2 * √3 + 2 * √2 := by
      simp only [Fin.sum_univ_three]
      have h0 := hle_single (S 0)
      have h1 := hle_single (S 1)
      have h2 := hle_single (S 2)
      have hsqrt : √2 ≤ √3 := Real.sqrt_le_sqrt (by norm_num)
      have hsqrt_pos : 0 ≤ √2 := Real.sqrt_nonneg 2
      have hsqrt3_pos : 0 ≤ √3 := Real.sqrt_nonneg 3
      have hcmp : √2 + √2 ≤ √3 + √3 := by linarith
      have hbound_nat : 2 * √2 ≤ 2 * √3 := by linarith
      have hcase : ∀ a b c : ℕ, a + b + c = 4 →
          (if a = 0 then (0 : ℝ) else if a = 1 then √3 else if a = 2 then 2 * √2
            else if a = 3 then 2 * √2 + √3 else 2 * √2 + 2 * √3) +
          (if b = 0 then 0 else if b = 1 then √3 else if b = 2 then 2 * √2
            else if b = 3 then 2 * √2 + √3 else 2 * √2 + 2 * √3) +
          (if c = 0 then 0 else if c = 1 then √3 else if c = 2 then 2 * √2
            else if c = 3 then 2 * √2 + √3 else 2 * √2 + 2 * √3) ≤ 2 * √3 + 2 * √2 := by
        intro a b c habc
        have ha : a ≤ 4 := by omega
        have hb : b ≤ 4 := by omega
        have hc : c ≤ 4 := by omega
        interval_cases a <;> interval_cases b <;> interval_cases c <;>
          (try omega) <;> norm_num <;> linarith
      linarith [hcase (S 0).card (S 1).card (S 2).card hcard]
    norm_num at hub
    linarith
  constructor
  · let assign : HalfSignVec 3 → Fin 3 := fun x =>
      if x.1 1 then 0 else if x.1 2 then 1 else 2
    let S : Fin 3 → Finset (HalfSignVec 3) := fun i => Finset.univ.filter (fun x => assign x = i)
    have hdisj : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂) := by
      intro i₁ i₂ hne; rw [Finset.disjoint_left]; intro x h1 h2
      simp [S] at h1 h2; exact hne (h1.symm.trans h2)
    rcases partition_lower_bound S (fun _ => true) hdisj with ⟨A, hA⟩
    have h0 : vecNorm (classSum (S 0) (fun _ => true)) = 2 * √2 := by
      let x1 : HalfSignVec 3 := ⟨fun j => if j = 0 then true else if j = 1 then true else true, by simp⟩
      let x2 : HalfSignVec 3 := ⟨fun j => if j = 0 then true else if j = 1 then true else false, by simp⟩
      have hne : x1 ≠ x2 := by intro h; have := congrFun (congrArg Subtype.val h) 2; simp [x1, x2] at this
      have hS0 : S 0 = {x1, x2} := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, assign]
        constructor
        · intro hx
          cases h1 : x.1 1 <;> simp [h1] at hx
          · cases h2 : x.1 2 <;> simp [h2] at hx
          · cases h2 : x.1 2
            · right; apply Subtype.ext; ext j; fin_cases j <;> simp [x2, x.2, h1, h2]
            · left; apply Subtype.ext; ext j; fin_cases j <;> simp [x1, x.2, h1, h2]
        · rintro (rfl | rfl) <;> simp [x1, x2]
      rw [hS0, vecNorm]
      have hsq : rowNormSq (classSum {x1, x2} (fun _ => true)) = 8 := by
        simp only [rowNormSq, classSum, Finset.sum_pair hne, Fin.sum_univ_three, signVal, ↓reduceIte,
          one_mul, x1, x2]
        norm_num
      rw [hsq, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have h1 : vecNorm (classSum (S 1) (fun _ => true)) = √3 := by
      let x1 : HalfSignVec 3 := ⟨fun j => if j = 0 then true else if j = 1 then false else true, by simp⟩
      have hS1 : S 1 = {x1} := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, assign]
        constructor
        · intro hx
          cases h1 : x.1 1 <;> cases h2 : x.1 2 <;> simp [h1, h2] at hx
          apply Subtype.ext; ext j; fin_cases j <;> simp [x1, x.2, h1, h2]
        · rintro rfl; simp [x1]
      rw [hS1, dim3_single_norm]
    have h2 : vecNorm (classSum (S 2) (fun _ => true)) = √3 := by
      let x1 : HalfSignVec 3 := ⟨fun j => if j = 0 then true else false, by simp⟩
      have hS2 : S 2 = {x1} := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, assign]
        constructor
        · intro hx
          cases h1 : x.1 1 <;> cases h2 : x.1 2 <;> simp [h1, h2] at hx
          apply Subtype.ext; ext j; fin_cases j <;> simp [x1, x.2, h1, h2]
        · rintro rfl; simp [x1]
      rw [hS2, dim3_single_norm]
    have hlb : (√3 + √2) / 2 ≤ expectedNormInf A.1 := by
      simp only [Fin.sum_univ_three, h0, h1, h2] at hA
      norm_num at hA
      linarith
    exact ⟨A, le_antisymm (hub_all A) hlb⟩
  · rintro _ ⟨A, rfl⟩; exact hub_all A

end Dim2And3

section DominationCertificate

def prefixSumsAux : ℕ → List ℕ → List ℕ
  | _, [] => []
  | acc, x :: xs => (acc + x) :: prefixSumsAux (acc + x) xs

def prefixSums (v : List ℕ) : List ℕ := prefixSumsAux 0 v

def Dominates (v w : List ℕ) : Prop :=
  (prefixSums v).Forall₂ (· ≥ ·) (prefixSums w)

def addVec : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (x + y) :: addVec xs ys
  | _, _ => []

def insertDesc : List ℕ → ℕ → List ℕ
  | [], c => [c]
  | x :: xs, c => if c ≥ x then c :: x :: xs else x :: insertDesc xs c

def listNormSq : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * x + listNormSq xs

def isDesc : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => decide (y ≤ x) && isDesc (y :: xs)

def checkFrontierValid (d : ℕ) (f : List (List (List ℕ))) : Bool :=
  f.all fun row => row.all fun v => decide (v.length = d) && isDesc v

def dominatesAuxBool : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (y ≤ x) && dominatesAuxBool xs ys
  | _, _ => false

def domBool (v w : List ℕ) : Bool :=
  dominatesAuxBool (prefixSums v) (prefixSums w)

theorem domBool_sound {v w : List ℕ} (h : domBool v w = true) : Dominates v w := by
  unfold domBool at h
  unfold Dominates
  have aux : ∀ l₁ l₂, dominatesAuxBool l₁ l₂ = true → List.Forall₂ (· ≥ ·) l₁ l₂ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ h; cases l₂ <;> simp [dominatesAuxBool] at h ⊢
    | cons x xs ih =>
      intro l₂ h
      cases l₂ with
      | nil => simp [dominatesAuxBool] at h
      | cons y ys =>
        simp [dominatesAuxBool] at h
        exact List.Forall₂.cons h.1 (ih ys h.2)
  exact aux _ _ h

def checkRowPairs (u : List ℕ) (vs target : List (List ℕ)) (c : ℕ) (ws : List ℕ) : Bool × List ℕ :=
  match vs, ws with
  | [], ws => (true, ws)
  | v :: vs', idx :: ws' =>
    let ok := match target[idx]? with
      | some w => domBool w (insertDesc (addVec u v) c)
      | none => false
    if ok then checkRowPairs u vs' target c ws' else (false, ws')
  | _ :: _, [] => (false, [])

theorem checkRowPairs_sound {u : List ℕ} {vs target : List (List ℕ)} {c : ℕ} {ws : List ℕ}
    (h : (checkRowPairs u vs target c ws).1 = true) :
    ∀ v ∈ vs, ∃ w ∈ target, Dominates w (insertDesc (addVec u v) c) := by
  induction vs generalizing ws with
  | nil => intro v hv; cases hv
  | cons v₀ vs ih =>
    cases ws with
    | nil => simp [checkRowPairs] at h
    | cons idx ws' =>
      simp only [checkRowPairs] at h
      cases hget : target[idx]? with
      | none => simp [hget] at h
      | some w =>
        simp only [hget] at h
        split_ifs at h with hok
        · have hrec := ih (ws := ws') h
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact ⟨w, List.mem_of_getElem? hget, domBool_sound hok⟩
          · exact hrec v hv'

def checkPairListAux (us vs target : List (List ℕ)) (c : ℕ) (ws : List ℕ) : Bool × List ℕ :=
  match us with
  | [] => (true, ws)
  | u :: us' =>
    let r := checkRowPairs u vs target c ws
    if r.1 then checkPairListAux us' vs target c r.2 else (false, r.2)

def checkPairList (us vs target : List (List ℕ)) (c : ℕ) (ws : List ℕ) : Bool :=
  (checkPairListAux us vs target c ws).1

theorem checkPairList_sound {us vs target : List (List ℕ)} {c : ℕ} {ws : List ℕ}
    (h : checkPairList us vs target c ws = true) :
    ∀ u ∈ us, ∀ v ∈ vs, ∃ w ∈ target, Dominates w (insertDesc (addVec u v) c) := by
  unfold checkPairList at h
  induction us generalizing ws with
  | nil => intro u hu; cases hu
  | cons u₀ us ih =>
    simp only [checkPairListAux] at h
    split at h
    · rename_i hok
      intro u hu v hv
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact checkRowPairs_sound hok v hv
      · exact ih h u hu' v hv
    · simp at h

def addNormSq : List ℕ → List ℕ → ℕ
  | x :: xs, y :: ys => (x + y) * (x + y) + addNormSq xs ys
  | _, _ => 0

theorem addNormSq_eq (u v : List ℕ) : addNormSq u v = listNormSq (addVec u v) := by
  induction u generalizing v with
  | nil => simp [addNormSq, addVec, listNormSq]
  | cons x xs ih =>
    cases v with
    | nil => simp [addNormSq, addVec, listNormSq]
    | cons y ys => simp [addNormSq, addVec, listNormSq, ih]

def checkSqPairList (us vs : List (List ℕ)) (c bound : ℕ) : Bool :=
  us.all fun u => vs.all fun v => decide (addNormSq u v + c * c ≤ bound)

theorem checkSqPairList_sound {us vs : List (List ℕ)} {c bound : ℕ}
    (h : checkSqPairList us vs c bound = true) :
    ∀ u ∈ us, ∀ v ∈ vs, listNormSq (addVec u v) + c ^ 2 ≤ bound := by
  intro u hu v hv
  simp only [checkSqPairList, List.all_eq_true, decide_eq_true_eq] at h
  rw [← addNormSq_eq, sq]
  exact h u hu v hv

lemma isDesc_sound : ∀ v : List ℕ, isDesc v = true → v.Pairwise (· ≥ ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: xs, h => by
    simp only [isDesc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := isDesc_sound (y :: xs) h.2
    refine List.Pairwise.cons ?_ ih
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact h.1
    · exact le_trans ((List.pairwise_cons.mp ih).1 z hz') h.1

lemma checkFrontierValid_sound {d : ℕ} {f : List (List (List ℕ))}
    (h : checkFrontierValid d f = true) (m : ℕ) (v : List ℕ) (hv : v ∈ f.getD m []) :
    v.length = d ∧ v.Pairwise (· ≥ ·) := by
  by_cases hm : m < f.length
  · have hrow : f.getD m [] ∈ f := by
      simp [List.getD_eq_getElem?_getD, hm]
    simp only [checkFrontierValid, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨(h _ hrow v hv).1, isDesc_sound v (h _ hrow v hv).2⟩
  · simp [List.getD_eq_getElem?_getD, hm] at hv

lemma prefixSumsAux_shift (a b : ℕ) (v : List ℕ) :
    prefixSumsAux (a + b) v = (prefixSumsAux b v).map (a + ·) := by
  induction v generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [prefixSumsAux, List.map_cons, add_assoc]
    congr 1
    exact ih (b + x)

lemma prefixSums_cons (x : ℕ) (xs : List ℕ) :
    prefixSums (x :: xs) = x :: (prefixSums xs).map (x + ·) := by
  unfold prefixSums
  have := prefixSumsAux_shift x 0 xs
  rw [add_zero] at this
  simp [prefixSumsAux, this]

lemma prefixSums_length (v : List ℕ) : (prefixSums v).length = v.length := by
  have aux : ∀ a (l : List ℕ), (prefixSumsAux a l).length = l.length := by
    intro a l; induction l generalizing a with
    | nil => rfl
    | cons x xs ih => simp [prefixSumsAux, ih]
  exact aux 0 v

lemma dominates_refl (v : List ℕ) : Dominates v v := by
  unfold Dominates
  induction (prefixSums v) with
  | nil => exact List.Forall₂.nil
  | cons x xs ih => exact List.Forall₂.cons le_rfl ih

lemma dominates_trans {u v w : List ℕ} (h1 : Dominates u v) (h2 : Dominates v w) :
    Dominates u w := by
  unfold Dominates at *
  have aux : ∀ a b c : List ℕ, a.Forall₂ (· ≥ ·) b → b.Forall₂ (· ≥ ·) c → a.Forall₂ (· ≥ ·) c := by
    intro a b c h1 h2
    induction h1 generalizing c with
    | nil => cases h2; exact List.Forall₂.nil
    | cons hxy _ ih =>
      cases h2 with
      | cons hyz hbc => exact List.Forall₂.cons (le_trans hyz hxy) (ih _ hbc)
  exact aux _ _ _ h1 h2

lemma dominates_length {v w : List ℕ} (h : Dominates v w) : v.length = w.length := by
  have := h.length_eq
  rwa [prefixSums_length, prefixSums_length] at this

/-- Sommation par parties : si `v, w` sont décroissants de même longueur et `v` domine `w`,
    alors `‖w‖₂² ≤ ‖v‖₂²`. -/
theorem listNormSq_le_of_dominates {v w : List ℕ}
    (hv : v.Pairwise (· ≥ ·)) (hw : w.Pairwise (· ≥ ·)) (hdom : Dominates v w) :
    listNormSq w ≤ listNormSq v := by
  -- Preuve en `ℤ` par sommation par parties sur les préfixes `P_k = ∑_{j≤k} (v_j - w_j) ≥ 0`.
  suffices h : (listNormSq w : ℤ) ≤ (listNormSq v : ℤ) by exact_mod_cast h
  have haux : ∀ (l₁ l₂ : List ℕ) (p : ℤ),
      l₁.Pairwise (· ≥ ·) →
      l₂.Pairwise (· ≥ ·) →
      0 ≤ p →
      ((prefixSumsAux 0 l₁).map (fun x : ℕ => (x : ℤ) + p)).Forall₂ (· ≥ ·)
        ((prefixSumsAux 0 l₂).map (fun x : ℕ => (x : ℤ))) →
      (listNormSq l₂ : ℤ) ≤ (listNormSq l₁ : ℤ) + p * ((l₁.headD 0 : ℤ) + (l₂.headD 0 : ℤ)) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ p _ _ hp hdom'
      cases l₂ with
      | nil => simp [listNormSq]
      | cons y ys => simp [prefixSumsAux] at hdom'
    | cons x xs ih =>
      intro l₂ p hxs hys hp hdom'
      cases l₂ with
      | nil => simp [prefixSumsAux] at hdom'
      | cons y ys =>
        simp only [prefixSumsAux, zero_add, List.map_cons] at hdom'
        cases hdom' with
        | cons hhead htail =>
          have hxs_s : xs.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hxs).2
          have hys_s : ys.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hys).2
          have hsh1 : (prefixSumsAux x xs).map (fun z : ℕ => (z : ℤ) + p) =
              (prefixSumsAux 0 xs).map (fun z : ℕ => (z : ℤ) + (p + (x : ℤ))) := by
            have := prefixSumsAux_shift x 0 xs
            rw [add_zero] at this
            rw [this, List.map_map]
            refine List.map_congr_left fun z _ => by dsimp only [Function.comp_apply]; push_cast; ring
          have hsh2 : (prefixSumsAux y ys).map (fun z : ℕ => (z : ℤ)) =
              (prefixSumsAux 0 ys).map (fun z : ℕ => (z : ℤ) + (y : ℤ)) := by
            have := prefixSumsAux_shift y 0 ys
            rw [add_zero] at this
            rw [this, List.map_map]
            refine List.map_congr_left fun z _ => by dsimp only [Function.comp_apply]; push_cast; ring
          have htail' : ((prefixSumsAux 0 xs).map (fun z : ℕ => (z : ℤ) + (p + (x : ℤ) - (y : ℤ)))).Forall₂ (· ≥ ·)
              ((prefixSumsAux 0 ys).map (fun z : ℕ => (z : ℤ))) := by
            rw [hsh1, hsh2] at htail
            clear hsh1 hsh2 hhead
            generalize prefixSumsAux 0 xs = A at htail ⊢
            generalize prefixSumsAux 0 ys = B at htail ⊢
            induction A generalizing B with
            | nil => cases B with | nil => exact List.Forall₂.nil | cons _ _ => cases htail
            | cons a A' ihA =>
              cases B with
              | nil => cases htail
              | cons b B' =>
                simp only [List.map_cons] at htail ⊢
                cases htail with
                | cons h _ =>
                  exact List.Forall₂.cons (by linarith) (ihA B' ‹_›)
          have hp' : 0 ≤ p + (x : ℤ) - (y : ℤ) := by linarith
          have hrec := ih ys (p + (x : ℤ) - (y : ℤ)) hxs_s hys_s hp' htail'
          have hxh : (xs.headD 0 : ℤ) ≤ (x : ℤ) := by
            cases xs with
            | nil => simp
            | cons x' xs' => exact_mod_cast (List.pairwise_cons.mp hxs).1 x' (by simp)
          have hyh : (ys.headD 0 : ℤ) ≤ (y : ℤ) := by
            cases ys with
            | nil => simp
            | cons y' ys' => exact_mod_cast (List.pairwise_cons.mp hys).1 y' (by simp)
          simp only [listNormSq, List.headD_cons] at hrec ⊢
          push_cast
          have hstep : (p + (x : ℤ) - (y : ℤ)) * ((xs.headD 0 : ℤ) + (ys.headD 0 : ℤ)) ≤
              (p + (x : ℤ) - (y : ℤ)) * ((x : ℤ) + (y : ℤ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hp'
          nlinarith
  have hdomZ : ((prefixSumsAux 0 v).map (fun x : ℕ => (x : ℤ) + 0)).Forall₂ (· ≥ ·)
      ((prefixSumsAux 0 w).map (fun x : ℕ => (x : ℤ))) := by
    unfold Dominates prefixSums at hdom
    have hmap : ∀ l₁ l₂ : List ℕ, l₁.Forall₂ (· ≥ ·) l₂ →
        (l₁.map (fun x : ℕ => (x : ℤ) + 0)).Forall₂ (· ≥ ·) (l₂.map (fun x : ℕ => (x : ℤ))) := by
      intro l₁ l₂ h
      induction h with
      | nil => exact List.Forall₂.nil
      | cons h _ ih => exact List.Forall₂.cons (by simp; exact_mod_cast h) ih
    exact hmap _ _ hdom
  have := haux v w 0 hv hw le_rfl hdomZ
  linarith

lemma insertDesc_pairwise {v : List ℕ} (hv : v.Pairwise (· ≥ ·)) (c : ℕ) :
    (insertDesc v c).Pairwise (· ≥ ·) := by
  induction v with
  | nil => simp [insertDesc]
  | cons x xs ih =>
    unfold insertDesc
    split_ifs with h
    · refine List.Pairwise.cons ?_ hv
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact h
      · exact le_trans ((List.pairwise_cons.mp hv).1 z hz') h
    · refine List.Pairwise.cons ?_ (ih (List.pairwise_cons.mp hv).2)
      intro z hz
      have hmem : z = c ∨ z ∈ xs := by
        have aux : ∀ (l : List ℕ), z ∈ insertDesc l c → z = c ∨ z ∈ l := by
          intro l hz'
          induction l with
          | nil => simp [insertDesc] at hz'; left; exact hz'
          | cons y ys ihy =>
            unfold insertDesc at hz'
            split_ifs at hz'
            · rcases List.mem_cons.mp hz' with rfl | hy
              · left; rfl
              · right; exact hy
            · rcases List.mem_cons.mp hz' with rfl | hy
              · right; simp
              · rcases ihy hy with rfl | hy'
                · left; rfl
                · right; simp [hy']
        exact aux xs hz
      rcases hmem with rfl | hz'
      · omega
      · exact (List.pairwise_cons.mp hv).1 z hz'

lemma insertDesc_length (v : List ℕ) (c : ℕ) : (insertDesc v c).length = v.length + 1 := by
  induction v with
  | nil => simp [insertDesc]
  | cons x xs ih =>
    unfold insertDesc; split_ifs <;> simp [ih]

lemma insertDesc_normSq (v : List ℕ) (c : ℕ) :
    listNormSq (insertDesc v c) = listNormSq v + c * c := by
  induction v with
  | nil => simp [insertDesc, listNormSq]
  | cons x xs ih =>
    unfold insertDesc; split_ifs <;> simp [listNormSq, ih] <;> ring

lemma addVec_pairwise {u v : List ℕ} (hu : u.Pairwise (· ≥ ·)) (hv : v.Pairwise (· ≥ ·)) :
    (addVec u v).Pairwise (· ≥ ·) := by
  induction u generalizing v with
  | nil => simp [addVec]
  | cons x xs ih =>
    cases v with
    | nil => simp [addVec]
    | cons y ys =>
      simp only [addVec]
      refine List.Pairwise.cons ?_ (ih (List.pairwise_cons.mp hu).2 (List.pairwise_cons.mp hv).2)
      intro z hz
      have hmem : ∃ a ∈ xs, ∃ b ∈ ys, z = a + b := by
        have aux : ∀ (l₁ l₂ : List ℕ), z ∈ addVec l₁ l₂ → ∃ a ∈ l₁, ∃ b ∈ l₂, z = a + b := by
          intro l₁; induction l₁ with
          | nil => intro l₂ h; simp [addVec] at h
          | cons a as iha =>
            intro l₂ h
            cases l₂ with
            | nil => simp [addVec] at h
            | cons b bs =>
              simp [addVec] at h
              rcases h with rfl | h'
              · exact ⟨a, by simp, b, by simp, rfl⟩
              · rcases iha bs h' with ⟨a', ha', b', hb', rfl⟩
                exact ⟨a', by simp [ha'], b', by simp [hb'], rfl⟩
        exact aux xs ys hz
      rcases hmem with ⟨a, ha, b, hb, rfl⟩
      exact Nat.add_le_add ((List.pairwise_cons.mp hu).1 a ha) ((List.pairwise_cons.mp hv).1 b hb)

lemma addVec_length {u v : List ℕ} (hlen : u.length = v.length) :
    (addVec u v).length = u.length := by
  induction u generalizing v with
  | nil => simp [addVec]
  | cons x xs ih =>
    cases v with
    | nil => simp at hlen
    | cons y ys => simp [addVec, ih (Nat.succ.inj hlen)]

/-- Somme des `k` premiers éléments d'une liste. -/
def topSum (k : ℕ) (l : List ℕ) : ℕ := (l.take k).sum

lemma prefixSumsAux_getElem? (a : ℕ) (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    (prefixSumsAux a l)[i]? = some (a + topSum (i + 1) l) := by
  induction l generalizing a i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [prefixSumsAux, topSum]
    | succ i =>
      simp only [prefixSumsAux, List.getElem?_cons_succ, topSum, List.take_succ_cons, List.sum_cons]
      have hi' : i < xs.length := by simp at hi; omega
      rw [ih (a + x) i hi']
      simp [topSum, add_assoc]

/-- Caractérisation de la domination par les sommes des `k` premiers termes. -/
theorem dominates_iff_topSum {u v : List ℕ} :
    Dominates u v ↔ u.length = v.length ∧ ∀ k ≤ u.length, topSum k v ≤ topSum k u := by
  constructor
  · intro h
    refine ⟨dominates_length h, ?_⟩
    intro k hk
    cases k with
    | zero => simp [topSum]
    | succ i =>
      have hi1 : i < u.length := by omega
      have hi2 : i < v.length := by have := dominates_length h; omega
      have h1 := prefixSumsAux_getElem? 0 u i hi1
      have h2 := prefixSumsAux_getElem? 0 v i hi2
      rw [zero_add] at h1 h2
      have hle : ∀ (l₁ l₂ : List ℕ), l₁.Forall₂ (· ≥ ·) l₂ →
          ∀ (j : ℕ) (x y : ℕ), l₁[j]? = some x → l₂[j]? = some y → y ≤ x := by
        intro l₁ l₂ hf
        induction hf with
        | nil => intro j _ _ h; simp at h
        | cons hab _ ih =>
          intro j x y hx hy
          cases j with
          | zero => simp at hx hy; subst hx hy; exact hab
          | succ j => exact ih j x y hx hy
      exact hle _ _ h i (topSum (i + 1) u) (topSum (i + 1) v) h1 h2
  · rintro ⟨hlen, htop⟩
    unfold Dominates prefixSums
    have aux : ∀ (p q : List ℕ) (sa sb : ℕ), p.length = q.length →
        (∀ k ≤ p.length, sb + topSum k q ≤ sa + topSum k p) →
        (prefixSumsAux sa p).Forall₂ (· ≥ ·) (prefixSumsAux sb q) := by
      intro p
      induction p with
      | nil =>
        intro q _ _ hq _
        cases q with
        | nil => exact List.Forall₂.nil
        | cons _ _ => simp at hq
      | cons p0 ps ihp =>
        intro q sa sb hq hqq
        cases q with
        | nil => simp at hq
        | cons q0 qs =>
          simp only [prefixSumsAux]
          have hhd : sb + q0 ≤ sa + p0 := by simpa [topSum] using hqq 1 (by simp)
          refine List.Forall₂.cons hhd ?_
          apply ihp qs (sa + p0) (sb + q0) (Nat.succ.inj hq)
          intro k hk
          have := hqq (k + 1) (by simp; omega)
          simp only [topSum, List.take_succ_cons, List.sum_cons] at this ⊢
          omega
    exact aux u v 0 0 hlen (by simpa using htop)

/-- Pour une liste triée décroissante `v`, `topSum (k+1) (insertDesc v c)` vaut
    `max (topSum (k+1) v) (topSum k v + c)`. -/
lemma topSum_insertDesc {v : List ℕ} (hv : v.Pairwise (· ≥ ·)) (c : ℕ) (k : ℕ) :
    topSum k (insertDesc v c) =
      match k with
      | 0 => 0
      | k' + 1 => max (topSum (k' + 1) v) (topSum k' v + c) := by
  induction v generalizing k with
  | nil => cases k <;> simp [topSum, insertDesc]
  | cons x xs ih =>
    cases k with
    | zero => simp [topSum]
    | succ k' =>
      unfold insertDesc
      split_ifs with hcx
      · simp only [topSum, List.take_succ_cons, List.sum_cons]
        have hstep : ((x :: xs).take (k' + 1)).sum ≤ ((x :: xs).take k').sum + c := by
          by_cases hk : k' < (x :: xs).length
          · have hdrop : ((x :: xs).take (k' + 1)).sum = ((x :: xs).take k').sum + (x :: xs)[k'] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.sum_append,
                List.sum_singleton]
            rw [hdrop]
            have hmem : (x :: xs)[k'] ∈ x :: xs := List.getElem_mem hk
            have hle : (x :: xs)[k'] ≤ c := by
              rcases List.mem_cons.mp hmem with heq | hxs
              · rw [heq]; exact hcx
              · exact le_trans ((List.pairwise_cons.mp hv).1 _ hxs) hcx
            exact Nat.add_le_add_left hle _
          · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]; omega
        have h1 : ((x :: xs).take (k' + 1)).sum = x + (xs.take k').sum := by
          simp [List.take_succ_cons]
        have h2 : ((x :: xs).take (k' + 1)).sum ≤ ((x :: xs).take k').sum + c := hstep
        have hres : max (x + (xs.take k').sum) (((x :: xs).take k').sum + c) =
            ((x :: xs).take k').sum + c := max_eq_right (by omega)
        rw [hres, add_comm]
      · have hxs : xs.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hv).2
        simp only [topSum, List.take_succ_cons, List.sum_cons]
        have hrec := ih hxs k'
        cases k' with
        | zero => simp only [topSum, List.take_zero, List.sum_nil, add_zero] at hrec ⊢; omega
        | succ k'' =>
          simp only [topSum, List.take_succ_cons, List.sum_cons] at hrec ⊢
          rw [hrec]
          omega

/-- `insertDesc` est monotone pour la domination entre listes décroissantes. -/
theorem dominates_insertDesc {u v : List ℕ} (hu : u.Pairwise (· ≥ ·)) (hv : v.Pairwise (· ≥ ·))
    (hdom : Dominates u v) (c : ℕ) :
    Dominates (insertDesc u c) (insertDesc v c) := by
  rw [dominates_iff_topSum] at hdom ⊢
  rcases hdom with ⟨hlen, htop⟩
  refine ⟨by rw [insertDesc_length, insertDesc_length, hlen], ?_⟩
  intro k hk
  rw [insertDesc_length] at hk
  rw [topSum_insertDesc hu c k, topSum_insertDesc hv c k]
  cases k with
  | zero => simp
  | succ k' =>
    have h2 : topSum k' v ≤ topSum k' u := htop k' (by omega)
    have h1 : topSum (k' + 1) v ≤ topSum (k' + 1) u := by
      by_cases hle : k' + 1 ≤ u.length
      · exact htop (k' + 1) hle
      · have hlen_eq : k' = u.length := by omega
        subst hlen_eq
        unfold topSum at h2 ⊢
        have hv1 : v.take (u.length + 1) = v := List.take_of_length_le (by omega)
        have hu1 : u.take (u.length + 1) = u := List.take_of_length_le (by omega)
        have hv2 : v.take u.length = v := List.take_of_length_le (by omega)
        have hu2 : u.take u.length = u := List.take_of_length_le le_rfl
        simp only [hv1, hu1]
        simpa [hv2, hu2] using h2
    simp only
    exact max_le_max h1 (by omega)

lemma topSum_addVec {u v : List ℕ} (hlen : u.length = v.length) (k : ℕ) :
    topSum k (addVec u v) = topSum k u + topSum k v := by
  induction u generalizing v k with
  | nil =>
    cases v with
    | nil => simp [topSum, addVec]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases v with
    | nil => simp at hlen
    | cons y ys =>
      cases k with
      | zero => simp [topSum]
      | succ k' =>
        simp only [addVec, topSum, List.take_succ_cons, List.sum_cons]
        have := ih (Nat.succ.inj hlen) k'
        simp only [topSum] at this
        omega

/-- Tri par insertion décroissant d'une liste d'entiers naturels. -/
def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc (sortDesc xs) x

lemma sortDesc_length (l : List ℕ) : (sortDesc l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortDesc, insertDesc_length, ih]

lemma sortDesc_pairwise (l : List ℕ) : (sortDesc l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insertDesc_pairwise ih x

lemma insertDesc_perm (l : List ℕ) (c : ℕ) : (insertDesc l c).Perm (c :: l) := by
  induction l with
  | nil => simp [insertDesc]
  | cons x xs ih =>
    unfold insertDesc
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons x ih).trans (List.Perm.swap c x xs)

lemma sortDesc_perm (l : List ℕ) : (sortDesc l).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons x xs ih => exact (insertDesc_perm _ x).trans (List.Perm.cons x ih)

lemma sortDesc_normSq (l : List ℕ) : listNormSq (sortDesc l) = listNormSq l := by
  have hperm : ∀ a b : List ℕ, a.Perm b → listNormSq a = listNormSq b := by
    intro a b h
    induction h with
    | nil => rfl
    | cons x _ ih => simp [listNormSq, ih]
    | swap x y _ => simp [listNormSq]; ring
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  exact hperm _ _ (sortDesc_perm l)

lemma subset_sum_le_topSum_sortDesc (l : List ℕ) (T : Finset (Fin l.length)) :
    (∑ j ∈ T, l[j.val]) ≤ topSum T.card (sortDesc l) := by
  induction l with
  | nil =>
    have hT : T = ∅ := by ext j; exact Fin.elim0 j
    simp [hT, topSum]
  | cons x xs ih =>
    rw [sortDesc, topSum_insertDesc (sortDesc_pairwise xs) x T.card]
    let T' : Finset (Fin xs.length) := Finset.univ.filter (fun j => j.succ ∈ T)
    have hsplit : ∑ j ∈ T, (x :: xs)[j.val] =
        (if (0 : Fin (x :: xs).length) ∈ T then x else 0) + ∑ j ∈ T', xs[j.val] := by
      have : ∑ j ∈ T, (x :: xs)[j.val] =
          ∑ j ∈ T.filter (fun j => j = 0), (x :: xs)[j.val] +
          ∑ j ∈ T.filter (fun j => j ≠ 0), (x :: xs)[j.val] :=
        (Finset.sum_filter_add_sum_filter_not T (fun j => j = 0) _).symm
      rw [this]
      congr 1
      · by_cases h0 : (0 : Fin (x :: xs).length) ∈ T
        · have : T.filter (fun j => j = 0) = {0} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
          simp [h0, this]
        · have : T.filter (fun j => j = 0) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨hj, rfl⟩; exact h0 hj
          simp [h0, this]
      · refine Finset.sum_bij (fun j hj => j.pred (Finset.mem_filter.mp hj).2) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pred]
          exact (Finset.mem_filter.mp hj).1
        · intro a ha b hb h
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          simpa [ha', hb'] using congrArg Fin.succ h
        · intro j hj
          simp only [T', Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨j.succ, Finset.mem_filter.mpr ⟨hj, Fin.succ_ne_zero j⟩, Fin.pred_succ j⟩
        · intro j hj
          have hne : j ≠ 0 := (Finset.mem_filter.mp hj).2
          cases j using Fin.cases with
          | zero => exact absurd rfl hne
          | succ j' => simp
    have hcard_eq : T.card = (if (0 : Fin (x :: xs).length) ∈ T then 1 else 0) + T'.card := by
      have hcard_ne : (T.filter (fun j => j ≠ 0)).card = T'.card := by
        refine Finset.card_bij (fun j hj => j.pred (Finset.mem_filter.mp hj).2) ?_ ?_ ?_
        · intro j hj
          simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pred]
          exact (Finset.mem_filter.mp hj).1
        · intro a ha b hb h
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          simpa [ha', hb'] using congrArg Fin.succ h
        · intro j hj
          simp only [T', Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨j.succ, Finset.mem_filter.mpr ⟨hj, Fin.succ_ne_zero j⟩, Fin.pred_succ j⟩
      rw [← Finset.card_filter_add_card_filter_not (s := T) (p := fun j => j = 0), hcard_ne]
      congr 1
      by_cases h0 : (0 : Fin (x :: xs).length) ∈ T
      · have : T.filter (fun j => j = 0) = {0} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
        simp [h0, this]
      · have : T.filter (fun j => j = 0) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hj, rfl⟩; exact h0 hj
        simp [h0, this]
    rw [hsplit]
    have hih := ih T'
    by_cases h0 : (0 : Fin (x :: xs).length) ∈ T
    · simp only [h0, ↓reduceIte] at hcard_eq ⊢
      rw [hcard_eq, show 1 + T'.card = T'.card + 1 by omega]
      exact le_max_of_le_right (by omega)
    · simp only [h0, ↓reduceIte, zero_add] at hcard_eq ⊢
      rw [hcard_eq]
      cases hc : T'.card with
      | zero => rw [Finset.card_eq_zero.mp hc]; simp
      | succ k' => rw [hc] at hih; exact le_max_of_le_left hih

lemma dominates_sortDesc_of_subset_sum {l v : List ℕ} (hlen : v.length = l.length)
    (hsub : ∀ T : Finset (Fin l.length), (∑ j ∈ T, l[j.val]) ≤ topSum T.card v) :
    Dominates v (sortDesc l) := by
  rw [dominates_iff_topSum]
  refine ⟨by rw [sortDesc_length, hlen], ?_⟩
  intro k hk
  rw [hlen] at hk
  have hex : ∀ (a : List ℕ) (m : ℕ), m ≤ a.length →
      ∃ T : Finset (Fin a.length), T.card = m ∧ (∑ j ∈ T, a[j.val]) = topSum m (sortDesc a) := by
    intro a
    induction a with
    | nil =>
      intro m hm
      have : m = 0 := by simp at hm; omega
      subst this; exact ⟨∅, rfl, by simp [topSum, sortDesc]⟩
    | cons x xs ih =>
      intro m hm
      rw [sortDesc, topSum_insertDesc (sortDesc_pairwise xs) x m]
      cases m with
      | zero => exact ⟨∅, rfl, by simp [topSum]⟩
      | succ k' =>
        by_cases hfull : k' + 1 ≤ xs.length
        · by_cases hcmp : topSum k' (sortDesc xs) + x ≤ topSum (k' + 1) (sortDesc xs)
          · rcases ih (k' + 1) hfull with ⟨T', hcard, hsum⟩
            let T := T'.map ⟨Fin.succ, Fin.succ_injective _⟩
            refine ⟨T, by simp [T, hcard], ?_⟩
            rw [Finset.sum_map]
            simp only [Function.Embedding.coeFn_mk, Fin.val_succ, List.getElem_cons_succ]
            rw [hsum, max_eq_left hcmp]
          · rcases ih k' (by omega) with ⟨T', hcard, hsum⟩
            let T := insert (0 : Fin (x :: xs).length) (T'.map ⟨Fin.succ, Fin.succ_injective _⟩)
            have h0nmem : (0 : Fin (x :: xs).length) ∉ T'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
              simp [Finset.mem_map]
            refine ⟨T, by simp [T, h0nmem, hcard], ?_⟩
            rw [Finset.sum_insert h0nmem, Finset.sum_map]
            simp only [Function.Embedding.coeFn_mk, Fin.val_zero, Fin.val_succ,
              List.getElem_cons_zero, List.getElem_cons_succ]
            have hle' : topSum (k' + 1) (sortDesc xs) ≤ topSum k' (sortDesc xs) + x := by omega
            rw [hsum, max_eq_right hle', add_comm]
        · have hk' : k' = xs.length := by simp at hm; omega
          subst hk'
          have h1 : topSum (xs.length + 1) (sortDesc xs) = (sortDesc xs).sum := by
            unfold topSum; rw [List.take_of_length_le (by rw [sortDesc_length]; omega)]
          have h2 : topSum xs.length (sortDesc xs) = (sortDesc xs).sum := by
            unfold topSum; rw [List.take_of_length_le (by rw [sortDesc_length])]
          rcases ih xs.length le_rfl with ⟨T', hcard, hsum⟩
          let T := insert (0 : Fin (x :: xs).length) (T'.map ⟨Fin.succ, Fin.succ_injective _⟩)
          have h0nmem : (0 : Fin (x :: xs).length) ∉ T'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
            simp [Finset.mem_map]
          refine ⟨T, by simp [T, h0nmem, hcard], ?_⟩
          rw [Finset.sum_insert h0nmem, Finset.sum_map]
          simp only [Function.Embedding.coeFn_mk, Fin.val_zero, Fin.val_succ,
            List.getElem_cons_zero, List.getElem_cons_succ, hsum, h1, h2]
          rw [max_eq_right (Nat.le_add_right _ _), add_comm]
  rcases hex l k hk with ⟨T, hcard, hsum⟩
  rw [← hsum, ← hcard]
  exact hsub T

def subsetSumInt {d : ℕ} (S : Finset (SignVec d)) (j : Fin d) : ℤ :=
  ∑ x ∈ S, signInt (x j)

def absList {d : ℕ} (s : Fin d → ℤ) : List ℕ :=
  List.ofFn (fun j : Fin d => (s j).natAbs)

lemma absList_length {d : ℕ} (s : Fin d → ℤ) : (absList s).length = d := by
  simp [absList]

lemma absList_normSq {d : ℕ} (s : Fin d → ℤ) :
    (listNormSq (absList s) : ℝ) = ∑ j : Fin d, (s j : ℝ) ^ 2 := by
  have aux : ∀ (l : List ℕ), (listNormSq l : ℝ) = (l.map (fun x : ℕ => (x : ℝ) ^ 2)).sum := by
    intro l; induction l with
    | nil => simp [listNormSq]
    | cons x xs ih => simp [listNormSq, ih, sq]
  rw [aux, absList, List.map_ofFn]
  have hsum : (List.ofFn ((fun x : ℕ => (x : ℝ) ^ 2) ∘ fun j : Fin d => (s j).natAbs)).sum =
      ∑ j : Fin d, ((s j).natAbs : ℝ) ^ 2 := by
    change (List.ofFn (fun j : Fin d => ((s j).natAbs : ℝ) ^ 2)).sum = _
    simp [List.sum_ofFn]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have habs : ((s j).natAbs : ℝ) = |(s j : ℝ)| := by
    have h1 : ((s j).natAbs : ℤ) = |s j| := Int.natCast_natAbs (s j)
    have h2 : (((s j).natAbs : ℤ) : ℝ) = ((|s j| : ℤ) : ℝ) := congrArg Int.cast h1
    simpa [Int.cast_abs] using h2
  rw [habs, sq_abs]

lemma dominates_addVec_of_sum {d : ℕ} {u v : List ℕ} {s₀ s₁ : Fin d → ℤ}
    (hu_len : u.length = d) (hv_len : v.length = d)
    (hu_dom : Dominates u (sortDesc (absList s₀)))
    (hv_dom : Dominates v (sortDesc (absList s₁))) :
    Dominates (addVec u v) (sortDesc (absList (s₀ + s₁))) := by
  rw [dominates_iff_topSum] at hu_dom hv_dom
  apply dominates_sortDesc_of_subset_sum
  · rw [addVec_length (hu_len.trans hv_len.symm), hu_len, absList_length]
  · intro T
    rw [topSum_addVec (hu_len.trans hv_len.symm)]
    have hlen0 : (absList (s₀ + s₁)).length = d := absList_length _
    let f : Fin (absList (s₀ + s₁)).length → Fin d := fun j => ⟨j.val, lt_of_lt_of_eq j.isLt hlen0⟩
    have hget_f : ∀ (s : Fin d → ℤ) (j : Fin (absList (s₀ + s₁)).length),
        (absList s)[j.val]'(lt_of_lt_of_eq j.isLt (hlen0.trans (absList_length s).symm)) =
          (s (f j)).natAbs := by
      intro s j
      unfold absList
      exact List.getElem_ofFn _
    have htri : ∑ j ∈ T, (absList (s₀ + s₁))[j.val] ≤
        ∑ j ∈ T, (s₀ (f j)).natAbs + ∑ j ∈ T, (s₁ (f j)).natAbs := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hget_f (s₀ + s₁) j]
      exact Int.natAbs_add_le _ _
    have h0 : ∑ j ∈ T, (s₀ (f j)).natAbs ≤ topSum T.card u := by
      have hlen_s0 : (absList s₀).length = d := absList_length s₀
      let emb0 : Fin (absList (s₀ + s₁)).length ↪ Fin (absList s₀).length :=
        ⟨fun j => ⟨j.val, lt_of_lt_of_eq j.isLt (hlen0.trans hlen_s0.symm)⟩,
          fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      let T₀ : Finset (Fin (absList s₀).length) := T.map emb0
      have hcard : T₀.card = T.card := by simp [T₀]
      have h1 := subset_sum_le_topSum_sortDesc (absList s₀) T₀
      have hsum_eq : ∑ j ∈ T₀, (absList s₀)[j.val] = ∑ j ∈ T, (s₀ (f j)).natAbs := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun j _ => hget_f s₀ j
      rw [hsum_eq, hcard] at h1
      have hle_len : T.card ≤ u.length := by
        calc T.card ≤ (absList (s₀ + s₁)).length := by simpa using Finset.card_le_univ T
          _ = d := hlen0
          _ = u.length := hu_len.symm
      exact h1.trans (hu_dom.2 T.card hle_len)
    have h1 : ∑ j ∈ T, (s₁ (f j)).natAbs ≤ topSum T.card v := by
      have hlen_s1 : (absList s₁).length = d := absList_length s₁
      let emb1 : Fin (absList (s₀ + s₁)).length ↪ Fin (absList s₁).length :=
        ⟨fun j => ⟨j.val, lt_of_lt_of_eq j.isLt (hlen0.trans hlen_s1.symm)⟩,
          fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      let T₁ : Finset (Fin (absList s₁).length) := T.map emb1
      have hcard : T₁.card = T.card := by simp [T₁]
      have h1 := subset_sum_le_topSum_sortDesc (absList s₁) T₁
      have hsum_eq : ∑ j ∈ T₁, (absList s₁)[j.val] = ∑ j ∈ T, (s₁ (f j)).natAbs := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun j _ => hget_f s₁ j
      rw [hsum_eq, hcard] at h1
      have hle_len : T.card ≤ v.length := by
        calc T.card ≤ (absList (s₀ + s₁)).length := by simpa using Finset.card_le_univ T
          _ = d := hlen0
          _ = v.length := hv_len.symm
      exact h1.trans (hv_dom.2 T.card hle_len)
    exact htri.trans (Nat.add_le_add h0 h1)

lemma split_last_coord {d : ℕ} (S : Finset (SignVec (d + 1))) :
    ∃ (S₀ S₁ : Finset (SignVec d)),
      S₀.card + S₁.card = S.card ∧
      S₀.card ≤ S₁.card ∧
      (∀ j : Fin d, subsetSumInt S j.castSucc = subsetSumInt S₀ j + subsetSumInt S₁ j) ∧
      (subsetSumInt S (Fin.last d)).natAbs = S.card - 2 * S₀.card := by
  let proj : SignVec (d + 1) → SignVec d := fun x j => x j.castSucc
  let A : Finset (SignVec d) := (S.filter (fun x => x (Fin.last d) = false)).image proj
  let B : Finset (SignVec d) := (S.filter (fun x => x (Fin.last d) = true)).image proj
  have hinj_false : Set.InjOn proj (S.filter (fun x => x (Fin.last d) = false) : Set _) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    ext j; cases j using Fin.lastCases with
    | last => exact hx.2.trans hy.2.symm
    | cast j' => exact congrFun hxy j'
  have hinj_true : Set.InjOn proj (S.filter (fun x => x (Fin.last d) = true) : Set _) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    ext j; cases j using Fin.lastCases with
    | last => exact hx.2.trans hy.2.symm
    | cast j' => exact congrFun hxy j'
  have hcardA : A.card = (S.filter (fun x => x (Fin.last d) = false)).card :=
    Finset.card_image_of_injOn hinj_false
  have hcardB : B.card = (S.filter (fun x => x (Fin.last d) = true)).card :=
    Finset.card_image_of_injOn hinj_true
  have hsum_card : A.card + B.card = S.card := by
    rw [hcardA, hcardB]
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x (Fin.last d) = false)
    have hnot : S.filter (fun x => ¬x (Fin.last d) = false) =
        S.filter (fun x => x (Fin.last d) = true) := by
      ext x; simp only [Finset.mem_filter]; cases x (Fin.last d) <;> simp
    rw [hnot] at h; exact h
  have hcoord : ∀ j : Fin d, subsetSumInt S j.castSucc = subsetSumInt A j + subsetSumInt B j := by
    intro j
    unfold subsetSumInt
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x => x (Fin.last d) = false)]
    have hnot : S.filter (fun x => ¬x (Fin.last d) = false) =
        S.filter (fun x => x (Fin.last d) = true) := by
      ext x; simp only [Finset.mem_filter]; cases x (Fin.last d) <;> simp
    rw [hnot, Finset.sum_image hinj_false, Finset.sum_image hinj_true]
  have hlast : subsetSumInt S (Fin.last d) = (B.card : ℤ) - (A.card : ℤ) := by
    unfold subsetSumInt
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x => x (Fin.last d) = false)]
    have hnot : S.filter (fun x => ¬x (Fin.last d) = false) =
        S.filter (fun x => x (Fin.last d) = true) := by
      ext x; simp only [Finset.mem_filter]; cases x (Fin.last d) <;> simp
    rw [hnot, hcardA, hcardB]
    have h1 : ∑ x ∈ S.filter (fun x => x (Fin.last d) = false), signInt (x (Fin.last d)) =
        -((S.filter (fun x => x (Fin.last d) = false)).card : ℤ) := by
      have : ∀ x ∈ S.filter (fun x => x (Fin.last d) = false), signInt (x (Fin.last d)) = -1 := by
        intro x hx; simp [(Finset.mem_filter.mp hx).2, signInt]
      rw [Finset.sum_congr rfl this]; simp
    have h2 : ∑ x ∈ S.filter (fun x => x (Fin.last d) = true), signInt (x (Fin.last d)) =
        ((S.filter (fun x => x (Fin.last d) = true)).card : ℤ) := by
      have : ∀ x ∈ S.filter (fun x => x (Fin.last d) = true), signInt (x (Fin.last d)) = 1 := by
        intro x hx; simp [(Finset.mem_filter.mp hx).2, signInt]
      rw [Finset.sum_congr rfl this]; simp
    rw [h1, h2]; ring
  by_cases hle : A.card ≤ B.card
  · refine ⟨A, B, hsum_card, hle, hcoord, ?_⟩
    rw [hlast]; omega
  · refine ⟨B, A, by omega, by omega, fun j => by rw [hcoord j, add_comm], ?_⟩
    rw [hlast]; omega

lemma absList_snoc {d : ℕ} (s : Fin d → ℤ) (s' : Fin (d + 1) → ℤ)
    (hcast : ∀ j : Fin d, s' j.castSucc = s j) :
    sortDesc (absList s') = insertDesc (sortDesc (absList s)) (s' (Fin.last d)).natAbs := by
  have hperm : (absList s').Perm ((s' (Fin.last d)).natAbs :: absList s) := by
    have hofFn : absList s' = List.ofFn (fun j : Fin (d + 1) => (s' j).natAbs) := rfl
    rw [hofFn, List.ofFn_succ']
    have hmap : List.ofFn (fun j : Fin d => (s' j.castSucc).natAbs) = absList s := by
      simp [absList, hcast]
    rw [hmap, List.concat_eq_append]
    exact List.perm_append_comm
  have hperm2 : (sortDesc (absList s')).Perm (insertDesc (sortDesc (absList s)) (s' (Fin.last d)).natAbs) :=
    (sortDesc_perm _).trans <| hperm.trans <| (List.Perm.cons _ (sortDesc_perm _).symm).trans
      (insertDesc_perm _ _).symm
  exact List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
    (sortDesc_pairwise _) (insertDesc_pairwise (sortDesc_pairwise _) _) hperm2

def frontier0 : List (List (List ℕ)) :=
  [
    [[]],
    [[]]
  ]

def frontier1 : List (List (List ℕ)) :=
  [
    [[0]],
    [[1]],
    [[0]]
  ]

def frontier2 : List (List (List ℕ)) :=
  [
    [[0, 0]],
    [[1, 1]],
    [[2, 0]],
    [[1, 1]],
    [[0, 0]]
  ]

def frontier3 : List (List (List ℕ)) :=
  [
    [[0, 0, 0]],
    [[1, 1, 1]],
    [[2, 2, 0]],
    [[3, 1, 1]],
    [[4, 0, 0], [2, 2, 2]],
    [[3, 1, 1]],
    [[2, 2, 0]],
    [[1, 1, 1]],
    [[0, 0, 0]]
  ]

def frontier4 : List (List (List ℕ)) :=
  [
    [[0, 0, 0, 0]],
    [[1, 1, 1, 1]],
    [[2, 2, 2, 0]],
    [[3, 3, 1, 1]],
    [[4, 4, 0, 0], [4, 2, 2, 2]],
    [[5, 3, 1, 1], [3, 3, 3, 3]],
    [[6, 2, 2, 0], [4, 4, 2, 2]],
    [[7, 1, 1, 1], [5, 3, 3, 1]],
    [[8, 0, 0, 0], [6, 2, 2, 2], [4, 4, 4, 0]],
    [[7, 1, 1, 1], [5, 3, 3, 1]],
    [[6, 2, 2, 0], [4, 4, 2, 2]],
    [[5, 3, 1, 1], [3, 3, 3, 3]],
    [[4, 4, 0, 0], [4, 2, 2, 2]],
    [[3, 3, 1, 1]],
    [[2, 2, 2, 0]],
    [[1, 1, 1, 1]],
    [[0, 0, 0, 0]]
  ]

def frontier5 : List (List (List ℕ)) :=
  [
    [[0, 0, 0, 0, 0]],
    [[1, 1, 1, 1, 1]],
    [[2, 2, 2, 2, 0]],
    [[3, 3, 3, 1, 1]],
    [[4, 4, 4, 0, 0], [4, 4, 2, 2, 2]],
    [[5, 5, 3, 1, 1], [5, 3, 3, 3, 3]],
    [[6, 6, 2, 2, 0], [6, 4, 4, 2, 2], [4, 4, 4, 4, 4]],
    [[7, 7, 1, 1, 1], [7, 5, 3, 3, 1], [5, 5, 5, 3, 3]],
    [[8, 8, 0, 0, 0], [8, 6, 2, 2, 2], [8, 4, 4, 4, 0], [6, 6, 4, 4, 2]],
    [[9, 7, 1, 1, 1], [9, 5, 3, 3, 1], [7, 7, 3, 3, 3], [7, 5, 5, 5, 1]],
    [[10, 6, 2, 2, 0], [10, 4, 4, 2, 2], [8, 8, 2, 2, 2], [8, 6, 4, 4, 2], [6, 6, 6, 6, 0]],
    [[11, 5, 3, 1, 1], [11, 3, 3, 3, 3], [9, 7, 3, 3, 1], [9, 5, 5, 3, 3], [7, 7, 5, 5, 1]],
    [[12, 4, 4, 0, 0], [12, 4, 2, 2, 2], [10, 6, 4, 2, 2], [10, 4, 4, 4, 4], [8, 8, 4, 4, 0], [8, 6, 6, 4, 2]],
    [[13, 3, 3, 1, 1], [11, 5, 5, 1, 1], [11, 5, 3, 3, 3], [9, 7, 5, 3, 1], [9, 5, 5, 5, 3], [7, 7, 7, 3, 3]],
    [[14, 2, 2, 2, 0], [12, 4, 4, 2, 2], [10, 6, 6, 2, 0], [10, 6, 4, 4, 2], [8, 8, 6, 2, 2], [8, 6, 6, 4, 4]],
    [[15, 1, 1, 1, 1], [13, 3, 3, 3, 1], [11, 5, 5, 3, 1], [9, 7, 7, 1, 1], [9, 7, 5, 3, 3], [7, 7, 5, 5, 5]],
    [[16, 0, 0, 0, 0], [14, 2, 2, 2, 2], [12, 4, 4, 4, 0], [10, 6, 6, 2, 2], [8, 8, 8, 0, 0], [8, 8, 4, 4, 4], [6, 6, 6, 6, 6]],
    [[15, 1, 1, 1, 1], [13, 3, 3, 3, 1], [11, 5, 5, 3, 1], [9, 7, 7, 1, 1], [9, 7, 5, 3, 3], [7, 7, 5, 5, 5]],
    [[14, 2, 2, 2, 0], [12, 4, 4, 2, 2], [10, 6, 6, 2, 0], [10, 6, 4, 4, 2], [8, 8, 6, 2, 2], [8, 6, 6, 4, 4]],
    [[13, 3, 3, 1, 1], [11, 5, 5, 1, 1], [11, 5, 3, 3, 3], [9, 7, 5, 3, 1], [9, 5, 5, 5, 3], [7, 7, 7, 3, 3]],
    [[12, 4, 4, 0, 0], [12, 4, 2, 2, 2], [10, 6, 4, 2, 2], [10, 4, 4, 4, 4], [8, 8, 4, 4, 0], [8, 6, 6, 4, 2]],
    [[11, 5, 3, 1, 1], [11, 3, 3, 3, 3], [9, 7, 3, 3, 1], [9, 5, 5, 3, 3], [7, 7, 5, 5, 1]],
    [[10, 6, 2, 2, 0], [10, 4, 4, 2, 2], [8, 8, 2, 2, 2], [8, 6, 4, 4, 2], [6, 6, 6, 6, 0]],
    [[9, 7, 1, 1, 1], [9, 5, 3, 3, 1], [7, 7, 3, 3, 3], [7, 5, 5, 5, 1]]
  ]

def frontier6 : List (List (List ℕ)) :=
  [
    [[0, 0, 0, 0, 0, 0]],
    [[1, 1, 1, 1, 1, 1]],
    [[2, 2, 2, 2, 2, 0]],
    [[3, 3, 3, 3, 1, 1]],
    [[4, 4, 4, 4, 0, 0], [4, 4, 4, 2, 2, 2]],
    [[5, 5, 5, 3, 1, 1], [5, 5, 3, 3, 3, 3]],
    [[6, 6, 6, 2, 2, 0], [6, 6, 4, 4, 2, 2], [6, 4, 4, 4, 4, 4]],
    [[7, 7, 7, 1, 1, 1], [7, 7, 5, 3, 3, 1], [7, 5, 5, 5, 3, 3], [5, 5, 5, 5, 5, 5]],
    [[8, 8, 8, 0, 0, 0], [8, 8, 6, 2, 2, 2], [8, 8, 4, 4, 4, 0], [8, 6, 6, 4, 4, 2], [6, 6, 6, 6, 4, 4]],
    [[9, 9, 7, 1, 1, 1], [9, 9, 5, 3, 3, 1], [9, 7, 7, 3, 3, 3], [9, 7, 5, 5, 5, 1], [7, 7, 7, 5, 5, 3]],
    [[10, 10, 6, 2, 2, 0], [10, 10, 4, 4, 2, 2], [10, 8, 8, 2, 2, 2], [10, 8, 6, 4, 4, 2], [10, 6, 6, 6, 6, 0], [8, 8, 8, 4, 4, 4], [8, 8, 6, 6, 6, 2]],
    [[11, 11, 5, 3, 1, 1], [11, 11, 3, 3, 3, 3], [11, 9, 7, 3, 3, 1], [11, 9, 5, 5, 3, 3], [11, 7, 7, 5, 5, 1], [9, 9, 9, 3, 3, 3], [9, 9, 7, 5, 5, 3], [9, 7, 7, 7, 7, 1]],
    [[12, 12, 4, 4, 0, 0], [12, 12, 4, 2, 2, 2], [12, 10, 6, 4, 2, 2], [12, 10, 4, 4, 4, 4], [12, 8, 8, 4, 4, 0], [12, 8, 6, 6, 4, 2], [10, 10, 8, 4, 4, 2], [10, 10, 6, 6, 4, 4], [10, 8, 8, 6, 6, 2], [8, 8, 8, 8, 8, 0]],
    [[13, 13, 3, 3, 1, 1], [13, 11, 5, 5, 1, 1], [13, 11, 5, 3, 3, 3], [13, 9, 7, 5, 3, 1], [13, 9, 5, 5, 5, 3], [13, 7, 7, 7, 3, 3], [11, 11, 7, 5, 3, 3], [11, 11, 5, 5, 5, 5], [11, 9, 9, 5, 5, 1], [11, 9, 7, 7, 5, 3], [9, 9, 9, 7, 7, 1]],
    [[14, 14, 2, 2, 2, 0], [14, 12, 4, 4, 2, 2], [14, 10, 6, 6, 2, 0], [14, 10, 6, 4, 4, 2], [14, 8, 8, 6, 2, 2], [14, 8, 6, 6, 4, 4], [12, 12, 6, 6, 2, 2], [12, 12, 6, 4, 4, 4], [12, 10, 8, 6, 4, 2], [12, 10, 6, 6, 6, 4], [12, 8, 8, 8, 4, 4], [10, 10, 10, 6, 6, 0], [10, 10, 8, 8, 6, 2]],
    [[15, 15, 1, 1, 1, 1], [15, 13, 3, 3, 3, 1], [15, 11, 5, 5, 3, 1], [15, 9, 7, 7, 1, 1], [15, 9, 7, 5, 3, 3], [15, 7, 7, 5, 5, 5], [13, 13, 5, 5, 3, 3], [13, 11, 7, 7, 3, 1], [13, 11, 7, 5, 5, 3], [13, 9, 9, 7, 3, 3], [13, 9, 7, 7, 5, 5], [11, 11, 9, 7, 5, 1], [11, 11, 7, 7, 7, 3], [11, 9, 9, 9, 5, 3]],
    [[16, 16, 0, 0, 0, 0], [16, 14, 2, 2, 2, 2], [16, 12, 4, 4, 4, 0], [16, 10, 6, 6, 2, 2], [16, 8, 8, 8, 0, 0], [16, 8, 8, 4, 4, 4], [16, 6, 6, 6, 6, 6], [14, 14, 4, 4, 4, 2], [14, 12, 6, 6, 4, 2], [14, 10, 8, 8, 2, 2], [14, 10, 8, 6, 4, 4], [14, 8, 8, 6, 6, 6], [12, 12, 8, 8, 4, 0], [12, 12, 8, 6, 6, 2], [12, 10, 10, 8, 4, 2], [12, 10, 8, 8, 6, 4], [10, 10, 10, 10, 4, 4]],
    [[17, 15, 1, 1, 1, 1], [17, 13, 3, 3, 3, 1], [17, 11, 5, 5, 3, 1], [17, 9, 7, 7, 1, 1], [17, 9, 7, 5, 3, 3], [17, 7, 7, 5, 5, 5], [15, 15, 3, 3, 3, 3], [15, 13, 5, 5, 5, 1], [15, 11, 7, 7, 3, 3], [15, 9, 9, 9, 1, 1], [15, 9, 9, 5, 5, 5], [15, 7, 7, 7, 7, 7], [13, 13, 7, 7, 5, 1], [13, 11, 9, 9, 3, 1], [13, 11, 9, 7, 5, 3], [13, 9, 9, 7, 7, 5], [11, 11, 11, 9, 3, 3], [11, 11, 9, 9, 5, 5]],
    [[18, 14, 2, 2, 2, 0], [18, 12, 4, 4, 2, 2], [18, 10, 6, 6, 2, 0], [18, 10, 6, 4, 4, 2], [18, 8, 8, 6, 2, 2], [18, 8, 6, 6, 4, 4], [16, 16, 2, 2, 2, 2], [16, 14, 4, 4, 4, 2], [16, 12, 6, 6, 4, 2], [16, 10, 8, 8, 2, 2], [16, 10, 8, 6, 4, 4], [16, 8, 8, 6, 6, 6], [14, 14, 6, 6, 6, 0], [14, 12, 8, 8, 4, 2], [14, 10, 10, 10, 2, 0], [14, 10, 10, 6, 6, 4], [14, 8, 8, 8, 8, 6], [12, 12, 10, 10, 2, 2], [12, 12, 10, 8, 4, 4], [12, 10, 10, 8, 6, 6]],
    [[19, 13, 3, 3, 1, 1], [19, 11, 5, 5, 1, 1], [19, 11, 5, 3, 3, 3], [19, 9, 7, 5, 3, 1], [19, 9, 5, 5, 5, 3], [19, 7, 7, 7, 3, 3], [17, 15, 3, 3, 3, 1], [17, 13, 5, 5, 3, 3], [17, 11, 7, 7, 3, 1], [17, 11, 7, 5, 5, 3], [17, 9, 9, 7, 3, 3], [17, 9, 7, 7, 5, 5], [15, 15, 5, 5, 5, 1], [15, 13, 7, 7, 5, 1], [15, 11, 9, 9, 3, 1], [15, 11, 9, 7, 5, 3], [15, 9, 9, 7, 7, 5], [13, 13, 9, 9, 3, 3], [13, 11, 11, 11, 1, 1], [13, 11, 11, 7, 5, 5], [13, 9, 9, 9, 7, 7], [11, 11, 11, 7, 7, 7]],
    [[20, 12, 4, 4, 0, 0], [20, 12, 4, 2, 2, 2], [20, 10, 6, 4, 2, 2], [20, 10, 4, 4, 4, 4], [20, 8, 8, 4, 4, 0], [20, 8, 6, 6, 4, 2], [18, 14, 4, 4, 2, 2], [18, 12, 6, 6, 2, 2], [18, 12, 6, 4, 4, 4], [18, 10, 8, 6, 4, 2], [18, 10, 6, 6, 6, 4], [18, 8, 8, 8, 4, 4], [16, 16, 4, 4, 4, 0], [16, 14, 6, 6, 4, 2], [16, 12, 8, 8, 4, 0], [16, 12, 8, 6, 6, 2], [16, 10, 10, 8, 4, 2], [16, 10, 8, 8, 6, 4], [14, 14, 8, 8, 4, 2], [14, 12, 10, 10, 2, 2], [14, 12, 10, 8, 4, 4], [14, 10, 10, 8, 6, 6], [12, 12, 12, 12, 0, 0], [12, 12, 12, 6, 6, 6], [12, 10, 10, 8, 8, 8]],
    [[21, 11, 5, 3, 1, 1], [21, 11, 3, 3, 3, 3], [21, 9, 7, 3, 3, 1], [21, 9, 5, 5, 3, 3], [21, 7, 7, 5, 5, 1], [19, 13, 5, 5, 1, 1], [19, 13, 5, 3, 3, 3], [19, 11, 7, 5, 3, 3], [19, 11, 5, 5, 5, 5], [19, 9, 9, 5, 5, 1], [19, 9, 7, 7, 5, 3], [17, 15, 5, 5, 3, 1], [17, 13, 7, 7, 3, 1], [17, 13, 7, 5, 5, 3], [17, 11, 9, 7, 5, 1], [17, 11, 7, 7, 7, 3], [17, 9, 9, 9, 5, 3], [15, 15, 7, 7, 3, 3], [15, 13, 9, 9, 3, 1], [15, 13, 9, 7, 5, 3], [15, 11, 11, 9, 3, 3], [15, 11, 9, 9, 5, 5], [13, 13, 11, 11, 1, 1], [13, 13, 11, 7, 5, 5], [13, 11, 11, 7, 7, 7], [11, 11, 9, 9, 9, 9]],
    [[22, 10, 6, 2, 2, 0], [22, 10, 4, 4, 2, 2], [22, 8, 8, 2, 2, 2], [22, 8, 6, 4, 4, 2], [22, 6, 6, 6, 6, 0], [20, 12, 6, 4, 2, 2], [20, 12, 4, 4, 4, 4], [20, 10, 8, 4, 4, 2], [20, 10, 6, 6, 4, 4], [20, 8, 8, 6, 6, 2], [18, 14, 6, 6, 2, 0], [18, 14, 6, 4, 4, 2], [18, 12, 8, 6, 4, 2], [18, 12, 6, 6, 6, 4], [18, 10, 10, 6, 6, 0], [18, 10, 8, 8, 6, 2], [16, 16, 6, 6, 2, 2], [16, 14, 8, 8, 2, 2], [16, 14, 8, 6, 4, 4], [16, 12, 10, 8, 4, 2], [16, 12, 8, 8, 6, 4], [16, 10, 10, 10, 4, 4], [14, 14, 10, 10, 2, 0], [14, 14, 10, 6, 6, 4], [14, 12, 12, 10, 2, 2], [14, 12, 12, 8, 4, 4], [14, 12, 10, 8, 6, 6], [12, 12, 10, 8, 8, 8], [10, 10, 10, 10, 10, 10]],
    [[23, 9, 7, 1, 1, 1], [23, 9, 5, 3, 3, 1], [23, 7, 7, 3, 3, 3], [23, 7, 5, 5, 5, 1], [21, 11, 7, 3, 3, 1], [21, 11, 5, 5, 3, 3], [21, 9, 9, 3, 3, 3], [21, 9, 7, 5, 5, 3], [21, 7, 7, 7, 7, 1], [19, 13, 7, 5, 3, 1], [19, 13, 5, 5, 5, 3], [19, 11, 9, 5, 5, 1], [19, 11, 7, 7, 5, 3], [19, 9, 9, 7, 7, 1], [17, 15, 7, 7, 1, 1], [17, 15, 7, 5, 3, 3], [17, 13, 9, 7, 3, 3], [17, 13, 7, 7, 5, 5], [17, 11, 11, 7, 5, 1], [17, 11, 9, 9, 5, 3], [15, 15, 9, 9, 1, 1], [15, 15, 9, 5, 5, 5], [15, 13, 11, 9, 3, 1], [15, 13, 11, 7, 5, 3], [15, 13, 9, 7, 7, 5], [15, 11, 11, 11, 3, 3], [15, 11, 11, 9, 5, 5], [13, 13, 13, 9, 3, 3], [13, 13, 9, 9, 7, 7], [11, 11, 11, 9, 9, 9]]
  ]

-- Certificate step d = 1
private def checkRow1_0 : Bool :=
  checkPairList (frontier0.getD 0 []) (frontier0.getD 0 []) (frontier1.getD 0 []) (0) [0]
private theorem certRow1_0 : checkRow1_0 = true := by decide
private def checkRow1_1 : Bool :=
  checkPairList (frontier0.getD 0 []) (frontier0.getD 1 []) (frontier1.getD 1 []) (1) [0]
private theorem certRow1_1 : checkRow1_1 = true := by decide
private def checkRow1_2 : Bool :=
  checkPairList (frontier0.getD 1 []) (frontier0.getD 1 []) (frontier1.getD 2 []) (0) [0]
private theorem certRow1_2 : checkRow1_2 = true := by decide

private theorem stepCert1 (m a : ℕ) (hm : m ≤ 2) (ha : a ≤ m / 2) (hlo : m ≤ a + 1)
    (u : List ℕ) (hu : u ∈ frontier0.getD a [])
    (v : List ℕ) (hv : v ∈ frontier0.getD (m - a) []) :
    ∃ w ∈ frontier1.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)) := by
  interval_cases m
  · have h0 := certRow1_0
    simp only [checkRow1_0] at h0
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h0 u hu v (by simpa using hv)
  · have h1 := certRow1_1
    simp only [checkRow1_1] at h1
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h1 u hu v (by simpa using hv)
  · have h2 := certRow1_2
    simp only [checkRow1_2] at h2
    have hmin_a : 1 ≤ a := by omega
    have hmax_a : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h2 u hu v (by simpa using hv)

-- Certificate step d = 2
private def checkRow2_0 : Bool :=
  checkPairList (frontier1.getD 0 []) (frontier1.getD 0 []) (frontier2.getD 0 []) (0) [0]
private theorem certRow2_0 : checkRow2_0 = true := by decide
private def checkRow2_1 : Bool :=
  checkPairList (frontier1.getD 0 []) (frontier1.getD 1 []) (frontier2.getD 1 []) (1) [0]
private theorem certRow2_1 : checkRow2_1 = true := by decide
private def checkRow2_2 : Bool :=
  checkPairList (frontier1.getD 0 []) (frontier1.getD 2 []) (frontier2.getD 2 []) (2) [0] && checkPairList (frontier1.getD 1 []) (frontier1.getD 1 []) (frontier2.getD 2 []) (0) [0]
private theorem certRow2_2 : checkRow2_2 = true := by decide
private def checkRow2_3 : Bool :=
  checkPairList (frontier1.getD 1 []) (frontier1.getD 2 []) (frontier2.getD 3 []) (1) [0]
private theorem certRow2_3 : checkRow2_3 = true := by decide
private def checkRow2_4 : Bool :=
  checkPairList (frontier1.getD 2 []) (frontier1.getD 2 []) (frontier2.getD 4 []) (0) [0]
private theorem certRow2_4 : checkRow2_4 = true := by decide

private theorem stepCert2 (m a : ℕ) (hm : m ≤ 4) (ha : a ≤ m / 2) (hlo : m ≤ a + 2)
    (u : List ℕ) (hu : u ∈ frontier1.getD a [])
    (v : List ℕ) (hv : v ∈ frontier1.getD (m - a) []) :
    ∃ w ∈ frontier2.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)) := by
  interval_cases m
  · have h0 := certRow2_0
    simp only [checkRow2_0] at h0
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h0 u hu v (by simpa using hv)
  · have h1 := certRow2_1
    simp only [checkRow2_1] at h1
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h1 u hu v (by simpa using hv)
  · have h2 := certRow2_2
    simp only [checkRow2_2, Bool.and_eq_true] at h2
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h2.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h2.2 u hu v (by simpa using hv)
  · have h3 := certRow2_3
    simp only [checkRow2_3] at h3
    have hmin_a : 1 ≤ a := by omega
    have hmax_a : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h3 u hu v (by simpa using hv)
  · have h4 := certRow2_4
    simp only [checkRow2_4] at h4
    have hmin_a : 2 ≤ a := by omega
    have hmax_a : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h4 u hu v (by simpa using hv)

-- Certificate step d = 3
private def checkRow3_0 : Bool :=
  checkPairList (frontier2.getD 0 []) (frontier2.getD 0 []) (frontier3.getD 0 []) (0) [0]
private theorem certRow3_0 : checkRow3_0 = true := by decide
private def checkRow3_1 : Bool :=
  checkPairList (frontier2.getD 0 []) (frontier2.getD 1 []) (frontier3.getD 1 []) (1) [0]
private theorem certRow3_1 : checkRow3_1 = true := by decide
private def checkRow3_2 : Bool :=
  checkPairList (frontier2.getD 0 []) (frontier2.getD 2 []) (frontier3.getD 2 []) (2) [0] && checkPairList (frontier2.getD 1 []) (frontier2.getD 1 []) (frontier3.getD 2 []) (0) [0]
private theorem certRow3_2 : checkRow3_2 = true := by decide
private def checkRow3_3 : Bool :=
  checkPairList (frontier2.getD 0 []) (frontier2.getD 3 []) (frontier3.getD 3 []) (3) [0] && checkPairList (frontier2.getD 1 []) (frontier2.getD 2 []) (frontier3.getD 3 []) (1) [0]
private theorem certRow3_3 : checkRow3_3 = true := by decide
private def checkRow3_4 : Bool :=
  checkPairList (frontier2.getD 0 []) (frontier2.getD 4 []) (frontier3.getD 4 []) (4) [0] && checkPairList (frontier2.getD 1 []) (frontier2.getD 3 []) (frontier3.getD 4 []) (2) [1] && checkPairList (frontier2.getD 2 []) (frontier2.getD 2 []) (frontier3.getD 4 []) (0) [0]
private theorem certRow3_4 : checkRow3_4 = true := by decide
private def checkRow3_5 : Bool :=
  checkPairList (frontier2.getD 1 []) (frontier2.getD 4 []) (frontier3.getD 5 []) (3) [0] && checkPairList (frontier2.getD 2 []) (frontier2.getD 3 []) (frontier3.getD 5 []) (1) [0]
private theorem certRow3_5 : checkRow3_5 = true := by decide
private def checkRow3_6 : Bool :=
  checkPairList (frontier2.getD 2 []) (frontier2.getD 4 []) (frontier3.getD 6 []) (2) [0] && checkPairList (frontier2.getD 3 []) (frontier2.getD 3 []) (frontier3.getD 6 []) (0) [0]
private theorem certRow3_6 : checkRow3_6 = true := by decide
private def checkRow3_7 : Bool :=
  checkPairList (frontier2.getD 3 []) (frontier2.getD 4 []) (frontier3.getD 7 []) (1) [0]
private theorem certRow3_7 : checkRow3_7 = true := by decide
private def checkRow3_8 : Bool :=
  checkPairList (frontier2.getD 4 []) (frontier2.getD 4 []) (frontier3.getD 8 []) (0) [0]
private theorem certRow3_8 : checkRow3_8 = true := by decide

private theorem stepCert3 (m a : ℕ) (hm : m ≤ 8) (ha : a ≤ m / 2) (hlo : m ≤ a + 4)
    (u : List ℕ) (hu : u ∈ frontier2.getD a [])
    (v : List ℕ) (hv : v ∈ frontier2.getD (m - a) []) :
    ∃ w ∈ frontier3.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)) := by
  interval_cases m
  · have h0 := certRow3_0
    simp only [checkRow3_0] at h0
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h0 u hu v (by simpa using hv)
  · have h1 := certRow3_1
    simp only [checkRow3_1] at h1
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h1 u hu v (by simpa using hv)
  · have h2 := certRow3_2
    simp only [checkRow3_2, Bool.and_eq_true] at h2
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h2.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h2.2 u hu v (by simpa using hv)
  · have h3 := certRow3_3
    simp only [checkRow3_3, Bool.and_eq_true] at h3
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h3.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h3.2 u hu v (by simpa using hv)
  · have h4 := certRow3_4
    simp only [checkRow3_4, Bool.and_eq_true] at h4
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h4.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h4.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h4.2 u hu v (by simpa using hv)
  · have h5 := certRow3_5
    simp only [checkRow3_5, Bool.and_eq_true] at h5
    have hmin_a : 1 ≤ a := by omega
    have hmax_a : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h5.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h5.2 u hu v (by simpa using hv)
  · have h6 := certRow3_6
    simp only [checkRow3_6, Bool.and_eq_true] at h6
    have hmin_a : 2 ≤ a := by omega
    have hmax_a : a ≤ 3 := by omega
    interval_cases a
    · simpa using checkPairList_sound h6.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h6.2 u hu v (by simpa using hv)
  · have h7 := certRow3_7
    simp only [checkRow3_7] at h7
    have hmin_a : 3 ≤ a := by omega
    have hmax_a : a ≤ 3 := by omega
    interval_cases a
    · simpa using checkPairList_sound h7 u hu v (by simpa using hv)
  · have h8 := certRow3_8
    simp only [checkRow3_8] at h8
    have hmin_a : 4 ≤ a := by omega
    have hmax_a : a ≤ 4 := by omega
    interval_cases a
    · simpa using checkPairList_sound h8 u hu v (by simpa using hv)

-- Certificate step d = 4
private def checkRow4_0 : Bool :=
  checkPairList (frontier3.getD 0 []) (frontier3.getD 0 []) (frontier4.getD 0 []) (0) [0]
private theorem certRow4_0 : checkRow4_0 = true := by decide
private def checkRow4_1 : Bool :=
  checkPairList (frontier3.getD 0 []) (frontier3.getD 1 []) (frontier4.getD 1 []) (1) [0]
private theorem certRow4_1 : checkRow4_1 = true := by decide
private def checkRow4_2 : Bool :=
  checkPairList (frontier3.getD 0 []) (frontier3.getD 2 []) (frontier4.getD 2 []) (2) [0] && checkPairList (frontier3.getD 1 []) (frontier3.getD 1 []) (frontier4.getD 2 []) (0) [0]
private theorem certRow4_2 : checkRow4_2 = true := by decide
private def checkRow4_3 : Bool :=
  checkPairList (frontier3.getD 0 []) (frontier3.getD 3 []) (frontier4.getD 3 []) (3) [0] && checkPairList (frontier3.getD 1 []) (frontier3.getD 2 []) (frontier4.getD 3 []) (1) [0]
private theorem certRow4_3 : checkRow4_3 = true := by decide
private def checkRow4_4 : Bool :=
  checkPairList (frontier3.getD 0 []) (frontier3.getD 4 []) (frontier4.getD 4 []) (4) [0,1] && checkPairList (frontier3.getD 1 []) (frontier3.getD 3 []) (frontier4.getD 4 []) (2) [1] && checkPairList (frontier3.getD 2 []) (frontier3.getD 2 []) (frontier4.getD 4 []) (0) [0]
private theorem certRow4_4 : checkRow4_4 = true := by decide
private def checkRow4_5 : Bool :=
  checkPairList (frontier3.getD 0 []) (frontier3.getD 5 []) (frontier4.getD 5 []) (5) [0] && checkPairList (frontier3.getD 1 []) (frontier3.getD 4 []) (frontier4.getD 5 []) (3) [0,1] && checkPairList (frontier3.getD 2 []) (frontier3.getD 3 []) (frontier4.getD 5 []) (1) [0]
private theorem certRow4_5 : checkRow4_5 = true := by decide
private def checkRow4_6 : Bool :=
  checkPairList (frontier3.getD 0 []) (frontier3.getD 6 []) (frontier4.getD 6 []) (6) [0] && checkPairList (frontier3.getD 1 []) (frontier3.getD 5 []) (frontier4.getD 6 []) (4) [1] && checkPairList (frontier3.getD 2 []) (frontier3.getD 4 []) (frontier4.getD 6 []) (2) [0,1] && checkPairList (frontier3.getD 3 []) (frontier3.getD 3 []) (frontier4.getD 6 []) (0) [0]
private theorem certRow4_6 : checkRow4_6 = true := by decide
private def checkRow4_7 : Bool :=
  checkPairList (frontier3.getD 0 []) (frontier3.getD 7 []) (frontier4.getD 7 []) (7) [0] && checkPairList (frontier3.getD 1 []) (frontier3.getD 6 []) (frontier4.getD 7 []) (5) [1] && checkPairList (frontier3.getD 2 []) (frontier3.getD 5 []) (frontier4.getD 7 []) (3) [1] && checkPairList (frontier3.getD 3 []) (frontier3.getD 4 []) (frontier4.getD 7 []) (1) [0,1]
private theorem certRow4_7 : checkRow4_7 = true := by decide
private def checkRow4_8 : Bool :=
  checkPairList (frontier3.getD 0 []) (frontier3.getD 8 []) (frontier4.getD 8 []) (8) [0] && checkPairList (frontier3.getD 1 []) (frontier3.getD 7 []) (frontier4.getD 8 []) (6) [1] && checkPairList (frontier3.getD 2 []) (frontier3.getD 6 []) (frontier4.getD 8 []) (4) [2] && checkPairList (frontier3.getD 3 []) (frontier3.getD 5 []) (frontier4.getD 8 []) (2) [1] && checkPairList (frontier3.getD 4 []) (frontier3.getD 4 []) (frontier4.getD 8 []) (0) [0,1,1,2]
private theorem certRow4_8 : checkRow4_8 = true := by decide
private def checkRow4_9 : Bool :=
  checkPairList (frontier3.getD 1 []) (frontier3.getD 8 []) (frontier4.getD 9 []) (7) [0] && checkPairList (frontier3.getD 2 []) (frontier3.getD 7 []) (frontier4.getD 9 []) (5) [1] && checkPairList (frontier3.getD 3 []) (frontier3.getD 6 []) (frontier4.getD 9 []) (3) [1] && checkPairList (frontier3.getD 4 []) (frontier3.getD 5 []) (frontier4.getD 9 []) (1) [0,1]
private theorem certRow4_9 : checkRow4_9 = true := by decide
private def checkRow4_10 : Bool :=
  checkPairList (frontier3.getD 2 []) (frontier3.getD 8 []) (frontier4.getD 10 []) (6) [0] && checkPairList (frontier3.getD 3 []) (frontier3.getD 7 []) (frontier4.getD 10 []) (4) [1] && checkPairList (frontier3.getD 4 []) (frontier3.getD 6 []) (frontier4.getD 10 []) (2) [0,1] && checkPairList (frontier3.getD 5 []) (frontier3.getD 5 []) (frontier4.getD 10 []) (0) [0]
private theorem certRow4_10 : checkRow4_10 = true := by decide
private def checkRow4_11 : Bool :=
  checkPairList (frontier3.getD 3 []) (frontier3.getD 8 []) (frontier4.getD 11 []) (5) [0] && checkPairList (frontier3.getD 4 []) (frontier3.getD 7 []) (frontier4.getD 11 []) (3) [0,1] && checkPairList (frontier3.getD 5 []) (frontier3.getD 6 []) (frontier4.getD 11 []) (1) [0]
private theorem certRow4_11 : checkRow4_11 = true := by decide
private def checkRow4_12 : Bool :=
  checkPairList (frontier3.getD 4 []) (frontier3.getD 8 []) (frontier4.getD 12 []) (4) [0,1] && checkPairList (frontier3.getD 5 []) (frontier3.getD 7 []) (frontier4.getD 12 []) (2) [1] && checkPairList (frontier3.getD 6 []) (frontier3.getD 6 []) (frontier4.getD 12 []) (0) [0]
private theorem certRow4_12 : checkRow4_12 = true := by decide
private def checkRow4_13 : Bool :=
  checkPairList (frontier3.getD 5 []) (frontier3.getD 8 []) (frontier4.getD 13 []) (3) [0] && checkPairList (frontier3.getD 6 []) (frontier3.getD 7 []) (frontier4.getD 13 []) (1) [0]
private theorem certRow4_13 : checkRow4_13 = true := by decide
private def checkRow4_14 : Bool :=
  checkPairList (frontier3.getD 6 []) (frontier3.getD 8 []) (frontier4.getD 14 []) (2) [0] && checkPairList (frontier3.getD 7 []) (frontier3.getD 7 []) (frontier4.getD 14 []) (0) [0]
private theorem certRow4_14 : checkRow4_14 = true := by decide
private def checkRow4_15 : Bool :=
  checkPairList (frontier3.getD 7 []) (frontier3.getD 8 []) (frontier4.getD 15 []) (1) [0]
private theorem certRow4_15 : checkRow4_15 = true := by decide
private def checkRow4_16 : Bool :=
  checkPairList (frontier3.getD 8 []) (frontier3.getD 8 []) (frontier4.getD 16 []) (0) [0]
private theorem certRow4_16 : checkRow4_16 = true := by decide

private theorem stepCert4 (m a : ℕ) (hm : m ≤ 16) (ha : a ≤ m / 2) (hlo : m ≤ a + 8)
    (u : List ℕ) (hu : u ∈ frontier3.getD a [])
    (v : List ℕ) (hv : v ∈ frontier3.getD (m - a) []) :
    ∃ w ∈ frontier4.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)) := by
  interval_cases m
  · have h0 := certRow4_0
    simp only [checkRow4_0] at h0
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h0 u hu v (by simpa using hv)
  · have h1 := certRow4_1
    simp only [checkRow4_1] at h1
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h1 u hu v (by simpa using hv)
  · have h2 := certRow4_2
    simp only [checkRow4_2, Bool.and_eq_true] at h2
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h2.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h2.2 u hu v (by simpa using hv)
  · have h3 := certRow4_3
    simp only [checkRow4_3, Bool.and_eq_true] at h3
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h3.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h3.2 u hu v (by simpa using hv)
  · have h4 := certRow4_4
    simp only [checkRow4_4, Bool.and_eq_true] at h4
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h4.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h4.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h4.2 u hu v (by simpa using hv)
  · have h5 := certRow4_5
    simp only [checkRow4_5, Bool.and_eq_true] at h5
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h5.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h5.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h5.2 u hu v (by simpa using hv)
  · have h6 := certRow4_6
    simp only [checkRow4_6, Bool.and_eq_true] at h6
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 3 := by omega
    interval_cases a
    · simpa using checkPairList_sound h6.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h6.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h6.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h6.2 u hu v (by simpa using hv)
  · have h7 := certRow4_7
    simp only [checkRow4_7, Bool.and_eq_true] at h7
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 3 := by omega
    interval_cases a
    · simpa using checkPairList_sound h7.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h7.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h7.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h7.2 u hu v (by simpa using hv)
  · have h8 := certRow4_8
    simp only [checkRow4_8, Bool.and_eq_true] at h8
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 4 := by omega
    interval_cases a
    · simpa using checkPairList_sound h8.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h8.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h8.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h8.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h8.2 u hu v (by simpa using hv)
  · have h9 := certRow4_9
    simp only [checkRow4_9, Bool.and_eq_true] at h9
    have hmin_a : 1 ≤ a := by omega
    have hmax_a : a ≤ 4 := by omega
    interval_cases a
    · simpa using checkPairList_sound h9.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h9.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h9.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h9.2 u hu v (by simpa using hv)
  · have h10 := certRow4_10
    simp only [checkRow4_10, Bool.and_eq_true] at h10
    have hmin_a : 2 ≤ a := by omega
    have hmax_a : a ≤ 5 := by omega
    interval_cases a
    · simpa using checkPairList_sound h10.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h10.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h10.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h10.2 u hu v (by simpa using hv)
  · have h11 := certRow4_11
    simp only [checkRow4_11, Bool.and_eq_true] at h11
    have hmin_a : 3 ≤ a := by omega
    have hmax_a : a ≤ 5 := by omega
    interval_cases a
    · simpa using checkPairList_sound h11.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h11.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h11.2 u hu v (by simpa using hv)
  · have h12 := certRow4_12
    simp only [checkRow4_12, Bool.and_eq_true] at h12
    have hmin_a : 4 ≤ a := by omega
    have hmax_a : a ≤ 6 := by omega
    interval_cases a
    · simpa using checkPairList_sound h12.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h12.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h12.2 u hu v (by simpa using hv)
  · have h13 := certRow4_13
    simp only [checkRow4_13, Bool.and_eq_true] at h13
    have hmin_a : 5 ≤ a := by omega
    have hmax_a : a ≤ 6 := by omega
    interval_cases a
    · simpa using checkPairList_sound h13.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h13.2 u hu v (by simpa using hv)
  · have h14 := certRow4_14
    simp only [checkRow4_14, Bool.and_eq_true] at h14
    have hmin_a : 6 ≤ a := by omega
    have hmax_a : a ≤ 7 := by omega
    interval_cases a
    · simpa using checkPairList_sound h14.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h14.2 u hu v (by simpa using hv)
  · have h15 := certRow4_15
    simp only [checkRow4_15] at h15
    have hmin_a : 7 ≤ a := by omega
    have hmax_a : a ≤ 7 := by omega
    interval_cases a
    · simpa using checkPairList_sound h15 u hu v (by simpa using hv)
  · have h16 := certRow4_16
    simp only [checkRow4_16] at h16
    have hmin_a : 8 ≤ a := by omega
    have hmax_a : a ≤ 8 := by omega
    interval_cases a
    · simpa using checkPairList_sound h16 u hu v (by simpa using hv)

-- Certificate step d = 5
private def checkRow5_0 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 0 []) (frontier5.getD 0 []) (0) [0]
private theorem certRow5_0 : checkRow5_0 = true := by decide
private def checkRow5_1 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 1 []) (frontier5.getD 1 []) (1) [0]
private theorem certRow5_1 : checkRow5_1 = true := by decide
private def checkRow5_2 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 2 []) (frontier5.getD 2 []) (2) [0] && checkPairList (frontier4.getD 1 []) (frontier4.getD 1 []) (frontier5.getD 2 []) (0) [0]
private theorem certRow5_2 : checkRow5_2 = true := by decide
private def checkRow5_3 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 3 []) (frontier5.getD 3 []) (3) [0] && checkPairList (frontier4.getD 1 []) (frontier4.getD 2 []) (frontier5.getD 3 []) (1) [0]
private theorem certRow5_3 : checkRow5_3 = true := by decide
private def checkRow5_4 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 4 []) (frontier5.getD 4 []) (4) [0,1] && checkPairList (frontier4.getD 1 []) (frontier4.getD 3 []) (frontier5.getD 4 []) (2) [1] && checkPairList (frontier4.getD 2 []) (frontier4.getD 2 []) (frontier5.getD 4 []) (0) [0]
private theorem certRow5_4 : checkRow5_4 = true := by decide
private def checkRow5_5 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 5 []) (frontier5.getD 5 []) (5) [0,1] && checkPairList (frontier4.getD 1 []) (frontier4.getD 4 []) (frontier5.getD 5 []) (3) [0,1] && checkPairList (frontier4.getD 2 []) (frontier4.getD 3 []) (frontier5.getD 5 []) (1) [0]
private theorem certRow5_5 : checkRow5_5 = true := by decide
private def checkRow5_6 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 6 []) (frontier5.getD 6 []) (6) [0,1] && checkPairList (frontier4.getD 1 []) (frontier4.getD 5 []) (frontier5.getD 6 []) (4) [1,2] && checkPairList (frontier4.getD 2 []) (frontier4.getD 4 []) (frontier5.getD 6 []) (2) [0,1] && checkPairList (frontier4.getD 3 []) (frontier4.getD 3 []) (frontier5.getD 6 []) (0) [0]
private theorem certRow5_6 : checkRow5_6 = true := by decide
private def checkRow5_7 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 7 []) (frontier5.getD 7 []) (7) [0,1] && checkPairList (frontier4.getD 1 []) (frontier4.getD 6 []) (frontier5.getD 7 []) (5) [1,2] && checkPairList (frontier4.getD 2 []) (frontier4.getD 5 []) (frontier5.getD 7 []) (3) [1,2] && checkPairList (frontier4.getD 3 []) (frontier4.getD 4 []) (frontier5.getD 7 []) (1) [0,1]
private theorem certRow5_7 : checkRow5_7 = true := by decide
private def checkRow5_8 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 8 []) (frontier5.getD 8 []) (8) [0,1,2] && checkPairList (frontier4.getD 1 []) (frontier4.getD 7 []) (frontier5.getD 8 []) (6) [1,3] && checkPairList (frontier4.getD 2 []) (frontier4.getD 6 []) (frontier5.getD 8 []) (4) [2,3] && checkPairList (frontier4.getD 3 []) (frontier4.getD 5 []) (frontier5.getD 8 []) (2) [1,3] && checkPairList (frontier4.getD 4 []) (frontier4.getD 4 []) (frontier5.getD 8 []) (0) [0,1,1,2]
private theorem certRow5_8 : checkRow5_8 = true := by decide
private def checkRow5_9 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 9 []) (frontier5.getD 9 []) (9) [0,1] && checkPairList (frontier4.getD 1 []) (frontier4.getD 8 []) (frontier5.getD 9 []) (7) [0,2,3] && checkPairList (frontier4.getD 2 []) (frontier4.getD 7 []) (frontier5.getD 9 []) (5) [1,3] && checkPairList (frontier4.getD 3 []) (frontier4.getD 6 []) (frontier5.getD 9 []) (3) [1,2] && checkPairList (frontier4.getD 4 []) (frontier4.getD 5 []) (frontier5.getD 9 []) (1) [0,1,1,3]
private theorem certRow5_9 : checkRow5_9 = true := by decide
private def checkRow5_10 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 10 []) (frontier5.getD 10 []) (10) [0,1] && checkPairList (frontier4.getD 1 []) (frontier4.getD 9 []) (frontier5.getD 10 []) (8) [2,3] && checkPairList (frontier4.getD 2 []) (frontier4.getD 8 []) (frontier5.getD 10 []) (6) [0,3,4] && checkPairList (frontier4.getD 3 []) (frontier4.getD 7 []) (frontier5.getD 10 []) (4) [1,3] && checkPairList (frontier4.getD 4 []) (frontier4.getD 6 []) (frontier5.getD 10 []) (2) [0,2,1,3] && checkPairList (frontier4.getD 5 []) (frontier4.getD 5 []) (frontier5.getD 10 []) (0) [0,3,3,4]
private theorem certRow5_10 : checkRow5_10 = true := by decide
private def checkRow5_11 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 11 []) (frontier5.getD 11 []) (11) [0,1] && checkPairList (frontier4.getD 1 []) (frontier4.getD 10 []) (frontier5.getD 11 []) (9) [2,3] && checkPairList (frontier4.getD 2 []) (frontier4.getD 9 []) (frontier5.getD 11 []) (7) [2,4] && checkPairList (frontier4.getD 3 []) (frontier4.getD 8 []) (frontier5.getD 11 []) (5) [0,3,4] && checkPairList (frontier4.getD 4 []) (frontier4.getD 7 []) (frontier5.getD 11 []) (3) [0,2,1,3] && checkPairList (frontier4.getD 5 []) (frontier4.getD 6 []) (frontier5.getD 11 []) (1) [0,2,2,4]
private theorem certRow5_11 : checkRow5_11 = true := by decide
private def checkRow5_12 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 12 []) (frontier5.getD 12 []) (12) [0,1] && checkPairList (frontier4.getD 1 []) (frontier4.getD 11 []) (frontier5.getD 12 []) (10) [2,3] && checkPairList (frontier4.getD 2 []) (frontier4.getD 10 []) (frontier5.getD 12 []) (8) [4,5] && checkPairList (frontier4.getD 3 []) (frontier4.getD 9 []) (frontier5.getD 12 []) (6) [2,5] && checkPairList (frontier4.getD 4 []) (frontier4.getD 8 []) (frontier5.getD 12 []) (4) [0,2,4,1,3,5] && checkPairList (frontier4.getD 5 []) (frontier4.getD 7 []) (frontier5.getD 12 []) (2) [1,2,2,5] && checkPairList (frontier4.getD 6 []) (frontier4.getD 6 []) (frontier5.getD 12 []) (0) [0,2,2,4]
private theorem certRow5_12 : checkRow5_12 = true := by decide
private def checkRow5_13 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 13 []) (frontier5.getD 13 []) (13) [0] && checkPairList (frontier4.getD 1 []) (frontier4.getD 12 []) (frontier5.getD 13 []) (11) [1,2] && checkPairList (frontier4.getD 2 []) (frontier4.getD 11 []) (frontier5.getD 13 []) (9) [3,4] && checkPairList (frontier4.getD 3 []) (frontier4.getD 10 []) (frontier5.getD 13 []) (7) [3,5] && checkPairList (frontier4.getD 4 []) (frontier4.getD 9 []) (frontier5.getD 13 []) (5) [1,3,2,4] && checkPairList (frontier4.getD 5 []) (frontier4.getD 8 []) (frontier5.getD 13 []) (3) [0,2,3,1,4,5] && checkPairList (frontier4.getD 6 []) (frontier4.getD 7 []) (frontier5.getD 13 []) (1) [0,1,1,3]
private theorem certRow5_13 : checkRow5_13 = true := by decide
private def checkRow5_14 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 14 []) (frontier5.getD 14 []) (14) [0] && checkPairList (frontier4.getD 1 []) (frontier4.getD 13 []) (frontier5.getD 14 []) (12) [1] && checkPairList (frontier4.getD 2 []) (frontier4.getD 12 []) (frontier5.getD 14 []) (10) [2,3] && checkPairList (frontier4.getD 3 []) (frontier4.getD 11 []) (frontier5.getD 14 []) (8) [4,5] && checkPairList (frontier4.getD 4 []) (frontier4.getD 10 []) (frontier5.getD 14 []) (6) [2,4,3,5] && checkPairList (frontier4.getD 5 []) (frontier4.getD 9 []) (frontier5.getD 14 []) (4) [1,3,3,5] && checkPairList (frontier4.getD 6 []) (frontier4.getD 8 []) (frontier5.getD 14 []) (2) [0,1,2,1,3,4] && checkPairList (frontier4.getD 7 []) (frontier4.getD 7 []) (frontier5.getD 14 []) (0) [0,1,1,2]
private theorem certRow5_14 : checkRow5_14 = true := by decide
private def checkRow5_15 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 15 []) (frontier5.getD 15 []) (15) [0] && checkPairList (frontier4.getD 1 []) (frontier4.getD 14 []) (frontier5.getD 15 []) (13) [1] && checkPairList (frontier4.getD 2 []) (frontier4.getD 13 []) (frontier5.getD 15 []) (11) [2] && checkPairList (frontier4.getD 3 []) (frontier4.getD 12 []) (frontier5.getD 15 []) (9) [3,4] && checkPairList (frontier4.getD 4 []) (frontier4.getD 11 []) (frontier5.getD 15 []) (7) [3,4,4,5] && checkPairList (frontier4.getD 5 []) (frontier4.getD 10 []) (frontier5.getD 15 []) (5) [2,4,4,5] && checkPairList (frontier4.getD 6 []) (frontier4.getD 9 []) (frontier5.getD 15 []) (3) [1,2,2,4] && checkPairList (frontier4.getD 7 []) (frontier4.getD 8 []) (frontier5.getD 15 []) (1) [0,1,2,1,2,3]
private theorem certRow5_15 : checkRow5_15 = true := by decide
private def checkRow5_16 : Bool :=
  checkPairList (frontier4.getD 0 []) (frontier4.getD 16 []) (frontier5.getD 16 []) (16) [0] && checkPairList (frontier4.getD 1 []) (frontier4.getD 15 []) (frontier5.getD 16 []) (14) [1] && checkPairList (frontier4.getD 2 []) (frontier4.getD 14 []) (frontier5.getD 16 []) (12) [2] && checkPairList (frontier4.getD 3 []) (frontier4.getD 13 []) (frontier5.getD 16 []) (10) [3] && checkPairList (frontier4.getD 4 []) (frontier4.getD 12 []) (frontier5.getD 16 []) (8) [4,3,3,5] && checkPairList (frontier4.getD 5 []) (frontier4.getD 11 []) (frontier5.getD 16 []) (6) [3,5,5,6] && checkPairList (frontier4.getD 6 []) (frontier4.getD 10 []) (frontier5.getD 16 []) (4) [2,3,3,5] && checkPairList (frontier4.getD 7 []) (frontier4.getD 9 []) (frontier5.getD 16 []) (2) [1,2,2,3] && checkPairList (frontier4.getD 8 []) (frontier4.getD 8 []) (frontier5.getD 16 []) (0) [0,1,2,1,2,3,2,3,4]
private theorem certRow5_16 : checkRow5_16 = true := by decide
private def checkRow5_17 : Bool :=
  checkPairList (frontier4.getD 1 []) (frontier4.getD 16 []) (frontier5.getD 17 []) (15) [0] && checkPairList (frontier4.getD 2 []) (frontier4.getD 15 []) (frontier5.getD 17 []) (13) [1] && checkPairList (frontier4.getD 3 []) (frontier4.getD 14 []) (frontier5.getD 17 []) (11) [2] && checkPairList (frontier4.getD 4 []) (frontier4.getD 13 []) (frontier5.getD 17 []) (9) [3,4] && checkPairList (frontier4.getD 5 []) (frontier4.getD 12 []) (frontier5.getD 17 []) (7) [3,4,4,5] && checkPairList (frontier4.getD 6 []) (frontier4.getD 11 []) (frontier5.getD 17 []) (5) [2,4,4,5] && checkPairList (frontier4.getD 7 []) (frontier4.getD 10 []) (frontier5.getD 17 []) (3) [1,2,2,4] && checkPairList (frontier4.getD 8 []) (frontier4.getD 9 []) (frontier5.getD 17 []) (1) [0,1,1,2,2,3]
private theorem certRow5_17 : checkRow5_17 = true := by decide
private def checkRow5_18 : Bool :=
  checkPairList (frontier4.getD 2 []) (frontier4.getD 16 []) (frontier5.getD 18 []) (14) [0] && checkPairList (frontier4.getD 3 []) (frontier4.getD 15 []) (frontier5.getD 18 []) (12) [1] && checkPairList (frontier4.getD 4 []) (frontier4.getD 14 []) (frontier5.getD 18 []) (10) [2,3] && checkPairList (frontier4.getD 5 []) (frontier4.getD 13 []) (frontier5.getD 18 []) (8) [4,5] && checkPairList (frontier4.getD 6 []) (frontier4.getD 12 []) (frontier5.getD 18 []) (6) [2,3,4,5] && checkPairList (frontier4.getD 7 []) (frontier4.getD 11 []) (frontier5.getD 18 []) (4) [1,3,3,5] && checkPairList (frontier4.getD 8 []) (frontier4.getD 10 []) (frontier5.getD 18 []) (2) [0,1,1,3,2,4] && checkPairList (frontier4.getD 9 []) (frontier4.getD 9 []) (frontier5.getD 18 []) (0) [0,1,1,2]
private theorem certRow5_18 : checkRow5_18 = true := by decide
private def checkRow5_19 : Bool :=
  checkPairList (frontier4.getD 3 []) (frontier4.getD 16 []) (frontier5.getD 19 []) (13) [0] && checkPairList (frontier4.getD 4 []) (frontier4.getD 15 []) (frontier5.getD 19 []) (11) [1,2] && checkPairList (frontier4.getD 5 []) (frontier4.getD 14 []) (frontier5.getD 19 []) (9) [3,4] && checkPairList (frontier4.getD 6 []) (frontier4.getD 13 []) (frontier5.getD 19 []) (7) [3,5] && checkPairList (frontier4.getD 7 []) (frontier4.getD 12 []) (frontier5.getD 19 []) (5) [1,2,3,4] && checkPairList (frontier4.getD 8 []) (frontier4.getD 11 []) (frontier5.getD 19 []) (3) [0,1,2,4,3,5] && checkPairList (frontier4.getD 9 []) (frontier4.getD 10 []) (frontier5.getD 19 []) (1) [0,1,1,3]
private theorem certRow5_19 : checkRow5_19 = true := by decide
private def checkRow5_20 : Bool :=
  checkPairList (frontier4.getD 4 []) (frontier4.getD 16 []) (frontier5.getD 20 []) (12) [0,1] && checkPairList (frontier4.getD 5 []) (frontier4.getD 15 []) (frontier5.getD 20 []) (10) [2,3] && checkPairList (frontier4.getD 6 []) (frontier4.getD 14 []) (frontier5.getD 20 []) (8) [4,5] && checkPairList (frontier4.getD 7 []) (frontier4.getD 13 []) (frontier5.getD 20 []) (6) [2,5] && checkPairList (frontier4.getD 8 []) (frontier4.getD 12 []) (frontier5.getD 20 []) (4) [0,1,2,3,4,5] && checkPairList (frontier4.getD 9 []) (frontier4.getD 11 []) (frontier5.getD 20 []) (2) [1,2,2,5] && checkPairList (frontier4.getD 10 []) (frontier4.getD 10 []) (frontier5.getD 20 []) (0) [0,2,2,4]
private theorem certRow5_20 : checkRow5_20 = true := by decide
private def checkRow5_21 : Bool :=
  checkPairList (frontier4.getD 5 []) (frontier4.getD 16 []) (frontier5.getD 21 []) (11) [0,1] && checkPairList (frontier4.getD 6 []) (frontier4.getD 15 []) (frontier5.getD 21 []) (9) [2,3] && checkPairList (frontier4.getD 7 []) (frontier4.getD 14 []) (frontier5.getD 21 []) (7) [2,4] && checkPairList (frontier4.getD 8 []) (frontier4.getD 13 []) (frontier5.getD 21 []) (5) [0,3,4] && checkPairList (frontier4.getD 9 []) (frontier4.getD 12 []) (frontier5.getD 21 []) (3) [0,1,2,3] && checkPairList (frontier4.getD 10 []) (frontier4.getD 11 []) (frontier5.getD 21 []) (1) [0,2,2,4]
private theorem certRow5_21 : checkRow5_21 = true := by decide
private def checkRow5_22 : Bool :=
  checkPairList (frontier4.getD 6 []) (frontier4.getD 16 []) (frontier5.getD 22 []) (10) [0,1] && checkPairList (frontier4.getD 7 []) (frontier4.getD 15 []) (frontier5.getD 22 []) (8) [2,3] && checkPairList (frontier4.getD 8 []) (frontier4.getD 14 []) (frontier5.getD 22 []) (6) [0,3,4] && checkPairList (frontier4.getD 9 []) (frontier4.getD 13 []) (frontier5.getD 22 []) (4) [1,3] && checkPairList (frontier4.getD 10 []) (frontier4.getD 12 []) (frontier5.getD 22 []) (2) [0,1,2,3] && checkPairList (frontier4.getD 11 []) (frontier4.getD 11 []) (frontier5.getD 22 []) (0) [0,3,3,4]
private theorem certRow5_22 : checkRow5_22 = true := by decide
private def checkRow5_23 : Bool :=
  checkPairList (frontier4.getD 7 []) (frontier4.getD 16 []) (frontier5.getD 23 []) (9) [0,1] && checkPairList (frontier4.getD 8 []) (frontier4.getD 15 []) (frontier5.getD 23 []) (7) [0,2,3] && checkPairList (frontier4.getD 9 []) (frontier4.getD 14 []) (frontier5.getD 23 []) (5) [1,3] && checkPairList (frontier4.getD 10 []) (frontier4.getD 13 []) (frontier5.getD 23 []) (3) [1,2] && checkPairList (frontier4.getD 11 []) (frontier4.getD 12 []) (frontier5.getD 23 []) (1) [0,1,1,3]
private theorem certRow5_23 : checkRow5_23 = true := by decide

private theorem stepCert5 (m a : ℕ) (hm : m ≤ 23) (ha : a ≤ m / 2) (hlo : m ≤ a + 16)
    (u : List ℕ) (hu : u ∈ frontier4.getD a [])
    (v : List ℕ) (hv : v ∈ frontier4.getD (m - a) []) :
    ∃ w ∈ frontier5.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)) := by
  interval_cases m
  · have h0 := certRow5_0
    simp only [checkRow5_0] at h0
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h0 u hu v (by simpa using hv)
  · have h1 := certRow5_1
    simp only [checkRow5_1] at h1
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h1 u hu v (by simpa using hv)
  · have h2 := certRow5_2
    simp only [checkRow5_2, Bool.and_eq_true] at h2
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h2.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h2.2 u hu v (by simpa using hv)
  · have h3 := certRow5_3
    simp only [checkRow5_3, Bool.and_eq_true] at h3
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h3.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h3.2 u hu v (by simpa using hv)
  · have h4 := certRow5_4
    simp only [checkRow5_4, Bool.and_eq_true] at h4
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h4.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h4.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h4.2 u hu v (by simpa using hv)
  · have h5 := certRow5_5
    simp only [checkRow5_5, Bool.and_eq_true] at h5
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h5.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h5.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h5.2 u hu v (by simpa using hv)
  · have h6 := certRow5_6
    simp only [checkRow5_6, Bool.and_eq_true] at h6
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 3 := by omega
    interval_cases a
    · simpa using checkPairList_sound h6.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h6.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h6.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h6.2 u hu v (by simpa using hv)
  · have h7 := certRow5_7
    simp only [checkRow5_7, Bool.and_eq_true] at h7
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 3 := by omega
    interval_cases a
    · simpa using checkPairList_sound h7.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h7.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h7.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h7.2 u hu v (by simpa using hv)
  · have h8 := certRow5_8
    simp only [checkRow5_8, Bool.and_eq_true] at h8
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 4 := by omega
    interval_cases a
    · simpa using checkPairList_sound h8.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h8.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h8.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h8.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h8.2 u hu v (by simpa using hv)
  · have h9 := certRow5_9
    simp only [checkRow5_9, Bool.and_eq_true] at h9
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 4 := by omega
    interval_cases a
    · simpa using checkPairList_sound h9.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h9.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h9.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h9.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h9.2 u hu v (by simpa using hv)
  · have h10 := certRow5_10
    simp only [checkRow5_10, Bool.and_eq_true] at h10
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 5 := by omega
    interval_cases a
    · simpa using checkPairList_sound h10.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h10.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h10.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h10.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h10.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h10.2 u hu v (by simpa using hv)
  · have h11 := certRow5_11
    simp only [checkRow5_11, Bool.and_eq_true] at h11
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 5 := by omega
    interval_cases a
    · simpa using checkPairList_sound h11.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h11.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h11.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h11.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h11.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h11.2 u hu v (by simpa using hv)
  · have h12 := certRow5_12
    simp only [checkRow5_12, Bool.and_eq_true] at h12
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 6 := by omega
    interval_cases a
    · simpa using checkPairList_sound h12.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h12.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h12.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h12.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h12.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h12.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h12.2 u hu v (by simpa using hv)
  · have h13 := certRow5_13
    simp only [checkRow5_13, Bool.and_eq_true] at h13
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 6 := by omega
    interval_cases a
    · simpa using checkPairList_sound h13.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h13.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h13.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h13.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h13.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h13.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h13.2 u hu v (by simpa using hv)
  · have h14 := certRow5_14
    simp only [checkRow5_14, Bool.and_eq_true] at h14
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 7 := by omega
    interval_cases a
    · simpa using checkPairList_sound h14.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h14.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h14.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h14.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h14.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h14.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h14.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h14.2 u hu v (by simpa using hv)
  · have h15 := certRow5_15
    simp only [checkRow5_15, Bool.and_eq_true] at h15
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 7 := by omega
    interval_cases a
    · simpa using checkPairList_sound h15.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h15.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h15.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h15.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h15.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h15.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h15.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h15.2 u hu v (by simpa using hv)
  · have h16 := certRow5_16
    simp only [checkRow5_16, Bool.and_eq_true] at h16
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 8 := by omega
    interval_cases a
    · simpa using checkPairList_sound h16.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h16.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h16.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h16.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h16.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h16.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h16.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h16.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h16.2 u hu v (by simpa using hv)
  · have h17 := certRow5_17
    simp only [checkRow5_17, Bool.and_eq_true] at h17
    have hmin_a : 1 ≤ a := by omega
    have hmax_a : a ≤ 8 := by omega
    interval_cases a
    · simpa using checkPairList_sound h17.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h17.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h17.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h17.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h17.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h17.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h17.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h17.2 u hu v (by simpa using hv)
  · have h18 := certRow5_18
    simp only [checkRow5_18, Bool.and_eq_true] at h18
    have hmin_a : 2 ≤ a := by omega
    have hmax_a : a ≤ 9 := by omega
    interval_cases a
    · simpa using checkPairList_sound h18.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h18.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h18.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h18.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h18.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h18.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h18.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h18.2 u hu v (by simpa using hv)
  · have h19 := certRow5_19
    simp only [checkRow5_19, Bool.and_eq_true] at h19
    have hmin_a : 3 ≤ a := by omega
    have hmax_a : a ≤ 9 := by omega
    interval_cases a
    · simpa using checkPairList_sound h19.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h19.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h19.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h19.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h19.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h19.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h19.2 u hu v (by simpa using hv)
  · have h20 := certRow5_20
    simp only [checkRow5_20, Bool.and_eq_true] at h20
    have hmin_a : 4 ≤ a := by omega
    have hmax_a : a ≤ 10 := by omega
    interval_cases a
    · simpa using checkPairList_sound h20.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h20.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h20.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h20.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h20.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h20.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h20.2 u hu v (by simpa using hv)
  · have h21 := certRow5_21
    simp only [checkRow5_21, Bool.and_eq_true] at h21
    have hmin_a : 5 ≤ a := by omega
    have hmax_a : a ≤ 10 := by omega
    interval_cases a
    · simpa using checkPairList_sound h21.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h21.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h21.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h21.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h21.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h21.2 u hu v (by simpa using hv)
  · have h22 := certRow5_22
    simp only [checkRow5_22, Bool.and_eq_true] at h22
    have hmin_a : 6 ≤ a := by omega
    have hmax_a : a ≤ 11 := by omega
    interval_cases a
    · simpa using checkPairList_sound h22.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h22.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h22.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h22.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h22.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h22.2 u hu v (by simpa using hv)
  · have h23 := certRow5_23
    simp only [checkRow5_23, Bool.and_eq_true] at h23
    have hmin_a : 7 ≤ a := by omega
    have hmax_a : a ≤ 11 := by omega
    interval_cases a
    · simpa using checkPairList_sound h23.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h23.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h23.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h23.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h23.2 u hu v (by simpa using hv)

-- Certificate step d = 6
private def checkRow6_0 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 0 []) (frontier6.getD 0 []) (0) [0]
private theorem certRow6_0 : checkRow6_0 = true := by decide
private def checkRow6_1 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 1 []) (frontier6.getD 1 []) (1) [0]
private theorem certRow6_1 : checkRow6_1 = true := by decide
private def checkRow6_2 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 2 []) (frontier6.getD 2 []) (2) [0] && checkPairList (frontier5.getD 1 []) (frontier5.getD 1 []) (frontier6.getD 2 []) (0) [0]
private theorem certRow6_2 : checkRow6_2 = true := by decide
private def checkRow6_3 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 3 []) (frontier6.getD 3 []) (3) [0] && checkPairList (frontier5.getD 1 []) (frontier5.getD 2 []) (frontier6.getD 3 []) (1) [0]
private theorem certRow6_3 : checkRow6_3 = true := by decide
private def checkRow6_4 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 4 []) (frontier6.getD 4 []) (4) [0,1] && checkPairList (frontier5.getD 1 []) (frontier5.getD 3 []) (frontier6.getD 4 []) (2) [1] && checkPairList (frontier5.getD 2 []) (frontier5.getD 2 []) (frontier6.getD 4 []) (0) [0]
private theorem certRow6_4 : checkRow6_4 = true := by decide
private def checkRow6_5 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 5 []) (frontier6.getD 5 []) (5) [0,1] && checkPairList (frontier5.getD 1 []) (frontier5.getD 4 []) (frontier6.getD 5 []) (3) [0,1] && checkPairList (frontier5.getD 2 []) (frontier5.getD 3 []) (frontier6.getD 5 []) (1) [0]
private theorem certRow6_5 : checkRow6_5 = true := by decide
private def checkRow6_6 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 6 []) (frontier6.getD 6 []) (6) [0,1,2] && checkPairList (frontier5.getD 1 []) (frontier5.getD 5 []) (frontier6.getD 6 []) (4) [1,2] && checkPairList (frontier5.getD 2 []) (frontier5.getD 4 []) (frontier6.getD 6 []) (2) [0,1] && checkPairList (frontier5.getD 3 []) (frontier5.getD 3 []) (frontier6.getD 6 []) (0) [0]
private theorem certRow6_6 : checkRow6_6 = true := by decide
private def checkRow6_7 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 7 []) (frontier6.getD 7 []) (7) [0,1,2] && checkPairList (frontier5.getD 1 []) (frontier5.getD 6 []) (frontier6.getD 7 []) (5) [1,2,3] && checkPairList (frontier5.getD 2 []) (frontier5.getD 5 []) (frontier6.getD 7 []) (3) [1,2] && checkPairList (frontier5.getD 3 []) (frontier5.getD 4 []) (frontier6.getD 7 []) (1) [0,1]
private theorem certRow6_7 : checkRow6_7 = true := by decide
private def checkRow6_8 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 8 []) (frontier6.getD 8 []) (8) [0,1,2,3] && checkPairList (frontier5.getD 1 []) (frontier5.getD 7 []) (frontier6.getD 8 []) (6) [1,3,4] && checkPairList (frontier5.getD 2 []) (frontier5.getD 6 []) (frontier6.getD 8 []) (4) [2,3,4] && checkPairList (frontier5.getD 3 []) (frontier5.getD 5 []) (frontier6.getD 8 []) (2) [1,3] && checkPairList (frontier5.getD 4 []) (frontier5.getD 4 []) (frontier6.getD 8 []) (0) [0,1,1,2]
private theorem certRow6_8 : checkRow6_8 = true := by decide
private def checkRow6_9 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 9 []) (frontier6.getD 9 []) (9) [0,1,2,3] && checkPairList (frontier5.getD 1 []) (frontier5.getD 8 []) (frontier6.getD 9 []) (7) [0,2,3,4] && checkPairList (frontier5.getD 2 []) (frontier5.getD 7 []) (frontier6.getD 9 []) (5) [1,3,4] && checkPairList (frontier5.getD 3 []) (frontier5.getD 6 []) (frontier6.getD 9 []) (3) [1,2,4] && checkPairList (frontier5.getD 4 []) (frontier5.getD 5 []) (frontier6.getD 9 []) (1) [0,1,1,3]
private theorem certRow6_9 : checkRow6_9 = true := by decide
private def checkRow6_10 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 10 []) (frontier6.getD 10 []) (10) [0,1,2,3,4] && checkPairList (frontier5.getD 1 []) (frontier5.getD 9 []) (frontier6.getD 10 []) (8) [2,3,5,6] && checkPairList (frontier5.getD 2 []) (frontier5.getD 8 []) (frontier6.getD 10 []) (6) [0,3,4,6] && checkPairList (frontier5.getD 3 []) (frontier5.getD 7 []) (frontier6.getD 10 []) (4) [1,3,5] && checkPairList (frontier5.getD 4 []) (frontier5.getD 6 []) (frontier6.getD 10 []) (2) [0,2,3,1,3,6] && checkPairList (frontier5.getD 5 []) (frontier5.getD 5 []) (frontier6.getD 10 []) (0) [0,3,3,4]
private theorem certRow6_10 : checkRow6_10 = true := by decide
private def checkRow6_11 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 11 []) (frontier6.getD 11 []) (11) [0,1,2,3,4] && checkPairList (frontier5.getD 1 []) (frontier5.getD 10 []) (frontier6.getD 11 []) (9) [2,3,5,6,7] && checkPairList (frontier5.getD 2 []) (frontier5.getD 9 []) (frontier6.getD 11 []) (7) [2,4,6,7] && checkPairList (frontier5.getD 3 []) (frontier5.getD 8 []) (frontier6.getD 11 []) (5) [0,3,4,6] && checkPairList (frontier5.getD 4 []) (frontier5.getD 7 []) (frontier6.getD 11 []) (3) [0,2,5,1,3,6] && checkPairList (frontier5.getD 5 []) (frontier5.getD 6 []) (frontier6.getD 11 []) (1) [0,2,4,2,4,7]
private theorem certRow6_11 : checkRow6_11 = true := by decide
private def checkRow6_12 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 12 []) (frontier6.getD 12 []) (12) [0,1,2,3,4,5] && checkPairList (frontier5.getD 1 []) (frontier5.getD 11 []) (frontier6.getD 12 []) (10) [2,3,6,7,8] && checkPairList (frontier5.getD 2 []) (frontier5.getD 10 []) (frontier6.getD 12 []) (8) [4,5,6,8,9] && checkPairList (frontier5.getD 3 []) (frontier5.getD 9 []) (frontier6.getD 12 []) (6) [2,5,7,8] && checkPairList (frontier5.getD 4 []) (frontier5.getD 8 []) (frontier6.getD 12 []) (4) [0,2,4,6,1,3,5,7] && checkPairList (frontier5.getD 5 []) (frontier5.getD 7 []) (frontier6.getD 12 []) (2) [1,2,6,2,5,8] && checkPairList (frontier5.getD 6 []) (frontier5.getD 6 []) (frontier6.getD 12 []) (0) [0,2,4,2,4,8,4,8,9]
private theorem certRow6_12 : checkRow6_12 = true := by decide
private def checkRow6_13 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 13 []) (frontier6.getD 13 []) (13) [0,1,2,3,4,5] && checkPairList (frontier5.getD 1 []) (frontier5.getD 12 []) (frontier6.getD 13 []) (11) [1,2,6,7,8,9] && checkPairList (frontier5.getD 2 []) (frontier5.getD 11 []) (frontier6.getD 13 []) (9) [3,4,8,9,10] && checkPairList (frontier5.getD 3 []) (frontier5.getD 10 []) (frontier6.getD 13 []) (7) [3,5,6,9,10] && checkPairList (frontier5.getD 4 []) (frontier5.getD 9 []) (frontier6.getD 13 []) (5) [1,3,6,8,2,4,7,9] && checkPairList (frontier5.getD 5 []) (frontier5.getD 8 []) (frontier6.getD 13 []) (3) [0,2,3,6,1,4,5,9] && checkPairList (frontier5.getD 6 []) (frontier5.getD 7 []) (frontier6.getD 13 []) (1) [0,1,3,1,3,8,3,8,10]
private theorem certRow6_13 : checkRow6_13 = true := by decide
private def checkRow6_14 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 14 []) (frontier6.getD 14 []) (14) [0,1,2,3,4,5] && checkPairList (frontier5.getD 1 []) (frontier5.getD 13 []) (frontier6.getD 14 []) (12) [1,6,7,8,9,10] && checkPairList (frontier5.getD 2 []) (frontier5.getD 12 []) (frontier6.getD 14 []) (10) [2,3,8,9,11,12] && checkPairList (frontier5.getD 3 []) (frontier5.getD 11 []) (frontier6.getD 14 []) (8) [4,5,8,10,12] && checkPairList (frontier5.getD 4 []) (frontier5.getD 10 []) (frontier6.getD 14 []) (6) [2,4,6,8,11,3,5,7,9,12] && checkPairList (frontier5.getD 5 []) (frontier5.getD 9 []) (frontier6.getD 14 []) (4) [1,3,7,8,3,5,9,10] && checkPairList (frontier5.getD 6 []) (frontier5.getD 8 []) (frontier6.getD 14 []) (2) [0,1,2,6,1,3,4,8,1,8,8,12] && checkPairList (frontier5.getD 7 []) (frontier5.getD 7 []) (frontier6.getD 14 []) (0) [0,1,2,1,2,8,2,8,11]
private theorem certRow6_14 : checkRow6_14 = true := by decide
private def checkRow6_15 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 15 []) (frontier6.getD 15 []) (15) [0,1,2,3,4,5] && checkPairList (frontier5.getD 1 []) (frontier5.getD 14 []) (frontier6.getD 15 []) (13) [1,6,7,8,9,10] && checkPairList (frontier5.getD 2 []) (frontier5.getD 13 []) (frontier6.getD 15 []) (11) [2,7,8,11,12,13] && checkPairList (frontier5.getD 3 []) (frontier5.getD 12 []) (frontier6.getD 15 []) (9) [3,4,9,10,11,13] && checkPairList (frontier5.getD 4 []) (frontier5.getD 11 []) (frontier6.getD 15 []) (7) [3,4,7,9,11,4,5,8,10,12] && checkPairList (frontier5.getD 5 []) (frontier5.getD 10 []) (frontier6.getD 15 []) (5) [2,4,6,8,11,4,5,8,10,13] && checkPairList (frontier5.getD 6 []) (frontier5.getD 9 []) (frontier6.getD 15 []) (3) [1,2,6,7,2,4,8,9,4,8,12,13] && checkPairList (frontier5.getD 7 []) (frontier5.getD 8 []) (frontier6.getD 15 []) (1) [0,1,2,2,1,2,3,7,1,7,7,11]
private theorem certRow6_15 : checkRow6_15 = true := by decide
private def checkRow6_16 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 16 []) (frontier6.getD 16 []) (16) [0,1,2,3,4,5,6] && checkPairList (frontier5.getD 1 []) (frontier5.getD 15 []) (frontier6.getD 16 []) (14) [1,7,8,9,10,11] && checkPairList (frontier5.getD 2 []) (frontier5.getD 14 []) (frontier6.getD 16 []) (12) [2,8,12,13,14,15] && checkPairList (frontier5.getD 3 []) (frontier5.getD 13 []) (frontier6.getD 16 []) (10) [3,9,10,14,15,16] && checkPairList (frontier5.getD 4 []) (frontier5.getD 12 []) (frontier6.getD 16 []) (8) [4,3,9,10,12,14,3,5,10,11,13,15] && checkPairList (frontier5.getD 5 []) (frontier5.getD 11 []) (frontier6.getD 16 []) (6) [3,5,8,10,13,5,6,10,11,15] && checkPairList (frontier5.getD 6 []) (frontier5.getD 10 []) (frontier6.getD 16 []) (4) [2,3,7,8,12,3,5,8,10,14,5,10,10,15,16] && checkPairList (frontier5.getD 7 []) (frontier5.getD 9 []) (frontier6.getD 16 []) (2) [1,2,7,3,2,3,8,9,3,8,13,14] && checkPairList (frontier5.getD 8 []) (frontier5.getD 8 []) (frontier6.getD 16 []) (0) [0,1,2,2,1,2,3,8,2,3,4,9,2,8,9,12]
private theorem certRow6_16 : checkRow6_16 = true := by decide
private def checkRow6_17 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 17 []) (frontier6.getD 17 []) (17) [0,1,2,3,4,5] && checkPairList (frontier5.getD 1 []) (frontier5.getD 16 []) (frontier6.getD 17 []) (15) [0,6,7,8,9,10,11] && checkPairList (frontier5.getD 2 []) (frontier5.getD 15 []) (frontier6.getD 17 []) (13) [1,7,12,13,14,15] && checkPairList (frontier5.getD 3 []) (frontier5.getD 14 []) (frontier6.getD 17 []) (11) [2,8,13,14,16,17] && checkPairList (frontier5.getD 4 []) (frontier5.getD 13 []) (frontier6.getD 17 []) (9) [3,9,8,13,14,16,4,8,10,14,15,17] && checkPairList (frontier5.getD 5 []) (frontier5.getD 12 []) (frontier6.getD 17 []) (7) [3,4,8,10,12,14,4,5,10,11,14,15] && checkPairList (frontier5.getD 6 []) (frontier5.getD 11 []) (frontier6.getD 17 []) (5) [2,4,7,8,12,4,5,8,10,14,5,10,10,15,17] && checkPairList (frontier5.getD 7 []) (frontier5.getD 10 []) (frontier6.getD 17 []) (3) [1,2,6,7,8,2,4,7,8,13,4,8,8,14,16] && checkPairList (frontier5.getD 8 []) (frontier5.getD 9 []) (frontier6.getD 17 []) (1) [0,1,1,2,1,2,7,8,2,3,8,9,2,8,12,13]
private theorem certRow6_17 : checkRow6_17 = true := by decide
private def checkRow6_18 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 18 []) (frontier6.getD 18 []) (18) [0,1,2,3,4,5] && checkPairList (frontier5.getD 1 []) (frontier5.getD 17 []) (frontier6.getD 18 []) (16) [6,7,8,9,10,11] && checkPairList (frontier5.getD 2 []) (frontier5.getD 16 []) (frontier6.getD 18 []) (14) [0,7,12,13,14,15,16] && checkPairList (frontier5.getD 3 []) (frontier5.getD 15 []) (frontier6.getD 18 []) (12) [1,8,13,17,18,19] && checkPairList (frontier5.getD 4 []) (frontier5.getD 14 []) (frontier6.getD 18 []) (10) [2,9,14,13,17,18,3,10,13,15,18,19] && checkPairList (frontier5.getD 5 []) (frontier5.getD 13 []) (frontier6.getD 18 []) (8) [4,9,10,13,15,18,5,10,11,15,16,19] && checkPairList (frontier5.getD 6 []) (frontier5.getD 12 []) (frontier6.getD 18 []) (6) [2,3,8,10,12,13,4,5,10,11,13,15,5,10,11,16,15,19] && checkPairList (frontier5.getD 7 []) (frontier5.getD 11 []) (frontier6.getD 18 []) (4) [1,3,7,8,8,3,5,8,10,13,8,10,10,15,18] && checkPairList (frontier5.getD 8 []) (frontier5.getD 10 []) (frontier6.getD 18 []) (2) [0,1,6,1,2,1,3,7,8,9,2,4,8,9,14,8,8,8,13,17] && checkPairList (frontier5.getD 9 []) (frontier5.getD 9 []) (frontier6.getD 18 []) (0) [0,1,7,2,1,2,8,9,7,8,12,13,2,9,13,14]
private theorem certRow6_18 : checkRow6_18 = true := by decide
private def checkRow6_19 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 19 []) (frontier6.getD 19 []) (19) [0,1,2,3,4,5] && checkPairList (frontier5.getD 1 []) (frontier5.getD 18 []) (frontier6.getD 19 []) (17) [6,7,8,9,10,11] && checkPairList (frontier5.getD 2 []) (frontier5.getD 17 []) (frontier6.getD 19 []) (15) [6,12,13,14,15,16] && checkPairList (frontier5.getD 3 []) (frontier5.getD 16 []) (frontier6.getD 19 []) (13) [0,7,13,17,18,19,20] && checkPairList (frontier5.getD 4 []) (frontier5.getD 15 []) (frontier6.getD 19 []) (11) [1,8,14,18,17,19,2,9,15,17,19,21] && checkPairList (frontier5.getD 5 []) (frontier5.getD 14 []) (frontier6.getD 19 []) (9) [3,10,14,15,17,19,4,11,15,16,19,20] && checkPairList (frontier5.getD 6 []) (frontier5.getD 13 []) (frontier6.getD 19 []) (7) [3,8,9,13,15,15,5,10,11,15,16,19,9,11,16,16,20,21] && checkPairList (frontier5.getD 7 []) (frontier5.getD 12 []) (frontier6.getD 19 []) (5) [1,2,7,9,12,9,3,4,9,11,13,15,7,9,15,16,15,19] && checkPairList (frontier5.getD 8 []) (frontier5.getD 11 []) (frontier6.getD 19 []) (3) [0,1,6,2,7,2,4,7,9,13,3,5,8,10,14,7,9,13,15,17] && checkPairList (frontier5.getD 9 []) (frontier5.getD 10 []) (frontier6.getD 19 []) (1) [0,1,6,7,8,1,3,7,8,14,7,8,12,13,14,8,8,8,14,18]
private theorem certRow6_19 : checkRow6_19 = true := by decide
private def checkRow6_20 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 20 []) (frontier6.getD 20 []) (20) [0,1,2,3,4,5] && checkPairList (frontier5.getD 1 []) (frontier5.getD 19 []) (frontier6.getD 20 []) (18) [6,7,8,9,10,11] && checkPairList (frontier5.getD 2 []) (frontier5.getD 18 []) (frontier6.getD 20 []) (16) [12,13,14,15,16,17] && checkPairList (frontier5.getD 3 []) (frontier5.getD 17 []) (frontier6.getD 20 []) (14) [6,13,18,19,20,21] && checkPairList (frontier5.getD 4 []) (frontier5.getD 16 []) (frontier6.getD 20 []) (12) [0,7,14,19,22,20,21,1,8,15,20,19,23,24] && checkPairList (frontier5.getD 5 []) (frontier5.getD 15 []) (frontier6.getD 20 []) (10) [2,9,16,19,20,21,3,10,17,20,21,24] && checkPairList (frontier5.getD 6 []) (frontier5.getD 14 []) (frontier6.getD 20 []) (8) [4,9,14,15,18,17,5,11,16,17,20,21,8,17,17,21,21,24] && checkPairList (frontier5.getD 7 []) (frontier5.getD 13 []) (frontier6.getD 20 []) (6) [2,7,8,13,10,15,5,9,10,15,17,20,8,15,17,20,21,23] && checkPairList (frontier5.getD 8 []) (frontier5.getD 12 []) (frontier6.getD 20 []) (4) [0,1,6,3,12,7,2,3,8,10,13,15,4,5,9,11,14,16,7,8,15,17,18,20] && checkPairList (frontier5.getD 9 []) (frontier5.getD 11 []) (frontier6.getD 20 []) (2) [1,2,6,7,7,2,5,7,9,14,7,9,13,15,18,7,9,14,16,19] && checkPairList (frontier5.getD 10 []) (frontier5.getD 10 []) (frontier6.getD 20 []) (0) [0,2,6,7,14,2,4,7,9,14,6,7,12,13,14,7,9,13,14,19,14,14,14,19,22]
private theorem certRow6_20 : checkRow6_20 = true := by decide
private def checkRow6_21 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 21 []) (frontier6.getD 21 []) (21) [0,1,2,3,4] && checkPairList (frontier5.getD 1 []) (frontier5.getD 20 []) (frontier6.getD 21 []) (19) [5,6,7,8,9,10] && checkPairList (frontier5.getD 2 []) (frontier5.getD 19 []) (frontier6.getD 21 []) (17) [11,12,13,14,15,16] && checkPairList (frontier5.getD 3 []) (frontier5.getD 18 []) (frontier6.getD 21 []) (15) [11,17,18,19,20,21] && checkPairList (frontier5.getD 4 []) (frontier5.getD 17 []) (frontier6.getD 21 []) (13) [5,12,18,22,20,21,6,13,19,20,23,24] && checkPairList (frontier5.getD 5 []) (frontier5.getD 16 []) (frontier6.getD 21 []) (11) [0,7,14,20,22,23,24,1,8,15,21,20,24,25] && checkPairList (frontier5.getD 6 []) (frontier5.getD 15 []) (frontier6.getD 21 []) (9) [2,9,14,18,19,21,3,10,16,20,21,24,7,15,21,21,24,25] && checkPairList (frontier5.getD 7 []) (frontier5.getD 14 []) (frontier6.getD 21 []) (7) [2,7,12,13,17,15,4,10,14,15,19,21,7,15,19,21,23,24] && checkPairList (frontier5.getD 8 []) (frontier5.getD 13 []) (frontier6.getD 21 []) (5) [0,5,6,11,7,7,3,7,8,13,15,19,4,9,10,14,16,19,7,13,15,19,21,23] && checkPairList (frontier5.getD 9 []) (frontier5.getD 12 []) (frontier6.getD 21 []) (3) [0,1,6,7,11,7,2,3,7,10,12,14,6,7,13,15,17,19,7,7,14,16,18,20] && checkPairList (frontier5.getD 10 []) (frontier5.getD 11 []) (frontier6.getD 21 []) (1) [0,2,5,7,12,2,4,7,9,12,5,7,11,12,12,7,9,12,14,18,12,12,18,18,22]
private theorem certRow6_21 : checkRow6_21 = true := by decide
private def checkRow6_22 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 22 []) (frontier6.getD 22 []) (22) [0,1,2,3,4] && checkPairList (frontier5.getD 1 []) (frontier5.getD 21 []) (frontier6.getD 22 []) (20) [5,6,7,8,9] && checkPairList (frontier5.getD 2 []) (frontier5.getD 20 []) (frontier6.getD 22 []) (18) [10,11,12,13,14,15] && checkPairList (frontier5.getD 3 []) (frontier5.getD 19 []) (frontier6.getD 22 []) (16) [16,17,18,19,20,21] && checkPairList (frontier5.getD 4 []) (frontier5.getD 18 []) (frontier6.getD 22 []) (14) [10,17,22,19,24,21,11,18,19,23,25,26] && checkPairList (frontier5.getD 5 []) (frontier5.getD 17 []) (frontier6.getD 22 []) (12) [5,12,19,24,25,26,6,13,20,21,26,27] && checkPairList (frontier5.getD 6 []) (frontier5.getD 16 []) (frontier6.getD 22 []) (10) [0,7,14,19,22,23,26,1,8,15,21,24,26,27,3,13,20,26,21,27,28] && checkPairList (frontier5.getD 7 []) (frontier5.getD 15 []) (frontier6.getD 22 []) (8) [2,7,12,17,18,20,3,9,15,19,20,26,6,13,20,25,26,27] && checkPairList (frontier5.getD 8 []) (frontier5.getD 14 []) (frontier6.getD 22 []) (6) [0,5,10,11,16,8,3,8,12,13,18,20,4,9,14,15,19,20,7,13,19,20,23,26] && checkPairList (frontier5.getD 9 []) (frontier5.getD 13 []) (frontier6.getD 22 []) (4) [1,5,6,11,8,12,3,7,8,12,15,18,6,12,13,18,20,23,7,12,15,19,21,25] && checkPairList (frontier5.getD 10 []) (frontier5.getD 12 []) (frontier6.getD 22 []) (2) [0,1,5,7,10,12,2,3,7,9,12,12,5,5,11,12,16,12,5,7,12,15,17,19,10,12,17,19,22,24] && checkPairList (frontier5.getD 11 []) (frontier5.getD 11 []) (frontier6.getD 22 []) (0) [0,3,5,7,10,3,4,7,9,12,5,7,10,12,17,7,9,12,14,19,10,12,17,19,22]
private theorem certRow6_22 : checkRow6_22 = true := by decide
private def checkRow6_23 : Bool :=
  checkPairList (frontier5.getD 0 []) (frontier5.getD 23 []) (frontier6.getD 23 []) (23) [0,1,2,3] && checkPairList (frontier5.getD 1 []) (frontier5.getD 22 []) (frontier6.getD 23 []) (21) [4,5,6,7,8] && checkPairList (frontier5.getD 2 []) (frontier5.getD 21 []) (frontier6.getD 23 []) (19) [9,10,11,12,13] && checkPairList (frontier5.getD 3 []) (frontier5.getD 20 []) (frontier6.getD 23 []) (17) [14,15,16,17,18,19] && checkPairList (frontier5.getD 4 []) (frontier5.getD 19 []) (frontier6.getD 23 []) (15) [14,20,16,22,19,25,15,16,21,23,24,26] && checkPairList (frontier5.getD 5 []) (frontier5.getD 18 []) (frontier6.getD 23 []) (13) [9,16,22,23,27,26,10,17,19,24,26,28] && checkPairList (frontier5.getD 6 []) (frontier5.getD 17 []) (frontier6.getD 23 []) (11) [4,11,18,22,23,24,5,12,19,25,26,28,7,17,24,26,28,29] && checkPairList (frontier5.getD 7 []) (frontier5.getD 16 []) (frontier6.getD 23 []) (9) [0,6,11,16,20,21,24,1,7,13,19,22,24,28,2,12,19,26,27,28,29] && checkPairList (frontier5.getD 8 []) (frontier5.getD 15 []) (frontier6.getD 23 []) (7) [0,4,9,14,15,12,2,7,12,16,17,24,3,8,13,18,19,24,5,12,19,23,24,28] && checkPairList (frontier5.getD 9 []) (frontier5.getD 14 []) (frontier6.getD 23 []) (5) [1,5,9,10,15,12,3,7,11,12,16,17,5,12,16,17,21,24,7,12,18,19,23,26] && checkPairList (frontier5.getD 10 []) (frontier5.getD 13 []) (frontier6.getD 23 []) (3) [1,4,5,9,11,11,2,6,7,11,12,16,4,9,10,15,12,16,5,11,12,16,19,23,9,16,16,22,25,27] && checkPairList (frontier5.getD 11 []) (frontier5.getD 12 []) (frontier6.getD 23 []) (1) [0,1,4,7,9,9,1,3,7,8,9,11,4,4,9,11,14,16,4,7,11,13,16,18,9,9,16,18,20,22]
private theorem certRow6_23 : checkRow6_23 = true := by decide

private theorem stepCert6 (m a : ℕ) (hm : m ≤ 23) (ha : a ≤ m / 2) (hlo : m ≤ a + 32)
    (u : List ℕ) (hu : u ∈ frontier5.getD a [])
    (v : List ℕ) (hv : v ∈ frontier5.getD (m - a) []) :
    ∃ w ∈ frontier6.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)) := by
  interval_cases m
  · have h0 := certRow6_0
    simp only [checkRow6_0] at h0
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h0 u hu v (by simpa using hv)
  · have h1 := certRow6_1
    simp only [checkRow6_1] at h1
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h1 u hu v (by simpa using hv)
  · have h2 := certRow6_2
    simp only [checkRow6_2, Bool.and_eq_true] at h2
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h2.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h2.2 u hu v (by simpa using hv)
  · have h3 := certRow6_3
    simp only [checkRow6_3, Bool.and_eq_true] at h3
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h3.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h3.2 u hu v (by simpa using hv)
  · have h4 := certRow6_4
    simp only [checkRow6_4, Bool.and_eq_true] at h4
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h4.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h4.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h4.2 u hu v (by simpa using hv)
  · have h5 := certRow6_5
    simp only [checkRow6_5, Bool.and_eq_true] at h5
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h5.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h5.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h5.2 u hu v (by simpa using hv)
  · have h6 := certRow6_6
    simp only [checkRow6_6, Bool.and_eq_true] at h6
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 3 := by omega
    interval_cases a
    · simpa using checkPairList_sound h6.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h6.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h6.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h6.2 u hu v (by simpa using hv)
  · have h7 := certRow6_7
    simp only [checkRow6_7, Bool.and_eq_true] at h7
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 3 := by omega
    interval_cases a
    · simpa using checkPairList_sound h7.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h7.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h7.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h7.2 u hu v (by simpa using hv)
  · have h8 := certRow6_8
    simp only [checkRow6_8, Bool.and_eq_true] at h8
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 4 := by omega
    interval_cases a
    · simpa using checkPairList_sound h8.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h8.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h8.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h8.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h8.2 u hu v (by simpa using hv)
  · have h9 := certRow6_9
    simp only [checkRow6_9, Bool.and_eq_true] at h9
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 4 := by omega
    interval_cases a
    · simpa using checkPairList_sound h9.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h9.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h9.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h9.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h9.2 u hu v (by simpa using hv)
  · have h10 := certRow6_10
    simp only [checkRow6_10, Bool.and_eq_true] at h10
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 5 := by omega
    interval_cases a
    · simpa using checkPairList_sound h10.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h10.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h10.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h10.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h10.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h10.2 u hu v (by simpa using hv)
  · have h11 := certRow6_11
    simp only [checkRow6_11, Bool.and_eq_true] at h11
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 5 := by omega
    interval_cases a
    · simpa using checkPairList_sound h11.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h11.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h11.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h11.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h11.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h11.2 u hu v (by simpa using hv)
  · have h12 := certRow6_12
    simp only [checkRow6_12, Bool.and_eq_true] at h12
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 6 := by omega
    interval_cases a
    · simpa using checkPairList_sound h12.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h12.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h12.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h12.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h12.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h12.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h12.2 u hu v (by simpa using hv)
  · have h13 := certRow6_13
    simp only [checkRow6_13, Bool.and_eq_true] at h13
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 6 := by omega
    interval_cases a
    · simpa using checkPairList_sound h13.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h13.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h13.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h13.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h13.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h13.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h13.2 u hu v (by simpa using hv)
  · have h14 := certRow6_14
    simp only [checkRow6_14, Bool.and_eq_true] at h14
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 7 := by omega
    interval_cases a
    · simpa using checkPairList_sound h14.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h14.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h14.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h14.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h14.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h14.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h14.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h14.2 u hu v (by simpa using hv)
  · have h15 := certRow6_15
    simp only [checkRow6_15, Bool.and_eq_true] at h15
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 7 := by omega
    interval_cases a
    · simpa using checkPairList_sound h15.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h15.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h15.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h15.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h15.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h15.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h15.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h15.2 u hu v (by simpa using hv)
  · have h16 := certRow6_16
    simp only [checkRow6_16, Bool.and_eq_true] at h16
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 8 := by omega
    interval_cases a
    · simpa using checkPairList_sound h16.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h16.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h16.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h16.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h16.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h16.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h16.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h16.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h16.2 u hu v (by simpa using hv)
  · have h17 := certRow6_17
    simp only [checkRow6_17, Bool.and_eq_true] at h17
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 8 := by omega
    interval_cases a
    · simpa using checkPairList_sound h17.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h17.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h17.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h17.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h17.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h17.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h17.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h17.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h17.2 u hu v (by simpa using hv)
  · have h18 := certRow6_18
    simp only [checkRow6_18, Bool.and_eq_true] at h18
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 9 := by omega
    interval_cases a
    · simpa using checkPairList_sound h18.1.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h18.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h18.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h18.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h18.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h18.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h18.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h18.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h18.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h18.2 u hu v (by simpa using hv)
  · have h19 := certRow6_19
    simp only [checkRow6_19, Bool.and_eq_true] at h19
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 9 := by omega
    interval_cases a
    · simpa using checkPairList_sound h19.1.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h19.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h19.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h19.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h19.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h19.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h19.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h19.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h19.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h19.2 u hu v (by simpa using hv)
  · have h20 := certRow6_20
    simp only [checkRow6_20, Bool.and_eq_true] at h20
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 10 := by omega
    interval_cases a
    · simpa using checkPairList_sound h20.1.1.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h20.1.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h20.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h20.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h20.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h20.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h20.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h20.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h20.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h20.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h20.2 u hu v (by simpa using hv)
  · have h21 := certRow6_21
    simp only [checkRow6_21, Bool.and_eq_true] at h21
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 10 := by omega
    interval_cases a
    · simpa using checkPairList_sound h21.1.1.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h21.1.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h21.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h21.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h21.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h21.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h21.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h21.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h21.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h21.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h21.2 u hu v (by simpa using hv)
  · have h22 := certRow6_22
    simp only [checkRow6_22, Bool.and_eq_true] at h22
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 11 := by omega
    interval_cases a
    · simpa using checkPairList_sound h22.1.1.1.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h22.1.1.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h22.1.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h22.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h22.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h22.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h22.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h22.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h22.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h22.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h22.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h22.2 u hu v (by simpa using hv)
  · have h23 := certRow6_23
    simp only [checkRow6_23, Bool.and_eq_true] at h23
    have hmin_a : 0 ≤ a := by omega
    have hmax_a : a ≤ 11 := by omega
    interval_cases a
    · simpa using checkPairList_sound h23.1.1.1.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h23.1.1.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h23.1.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h23.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h23.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h23.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h23.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h23.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h23.1.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h23.1.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h23.1.2 u hu v (by simpa using hv)
    · simpa using checkPairList_sound h23.2 u hu v (by simpa using hv)

private theorem frontier0_valid : checkFrontierValid 0 frontier0 = true := by decide
private theorem frontier1_valid : checkFrontierValid 1 frontier1 = true := by decide
private theorem frontier2_valid : checkFrontierValid 2 frontier2 = true := by decide
private theorem frontier3_valid : checkFrontierValid 3 frontier3 = true := by decide
private theorem frontier4_valid : checkFrontierValid 4 frontier4 = true := by decide
private theorem frontier5_valid : checkFrontierValid 5 frontier5 = true := by decide
private theorem frontier6_valid : checkFrontierValid 6 frontier6 = true := by decide

def maxSq7 : List ℕ := [0, 7, 24, 47, 80, 111, 152, 199, 256, 295, 344, 399, 464, 527, 600, 679, 768, 807, 856, 911, 976, 1039, 1112, 1191]

private def checkRow7_0 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 0 []) (0) 0
private theorem certRow7_0 : checkRow7_0 = true := by decide
private def checkRow7_1 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 1 []) (1) 7
private theorem certRow7_1 : checkRow7_1 = true := by decide
private def checkRow7_2 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 2 []) (2) 24 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 1 []) (0) 24
private theorem certRow7_2 : checkRow7_2 = true := by decide
private def checkRow7_3 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 3 []) (3) 47 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 2 []) (1) 47
private theorem certRow7_3 : checkRow7_3 = true := by decide
private def checkRow7_4 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 4 []) (4) 80 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 3 []) (2) 80 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 2 []) (0) 80
private theorem certRow7_4 : checkRow7_4 = true := by decide
private def checkRow7_5 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 5 []) (5) 111 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 4 []) (3) 111 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 3 []) (1) 111
private theorem certRow7_5 : checkRow7_5 = true := by decide
private def checkRow7_6 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 6 []) (6) 152 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 5 []) (4) 152 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 4 []) (2) 152 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 3 []) (0) 152
private theorem certRow7_6 : checkRow7_6 = true := by decide
private def checkRow7_7 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 7 []) (7) 199 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 6 []) (5) 199 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 5 []) (3) 199 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 4 []) (1) 199
private theorem certRow7_7 : checkRow7_7 = true := by decide
private def checkRow7_8 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 8 []) (8) 256 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 7 []) (6) 256 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 6 []) (4) 256 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 5 []) (2) 256 && checkSqPairList (frontier6.getD 4 []) (frontier6.getD 4 []) (0) 256
private theorem certRow7_8 : checkRow7_8 = true := by decide
private def checkRow7_9 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 9 []) (9) 295 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 8 []) (7) 295 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 7 []) (5) 295 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 6 []) (3) 295 && checkSqPairList (frontier6.getD 4 []) (frontier6.getD 5 []) (1) 295
private theorem certRow7_9 : checkRow7_9 = true := by decide
private def checkRow7_10 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 10 []) (10) 344 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 9 []) (8) 344 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 8 []) (6) 344 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 7 []) (4) 344 && checkSqPairList (frontier6.getD 4 []) (frontier6.getD 6 []) (2) 344 && checkSqPairList (frontier6.getD 5 []) (frontier6.getD 5 []) (0) 344
private theorem certRow7_10 : checkRow7_10 = true := by decide
private def checkRow7_11 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 11 []) (11) 399 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 10 []) (9) 399 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 9 []) (7) 399 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 8 []) (5) 399 && checkSqPairList (frontier6.getD 4 []) (frontier6.getD 7 []) (3) 399 && checkSqPairList (frontier6.getD 5 []) (frontier6.getD 6 []) (1) 399
private theorem certRow7_11 : checkRow7_11 = true := by decide
private def checkRow7_12 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 12 []) (12) 464 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 11 []) (10) 464 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 10 []) (8) 464 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 9 []) (6) 464 && checkSqPairList (frontier6.getD 4 []) (frontier6.getD 8 []) (4) 464 && checkSqPairList (frontier6.getD 5 []) (frontier6.getD 7 []) (2) 464 && checkSqPairList (frontier6.getD 6 []) (frontier6.getD 6 []) (0) 464
private theorem certRow7_12 : checkRow7_12 = true := by decide
private def checkRow7_13 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 13 []) (13) 527 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 12 []) (11) 527 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 11 []) (9) 527 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 10 []) (7) 527 && checkSqPairList (frontier6.getD 4 []) (frontier6.getD 9 []) (5) 527 && checkSqPairList (frontier6.getD 5 []) (frontier6.getD 8 []) (3) 527 && checkSqPairList (frontier6.getD 6 []) (frontier6.getD 7 []) (1) 527
private theorem certRow7_13 : checkRow7_13 = true := by decide
private def checkRow7_14 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 14 []) (14) 600 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 13 []) (12) 600 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 12 []) (10) 600 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 11 []) (8) 600 && checkSqPairList (frontier6.getD 4 []) (frontier6.getD 10 []) (6) 600 && checkSqPairList (frontier6.getD 5 []) (frontier6.getD 9 []) (4) 600 && checkSqPairList (frontier6.getD 6 []) (frontier6.getD 8 []) (2) 600 && checkSqPairList (frontier6.getD 7 []) (frontier6.getD 7 []) (0) 600
private theorem certRow7_14 : checkRow7_14 = true := by decide
private def checkRow7_15 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 15 []) (15) 679 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 14 []) (13) 679 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 13 []) (11) 679 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 12 []) (9) 679 && checkSqPairList (frontier6.getD 4 []) (frontier6.getD 11 []) (7) 679 && checkSqPairList (frontier6.getD 5 []) (frontier6.getD 10 []) (5) 679 && checkSqPairList (frontier6.getD 6 []) (frontier6.getD 9 []) (3) 679 && checkSqPairList (frontier6.getD 7 []) (frontier6.getD 8 []) (1) 679
private theorem certRow7_15 : checkRow7_15 = true := by decide
private def checkRow7_16 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 16 []) (16) 768 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 15 []) (14) 768 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 14 []) (12) 768 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 13 []) (10) 768 && checkSqPairList (frontier6.getD 4 []) (frontier6.getD 12 []) (8) 768 && checkSqPairList (frontier6.getD 5 []) (frontier6.getD 11 []) (6) 768 && checkSqPairList (frontier6.getD 6 []) (frontier6.getD 10 []) (4) 768 && checkSqPairList (frontier6.getD 7 []) (frontier6.getD 9 []) (2) 768 && checkSqPairList (frontier6.getD 8 []) (frontier6.getD 8 []) (0) 768
private theorem certRow7_16 : checkRow7_16 = true := by decide
private def checkRow7_17 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 17 []) (17) 807 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 16 []) (15) 807 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 15 []) (13) 807 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 14 []) (11) 807 && checkSqPairList (frontier6.getD 4 []) (frontier6.getD 13 []) (9) 807 && checkSqPairList (frontier6.getD 5 []) (frontier6.getD 12 []) (7) 807 && checkSqPairList (frontier6.getD 6 []) (frontier6.getD 11 []) (5) 807 && checkSqPairList (frontier6.getD 7 []) (frontier6.getD 10 []) (3) 807 && checkSqPairList (frontier6.getD 8 []) (frontier6.getD 9 []) (1) 807
private theorem certRow7_17 : checkRow7_17 = true := by decide
private def checkRow7_18 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 18 []) (18) 856 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 17 []) (16) 856 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 16 []) (14) 856 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 15 []) (12) 856 && checkSqPairList (frontier6.getD 4 []) (frontier6.getD 14 []) (10) 856 && checkSqPairList (frontier6.getD 5 []) (frontier6.getD 13 []) (8) 856 && checkSqPairList (frontier6.getD 6 []) (frontier6.getD 12 []) (6) 856 && checkSqPairList (frontier6.getD 7 []) (frontier6.getD 11 []) (4) 856 && checkSqPairList (frontier6.getD 8 []) (frontier6.getD 10 []) (2) 856 && checkSqPairList (frontier6.getD 9 []) (frontier6.getD 9 []) (0) 856
private theorem certRow7_18 : checkRow7_18 = true := by decide
private def checkRow7_19 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 19 []) (19) 911 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 18 []) (17) 911 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 17 []) (15) 911 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 16 []) (13) 911 && checkSqPairList (frontier6.getD 4 []) (frontier6.getD 15 []) (11) 911 && checkSqPairList (frontier6.getD 5 []) (frontier6.getD 14 []) (9) 911 && checkSqPairList (frontier6.getD 6 []) (frontier6.getD 13 []) (7) 911 && checkSqPairList (frontier6.getD 7 []) (frontier6.getD 12 []) (5) 911 && checkSqPairList (frontier6.getD 8 []) (frontier6.getD 11 []) (3) 911 && checkSqPairList (frontier6.getD 9 []) (frontier6.getD 10 []) (1) 911
private theorem certRow7_19 : checkRow7_19 = true := by decide
private def checkRow7_20 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 20 []) (20) 976 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 19 []) (18) 976 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 18 []) (16) 976 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 17 []) (14) 976 && checkSqPairList (frontier6.getD 4 []) (frontier6.getD 16 []) (12) 976 && checkSqPairList (frontier6.getD 5 []) (frontier6.getD 15 []) (10) 976 && checkSqPairList (frontier6.getD 6 []) (frontier6.getD 14 []) (8) 976 && checkSqPairList (frontier6.getD 7 []) (frontier6.getD 13 []) (6) 976 && checkSqPairList (frontier6.getD 8 []) (frontier6.getD 12 []) (4) 976 && checkSqPairList (frontier6.getD 9 []) (frontier6.getD 11 []) (2) 976 && checkSqPairList (frontier6.getD 10 []) (frontier6.getD 10 []) (0) 976
private theorem certRow7_20 : checkRow7_20 = true := by decide
private def checkRow7_21 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 21 []) (21) 1039 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 20 []) (19) 1039 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 19 []) (17) 1039 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 18 []) (15) 1039 && checkSqPairList (frontier6.getD 4 []) (frontier6.getD 17 []) (13) 1039 && checkSqPairList (frontier6.getD 5 []) (frontier6.getD 16 []) (11) 1039 && checkSqPairList (frontier6.getD 6 []) (frontier6.getD 15 []) (9) 1039 && checkSqPairList (frontier6.getD 7 []) (frontier6.getD 14 []) (7) 1039 && checkSqPairList (frontier6.getD 8 []) (frontier6.getD 13 []) (5) 1039 && checkSqPairList (frontier6.getD 9 []) (frontier6.getD 12 []) (3) 1039 && checkSqPairList (frontier6.getD 10 []) (frontier6.getD 11 []) (1) 1039
private theorem certRow7_21 : checkRow7_21 = true := by decide
private def checkRow7_22 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 22 []) (22) 1112 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 21 []) (20) 1112 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 20 []) (18) 1112 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 19 []) (16) 1112 && checkSqPairList (frontier6.getD 4 []) (frontier6.getD 18 []) (14) 1112 && checkSqPairList (frontier6.getD 5 []) (frontier6.getD 17 []) (12) 1112 && checkSqPairList (frontier6.getD 6 []) (frontier6.getD 16 []) (10) 1112 && checkSqPairList (frontier6.getD 7 []) (frontier6.getD 15 []) (8) 1112 && checkSqPairList (frontier6.getD 8 []) (frontier6.getD 14 []) (6) 1112 && checkSqPairList (frontier6.getD 9 []) (frontier6.getD 13 []) (4) 1112 && checkSqPairList (frontier6.getD 10 []) (frontier6.getD 12 []) (2) 1112 && checkSqPairList (frontier6.getD 11 []) (frontier6.getD 11 []) (0) 1112
private theorem certRow7_22 : checkRow7_22 = true := by decide
private def checkRow7_23 : Bool :=
  checkSqPairList (frontier6.getD 0 []) (frontier6.getD 23 []) (23) 1191 && checkSqPairList (frontier6.getD 1 []) (frontier6.getD 22 []) (21) 1191 && checkSqPairList (frontier6.getD 2 []) (frontier6.getD 21 []) (19) 1191 && checkSqPairList (frontier6.getD 3 []) (frontier6.getD 20 []) (17) 1191 && checkSqPairList (frontier6.getD 4 []) (frontier6.getD 19 []) (15) 1191 && checkSqPairList (frontier6.getD 5 []) (frontier6.getD 18 []) (13) 1191 && checkSqPairList (frontier6.getD 6 []) (frontier6.getD 17 []) (11) 1191 && checkSqPairList (frontier6.getD 7 []) (frontier6.getD 16 []) (9) 1191 && checkSqPairList (frontier6.getD 8 []) (frontier6.getD 15 []) (7) 1191 && checkSqPairList (frontier6.getD 9 []) (frontier6.getD 14 []) (5) 1191 && checkSqPairList (frontier6.getD 10 []) (frontier6.getD 13 []) (3) 1191 && checkSqPairList (frontier6.getD 11 []) (frontier6.getD 12 []) (1) 1191
private theorem certRow7_23 : checkRow7_23 = true := by decide

private theorem stepCert7 (m a : ℕ) (hm : m ≤ 23) (ha : a ≤ m / 2)
    (u : List ℕ) (hu : u ∈ frontier6.getD a [])
    (v : List ℕ) (hv : v ∈ frontier6.getD (m - a) []) :
    listNormSq (addVec u v) + (m - 2 * a) ^ 2 ≤ maxSq7.getD m 0 := by
  interval_cases m
  · have h0 := certRow7_0
    simp only [checkRow7_0] at h0
    have hmax_a : a ≤ 0 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h0 u hu v (by simpa using hv)
  · have h1 := certRow7_1
    simp only [checkRow7_1] at h1
    have hmax_a : a ≤ 0 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h1 u hu v (by simpa using hv)
  · have h2 := certRow7_2
    simp only [checkRow7_2, Bool.and_eq_true] at h2
    have hmax_a : a ≤ 1 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h2.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h2.2 u hu v (by simpa using hv)
  · have h3 := certRow7_3
    simp only [checkRow7_3, Bool.and_eq_true] at h3
    have hmax_a : a ≤ 1 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h3.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h3.2 u hu v (by simpa using hv)
  · have h4 := certRow7_4
    simp only [checkRow7_4, Bool.and_eq_true] at h4
    have hmax_a : a ≤ 2 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h4.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h4.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h4.2 u hu v (by simpa using hv)
  · have h5 := certRow7_5
    simp only [checkRow7_5, Bool.and_eq_true] at h5
    have hmax_a : a ≤ 2 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h5.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h5.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h5.2 u hu v (by simpa using hv)
  · have h6 := certRow7_6
    simp only [checkRow7_6, Bool.and_eq_true] at h6
    have hmax_a : a ≤ 3 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h6.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h6.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h6.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h6.2 u hu v (by simpa using hv)
  · have h7 := certRow7_7
    simp only [checkRow7_7, Bool.and_eq_true] at h7
    have hmax_a : a ≤ 3 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h7.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h7.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h7.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h7.2 u hu v (by simpa using hv)
  · have h8 := certRow7_8
    simp only [checkRow7_8, Bool.and_eq_true] at h8
    have hmax_a : a ≤ 4 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h8.1.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h8.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h8.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h8.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h8.2 u hu v (by simpa using hv)
  · have h9 := certRow7_9
    simp only [checkRow7_9, Bool.and_eq_true] at h9
    have hmax_a : a ≤ 4 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h9.1.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h9.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h9.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h9.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h9.2 u hu v (by simpa using hv)
  · have h10 := certRow7_10
    simp only [checkRow7_10, Bool.and_eq_true] at h10
    have hmax_a : a ≤ 5 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h10.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h10.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h10.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h10.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h10.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h10.2 u hu v (by simpa using hv)
  · have h11 := certRow7_11
    simp only [checkRow7_11, Bool.and_eq_true] at h11
    have hmax_a : a ≤ 5 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h11.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h11.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h11.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h11.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h11.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h11.2 u hu v (by simpa using hv)
  · have h12 := certRow7_12
    simp only [checkRow7_12, Bool.and_eq_true] at h12
    have hmax_a : a ≤ 6 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h12.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h12.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h12.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h12.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h12.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h12.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h12.2 u hu v (by simpa using hv)
  · have h13 := certRow7_13
    simp only [checkRow7_13, Bool.and_eq_true] at h13
    have hmax_a : a ≤ 6 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h13.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h13.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h13.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h13.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h13.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h13.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h13.2 u hu v (by simpa using hv)
  · have h14 := certRow7_14
    simp only [checkRow7_14, Bool.and_eq_true] at h14
    have hmax_a : a ≤ 7 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h14.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h14.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h14.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h14.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h14.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h14.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h14.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h14.2 u hu v (by simpa using hv)
  · have h15 := certRow7_15
    simp only [checkRow7_15, Bool.and_eq_true] at h15
    have hmax_a : a ≤ 7 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h15.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h15.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h15.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h15.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h15.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h15.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h15.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h15.2 u hu v (by simpa using hv)
  · have h16 := certRow7_16
    simp only [checkRow7_16, Bool.and_eq_true] at h16
    have hmax_a : a ≤ 8 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h16.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h16.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h16.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h16.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h16.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h16.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h16.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h16.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h16.2 u hu v (by simpa using hv)
  · have h17 := certRow7_17
    simp only [checkRow7_17, Bool.and_eq_true] at h17
    have hmax_a : a ≤ 8 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h17.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h17.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h17.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h17.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h17.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h17.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h17.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h17.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h17.2 u hu v (by simpa using hv)
  · have h18 := certRow7_18
    simp only [checkRow7_18, Bool.and_eq_true] at h18
    have hmax_a : a ≤ 9 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h18.1.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h18.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h18.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h18.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h18.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h18.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h18.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h18.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h18.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h18.2 u hu v (by simpa using hv)
  · have h19 := certRow7_19
    simp only [checkRow7_19, Bool.and_eq_true] at h19
    have hmax_a : a ≤ 9 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h19.1.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h19.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h19.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h19.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h19.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h19.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h19.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h19.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h19.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h19.2 u hu v (by simpa using hv)
  · have h20 := certRow7_20
    simp only [checkRow7_20, Bool.and_eq_true] at h20
    have hmax_a : a ≤ 10 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h20.1.1.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h20.1.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h20.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h20.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h20.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h20.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h20.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h20.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h20.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h20.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h20.2 u hu v (by simpa using hv)
  · have h21 := certRow7_21
    simp only [checkRow7_21, Bool.and_eq_true] at h21
    have hmax_a : a ≤ 10 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h21.1.1.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h21.1.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h21.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h21.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h21.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h21.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h21.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h21.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h21.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h21.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h21.2 u hu v (by simpa using hv)
  · have h22 := certRow7_22
    simp only [checkRow7_22, Bool.and_eq_true] at h22
    have hmax_a : a ≤ 11 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h22.1.1.1.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h22.1.1.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h22.1.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h22.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h22.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h22.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h22.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h22.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h22.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h22.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h22.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h22.2 u hu v (by simpa using hv)
  · have h23 := certRow7_23
    simp only [checkRow7_23, Bool.and_eq_true] at h23
    have hmax_a : a ≤ 11 := by omega
    interval_cases a
    · simpa [maxSq7] using checkSqPairList_sound h23.1.1.1.1.1.1.1.1.1.1.1 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h23.1.1.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h23.1.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h23.1.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h23.1.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h23.1.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h23.1.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h23.1.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h23.1.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h23.1.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h23.1.2 u hu v (by simpa using hv)
    · simpa [maxSq7] using checkSqPairList_sound h23.2 u hu v (by simpa using hv)

/-- Étape d'induction générique sur la dimension du cube. -/
private theorem cube_dom_step {d half maxM : ℕ}
    {prev curr : List (List (List ℕ))}
    (hprev_valid : checkFrontierValid d prev = true)
    (hstep : ∀ m a, m ≤ maxM → a ≤ m / 2 → m ≤ a + half →
      ∀ u ∈ prev.getD a [], ∀ v ∈ prev.getD (m - a) [],
        ∃ w ∈ curr.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)))
    (hih : ∀ S : Finset (SignVec d), S.card ≤ maxM →
      ∃ u ∈ prev.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))))
    (hhalf : 2 ^ d = half)
    (S : Finset (SignVec (d + 1))) (hS : S.card ≤ maxM) :
    ∃ w ∈ curr.getD S.card [], Dominates w (sortDesc (absList (subsetSumInt S))) := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have h0_le : S₀.card ≤ maxM := by omega
  have h1_le : S₁.card ≤ maxM := by omega
  have h1_eq : S₁.card = S.card - S₀.card := by omega
  have hS1_bound : S₁.card ≤ half := by
    rw [← hhalf]
    calc S₁.card ≤ Fintype.card (SignVec d) := Finset.card_le_univ S₁
      _ = 2 ^ d := by simp [SignVec]
  rcases hih S₀ h0_le with ⟨u, hu, hdom0⟩
  rcases hih S₁ h1_le with ⟨v, hv, hdom1⟩
  have hu_v := checkFrontierValid_sound hprev_valid S₀.card u hu
  have hv_v := checkFrontierValid_sound hprev_valid S₁.card v hv
  have hv' : v ∈ prev.getD (S.card - S₀.card) [] := by rwa [← h1_eq]
  rcases hstep S.card S₀.card hS (by omega) (by omega) u hu v hv' with ⟨w, hw, hw_dom⟩
  have hadd_dom : Dominates (addVec u v) (sortDesc (absList (subsetSumInt S₀ + subsetSumInt S₁))) :=
    dominates_addVec_of_sum hu_v.1 hv_v.1 hdom0 hdom1
  have hins_dom : Dominates (insertDesc (addVec u v) (S.card - 2 * S₀.card))
      (insertDesc (sortDesc (absList (subsetSumInt S₀ + subsetSumInt S₁))) (S.card - 2 * S₀.card)) :=
    dominates_insertDesc (addVec_pairwise hu_v.2 hv_v.2) (sortDesc_pairwise _) hadd_dom _
  have hsnoc : sortDesc (absList (subsetSumInt S)) =
      insertDesc (sortDesc (absList (subsetSumInt S₀ + subsetSumInt S₁))) (S.card - 2 * S₀.card) := by
    rw [← hlast]
    exact absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
  refine ⟨w, hw, ?_⟩
  rw [hsnoc]
  exact dominates_trans hw_dom hins_dom

private theorem dim0_dom (S : Finset (SignVec 0)) (_ : S.card ≤ 23) :
    ∃ u ∈ frontier0.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) := by
  have hle : S.card ≤ 1 := by
    calc S.card ≤ Fintype.card (SignVec 0) := Finset.card_le_univ S
      _ = 1 := by simp [SignVec]
  interval_cases hc : S.card
  · refine ⟨[], by decide, ?_⟩
    simp [Dominates, prefixSums, prefixSumsAux, sortDesc, absList]
  · refine ⟨[], by decide, ?_⟩
    simp [Dominates, prefixSums, prefixSumsAux, sortDesc, absList]

private theorem dim1_dom (S : Finset (SignVec 1)) (hS : S.card ≤ 2) :
    ∃ u ∈ frontier1.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) :=
  cube_dom_step frontier0_valid (fun m a hm ha hlo => stepCert1 m a hm ha hlo)
    (fun T _ => dim0_dom T (by
      have : T.card ≤ 1 := by
        calc T.card ≤ Fintype.card (SignVec 0) := Finset.card_le_univ T
          _ = 1 := by simp [SignVec]
      omega)) rfl S hS

private theorem dim2_dom (S : Finset (SignVec 2)) (hS : S.card ≤ 4) :
    ∃ u ∈ frontier2.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) :=
  cube_dom_step frontier1_valid (fun m a hm ha hlo => stepCert2 m a hm ha hlo)
    (fun T _ => dim1_dom T (by
      calc T.card ≤ Fintype.card (SignVec 1) := Finset.card_le_univ T
        _ = 2 := by simp [SignVec])) rfl S hS

private theorem dim3_dom (S : Finset (SignVec 3)) (hS : S.card ≤ 8) :
    ∃ u ∈ frontier3.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) :=
  cube_dom_step frontier2_valid (fun m a hm ha hlo => stepCert3 m a hm ha hlo)
    (fun T _ => dim2_dom T (by
      calc T.card ≤ Fintype.card (SignVec 2) := Finset.card_le_univ T
        _ = 4 := by simp [SignVec])) rfl S hS

private theorem dim4_dom (S : Finset (SignVec 4)) (hS : S.card ≤ 16) :
    ∃ u ∈ frontier4.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) :=
  cube_dom_step frontier3_valid (fun m a hm ha hlo => stepCert4 m a hm ha hlo)
    (fun T _ => dim3_dom T (by
      calc T.card ≤ Fintype.card (SignVec 3) := Finset.card_le_univ T
        _ = 8 := by simp [SignVec])) rfl S hS

private theorem dim5_dom (S : Finset (SignVec 5)) (hS : S.card ≤ 23) :
    ∃ u ∈ frontier5.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) :=
  cube_dom_step frontier4_valid (fun m a hm ha hlo => stepCert5 m a hm ha hlo)
    (fun T _ => dim4_dom T (by
      calc T.card ≤ Fintype.card (SignVec 4) := Finset.card_le_univ T
        _ = 16 := by simp [SignVec])) rfl S hS

private theorem dim6_dom (S : Finset (SignVec 6)) (hS : S.card ≤ 23) :
    ∃ u ∈ frontier6.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) :=
  cube_dom_step frontier5_valid (fun m a hm ha hlo => stepCert6 m a hm ha hlo)
    dim5_dom rfl S hS

/-- Théorème certifié en dimension 7 (vérifié dans le noyau Lean par `decide`,
    zéro `native_decide`) : pour toute partie `S ⊆ {±1}^7` de taille `m ≤ 23`,
    la norme au carré de sa somme est au plus `maxSq7[m]`. -/
theorem dim7_normSq_le_maxSq7 (S : Finset (SignVec 7)) (hS : S.card ≤ 23) :
    listNormSq (absList (subsetSumInt S)) ≤ maxSq7.getD S.card 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have h0_le : S₀.card ≤ 23 := by omega
  have h1_le : S₁.card ≤ 23 := by omega
  have h1_eq : S₁.card = S.card - S₀.card := by omega
  rcases dim6_dom S₀ h0_le with ⟨u, hu, hdom0⟩
  rcases dim6_dom S₁ h1_le with ⟨v, hv, hdom1⟩
  have hu_v := checkFrontierValid_sound frontier6_valid S₀.card u hu
  have hv_v := checkFrontierValid_sound frontier6_valid S₁.card v hv
  have hv' : v ∈ frontier6.getD (S.card - S₀.card) [] := by rwa [← h1_eq]
  have hadd_dom := dominates_addVec_of_sum hu_v.1 hv_v.1 hdom0 hdom1
  have hsq_le : listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) ≤ listNormSq (addVec u v) := by
    rw [← sortDesc_normSq]
    exact listNormSq_le_of_dominates (addVec_pairwise hu_v.2 hv_v.2) (sortDesc_pairwise _) hadd_dom
  have hsnoc_sq : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (S.card - 2 * S₀.card) ^ 2 := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, sq]
  rw [hsnoc_sq]
  have hcert := stepCert7 S.card S₀.card hS (by omega) u hu v hv'
  omega

end DominationCertificate

section Dim4To8

/-- Fonction affine de borne en dimension 7 : `L_7(m) = 2(16 - m) + 2√3 (m - 8)`. -/
noncomputable def L7 (m : ℝ) : ℝ := 2 * (16 - m) + 2 * √3 * (m - 8)

lemma sqrt3_gt : (1.7320 : ℝ) < √3 := by
  have h : (1.7320 : ℝ) ^ 2 < 3 := by norm_num
  have := Real.sqrt_lt_sqrt (by norm_num) h
  rwa [Real.sqrt_sq (by norm_num)] at this

lemma sqrt3_lt : √3 < (1.7321 : ℝ) := by
  have h : (3 : ℝ) < (1.7321 : ℝ) ^ 2 := by norm_num
  have := Real.sqrt_lt_sqrt (by norm_num) h
  rwa [Real.sqrt_sq (by norm_num)] at this

lemma L7_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ L7 m := by
  unfold L7
  have h1 : (1.7320 : ℝ) < √3 := sqrt3_gt
  have h2 : 0 ≤ (2 * √3 - 2) * m := mul_nonneg (by linarith) hm
  have h3 : 0 ≤ 32 - 16 * √3 := by linarith [sqrt3_lt]
  linarith

/-- Pour `m ≤ 23`, la borne du certificat vérifie `maxSq7[m] ≤ L_7(m)²`. -/
theorem maxSq7_le_L7_sq (m : ℕ) (hm : m ≤ 23) :
    (maxSq7.getD m 0 : ℝ) ≤ L7 (m : ℝ) ^ 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlo := sqrt3_gt
  have hhi := sqrt3_lt
  unfold L7
  interval_cases m <;> simp only [maxSq7, List.getD_eq_getElem?_getD] <;>
    norm_num <;> nlinarith [h3, hlo, hhi]

/-- Pour `m ≥ 24`, `8√m ≤ L_7(m)` par concavité de `√m`. -/
theorem sqrt64_le_L7 {m : ℝ} (hm : 24 ≤ m) : 8 * √m ≤ L7 m := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlo := sqrt3_gt
  have hLpos : 0 ≤ L7 m := L7_nonneg (by linarith)
  have hsq : 64 * m ≤ L7 m ^ 2 := by
    unfold L7
    have hd : 0 ≤ m - 24 := by linarith
    have h1 : 2 * (16 - m) + 2 * √3 * (m - 8) =
        (32 * √3 - 16) + (2 * √3 - 2) * (m - 24) := by ring
    rw [h1]
    have hc1 : 0 < 32 * √3 - 16 := by linarith
    have hc2 : 0 < 2 * √3 - 2 := by linarith
    have hval24 : 64 * 24 < (32 * √3 - 16) ^ 2 := by nlinarith [h3, hlo]
    have hslope : 64 < 2 * (32 * √3 - 16) * (2 * √3 - 2) := by nlinarith [h3, hlo]
    nlinarith [sq_nonneg ((2 * √3 - 2) * (m - 24))]
  have : (8 * √m) ^ 2 ≤ L7 m ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
  nlinarith [Real.sqrt_nonneg m]

/-- Version rigoureuse pour une partie sans paire antipodale en dimension 7 :
    `‖∑_{x∈S} x‖₂ ≤ L_7(|S|)`. -/
theorem dim7_noantipodal_norm_le_L7 (S : Finset (SignVec 7))
    (hno : ∀ x ∈ S, (fun j => !(x j)) ∉ S) :
    √(∑ j : Fin 7, (subsetSumInt S j : ℝ) ^ 2) ≤ L7 (S.card : ℝ) := by
  have hcard64 : S.card ≤ 64 := by
    let H := Finset.univ.image (fun x : SignVec 7 => if x 0 then x else fun j => !(x j))
    have hsub : S.image (fun x => if x 0 then x else fun j => !(x j)) ⊆ H :=
      Finset.image_subset_image (Finset.subset_univ S)
    have hinj : Set.InjOn (fun x : SignVec 7 => if x 0 then x else fun j => !(x j)) S := by
      intro x hx y hy hxy
      dsimp only at hxy
      cases hx0 : x 0 <;> cases hy0 : y 0 <;> simp [hx0, hy0] at hxy
      · ext j; exact Bool.not_inj (congrFun hxy j)
      · exfalso
        have : y = fun j => !(x j) := by ext j; have := congrFun hxy j; simp [this]
        exact hno x hx (this ▸ hy)
      · exfalso
        have : y = fun j => !(x j) := by ext j; have := congrFun hxy j; simp [this]
        exact hno x hx (this ▸ hy)
      · exact hxy
    have hHcard : H.card ≤ 64 := by
      have hsub2 : H ⊆ Finset.univ.filter (fun x : SignVec 7 => x 0 = true) := by
        intro y hy
        simp only [H, Finset.mem_image, Finset.mem_univ, true_and] at hy
        rcases hy with ⟨x, rfl⟩
        cases hx0 : x 0 <;> simp [hx0]
      have hcf : (Finset.univ.filter (fun x : SignVec 7 => x 0 = true)).card = 64 := by
        have hbij : (Finset.univ.filter (fun x : SignVec 7 => x 0 = true)).card =
            Fintype.card (HalfSignVec 7) := by
          rw [Fintype.card_subtype]
        rw [hbij, card_halfSignVec]; norm_num
      exact (Finset.card_le_card hsub2).trans (le_of_eq hcf)
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans hHcard
  by_cases h23 : S.card ≤ 23
  · have hcert := dim7_normSq_le_maxSq7 S h23
    have hsq : ∑ j : Fin 7, (subsetSumInt S j : ℝ) ^ 2 ≤ L7 (S.card : ℝ) ^ 2 := by
      rw [← absList_normSq]
      have hc : (listNormSq (absList (subsetSumInt S)) : ℝ) ≤ (maxSq7.getD S.card 0 : ℝ) := by
        exact_mod_cast hcert
      exact hc.trans (maxSq7_le_L7_sq S.card h23)
    exact (Real.sqrt_le_iff).mpr ⟨L7_nonneg (Nat.cast_nonneg _), hsq⟩
  · -- Injecter `S` dans `HalfSignVec 7` avec orientation `σ`.
    let f : SignVec 7 → HalfSignVec 7 := fun x =>
      if h : x 0 = true then ⟨x, h⟩ else ⟨fun j => !(x j), by cases hx : x 0 <;> simp_all⟩
    let σ : HalfSignVec 7 → Bool := fun y => decide (y.1 ∈ S)
    let T : Finset (HalfSignVec 7) := S.image f
    have hinj : Set.InjOn f S := by
      intro x hx y hy hxy
      have hval := congrArg Subtype.val hxy
      dsimp only [f] at hval
      split_ifs at hval with hx0 hy0
      · exact hval
      · exfalso
        have : y = fun j => !(x j) := by
          ext j; have := congrFun hval j; cases h1 : x j <;> cases h2 : y j <;> simp_all
        exact hno x hx (this ▸ hy)
      · exfalso
        have : y = fun j => !(x j) := by
          ext j; have := congrFun hval j; cases h1 : x j <;> cases h2 : y j <;> simp_all
        exact hno x hx (this ▸ hy)
      · ext j; exact Bool.not_inj (congrFun hval j)
    have hTcard : T.card = S.card := Finset.card_image_of_injOn hinj
    have hsum_eq : ∀ j : Fin 7, (subsetSumInt S j : ℝ) = classSum T σ j := by
      intro j
      unfold classSum subsetSumInt
      rw [Finset.sum_image hinj]
      push_cast
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [signVal_eq_cast]
      dsimp only [f, σ]
      split_ifs with hx0
      · simp [hx, signInt, signVal]
      · have hnot : (fun k => !(x k)) ∉ S := hno x hx
        cases hxj : x j <;> simp [hnot, signVal, signInt, hxj]
    have hnorm := class_vecNorm_le T σ
    rw [hTcard] at hnorm
    have heq_norm : √(∑ j : Fin 7, (subsetSumInt S j : ℝ) ^ 2) = vecNorm (classSum T σ) := by
      simp [vecNorm, rowNormSq, hsum_eq]
    rw [heq_norm]
    calc vecNorm (classSum T σ)
        ≤ √(((2 ^ (7 - 1) : ℕ) : ℝ) * (S.card : ℝ)) := hnorm
      _ = 8 * √(S.card : ℝ) := by
          rw [show ((2 ^ (7 - 1) : ℕ) : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
      _ ≤ L7 (S.card : ℝ) := sqrt64_le_L7 (by exact_mod_cast (by omega : 24 ≤ S.card))

/-- Borne supérieure exacte pour `4 ≤ n ≤ 7` par prolongement au cube de dimension 7. -/
theorem upper_bound_4_to_7 {n : ℕ} [NeZero n] (hn4 : 4 ≤ n) (hn7 : n ≤ 7) (A : UnitRowMat n) :
    expectedNormInf A.1 ≤ ((8 - (n : ℝ)) * √3 + 2 * ((n : ℝ) - 4)) / 4 := by
  rcases partition_upper_bound A with ⟨S, σ, hdisj, hcov, hub⟩
  have hcard : ∑ i : Fin n, (S i).card = 2 ^ (n - 1) := by
    have hunion : Finset.univ.biUnion S = Finset.univ := by ext x; simp [hcov x]
    have h1 := Finset.card_biUnion (s := Finset.univ) (t := S) (fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne)
    rw [hunion, Finset.card_univ, card_halfSignVec] at h1
    exact h1.symm
  -- Pour toute classe `T ⊆ HalfSignVec n`, prolonger au cube de dimension 7 par `r = 2^(7 - n)` copies.
  have hclass_bound : ∀ (T : Finset (HalfSignVec n)),
      vecNorm (classSum T σ) ≤ L7 ((2 ^ (7 - n) : ℕ) * (T.card : ℝ)) / ((2 ^ (7 - n) : ℕ) : ℝ) := by
    intro T
    let k := 7 - n
    let r := 2 ^ k
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    -- Bijection `T × SignVec k → SignVec 7` combinant l'orientation `σ x` sur les `n` premières coords
    -- et un signe libre `y : SignVec k` sur les `k` dernières coords.
    let extFun : HalfSignVec n × SignVec k → SignVec 7 := fun ⟨x, y⟩ j =>
      if h : j.val < n then
        if σ x then x.1 ⟨j.val, h⟩ else !(x.1 ⟨j.val, h⟩)
      else
        y ⟨j.val - n, by omega⟩
    let S7 : Finset (SignVec 7) := (T ×ˢ (Finset.univ : Finset (SignVec k))).image extFun
    have hinj : Set.InjOn extFun (T ×ˢ (Finset.univ : Finset (SignVec k)) : Set _) := by
      rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      have h0 : x₁.1 0 = true := x₁.2
      have h0' : x₂.1 0 = true := x₂.2
      have he0 := congrFun heq ⟨0, by omega⟩
      have hσ_eq : σ x₁ = σ x₂ := by
        simp only [extFun, show (0 : ℕ) < n by omega, ↓reduceDIte] at he0
        cases h1 : σ x₁ <;> cases h2 : σ x₂ <;> simp_all
      have hx_eq : x₁ = x₂ := by
        apply Subtype.ext; ext j
        have hej := congrFun heq ⟨j.val, by omega⟩
        simp only [extFun, j.isLt, ↓reduceDIte, hσ_eq] at hej
        cases hσ : σ x₂ <;> simp [hσ] at hej <;> exact hej
      have hy_eq : y₁ = y₂ := by
        ext j
        have hej := congrFun heq ⟨n + j.val, by omega⟩
        simp only [extFun, show ¬(n + j.val < n) by omega, ↓reduceDIte,
          show n + j.val - n = j.val by omega] at hej
        exact hej
      exact Prod.ext hx_eq hy_eq
    have hno : ∀ z ∈ S7, (fun j => !(z j)) ∉ S7 := by
      intro z hz hnz
      simp only [S7, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hz hnz
      rcases hz with ⟨⟨x₁, y₁⟩, hx₁, rfl⟩
      rcases hnz with ⟨⟨x₂, y₂⟩, hx₂, heq⟩
      have he0 := congrFun heq ⟨0, by omega⟩
      simp only [extFun, show (0 : ℕ) < n by omega, ↓reduceDIte] at he0
      have h0x : x₁.1 ⟨0, by omega⟩ = true := x₁.2
      have h0y : x₂.1 ⟨0, by omega⟩ = true := x₂.2
      rw [h0x, h0y] at he0
      have hσ_ne : σ x₁ ≠ σ x₂ := by
        cases h1 : σ x₁ <;> cases h2 : σ x₂ <;> simp only [h1, h2, ↓reduceIte] at he0
        · simp at he0
        · decide
        · decide
        · simp at he0
      -- Wait: if σ x₁ ≠ σ x₂, then `extFun (x₂, y₂) = - extFun (x₁, y₁)` IS possible if x₁ = x₂!
      -- OH! Different elements of T can have DIFFERENT σ values, so check!
      -- Actually, for x₁, x₂ ∈ HalfSignVec n, `extFun` uses `σ x₁` and `σ x₂`!
      -- If σ x₁ = true and σ x₂ = false and x₁ = x₂, impossible since x₁ is a single element!
      -- If x₁ ≠ x₂, they differ on some j < n, so `!(extFun (x₁,y₁) j) = extFun (x₂,y₂) j`
      -- implies `x₁ j = x₂ j` since σ x₁ ≠ σ x₂! Hence x₁ = x₂, contradiction with σ x₁ ≠ σ x₂!
      have hx_eq : x₁ = x₂ := by
        apply Subtype.ext; ext j
        have hej := congrFun heq ⟨j.val, by omega⟩
        simp only [extFun, j.isLt, ↓reduceDIte] at hej
        cases h1 : σ x₁ <;> cases h2 : σ x₂ <;> simp_all
      exact hσ_ne (hx_eq ▸ rfl)
    have hinj' : Set.InjOn extFun ((T ×ˢ (Finset.univ : Finset (SignVec k)) : Finset _) : Set _) := by
      simpa [Finset.coe_product] using hinj
    have hS7_card : S7.card = r * T.card := by
      rw [Finset.card_image_of_injOn hinj', Finset.card_product, Finset.card_univ]
      simp [SignVec, r, mul_comm]
    have hcoord_lt : ∀ (j : Fin n),
        (subsetSumInt S7 ⟨j.val, by omega⟩ : ℝ) = (r : ℝ) * classSum T σ j := by
      intro j
      unfold subsetSumInt classSum
      rw [Finset.sum_image hinj', Finset.sum_product]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hconst : ∀ y : SignVec k, (signInt (extFun (x, y) ⟨j.val, by omega⟩) : ℝ) =
          signVal (σ x) * signVal (x.1 j) := by
        intro y
        simp only [extFun, j.isLt, ↓reduceDIte, ← signVal_eq_cast]
        cases σ x <;> cases hx' : x.1 j <;> simp [signVal, hx']
      simp_rw [hconst, Finset.sum_const, Finset.card_univ]
      simp [SignVec, r, nsmul_eq_mul]
    have hcoord_ge : ∀ (j : Fin 7), ¬(j.val < n) → (subsetSumInt S7 j : ℝ) = 0 := by
      intro j hj
      unfold subsetSumInt
      rw [Finset.sum_image hinj', Finset.sum_product]
      push_cast
      refine Finset.sum_eq_zero fun x _ => ?_
      let idx : Fin k := ⟨j.val - n, by omega⟩
      have hconst : ∀ y : SignVec k, (signInt (extFun (x, y) j) : ℝ) = signVal (y idx) := by
        intro y; simp [extFun, hj, idx, ← signVal_eq_cast]
      simp_rw [hconst]
      let flip : SignVec k ≃ SignVec k :=
        { toFun := fun y => Function.update y idx (!(y idx))
          invFun := fun y => Function.update y idx (!(y idx))
          left_inv := fun y => by ext t; by_cases h : t = idx <;> simp [h]
          right_inv := fun y => by ext t; by_cases h : t = idx <;> simp [h] }
      have hneg : ∑ y : SignVec k, signVal (y idx) = -∑ y : SignVec k, signVal (y idx) := by
        conv_lhs => rw [← Equiv.sum_comp flip]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => by simp [flip, signVal_neg]
      linarith
    have hsq_eq : ∑ j : Fin 7, (subsetSumInt S7 j : ℝ) ^ 2 =
        (r : ℝ) ^ 2 * rowNormSq (classSum T σ) := by
      have hsplit : ∑ j : Fin 7, (subsetSumInt S7 j : ℝ) ^ 2 =
          ∑ j : Fin n, (subsetSumInt S7 ⟨j.val, by omega⟩ : ℝ) ^ 2 := by
        symm
        refine Finset.sum_bij_ne_zero (fun j _ _ => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _ _; exact Finset.mem_univ _
        · intro a _ _ b _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _ hj
          by_cases hlt : j.val < n
          · exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, hj, rfl⟩
          · exact absurd (by rw [hcoord_ge j hlt]; norm_num) hj
        · intro _ _ _; rfl
      rw [hsplit]
      simp_rw [hcoord_lt, mul_pow, ← Finset.mul_sum, rowNormSq]
    have hdim7 := dim7_noantipodal_norm_le_L7 S7 hno
    rw [hsq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr_pos.le, hS7_card] at hdim7
    rw [le_div_iff₀ hr_pos, mul_comm]
    change (r : ℝ) * √(rowNormSq (classSum T σ)) ≤ L7 ((r : ℝ) * (T.card : ℝ))
    simpa [Nat.cast_mul, r, k] using hdim7
  -- Sommer sur les n classes : r * H = 64!
  let r : ℕ := 2 ^ (7 - n)
  have hrH : r * 2 ^ (n - 1) = 64 := by
    have : (7 - n) + (n - 1) = 6 := by omega
    calc 2 ^ (7 - n) * 2 ^ (n - 1) = 2 ^ ((7 - n) + (n - 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ 6 := by rw [this]
      _ = 64 := by norm_num
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hH_pos : (0 : ℝ) < ((2 ^ (n - 1) : ℕ) : ℝ) := by positivity
  have hsum_bound : ∑ i : Fin n, vecNorm (classSum (S i) σ) ≤
      ((2 ^ (n - 1) : ℕ) : ℝ) * (((8 - (n : ℝ)) * √3 + 2 * ((n : ℝ) - 4)) / 4) := by
    calc ∑ i : Fin n, vecNorm (classSum (S i) σ)
        ≤ ∑ i : Fin n, L7 ((r : ℝ) * ((S i).card : ℝ)) / (r : ℝ) :=
          Finset.sum_le_sum fun i _ => hclass_bound (S i)
      _ = (∑ i : Fin n, (32 - 16 * √3 + (2 * √3 - 2) * ((r : ℝ) * ((S i).card : ℝ)))) / (r : ℝ) := by
          rw [← Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun i _ => by unfold L7; ring
      _ = ((n : ℝ) * (32 - 16 * √3) + (2 * √3 - 2) * ((r : ℝ) * ((2 ^ (n - 1) : ℕ) : ℝ))) / (r : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum, hcard]
      _ = ((2 ^ (n - 1) : ℕ) : ℝ) * (((8 - (n : ℝ)) * √3 + 2 * ((n : ℝ) - 4)) / 4) := by
          have hrH_r : (r : ℝ) * ((2 ^ (n - 1) : ℕ) : ℝ) = 64 := by exact_mod_cast hrH
          field_simp [hr_pos.ne']
          rw [mul_assoc, hrH_r]
          ring
  nlinarith

/-- Construction optimale pour `4 ≤ n ≤ 8` atteignant `((8 - n)√3 + 2(n - 4)) / 4`. -/
theorem witness_4_to_8 {n : ℕ} [NeZero n] (hn4 : 4 ≤ n) (hn8 : n ≤ 8) :
    ∃ A : UnitRowMat n,
      ((8 - (n : ℝ)) * √3 + 2 * ((n : ℝ) - 4)) / 4 ≤ expectedNormInf A.1 := by
  -- Coder `(x_1, x_2) ∈ {±1}^2` en `c ∈ {0, 1, 2, 3}`, scinder `c < n - 4` selon `x_3`.
  let baseClass : HalfSignVec n → ℕ := fun x =>
    (if x.1 ⟨1, by omega⟩ then 0 else 2) + (if x.1 ⟨2, by omega⟩ then 0 else 1)
  let assign : HalfSignVec n → Fin n := fun x =>
    let c := baseClass x
    if hc : c < n - 4 then
      if x.1 ⟨3, by omega⟩ then ⟨c, by omega⟩ else ⟨4 + c, by
        have hbc4 : baseClass x < 4 := by
          dsimp [baseClass]; split_ifs <;> omega
        omega⟩
    else ⟨c, by
      have hbc4 : baseClass x < 4 := by
        dsimp [baseClass]; split_ifs <;> omega
      omega⟩
  let S : Fin n → Finset (HalfSignVec n) := fun i => Finset.univ.filter (fun x => assign x = i)
  have hdisj : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂) := by
    intro i₁ i₂ hne; rw [Finset.disjoint_left]; intro x h1 h2
    simp [S] at h1 h2; exact hne (h1.symm.trans h2)
  rcases partition_lower_bound S (fun _ => true) hdisj with ⟨A, hA⟩
  -- Calculer `classSum (S i) (fun _ => true)` : chaque coordonnée libre s'annule !
  have hj_ge3 : ∀ (i j : Fin n),
      (if i.val < 4 then 3 ≤ j.val ∧ (i.val < n - 4 → 4 ≤ j.val) else 4 ≤ j.val) → 3 ≤ j.val := by
    intro i j hj; by_cases hi : i.val < 4 <;> simp [hi] at hj <;> omega
  have hfree_zero : ∀ (i : Fin n) (j : Fin n),
      (if i.val < 4 then 3 ≤ j.val ∧ (i.val < n - 4 → 4 ≤ j.val) else 4 ≤ j.val) →
      classSum (S i) (fun _ => true) j = 0 := by
    intro i j hj
    have hj3v : 3 ≤ j.val := hj_ge3 i j hj
    let flip : HalfSignVec n ≃ HalfSignVec n :=
      { toFun := fun x => ⟨Function.update x.1 j (!(x.1 j)), by
          have hne : (0 : Fin n) ≠ j := fun h => by
            have := congrArg Fin.val h; change 0 = j.val at this; omega
          simp [Function.update_of_ne hne, x.2]⟩
        invFun := fun x => ⟨Function.update x.1 j (!(x.1 j)), by
          have hne : (0 : Fin n) ≠ j := fun h => by
            have := congrArg Fin.val h; change 0 = j.val at this; omega
          simp [Function.update_of_ne hne, x.2]⟩
        left_inv := fun x => by apply Subtype.ext; ext t; by_cases h : t = j <;> simp [h]
        right_inv := fun x => by apply Subtype.ext; ext t; by_cases h : t = j <;> simp [h] }
    have hmem : ∀ x : HalfSignVec n, flip x ∈ S i ↔ x ∈ S i := by
      intro x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hj1 : (⟨1, by omega⟩ : Fin n) ≠ j := fun h => by
        have := congrArg Fin.val h; change 1 = j.val at this; omega
      have hj2 : (⟨2, by omega⟩ : Fin n) ≠ j := fun h => by
        have := congrArg Fin.val h; change 2 = j.val at this; omega
      have hbc : baseClass (flip x) = baseClass x := by
        simp [baseClass, flip, Function.update_of_ne hj1, Function.update_of_ne hj2]
      by_cases hlt : baseClass x < n - 4
      · by_cases hi_int : n - 4 ≤ i.val ∧ i.val < 4
        · simp only [assign, hbc, hlt, ↓reduceDIte]
          constructor <;> intro ha
          · exfalso; split_ifs at ha <;> (have := congrArg Fin.val ha; dsimp at this; omega)
          · exfalso; split_ifs at ha <;> (have := congrArg Fin.val ha; dsimp at this; omega)
        · have hj4v : 4 ≤ j.val := by
            by_cases hi : i.val < 4
            · simp [hi] at hj hi_int; exact hj.2 (by omega)
            · simp [hi] at hj; exact hj
          have hj3 : (⟨3, by omega⟩ : Fin n) ≠ j := fun h => by
            have := congrArg Fin.val h; change 3 = j.val at this; omega
          have hval_eq : (assign (flip x)).val = (assign x).val := by
            have hfx3 : (flip x).1 ⟨3, by omega⟩ = x.1 ⟨3, by omega⟩ := by
              simp [flip, Function.update_of_ne hj3]
            dsimp only [assign]
            simp only [hbc, hfx3]
          exact ⟨fun h => Fin.ext (hval_eq.symm.trans (congrArg Fin.val h)),
            fun h => Fin.ext (hval_eq.trans (congrArg Fin.val h))⟩
      · simp [assign, hbc, hlt]
    have hneg : classSum (S i) (fun _ => true) j = -classSum (S i) (fun _ => true) j := by
      unfold classSum
      conv_lhs =>
        rw [← Finset.sum_bij (s := S i) (t := S i) (fun x _ => flip x)
          (fun x hx => (hmem x).mpr hx)
          (fun a _ b _ h => flip.injective h)
          (fun y hy => ⟨flip y, (hmem y).mpr hy, flip.right_inv y⟩)
          (fun _ _ => rfl)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by simp [flip, signVal_neg]
    linarith
  have hbc_lt4 : ∀ x : HalfSignVec n, baseClass x < 4 := by
    intro x; dsimp [baseClass]; split_ifs <;> omega
  have hbc_coords : ∀ (x : HalfSignVec n) (c : ℕ), c < 4 → baseClass x = c →
      x.1 ⟨1, by omega⟩ = decide (c < 2) ∧ x.1 ⟨2, by omega⟩ = decide (c % 2 = 0) := by
    intro x c hc hbc
    cases h1 : x.1 ⟨1, by omega⟩ <;> cases h2 : x.1 ⟨2, by omega⟩ <;>
      simp [baseClass, h1, h2] at hbc <;> subst hbc <;> decide
  have hbc_mk : ∀ (c : ℕ), c < 4 →
      (if decide (c < 2) then 0 else 2) + (if decide (c % 2 = 0) then 0 else 1) = c := by
    intro c hc; interval_cases c <;> decide
  have hassign_val : ∀ x : HalfSignVec n,
      (assign x).val =
        if baseClass x < n - 4 then
          if x.1 ⟨3, by omega⟩ then baseClass x else 4 + baseClass x
        else baseClass x := by
    intro x; dsimp only [assign]; split_ifs <;> rfl
  -- Calculer le cardinal exact de chaque classe : intacte = H/4, scindée = H/8.
  have hcard_intact : ∀ i : Fin n, n - 4 ≤ i.val → i.val < 4 →
      (S i).card * 4 = 2 ^ (n - 1) := by
    intro i hlo hhi
    have hbij : (S i).card = 2 ^ (n - 3) := by
      let e : S i ≃ SignVec (n - 3) :=
        { toFun := fun ⟨x, _⟩ j => x.1 ⟨3 + j.val, by omega⟩
          invFun := fun y =>
            ⟨⟨fun k =>
                if k.val = 0 then true
                else if k.val = 1 then decide (i.val < 2)
                else if k.val = 2 then decide (i.val % 2 = 0)
                else y ⟨k.val - 3, by omega⟩, by simp⟩, by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              apply Fin.ext
              rw [hassign_val]
              have hbc : baseClass ⟨fun k =>
                  if k.val = 0 then true
                  else if k.val = 1 then decide (i.val < 2)
                  else if k.val = 2 then decide (i.val % 2 = 0)
                  else y ⟨k.val - 3, by omega⟩, by simp⟩ = i.val := by
                dsimp only [baseClass]; exact hbc_mk i.val hhi
              rw [hbc, if_neg (by omega)]⟩
          left_inv := by
            rintro ⟨x, hxi⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxi
            have hbc_eq : baseClass x = i.val := by
              have hval := congrArg Fin.val hxi
              rw [hassign_val] at hval
              split_ifs at hval <;> omega
            have hc := hbc_coords x i.val hhi hbc_eq
            apply Subtype.ext; apply Subtype.ext; ext k
            by_cases h0 : k.val = 0
            · rw [show k = 0 from Fin.ext h0]; exact x.2.symm
            · by_cases h1 : k.val = 1
              · rw [show k = ⟨1, by omega⟩ from Fin.ext h1]; simp [hc.1]
              · by_cases h2 : k.val = 2
                · rw [show k = ⟨2, by omega⟩ from Fin.ext h2]; simp [hc.2]
                · have hlt_sub : 3 + (k.val - 3) = k.val := by omega
                  change (if k.val = 0 then true
                    else if k.val = 1 then decide (i.val < 2)
                    else if k.val = 2 then decide (i.val % 2 = 0)
                    else x.1 ⟨3 + (k.val - 3), by omega⟩) = x.1 k
                  simp only [h0, h1, h2, ↓reduceIte]
                  exact congrArg x.1 (Fin.ext hlt_sub)
          right_inv := by
            intro y; ext j; simp [show 3 + j.val ≠ 1 by omega, show 3 + j.val ≠ 2 by omega] }
      have := Fintype.card_congr e
      simp [SignVec] at this
      exact this
    rw [hbij]
    calc 2 ^ (n - 3) * 4 = 2 ^ (n - 3) * 2 ^ 2 := by norm_num
      _ = 2 ^ ((n - 3) + 2) := (pow_add 2 _ _).symm
      _ = 2 ^ (n - 1) := by congr 1; omega
  have hcard_split : ∀ i : Fin n, i.val < n - 4 ∨ 4 ≤ i.val →
      (S i).card * 8 = 2 ^ (n - 1) := by
    intro i hsp
    have hbij : (S i).card = 2 ^ (n - 4) := by
      let c := if i.val < 4 then i.val else i.val - 4
      let b3 := decide (i.val < 4)
      have hi_lt : i.val < n := i.isLt
      have hc4 : c < 4 := by dsimp [c]; rcases hsp with h | h <;> split_ifs <;> omega
      have hclt : c < n - 4 := by dsimp [c]; rcases hsp with h | h <;> split_ifs <;> omega
      let e : S i ≃ SignVec (n - 4) :=
        { toFun := fun ⟨x, _⟩ j => x.1 ⟨4 + j.val, by omega⟩
          invFun := fun y =>
            ⟨⟨fun k =>
                if k.val = 0 then true
                else if k.val = 1 then decide (c < 2)
                else if k.val = 2 then decide (c % 2 = 0)
                else if k.val = 3 then b3
                else y ⟨k.val - 4, by omega⟩, by simp⟩, by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              apply Fin.ext
              rw [hassign_val]
              have hbc : baseClass ⟨fun k =>
                  if k.val = 0 then true
                  else if k.val = 1 then decide (c < 2)
                  else if k.val = 2 then decide (c % 2 = 0)
                  else if k.val = 3 then b3
                  else y ⟨k.val - 4, by omega⟩, by simp⟩ = c := by
                dsimp only [baseClass]; exact hbc_mk c hc4
              simp only [hbc, hclt, ↓reduceIte]
              change (if b3 then c else 4 + c) = i.val
              dsimp only [b3, c]
              by_cases hi4 : i.val < 4 <;> simp [hi4] <;> omega⟩
          left_inv := by
            rintro ⟨x, hxi⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxi
            have hvals : baseClass x = c ∧ x.1 ⟨3, by omega⟩ = b3 := by
              have hval := congrArg Fin.val hxi
              have h4 : baseClass x < 4 := hbc_lt4 x
              rw [hassign_val] at hval
              by_cases hlt : baseClass x < n - 4
              · rw [if_pos hlt] at hval
                cases hx3 : x.1 ⟨3, by omega⟩ <;> simp only [hx3, ↓reduceIte, Bool.false_eq_true] at hval
                · refine ⟨?_, ?_⟩
                  · have : ¬(i.val < 4) := by omega
                    dsimp [c]; rw [if_neg this]; omega
                  · have : ¬(i.val < 4) := by omega
                    dsimp [b3]; exact (decide_eq_false_iff_not.mpr this).symm
                · refine ⟨?_, ?_⟩
                  · have : i.val < 4 := by omega
                    dsimp [c]; rw [if_pos this]; omega
                  · have : i.val < 4 := by omega
                    dsimp [b3]; exact (decide_eq_true_iff.mpr this).symm
              · rw [if_neg hlt] at hval; exfalso; rcases hsp with h | h <;> omega
            have hc := hbc_coords x c hc4 hvals.1
            apply Subtype.ext; apply Subtype.ext; ext k
            by_cases h0 : k.val = 0
            · rw [show k = 0 from Fin.ext h0]; exact x.2.symm
            · by_cases h1 : k.val = 1
              · rw [show k = ⟨1, by omega⟩ from Fin.ext h1]; simp [hc.1]
              · by_cases h2 : k.val = 2
                · rw [show k = ⟨2, by omega⟩ from Fin.ext h2]; simp [hc.2]
                · by_cases h3 : k.val = 3
                  · rw [show k = ⟨3, by omega⟩ from Fin.ext h3]; simp [hvals.2]
                  · have hlt_sub : 4 + (k.val - 4) = k.val := by omega
                    change (if k.val = 0 then true
                      else if k.val = 1 then decide (c < 2)
                      else if k.val = 2 then decide (c % 2 = 0)
                      else if k.val = 3 then b3
                      else x.1 ⟨4 + (k.val - 4), by omega⟩) = x.1 k
                    simp only [h0, h1, h2, h3, ↓reduceIte]
                    exact congrArg x.1 (Fin.ext hlt_sub)
          right_inv := by
            intro y; ext j; simp [show 4 + j.val ≠ 1 by omega, show 4 + j.val ≠ 2 by omega,
              show 4 + j.val ≠ 3 by omega] }
      have := Fintype.card_congr e
      simp [SignVec] at this
      exact this
    rw [hbij]
    calc 2 ^ (n - 4) * 8 = 2 ^ (n - 4) * 2 ^ 3 := by norm_num
      _ = 2 ^ ((n - 4) + 3) := (pow_add 2 _ _).symm
      _ = 2 ^ (n - 1) := by congr 1; omega
  -- Norme de chaque classe : intacte = √3 * (H / 4), scindée = 2 * (H / 8) = H / 4.
  have hnorm_class : ∀ i : Fin n,
      vecNorm (classSum (S i) (fun _ => true)) =
        if n - 4 ≤ i.val ∧ i.val < 4 then √3 * ((2 ^ (n - 1) : ℕ) : ℝ) / 4
        else ((2 ^ (n - 1) : ℕ) : ℝ) / 4 := by
    intro i
    have hfixed : ∀ j : Fin n, (j.val < 3 ∨ (j.val = 3 ∧ (i.val < n - 4 ∨ 4 ≤ i.val))) →
        (classSum (S i) (fun _ => true) j) ^ 2 = ((S i).card : ℝ) ^ 2 := by
      intro j hj
      have hconst : ∀ x ∈ S i, ∀ y ∈ S i, x.1 j = y.1 j := by
        intro x hx y hy
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, assign] at hx hy
        rcases hj with hj3 | ⟨hj3, hsp⟩
        · have hbcx : baseClass x = baseClass y := by
            have hvx := congrArg Fin.val hx
            have hvy := congrArg Fin.val hy
            have h4x := hbc_lt4 x; have h4y := hbc_lt4 y
            rw [hassign_val] at hvx hvy
            split_ifs at hvx hvy <;> omega
          have hcx := hbc_coords x (baseClass x) (hbc_lt4 x) rfl
          have hcy := hbc_coords y (baseClass x) (hbc_lt4 x) hbcx.symm
          interval_cases hjv : j.val
          · rw [show j = 0 from Fin.ext hjv]; exact x.2.trans y.2.symm
          · rw [show j = ⟨1, by omega⟩ from Fin.ext hjv]; exact hcx.1.trans hcy.1.symm
          · rw [show j = ⟨2, by omega⟩ from Fin.ext hjv]; exact hcx.2.trans hcy.2.symm
        · rw [show j = ⟨3, by omega⟩ from Fin.ext hj3]
          have hvx := congrArg Fin.val hx
          have hvy := congrArg Fin.val hy
          have h4x := hbc_lt4 x; have h4y := hbc_lt4 y
          rw [hassign_val] at hvx hvy
          by_cases hbx : baseClass x < n - 4
          · by_cases hby : baseClass y < n - 4
            · rw [if_pos hbx] at hvx; rw [if_pos hby] at hvy
              cases hx3 : x.1 ⟨3, by omega⟩ <;> cases hy3 : y.1 ⟨3, by omega⟩ <;>
                simp only [hx3, hy3, ↓reduceIte, Bool.false_eq_true] at hvx hvy <;>
                (try rfl) <;> omega
            · rw [if_neg hby] at hvy; exfalso; rcases hsp with h | h <;> omega
          · rw [if_neg hbx] at hvx; exfalso; rcases hsp with h | h <;> omega
      by_cases hne : (S i).Nonempty
      · rcases hne with ⟨x0, hx0⟩
        have heq : classSum (S i) (fun _ => true) j = ((S i).card : ℝ) * signVal (x0.1 j) := by
          unfold classSum
          calc ∑ x ∈ S i, signVal true * signVal (x.1 j)
              = ∑ _x ∈ S i, signVal (x0.1 j) :=
                Finset.sum_congr rfl fun x hx => by simp [signVal, hconst x hx x0 hx0]
            _ = ((S i).card : ℝ) * signVal (x0.1 j) := by simp
        rw [heq, mul_pow, signVal_sq, mul_one]
      · simp [Finset.not_nonempty_iff_eq_empty.mp hne, classSum]
    by_cases hint : n - 4 ≤ i.val ∧ i.val < 4
    · rw [if_pos hint]
      have hsq : rowNormSq (classSum (S i) (fun _ => true)) = 3 * ((S i).card : ℝ) ^ 2 := by
        unfold rowNormSq
        have hsum3 : ∑ j : Fin n, classSum (S i) (fun _ => true) j ^ 2 =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < 3),
              classSum (S i) (fun _ => true) j ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
          have hj3 : 3 ≤ j.val := by simp at hj; omega
          have hz := hfree_zero i j (by simp [hint.2, hj3]; omega)
          simp [hz]
        rw [hsum3]
        have heq : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < 3),
            classSum (S i) (fun _ => true) j ^ 2 =
            ∑ _j ∈ Finset.univ.filter (fun j : Fin n => j.val < 3), ((S i).card : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun j hj => hfixed j (Or.inl (Finset.mem_filter.mp hj).2)
        have hcard3 : (Finset.univ.filter (fun j : Fin n => j.val < 3)).card = 3 := by
          have := Finset.card_bij (s := Finset.univ.filter (fun j : Fin n => j.val < 3))
            (t := Finset.range 3) (fun j _ => j.val)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun a _ b _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩,
              by simp [Finset.mem_range.mp hk], rfl⟩)
          simpa using this
        rw [heq, Finset.sum_const, hcard3, nsmul_eq_mul]; norm_num
      have hsc : ((S i).card : ℝ) = ((2 ^ (n - 1) : ℕ) : ℝ) / 4 := by
        have := hcard_intact i hint.1 hint.2
        have : ((S i).card : ℝ) * 4 = ((2 ^ (n - 1) : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      rw [vecNorm, hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg _), hsc]; ring
    · simp only [hint, ↓reduceIte]
      have hsp : i.val < n - 4 ∨ 4 ≤ i.val := by omega
      have hsq : rowNormSq (classSum (S i) (fun _ => true)) = 4 * ((S i).card : ℝ) ^ 2 := by
        unfold rowNormSq
        have hsum4 : ∑ j : Fin n, classSum (S i) (fun _ => true) j ^ 2 =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < 4),
              classSum (S i) (fun _ => true) j ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
          have hj4 : 4 ≤ j.val := by simp at hj; omega
          have hz := hfree_zero i j (by split_ifs <;> omega)
          simp [hz]
        rw [hsum4]
        have heq : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < 4),
            classSum (S i) (fun _ => true) j ^ 2 =
            ∑ _j ∈ Finset.univ.filter (fun j : Fin n => j.val < 4), ((S i).card : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun j hj => by
            have hjv := (Finset.mem_filter.mp hj).2
            by_cases h3 : j.val < 3
            · exact hfixed j (Or.inl h3)
            · exact hfixed j (Or.inr ⟨by omega, hsp⟩)
        have hcard4 : (Finset.univ.filter (fun j : Fin n => j.val < 4)).card = 4 := by
          have := Finset.card_bij (s := Finset.univ.filter (fun j : Fin n => j.val < 4))
            (t := Finset.range 4) (fun j _ => j.val)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun a _ b _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩,
              by simp [Finset.mem_range.mp hk], rfl⟩)
          simpa using this
        rw [heq, Finset.sum_const, hcard4, nsmul_eq_mul]; norm_num
      have hsc : ((S i).card : ℝ) = ((2 ^ (n - 1) : ℕ) : ℝ) / 8 := by
        have := hcard_split i hsp
        have : ((S i).card : ℝ) * 8 = ((2 ^ (n - 1) : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      rw [vecNorm, hsq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num), Real.sqrt_sq (Nat.cast_nonneg _), hsc]; ring
  -- Sommer les n classes : (8 - n) classes intactes, (2n - 8) classes scindées !
  have hsum_eq : ∑ i : Fin n, vecNorm (classSum (S i) (fun _ => true)) =
      ((2 ^ (n - 1) : ℕ) : ℝ) * (((8 - (n : ℝ)) * √3 + 2 * ((n : ℝ) - 4)) / 4) := by
    simp_rw [hnorm_class]
    let P : Fin n → Prop := fun i => n - 4 ≤ i.val ∧ i.val < 4
    let I := Finset.univ.filter P
    let Ic := Finset.univ.filter (fun i : Fin n => ¬P i)
    have hcardI : I.card = 8 - n := by
      have := Finset.card_bij (s := I) (t := Finset.Ico (n - 4) 4) (fun i _ => i.val)
        (fun i hi => Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
        (fun a _ b _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by rw [Finset.mem_Ico] at hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩)
      rw [this, Nat.card_Ico]; omega
    have hcardIc : Ic.card = 2 * n - 8 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := P)
      rw [Finset.card_univ, Fintype.card_fin] at h
      change I.card + Ic.card = n at h
      omega
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    have h1 : ∑ i ∈ I, (if P i then √3 * ((2 ^ (n - 1) : ℕ) : ℝ) / 4
        else ((2 ^ (n - 1) : ℕ) : ℝ) / 4) =
        ((8 - n : ℕ) : ℝ) * (√3 * ((2 ^ (n - 1) : ℕ) : ℝ) / 4) := by
      calc _ = ∑ _i ∈ I, (√3 * ((2 ^ (n - 1) : ℕ) : ℝ) / 4) :=
            Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_filter.mp hi).2
        _ = _ := by simp [hcardI]
    have h2 : ∑ i ∈ Ic, (if P i then √3 * ((2 ^ (n - 1) : ℕ) : ℝ) / 4
        else ((2 ^ (n - 1) : ℕ) : ℝ) / 4) =
        ((2 * n - 8 : ℕ) : ℝ) * (((2 ^ (n - 1) : ℕ) : ℝ) / 4) := by
      calc _ = ∑ _i ∈ Ic, (((2 ^ (n - 1) : ℕ) : ℝ) / 4) :=
            Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_filter.mp hi).2
        _ = _ := by simp [hcardIc]
    rw [h1, h2]
    rw [Nat.cast_sub hn8, Nat.cast_sub (by omega : 8 ≤ 2 * n)]
    push_cast; ring
  have hHpos : (0 : ℝ) < ((2 ^ (n - 1) : ℕ) : ℝ) := by positivity
  refine ⟨A, ?_⟩
  rw [hsum_eq] at hA
  nlinarith

/-- Maxima exacts `M_4 = √3`, `M_5 = (3√3 + 2)/4`, `M_6 = (√3 + 2)/2`, `M_7 = (√3 + 6)/4`. -/
theorem M4_to_7_exact {n : ℕ} [NeZero n] (hn4 : 4 ≤ n) (hn7 : n ≤ 7) :
    IsGreatest { v : ℝ | ∃ A : UnitRowMat n, expectedNormInf A.1 = v }
      (((8 - (n : ℝ)) * √3 + 2 * ((n : ℝ) - 4)) / 4) := by
  constructor
  · rcases witness_4_to_8 hn4 (by omega) with ⟨A, hlb⟩
    exact ⟨A, le_antisymm (upper_bound_4_to_7 hn4 hn7 A) hlb⟩
  · rintro _ ⟨A, rfl⟩
    exact upper_bound_4_to_7 hn4 hn7 A

theorem M4_exact : IsGreatest { v : ℝ | ∃ A : UnitRowMat 4, expectedNormInf A.1 = v } (√3) := by
  have := M4_to_7_exact (n := 4) (by norm_num) (by norm_num)
  convert this using 1; norm_num

theorem M5_exact :
    IsGreatest { v : ℝ | ∃ A : UnitRowMat 5, expectedNormInf A.1 = v } ((3 * √3 + 2) / 4) := by
  have := M4_to_7_exact (n := 5) (by norm_num) (by norm_num)
  convert this using 1; norm_num

theorem M6_exact :
    IsGreatest { v : ℝ | ∃ A : UnitRowMat 6, expectedNormInf A.1 = v } ((√3 + 2) / 2) := by
  have := M4_to_7_exact (n := 6) (by norm_num) (by norm_num)
  convert this using 1; norm_num; ring

theorem M7_exact :
    IsGreatest { v : ℝ | ∃ A : UnitRowMat 7, expectedNormInf A.1 = v } ((√3 + 6) / 4) := by
  have := M4_to_7_exact (n := 7) (by norm_num) (by norm_num)
  convert this using 1; norm_num

/-- En dimension 8 : la construction témoin donne `M_8 ≥ 2`. -/
theorem M8_lower_bound :
    ∃ A : UnitRowMat 8, (2 : ℝ) ≤ expectedNormInf A.1 := by
  rcases witness_4_to_8 (n := 8) (by norm_num) (by norm_num) with ⟨A, hlb⟩
  refine ⟨A, ?_⟩
  norm_num at hlb
  exact hlb

/-- En dimension 8 : la borne générale de Cauchy–Schwarz donne `M_8 ≤ 2√2`
    (note : `exact.md` écrit par coquille que `M_n ≤ √n` suffit pour `n = 2, 8`). -/
theorem M8_sqrt_upper_bound (A : UnitRowMat 8) : expectedNormInf A.1 ≤ 2 * √2 := by
  have h := expectedNormInf_le_sqrt A
  rw [show ((8 : ℕ) : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)] at h
  exact h

/-- En dimension 8, résultat conditionnel : si toute classe orientée de taille `m` vérifie
    la borne affine `L_8(m) = 2(32 - m) + 2√3(m - 16)`, alors `M_8 = 2`. -/
theorem M8_exact_cond
    (hL8 : ∀ (S : Finset (HalfSignVec 8)) (σ : HalfSignVec 8 → Bool),
      vecNorm (classSum S σ) ≤ 2 * (32 - (S.card : ℝ)) + 2 * √3 * ((S.card : ℝ) - 16)) :
    IsGreatest { v : ℝ | ∃ A : UnitRowMat 8, expectedNormInf A.1 = v } 2 := by
  have hub : ∀ A : UnitRowMat 8, expectedNormInf A.1 ≤ 2 := by
    intro A
    rcases partition_upper_bound A with ⟨S, σ, hdisj, hcov, hubA⟩
    have hcard : ∑ i : Fin 8, (S i).card = 128 := by
      have hunion : Finset.univ.biUnion S = Finset.univ := by ext x; simp [hcov x]
      have h1 := Finset.card_biUnion (s := Finset.univ) (t := S) (fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne)
      rw [hunion, Finset.card_univ, card_halfSignVec] at h1
      norm_num at h1; exact h1.symm
    have hsum : ∑ i : Fin 8, vecNorm (classSum (S i) σ) ≤ 256 := by
      calc ∑ i : Fin 8, vecNorm (classSum (S i) σ)
          ≤ ∑ i : Fin 8, (2 * (32 - ((S i).card : ℝ)) + 2 * √3 * (((S i).card : ℝ) - 16)) :=
            Finset.sum_le_sum fun i _ => hL8 (S i) σ
        _ = 8 * (64 - 32 * √3) + (2 * √3 - 2) * ∑ i : Fin 8, ((S i).card : ℝ) := by
            simp_rw [show ∀ x : ℝ, 2 * (32 - x) + 2 * √3 * (x - 16) =
              (64 - 32 * √3) + (2 * √3 - 2) * x by intro x; ring]
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]; norm_num
        _ = 256 := by rw [← Nat.cast_sum, hcard]; norm_num; ring
    norm_num at hubA
    linarith
  constructor
  · rcases M8_lower_bound with ⟨A, hlb⟩
    exact ⟨A, le_antisymm (hub A) hlb⟩
  · rintro _ ⟨A, rfl⟩; exact hub A

end Dim4To8

section SecondOrderBounds

open MeasureTheory Filter

/-- Densité gaussienne standard `φ(x) = (2π)^{-1/2} exp(-x² / 2)`. -/
noncomputable def stdGaussPdf (x : ℝ) : ℝ :=
  (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)

/-- Queue gaussienne bilatérale `Q(t) = Pr(|Z| > t) = 2 ∫_t^∞ φ(x) dx`. -/
noncomputable def stdGaussTail (t : ℝ) : ℝ :=
  2 * ∫ x in Set.Ioi t, stdGaussPdf x

lemma stdGaussPdf_nonneg (x : ℝ) : 0 ≤ stdGaussPdf x := by
  unfold stdGaussPdf; positivity

lemma stdGaussPdf_integrable : Integrable stdGaussPdf := by
  have h : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have heq : stdGaussPdf = fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x; unfold stdGaussPdf; congr 2; ring
  rw [heq]
  exact h.const_mul _

/-- Inégalité de translation supérieure (`bounds.md`) :
    pour tout `b > 0` et `u ≥ 0`, `Q(b + u / b) ≤ e^{-u} Q(b)`. -/
theorem stdGaussTail_upper_translate {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) :
    stdGaussTail (b + u / b) ≤ Real.exp (-u) * stdGaussTail b := by
  unfold stdGaussTail
  have hshift : (∫ x in Set.Ioi (b + u / b), stdGaussPdf x) =
      ∫ y in Set.Ioi b, stdGaussPdf (y + u / b) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_right_eq_self
        (fun x => (Set.Ioi (b + u / b)).indicator stdGaussPdf x) (u / b)]
    congr 1; ext y
    by_cases hy : b < y
    · have hy' : b + u / b < y + u / b := by linarith
      simp [Set.indicator_of_mem (show y ∈ Set.Ioi b from hy),
        Set.indicator_of_mem (show y + u / b ∈ Set.Ioi (b + u / b) from hy')]
    · have hy' : ¬(b + u / b < y + u / b) := by linarith
      simp [Set.indicator_of_notMem (show y ∉ Set.Ioi b from hy),
        Set.indicator_of_notMem (show y + u / b ∉ Set.Ioi (b + u / b) from hy')]
  rw [hshift]
  have hpw : ∀ y ∈ Set.Ioi b, stdGaussPdf (y + u / b) ≤ Real.exp (-u) * stdGaussPdf y := by
    intro y hy
    have hby : b < y := hy
    unfold stdGaussPdf
    rw [← mul_assoc, mul_comm (Real.exp (-u)), mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h1 : u ≤ u * (y / b) := by
      have : 1 ≤ y / b := (one_le_div hb).mpr hby.le
      nlinarith
    have h2 : 0 ≤ (u / b) ^ 2 / 2 := by positivity
    have hkey : -((y + u / b) ^ 2) / 2 = -(y ^ 2) / 2 - u * (y / b) - (u / b) ^ 2 / 2 := by
      field_simp [hb.ne']; ring
    linarith
  have hint : ∫ y in Set.Ioi b, stdGaussPdf (y + u / b) ≤
      ∫ y in Set.Ioi b, Real.exp (-u) * stdGaussPdf y := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi hpw
    · exact (stdGaussPdf_integrable.comp_add_right (u / b)).integrableOn
    · exact (stdGaussPdf_integrable.const_mul _).integrableOn
  rw [MeasureTheory.integral_const_mul] at hint
  linarith

/-- Inégalité de translation inférieure (`bounds.md`) :
    pour tout `b > 0` et `0 ≤ u ≤ b²`, `Q(b - u / b) ≥ e^{u - u²/(2b²)} Q(b)`. -/
theorem stdGaussTail_lower_translate {b u : ℝ} (hb : 0 < b) (hu0 : 0 ≤ u) :
    Real.exp (u - u ^ 2 / (2 * b ^ 2)) * stdGaussTail b ≤ stdGaussTail (b - u / b) := by
  unfold stdGaussTail
  have hshift : (∫ x in Set.Ioi (b - u / b), stdGaussPdf x) =
      ∫ y in Set.Ioi b, stdGaussPdf (y - u / b) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_sub_right_eq_self
        (fun x => (Set.Ioi (b - u / b)).indicator stdGaussPdf x) (u / b)]
    congr 1; ext y
    by_cases hy : b < y
    · have hy' : b - u / b < y - u / b := by linarith
      simp [Set.indicator_of_mem (show y ∈ Set.Ioi b from hy),
        Set.indicator_of_mem (show y - u / b ∈ Set.Ioi (b - u / b) from hy')]
    · have hy' : ¬(b - u / b < y - u / b) := by linarith
      simp [Set.indicator_of_notMem (show y ∉ Set.Ioi b from hy),
        Set.indicator_of_notMem (show y - u / b ∉ Set.Ioi (b - u / b) from hy')]
  rw [hshift]
  have hpw : ∀ y ∈ Set.Ioi b,
      Real.exp (u - u ^ 2 / (2 * b ^ 2)) * stdGaussPdf y ≤ stdGaussPdf (y - u / b) := by
    intro y hy
    have hby : b < y := hy
    unfold stdGaussPdf
    rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h1 : u ≤ u * (y / b) := by
      have : 1 ≤ y / b := (one_le_div hb).mpr hby.le
      nlinarith
    have hkey : -((y - u / b) ^ 2) / 2 = -(y ^ 2) / 2 + u * (y / b) - u ^ 2 / (2 * b ^ 2) := by
      field_simp [hb.ne']; ring
    linarith
  have hint : ∫ y in Set.Ioi b, Real.exp (u - u ^ 2 / (2 * b ^ 2)) * stdGaussPdf y ≤
      ∫ y in Set.Ioi b, stdGaussPdf (y - u / b) := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi hpw
    · exact (stdGaussPdf_integrable.const_mul _).integrableOn
    · exact (stdGaussPdf_integrable.comp_sub_right (u / b)).integrableOn
  rw [MeasureTheory.integral_const_mul] at hint
  linarith

/-- Simplification pour la convergence dominée gauche (`bounds.md`) :
    pour `0 ≤ u ≤ b²`, `u / 2 ≤ u - u² / (2b²)`. -/
lemma lower_tail_exponent_ge_half {b u : ℝ} (hb : 0 < b) (hu0 : 0 ≤ u) (hub : u ≤ b ^ 2) :
    u / 2 ≤ u - u ^ 2 / (2 * b ^ 2) := by
  have h1 : u ^ 2 / (2 * b ^ 2) ≤ u / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- Borne élémentaire `(1 - q)^n ≤ exp(-n q)` pour `q ∈ [0, 1]`. -/
lemma one_sub_pow_le_exp {q : ℝ} (hq : q ≤ 1) (n : ℕ) :
    (1 - q) ^ n ≤ Real.exp (-(n : ℝ) * q) := by
  have h0 : 0 ≤ 1 - q := sub_nonneg.mpr hq
  calc (1 - q) ^ n ≤ (Real.exp (-q)) ^ n :=
        pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (-q)]) n
    _ = Real.exp ((n : ℝ) * (-q)) := (Real.exp_nat_mul (-q) n).symm
    _ = Real.exp (-(n : ℝ) * q) := by ring_nf

/-- Borne intégrale de la queue translatée : si `n * Q(b) = 1`, alors `∫₀^∞ n Q(b + u/b) du ≤ 1`. -/
theorem integral_scaled_tail_le_one {n : ℝ} {b : ℝ} (hn : 0 ≤ n) (hb : 0 < b)
    (hQb : n * stdGaussTail b = 1)
    (hint : IntegrableOn (fun u : ℝ => n * stdGaussTail (b + u / b)) (Set.Ioi 0)) :
    (∫ u in Set.Ioi (0 : ℝ), n * stdGaussTail (b + u / b)) ≤ 1 := by
  have hexp_int : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_neg_Ioi 0
  have hexp_val : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u)) = 1 := by
    have := integral_exp_neg_Ioi (0 : ℝ)
    simpa using this
  calc ∫ u in Set.Ioi (0 : ℝ), n * stdGaussTail (b + u / b)
      ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) := by
        refine setIntegral_mono_on hint hexp_int measurableSet_Ioi fun u hu => ?_
        have := stdGaussTail_upper_translate hb (le_of_lt hu)
        calc n * stdGaussTail (b + u / b)
            ≤ n * (Real.exp (-u) * stdGaussTail b) := mul_le_mul_of_nonneg_left this hn
          _ = Real.exp (-u) * (n * stdGaussTail b) := by ring
          _ = Real.exp (-u) := by rw [hQb, mul_one]
    _ = 1 := hexp_val

/-- Développement de second ordre de `b_n²` à partir de `n Q(b_n) = 1` et de l'équivalent de Mills. -/
theorem bn_sq_asymptotic {b : ℕ → ℝ} (hb_pos : ∀ᶠ n : ℕ in atTop, 0 < b n)
    (hb_top : Tendsto b atTop atTop)
    (hnorm : ∀ᶠ n : ℕ in atTop, (n : ℝ) * stdGaussTail (b n) = 1)
    (hmills : Tendsto (fun n : ℕ => stdGaussTail (b n) /
        (√(2 / Real.pi) * Real.exp (-(b n) ^ 2 / 2) / b n)) atTop (nhds 1)) :
    Tendsto (fun n : ℕ => (b n) ^ 2 - (2 * Real.log n - Real.log (Real.log n) - Real.log Real.pi))
      atTop (nhds 0) := by
  -- Prendre log de `n * √(2/π) * exp(-b_n²/2) / b_n → 1` donne:
  -- `b_n² / 2 - log n + log b_n - (1/2) log 2 + (1/2) log π → 0`,
  -- d'où `b_n² / (2 log n) → 1`, puis `log (b_n²) - log (2 log n) → 0`.
  let r : ℕ → ℝ := fun n =>
    stdGaussTail (b n) / (√(2 / Real.pi) * Real.exp (-(b n) ^ 2 / 2) / b n)
  have hlog_r : Tendsto (fun n : ℕ => Real.log (r n)) atTop (nhds 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hmills
    rw [Real.log_one] at h
    exact h
  have hrel : ∀ᶠ n : ℕ in atTop,
      (b n) ^ 2 / 2 + Real.log (b n) - Real.log n + Real.log Real.pi / 2 - Real.log 2 / 2 =
        Real.log (r n) := by
    filter_upwards [hb_pos, hnorm, hmills.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_ge_atTop 2] with n hbp hnn hrp hn2
    have hlog_eq : Real.log ((n : ℝ) * (√(2 / Real.pi) * Real.exp (-(b n) ^ 2 / 2) / b n)) =
        -Real.log (r n) := by
      have hmul : (n : ℝ) * (√(2 / Real.pi) * Real.exp (-(b n) ^ 2 / 2) / b n) = (r n)⁻¹ := by
        dsimp only [r]
        have hpos_d : 0 < √(2 / Real.pi) * Real.exp (-(b n) ^ 2 / 2) / b n := by positivity
        have hQne : stdGaussTail (b n) ≠ 0 := by intro h0; rw [h0, mul_zero] at hnn; norm_num at hnn
        have hn_eq : (n : ℝ) = (stdGaussTail (b n))⁻¹ := eq_inv_of_mul_eq_one_left hnn
        rw [hn_eq]; field_simp [hpos_d.ne', hQne]
      rw [hmul, Real.log_inv]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq : Real.log (√(2 / Real.pi)) = (Real.log 2 - Real.log Real.pi) / 2 := by
      rw [Real.log_sqrt (by positivity), Real.log_div (by norm_num) hpi.ne']
    rw [Real.log_mul hn_pos.ne' (by positivity),
      Real.log_div (by positivity) hbp.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp, hsq] at hlog_eq
    linarith
  have hdiff0 : Tendsto (fun n : ℕ =>
      (b n) ^ 2 / 2 + Real.log (b n) - Real.log n + Real.log Real.pi / 2 - Real.log 2 / 2)
      atTop (nhds 0) :=
    hlog_r.congr' (hrel.mono fun _ h => h.symm)
  -- `log (b n) / (b n)² → 0` puis `(b n)² / (2 log n) → 1`.
  have hlog_div_sq : Tendsto (fun n => Real.log (b n) / (b n) ^ 2) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
      isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1) |>.tendsto_div_nhds_zero |>.congr
        (fun x => by simp)
    have h2 : Tendsto (fun n : ℕ => Real.log (b n) / b n) atTop (nhds 0) := h1.comp hb_top
    have h3 : Tendsto (fun n : ℕ => (b n)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp hb_top
    have hmul := h2.mul h3
    simp only [mul_zero] at hmul
    exact hmul.congr' (hb_pos.mono fun n h => by field_simp [h.ne'])
  have hratio : Tendsto (fun n : ℕ => (b n) ^ 2 / (2 * Real.log n)) atTop (nhds 1) := by
    have hlog_top : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ =>
        1 / 2 + Real.log (b n) / (b n) ^ 2 +
        (Real.log Real.pi / 2 - Real.log 2 / 2 -
          ((b n) ^ 2 / 2 + Real.log (b n) - Real.log n + Real.log Real.pi / 2 - Real.log 2 / 2)) /
          (b n) ^ 2) atTop (nhds (1 / 2)) := by
      have hc : Tendsto (fun n : ℕ =>
          (Real.log Real.pi / 2 - Real.log 2 / 2 -
            ((b n) ^ 2 / 2 + Real.log (b n) - Real.log n + Real.log Real.pi / 2 - Real.log 2 / 2)) *
            ((b n) ^ 2)⁻¹) atTop (nhds 0) := by
        have hnum := (tendsto_const_nhds (x := Real.log Real.pi / 2 - Real.log 2 / 2)).sub hdiff0
        have hden : Tendsto (fun n : ℕ => ((b n) ^ 2)⁻¹) atTop (nhds 0) := by
          simpa [inv_pow] using (tendsto_inv_atTop_zero.comp hb_top).pow 2
        simpa using hnum.mul hden
      have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hlog_div_sq |>.add hc
      simpa [div_eq_mul_inv] using this
    have heq_inv : Tendsto (fun n : ℕ => Real.log n / (b n) ^ 2) atTop (nhds (1 / 2)) :=
      h1.congr' (hb_pos.mono fun n h => by field_simp [h.ne']; ring)
    have h2 : Tendsto (fun n : ℕ => (2 * (Real.log n / (b n) ^ 2))⁻¹) atTop (nhds ((2 * (1 / 2))⁻¹)) :=
      (heq_inv.const_mul 2).inv₀ (by norm_num)
    norm_num at h2
    exact h2.congr' (by
      filter_upwards [hb_pos, hlog_top.eventually_gt_atTop 0] with n hbp hlp
      field_simp [hbp.ne', hlp.ne'])
  have hlog_ratio : Tendsto (fun n : ℕ => Real.log ((b n) ^ 2 / (2 * Real.log n))) atTop (nhds 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at h
    exact h
  have hlog_top : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcomb : Tendsto (fun n : ℕ =>
      2 * ((b n) ^ 2 / 2 + Real.log (b n) - Real.log n + Real.log Real.pi / 2 - Real.log 2 / 2) -
      Real.log ((b n) ^ 2 / (2 * Real.log n))) atTop (nhds 0) := by
    simpa using (hdiff0.const_mul 2).sub hlog_ratio
  refine hcomb.congr' ?_
  filter_upwards [hb_pos, hlog_top.eventually_gt_atTop 0] with n hbp hlp
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) hlp.ne',
    Real.log_pow]
  push_cast; ring

/-- Borne supérieure de second ordre conditionnelle au théorème publié de Pinelis (`bounds.md`). -/
theorem upper_bound_second_order_cond {M b ε : ℕ → ℝ}
    (hb_pos : ∀ᶠ n : ℕ in atTop, 0 < b n)
    (hnorm : ∀ᶠ n : ℕ in atTop, (n : ℝ) * stdGaussTail (b n) = 1)
    (hε_tendsto : Tendsto ε atTop (nhds 0))
    (hpinelis : ∀ᶠ n : ℕ in atTop,
      b n * (M n - b n) ≤ (1 + ε n) * ∫ u in Set.Ioi (0 : ℝ), (n : ℝ) * stdGaussTail (b n + u / b n))
    (hint : ∀ᶠ n : ℕ in atTop, IntegrableOn (fun u : ℝ => (n : ℝ) * stdGaussTail (b n + u / b n)) (Set.Ioi 0)) :
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop, b n * (M n - b n) ≤ 1 + δ := by
  intro δ hδ
  have h1e : Tendsto (fun n : ℕ => 1 + ε n) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hε_tendsto
  filter_upwards [hb_pos, hnorm, hpinelis, hint,
    h1e.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + δ)),
    hε_tendsto.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with n hbp hnn hp hi hlt hgt
  have hI : (∫ u in Set.Ioi (0 : ℝ), (n : ℝ) * stdGaussTail (b n + u / b n)) ≤ 1 :=
    integral_scaled_tail_le_one (Nat.cast_nonneg n) hbp hnn hi
  have h1en : 0 ≤ 1 + ε n := by linarith
  calc b n * (M n - b n)
      ≤ (1 + ε n) * ∫ u in Set.Ioi (0 : ℝ), (n : ℝ) * stdGaussTail (b n + u / b n) := hp
    _ ≤ (1 + ε n) * 1 := mul_le_mul_of_nonneg_left hI h1en
    _ ≤ 1 + δ := by linarith

/-- Identité algébrique exacte de l'exposant de Chernoff du chi-deux (`bounds.md`) :
    pour `δ > 0`, `s = (1 + δ)²`, `t = (1 - 1/s)/2`, on a `s - 1 - log s > 0` et
    `(1 - 2t)^{-n/2} e^{-tns} = e^{-n(s - 1 - log s)/2}`. -/
theorem chi_square_chernoff_exponent (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let s := (1 + δ) ^ 2
    let t := (1 - 1 / s) / 2
    0 < s - 1 - Real.log s ∧
    (1 - 2 * t) ^ (-(n : ℝ) / 2) * Real.exp (-t * n * s) =
      Real.exp (-(n : ℝ) * (s - 1 - Real.log s) / 2) := by
  intro s t
  have hs_gt : 1 < s := by dsimp [s]; nlinarith
  have hs_pos : 0 < s := by linarith
  constructor
  · have hlt : Real.log s < s - 1 := by
      have hne : s ≠ 1 := hs_gt.ne'
      exact Real.log_lt_sub_one_of_pos hs_pos hne
    linarith
  · have h1m2t : 1 - 2 * t = s⁻¹ := by dsimp [t]; field_simp [hs_pos.ne']; ring
    rw [h1m2t, Real.rpow_def_of_pos (inv_pos.mpr hs_pos), Real.log_inv, ← Real.exp_add]
    congr 1
    dsimp [t]
    field_simp [hs_pos.ne']
    ring

/-- Corollaire de second ordre sur `M_n²` à partir de `b_n² = 2 log n - log log n - log π + o(1)`
    et de `γ - o(1) ≤ b_n (M_n - b_n) ≤ 1 + o(1)`. -/
theorem M_sq_second_order {M b : ℕ → ℝ} {γ : ℝ}
    (hb_top : Tendsto b atTop atTop)
    (hb_sq : Tendsto (fun n : ℕ => (b n) ^ 2 - (2 * Real.log n - Real.log (Real.log n) - Real.log Real.pi))
      atTop (nhds 0))
    (hlo : ∀ η > 0, ∀ᶠ n in atTop, γ - η ≤ b n * (M n - b n))
    (hhi : ∀ η > 0, ∀ᶠ n in atTop, b n * (M n - b n) ≤ 1 + η) :
    ∀ η > 0, ∀ᶠ n in atTop,
      2 * γ - η ≤ (M n) ^ 2 - (2 * Real.log n - Real.log (Real.log n) - Real.log Real.pi) ∧
      (M n) ^ 2 - (2 * Real.log n - Real.log (Real.log n) - Real.log Real.pi) ≤ 2 + η := by
  intro η hη
  have hB : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, |b n * (M n - b n)| ≤ K := by
    refine ⟨max |γ - 1| |(1 : ℝ) + 1|, by positivity, ?_⟩
    filter_upwards [hlo 1 (by norm_num), hhi 1 (by norm_num)] with n hl hh
    rw [abs_le]
    constructor
    · linarith [neg_le_abs (γ - 1), le_max_left |γ - 1| |(1 : ℝ) + 1|]
    · linarith [le_abs_self ((1 : ℝ) + 1), le_max_right |γ - 1| |(1 : ℝ) + 1|]
  rcases hB with ⟨K, hK, hbound⟩
  have hsq_zero : Tendsto (fun n : ℕ => K ^ 2 / (b n) ^ 2) atTop (nhds 0) := by
    have := (tendsto_inv_atTop_zero.comp hb_top).pow 2
    simpa [div_eq_mul_inv, inv_pow] using this.const_mul (K ^ 2)
  have h1 : ∀ᶠ n in atTop,
      |(b n) ^ 2 - (2 * Real.log n - Real.log (Real.log n) - Real.log Real.pi)| < η / 4 :=
    hb_sq.eventually (by
      have : Metric.ball (0 : ℝ) (η / 4) ∈ nhds 0 := Metric.ball_mem_nhds 0 (by linarith)
      filter_upwards [this] with x hx
      simpa [Real.dist_eq] using hx)
  have h2 : ∀ᶠ n in atTop, K ^ 2 / (b n) ^ 2 < η / 4 :=
    hsq_zero.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hb_top.eventually_gt_atTop 0, hlo (η / 4) (by linarith),
    hhi (η / 4) (by linarith), hbound, h1, h2] with n hbp hl hh hbd hsq1 hK2
  have hdiff_id : (M n) ^ 2 - (b n) ^ 2 =
      2 * (b n * (M n - b n)) + (b n * (M n - b n)) ^ 2 / (b n) ^ 2 := by
    field_simp [hbp.ne']; ring
  have hrem_nn : 0 ≤ (b n * (M n - b n)) ^ 2 / (b n) ^ 2 := by positivity
  have hrem_le : (b n * (M n - b n)) ^ 2 / (b n) ^ 2 ≤ K ^ 2 / (b n) ^ 2 := by
    have hsq : (b n * (M n - b n)) ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs (b n * (M n - b n))]
      exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
    exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
  have hsq_abs := abs_lt.mp hsq1
  constructor <;> linarith

/-- Étape de Cauchy–Schwarz pour la minoration (`bounds.md`) :
    si `0 ≤ Y`, `E[Y / R] ≥ E[Y] / (1 + δ) - E[Y · 1_{R > 1 + δ}]` et
    `E[Y · 1_{E}] ≤ √(E[Y²] · P(E))`. -/
theorem lower_bound_cs_step {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Y : α → ℝ} {E : Set α} {δ : ℝ} (hδ : 0 < δ)
    (hY_int : Integrable Y μ)
    (hcs : (∫ ω in E, Y ω ∂μ) ≤ √((∫ ω, Y ω ^ 2 ∂μ) * (μ.real E)))
    {M_val : ℝ}
    (hM : (1 + δ)⁻¹ * (∫ ω in Eᶜ, Y ω ∂μ) ≤ M_val)
    (hEm : MeasurableSet E) :
    ((∫ ω, Y ω ∂μ) - √((∫ ω, Y ω ^ 2 ∂μ) * (μ.real E))) / (1 + δ) ≤ M_val := by
  have hsplit : (∫ ω, Y ω ∂μ) = (∫ ω in E, Y ω ∂μ) + (∫ ω in Eᶜ, Y ω ∂μ) :=
    (MeasureTheory.integral_add_compl hEm hY_int).symm
  have h1d : 0 < 1 + δ := by linarith
  calc ((∫ ω, Y ω ∂μ) - √((∫ ω, Y ω ^ 2 ∂μ) * (μ.real E))) / (1 + δ)
      ≤ ((∫ ω, Y ω ∂μ) - (∫ ω in E, Y ω ∂μ)) / (1 + δ) := by gcongr
    _ = (1 + δ)⁻¹ * (∫ ω in Eᶜ, Y ω ∂μ) := by rw [hsplit]; field_simp [h1d.ne']; ring
    _ ≤ M_val := hM

end SecondOrderBounds

end Open100.Open065
