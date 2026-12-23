import Open100.Open065

/-!
# OPEN-065 — Clôture inconditionnelle en dimension 8 (`M_8 = 2`)

Preuve inconditionnelle de `M_8 = 2` (0 `sorry`, 0 `native_decide`, axiomes standard
uniquement), fermant l'unique écart restant de `Open100.Open065`.

Architecture du certificat minimal (généré et vérifié par `problems/OPEN-065/verify_dim8.py`) :
1. Symétrie par complémentarité `absList (subsetSumInt Sᶜ) = absList (subsetSumInt S)` :
   réduit `d = 5` à `m ≤ 16` et `d = 6` à `m ≤ 32`.
2. Borne de Hamming `L¹` élémentaire : pour tout `c : ℤ`,
   `∑ j, |s_j| ≤ c |S| + ∑_k C(d, k) max(0, d - 2k - c)`.
3. Inégalité triangulaire entière et borne croisée `L¹` sur le découpage selon la
   dernière coordonnée.
4. Frontières de domination réduites `f0..f7` (≤ 172 vecteurs pour `f7[0..17]`),
   vérifiées dans le noyau Lean par `decide`.
5. Trois étages clairsemés :
   - `d = 5 → 6` (`m = 18..32`) : table exacte `maxSq6[0..32]` ;
   - `d = 6 → 7` (`b = 24..47`) : table certifiée `B7[24..47]` (complétant `maxSq7[0..23]`
     déjà prouvé dans `Open065.lean`), avec seulement 8 paires vectorielles ;
   - `d = 7 → 8` (`m = 0..47`) : borne `⌊L_8(m)²⌋`, avec seulement 22 paires vectorielles.
6. Concavité pour `m ≥ 48` : `√(128 m) ≤ L_8(m)`.
7. Application de `Open100.Open065.M8_exact_cond` → `M_8 = 2`.
-/

namespace Open100.Open065

open scoped BigOperators

section Dim8Helpers

/-- Somme des coordonnées des vecteurs de `Sᶜ` : opposée à celle de `S`. -/
private lemma subsetSumInt_univ (d : ℕ) (j : Fin d) :
    subsetSumInt (Finset.univ : Finset (SignVec d)) j = 0 := by
  unfold subsetSumInt
  let flip : SignVec d → SignVec d := fun x k => if k = j then !(x k) else x k
  have hinv : Function.Involutive flip := by
    intro x; ext k; dsimp only [flip]; split_ifs <;> simp
  have hsum : ∑ x : SignVec d, signInt (x j) = ∑ x : SignVec d, signInt ((flip x) j) :=
    (Equiv.sum_comp hinv.toPerm _).symm
  have hneg : ∀ x : SignVec d, signInt ((flip x) j) = -signInt (x j) := by
    intro x; dsimp only [flip]; cases x j <;> simp [signInt]
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum
  omega

private lemma subsetSumInt_compl {d : ℕ} (S : Finset (SignVec d)) (j : Fin d) :
    subsetSumInt Sᶜ j = -subsetSumInt S j := by
  have hadd : subsetSumInt S j + subsetSumInt Sᶜ j = subsetSumInt Finset.univ j := by
    unfold subsetSumInt
    exact Finset.sum_add_sum_compl S (fun x => signInt (x j))
  rw [subsetSumInt_univ] at hadd
  omega

private lemma absList_compl {d : ℕ} (S : Finset (SignVec d)) :
    absList (subsetSumInt Sᶜ) = absList (subsetSumInt S) := by
  unfold absList
  simp [subsetSumInt_compl]

private lemma card_compl_signVec {d : ℕ} (S : Finset (SignVec d)) :
    Sᶜ.card = 2 ^ d - S.card := by
  have h := Finset.card_compl S
  simpa [SignVec] using h

private lemma subsetSumInt_natAbs_le_card {d : ℕ} (S : Finset (SignVec d)) (j : Fin d) :
    (subsetSumInt S j).natAbs ≤ S.card := by
  unfold subsetSumInt
  have h := Int.natAbs_sum_le S (fun x => signInt (x j))
  refine h.trans ?_
  have hone : ∀ x : SignVec d, (signInt (x j)).natAbs = 1 := by
    intro x; cases x j <;> simp [signInt]
  simp [hone]

/-- Queue binomiale utilisée dans la borne de Hamming `L¹`. -/
def hammingTail (d : ℕ) (c : ℤ) : ℕ :=
  ∑ k ∈ Finset.range (d + 1), Nat.choose d k * Int.toNat ((d : ℤ) - 2 * k - c)

private lemma sum_signInt_eq_sub_two_false {d : ℕ} (y : SignVec d) :
    ∑ j : Fin d, signInt (y j) = (d : ℤ) - 2 * ((Finset.univ.filter (fun j => y j = false)).card : ℤ) := by
  have hterm : ∀ j : Fin d, signInt (y j) = 1 - 2 * (if y j = false then (1 : ℤ) else 0) := by
    intro j; cases y j <;> simp [signInt]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Finset.sum_boole]

private lemma card_signVec_false_eq_choose (d k : ℕ) :
    (Finset.univ.filter (fun y : SignVec d => (Finset.univ.filter (fun j => y j = false)).card = k)).card =
      Nat.choose d k := by
  let f : SignVec d → Finset (Fin d) := fun y => Finset.univ.filter (fun j => y j = false)
  let g : Finset (Fin d) → SignVec d := fun A j => !decide (j ∈ A)
  have hbij : (Finset.univ.filter (fun y : SignVec d => (f y).card = k)).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin d))).card := by
    refine Finset.card_bij (fun y _ => f y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp [Finset.mem_powersetCard, hy]
    · intro y₁ _ y₂ _ h
      ext j
      have hj := Finset.ext_iff.mp h j
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      cases h1 : y₁ j <;> cases h2 : y₂ j <;> simp_all
    · intro A hA
      refine ⟨g A, ?_, ?_⟩
      · simp only [Finset.mem_powersetCard] at hA
        have hfg : f (g A) = A := by ext j; simp [f, g]
        simp [hfg, hA.2]
      · ext j; simp [f, g]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma sum_hamming_pos_part (d : ℕ) (σ : SignVec d) (c : ℤ) :
    ∑ x : SignVec d, Int.toNat ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) =
      hammingTail d c := by
  let e : SignVec d ≃ SignVec d :=
    { toFun := fun x j => (x j == σ j)
      invFun := fun y j => (y j == σ j)
      left_inv := fun x => by ext j; cases hx : x j <;> cases hσ : σ j <;> simp [hx, hσ]
      right_inv := fun y => by ext j; cases hy : y j <;> cases hσ : σ j <;> simp [hy, hσ] }
  have hmul : ∀ (a b : Bool), signInt a * signInt b = signInt (a == b) := by
    intro a b; cases a <;> cases b <;> simp [signInt]
  have hreidx : ∑ x : SignVec d, Int.toNat ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) =
      ∑ y : SignVec d, Int.toNat ((∑ j : Fin d, signInt (y j)) - c) := by
    refine Fintype.sum_equiv e _ _ fun x => ?_
    simp [e, hmul]
  rw [hreidx]
  unfold hammingTail
  have hmaps : ∀ y ∈ (Finset.univ : Finset (SignVec d)),
      (Finset.univ.filter (fun j => y j = false)).card ∈ Finset.range (d + 1) := by
    intro y _
    simp only [Finset.mem_range]
    have hle : (Finset.univ.filter (fun j => y j = false)).card ≤ d := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun j => y j = false)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ y ∈ Finset.univ.filter (fun y : SignVec d => (Finset.univ.filter (fun j => y j = false)).card = k),
      Int.toNat ((∑ j : Fin d, signInt (y j)) - c) = Int.toNat ((d : ℤ) - 2 * k - c) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [sum_signInt_eq_sub_two_false, hy]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_signVec_false_eq_choose]

/-- Borne élémentaire de Hamming `L¹` pour toute partie `S ⊆ {±1}^d` et tout seuil `c : ℤ`. -/
theorem subsetSumInt_l1_le_hammingTail {d : ℕ} (S : Finset (SignVec d)) (c : ℤ) :
    ∑ j : Fin d, (subsetSumInt S j).natAbs ≤
      Int.toNat (c * (S.card : ℤ) + (hammingTail d c : ℤ)) := by
  let σ : SignVec d := fun j => decide (0 ≤ subsetSumInt S j)
  have habs : ∀ j : Fin d, ((subsetSumInt S j).natAbs : ℤ) = subsetSumInt S j * signInt (σ j) := by
    intro j; dsimp only [σ]; by_cases h : 0 ≤ subsetSumInt S j
    · simp [h, signInt]
    · simp [h, signInt]; omega
  have hsum_z : ((∑ j : Fin d, (subsetSumInt S j).natAbs : ℕ) : ℤ) ≤
      c * (S.card : ℤ) + (hammingTail d c : ℤ) := by
    calc ((∑ j : Fin d, (subsetSumInt S j).natAbs : ℕ) : ℤ)
        = ∑ j : Fin d, ((subsetSumInt S j).natAbs : ℤ) := by push_cast; rfl
      _ = ∑ j : Fin d, subsetSumInt S j * signInt (σ j) := by simp_rw [habs]
      _ = ∑ x ∈ S, ∑ j : Fin d, signInt (x j) * signInt (σ j) := by
          simp_rw [subsetSumInt, Finset.sum_mul]; exact Finset.sum_comm
      _ = c * (S.card : ℤ) + ∑ x ∈ S, ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ c * (S.card : ℤ) + ∑ x ∈ S, (Int.toNat ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) : ℤ) := by
          have hle : ∑ x ∈ S, ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) ≤
              ∑ x ∈ S, (Int.toNat ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) : ℤ) :=
            Finset.sum_le_sum fun x _ => Int.self_le_toNat _
          linarith
      _ ≤ c * (S.card : ℤ) + ∑ x : SignVec d, (Int.toNat ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) : ℤ) := by
          have hle : ∑ x ∈ S, (Int.toNat ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) : ℤ) ≤
              ∑ x : SignVec d, (Int.toNat ((∑ j : Fin d, signInt (x j) * signInt (σ j)) - c) : ℤ) :=
            Finset.sum_le_univ_sum_of_nonneg fun x => Int.natCast_nonneg _
          linarith
      _ = c * (S.card : ℤ) + (hammingTail d c : ℤ) := by
          rw [← Nat.cast_sum, sum_hamming_pos_part]
  have hnn : 0 ≤ c * (S.card : ℤ) + (hammingTail d c : ℤ) := le_trans (by positivity) hsum_z
  exact (Nat.cast_le (α := ℤ)).mp (hsum_z.trans_eq (Int.toNat_of_nonneg hnn).symm)

private lemma subsetSumInt_l1_le_hammingTail_min {d : ℕ} (S : Finset (SignVec d)) (c : ℤ) :
    ∑ j : Fin d, (subsetSumInt S j).natAbs ≤
      Int.toNat (c * ((min S.card (2 ^ d - S.card) : ℕ) : ℤ) + (hammingTail d c : ℤ)) := by
  have hle : S.card ≤ 2 ^ d := by
    calc S.card ≤ Fintype.card (SignVec d) := Finset.card_le_univ S
      _ = 2 ^ d := by simp [SignVec]
  by_cases h : S.card ≤ 2 ^ d - S.card
  · rw [min_eq_left h]; exact subsetSumInt_l1_le_hammingTail S c
  · rw [min_eq_right (by omega), ← card_compl_signVec S]
    have heq : ∑ j : Fin d, (subsetSumInt S j).natAbs = ∑ j : Fin d, (subsetSumInt Sᶜ j).natAbs := by
      refine Finset.sum_congr rfl fun j _ => by rw [subsetSumInt_compl, Int.natAbs_neg]
    rw [heq]; exact subsetSumInt_l1_le_hammingTail Sᶜ c

/-- Borne croisée `L¹` sur le découpage d'une somme en deux faces. -/
private lemma split_normSq_le_l1 {d : ℕ} (S₀ S₁ : Finset (SignVec d))
    (A B C L D : ℕ) (c : ℤ)
    (hA : listNormSq (absList (subsetSumInt S₀)) ≤ A)
    (hB : listNormSq (absList (subsetSumInt S₁)) ≤ B)
    (hL : Int.toNat (c * ((min S₁.card (2 ^ d - S₁.card) : ℕ) : ℤ) + (hammingTail d c : ℤ)) ≤ L)
    (hD : A + B + 2 * S₀.card * L + C * C ≤ D) :
    listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + C * C ≤ D := by
  have hl1 : ∑ j : Fin d, (subsetSumInt S₁ j).natAbs ≤ L :=
    (subsetSumInt_l1_le_hammingTail_min S₁ c).trans hL
  have hdot : ∑ j : Fin d, subsetSumInt S₀ j * subsetSumInt S₁ j ≤ (S₀.card * L : ℤ) := by
    calc ∑ j : Fin d, subsetSumInt S₀ j * subsetSumInt S₁ j
        ≤ ∑ j : Fin d, ((subsetSumInt S₀ j).natAbs * (subsetSumInt S₁ j).natAbs : ℤ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := Int.le_natAbs (a := subsetSumInt S₀ j * subsetSumInt S₁ j)
          rwa [Int.natAbs_mul, Nat.cast_mul] at h1
      _ ≤ ∑ j : Fin d, ((S₀.card : ℤ) * ((subsetSumInt S₁ j).natAbs : ℤ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := subsetSumInt_natAbs_le_card S₀ j
          have : ((subsetSumInt S₀ j).natAbs : ℤ) ≤ (S₀.card : ℤ) := by exact_mod_cast hj
          exact mul_le_mul_of_nonneg_right this (Int.natCast_nonneg _)
      _ = (S₀.card : ℤ) * ∑ j : Fin d, ((subsetSumInt S₁ j).natAbs : ℤ) := by
          rw [← Finset.mul_sum]
      _ ≤ (S₀.card : ℤ) * (L : ℤ) := by
          rw [← Nat.cast_sum]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl1) (Int.natCast_nonneg _)
      _ = (S₀.card * L : ℤ) := by rfl
  have hsum_eq : (listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) : ℤ) =
      (listNormSq (absList (subsetSumInt S₀)) : ℤ) + (listNormSq (absList (subsetSumInt S₁)) : ℤ) +
        2 * ∑ j : Fin d, subsetSumInt S₀ j * subsetSumInt S₁ j := by
    have hz : ∀ s : Fin d → ℤ, (listNormSq (absList s) : ℤ) = ∑ j : Fin d, s j ^ 2 := by
      intro s
      have hr : (listNormSq (absList s) : ℝ) = ∑ j : Fin d, (s j : ℝ) ^ 2 := absList_normSq s
      exact_mod_cast hr
    rw [hz, hz, hz]
    simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    ring
  have hAz : (listNormSq (absList (subsetSumInt S₀)) : ℤ) ≤ A := by exact_mod_cast hA
  have hBz : (listNormSq (absList (subsetSumInt S₁)) : ℤ) ≤ B := by exact_mod_cast hB
  have hDz : (A : ℤ) + B + 2 * S₀.card * L + C * C ≤ D := by exact_mod_cast hD
  have hfin : (listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + C * C : ℤ) ≤ D := by
    linarith
  exact_mod_cast hfin

/-- Inégalité triangulaire entière pure (zéro racine carrée). -/
private lemma split_normSq_le_tri {d : ℕ} (S₀ S₁ : Finset (SignVec d))
    (A B C D : ℕ)
    (hA : listNormSq (absList (subsetSumInt S₀)) ≤ A)
    (hB : listNormSq (absList (subsetSumInt S₁)) ≤ B)
    (hsum : A + B + C * C ≤ D)
    (hdisc : 4 * A * B ≤ (D - (A + B + C * C)) * (D - (A + B + C * C))) :
    listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + C * C ≤ D := by
  have hz : ∀ s : Fin d → ℤ, (listNormSq (absList s) : ℤ) = ∑ j : Fin d, s j ^ 2 := by
    intro s
    have hr : (listNormSq (absList s) : ℝ) = ∑ j : Fin d, (s j : ℝ) ^ 2 := absList_normSq s
    exact_mod_cast hr
  set x : ℤ := ∑ j : Fin d, subsetSumInt S₀ j * subsetSumInt S₁ j
  set a : ℤ := ∑ j : Fin d, subsetSumInt S₀ j ^ 2
  set b : ℤ := ∑ j : Fin d, subsetSumInt S₁ j ^ 2
  have hcs : x ^ 2 ≤ a * b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (subsetSumInt S₀) (subsetSumInt S₁)
  have ha_nn : 0 ≤ a := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hb_nn : 0 ≤ b := Finset.sum_nonneg fun j _ => sq_nonneg _
  have ha_le : a ≤ A := by
    have h1 := hz (subsetSumInt S₀)
    have h2 : (listNormSq (absList (subsetSumInt S₀)) : ℤ) ≤ A := by exact_mod_cast hA
    change (listNormSq (absList (subsetSumInt S₀)) : ℤ) = a at h1; omega
  have hb_le : b ≤ B := by
    have h1 := hz (subsetSumInt S₁)
    have h2 : (listNormSq (absList (subsetSumInt S₁)) : ℤ) ≤ B := by exact_mod_cast hB
    change (listNormSq (absList (subsetSumInt S₁)) : ℤ) = b at h1; omega
  have hab : a * b ≤ (A : ℤ) * B := mul_le_mul ha_le hb_le hb_nn (Int.natCast_nonneg _)
  have hrem_nn : 0 ≤ (D : ℤ) - (A + B + C * C) := by
    have : (A : ℤ) + B + C * C ≤ D := by exact_mod_cast hsum
    linarith
  have hdisc_z : 4 * (A : ℤ) * B ≤ ((D : ℤ) - (A + B + C * C)) ^ 2 := by
    have h1 : ((4 * A * B : ℕ) : ℤ) ≤ (((D - (A + B + C * C)) * (D - (A + B + C * C)) : ℕ) : ℤ) :=
      by exact_mod_cast hdisc
    have h2 : ((D - (A + B + C * C) : ℕ) : ℤ) = (D : ℤ) - (A + B + C * C) := by omega
    push_cast at h1; rw [h2] at h1; linarith
  have h2x : 2 * x ≤ (D : ℤ) - (A + B + C * C) := by nlinarith
  have hsum_eq : (listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) : ℤ) = a + b + 2 * x := by
    rw [hz]
    simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc, a, b, x]
    ring
  have hfin : (listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + C * C : ℤ) ≤ D := by linarith
  exact_mod_cast hfin

/-- Vérification booléenne de l'inégalité triangulaire entière. -/
def triOkBool (A B C D : ℕ) : Bool :=
  decide (A + B + C * C ≤ D) && decide (4 * A * B ≤ (D - (A + B + C * C)) * (D - (A + B + C * C)))

private lemma triOkBool_sound {A B C D : ℕ} (h : triOkBool A B C D = true) :
    A + B + C * C ≤ D ∧ 4 * A * B ≤ (D - (A + B + C * C)) * (D - (A + B + C * C)) := by
  simpa [triOkBool, Bool.and_eq_true] using h

/-- Étape d'induction générique avec réduction par complémentarité. -/
private lemma cube_dom_step_compl {d lim prevLim : ℕ}
    {prev curr : List (List (List ℕ))}
    (hprev_valid : checkFrontierValid d prev = true)
    (hstep : ∀ m a, m ≤ lim → a ≤ m / 2 → m ≤ a + 2 ^ d →
      ∀ u ∈ prev.getD (min a (2 ^ d - a)) [],
      ∀ v ∈ prev.getD (min (m - a) (2 ^ d - (m - a))) [],
        ∃ w ∈ curr.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)))
    (hih : ∀ S : Finset (SignVec d), S.card ≤ prevLim →
      ∃ u ∈ prev.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))))
    (hcov : ∀ k : ℕ, k ≤ 2 ^ d → min k (2 ^ d - k) ≤ prevLim)
    (S : Finset (SignVec (d + 1))) (hS : S.card ≤ lim) :
    ∃ w ∈ curr.getD S.card [], Dominates w (sortDesc (absList (subsetSumInt S))) := by
  have hdom_min : ∀ T : Finset (SignVec d),
      ∃ u ∈ prev.getD (min T.card (2 ^ d - T.card)) [],
        Dominates u (sortDesc (absList (subsetSumInt T))) := by
    intro T
    have hTle : T.card ≤ 2 ^ d := by
      calc T.card ≤ Fintype.card (SignVec d) := Finset.card_le_univ T
        _ = 2 ^ d := by simp [SignVec]
    by_cases hle : T.card ≤ 2 ^ d - T.card
    · have hmin : min T.card (2 ^ d - T.card) = T.card := min_eq_left hle
      rw [hmin]
      exact hih T (by simpa [hmin] using hcov T.card hTle)
    · have hmin : min T.card (2 ^ d - T.card) = 2 ^ d - T.card := min_eq_right (by omega)
      rw [hmin, ← card_compl_signVec T]
      have hc_le : Tᶜ.card ≤ prevLim := by
        rw [card_compl_signVec]; simpa [hmin] using hcov T.card hTle
      rcases hih Tᶜ hc_le with ⟨u, hu, hdom⟩
      rw [absList_compl] at hdom
      exact ⟨u, hu, hdom⟩
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hS1_bound : S₁.card ≤ 2 ^ d := by
    calc S₁.card ≤ Fintype.card (SignVec d) := Finset.card_le_univ S₁
      _ = 2 ^ d := by simp [SignVec]
  have h1_eq : S₁.card = S.card - S₀.card := by omega
  rcases hdom_min S₀ with ⟨u, hu, hdom0⟩
  rcases hdom_min S₁ with ⟨v, hv, hdom1⟩
  have hu_v := checkFrontierValid_sound hprev_valid _ u hu
  have hv_v := checkFrontierValid_sound hprev_valid _ v hv
  have hv' : v ∈ prev.getD (min (S.card - S₀.card) (2 ^ d - (S.card - S₀.card))) [] := by
    rwa [← h1_eq]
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

end Dim8Helpers

section Dim8Frontiers

private def f8_0 : List (List (List ℕ)) :=
[
  [[]]
]
private theorem f8_0_valid : checkFrontierValid 0 f8_0 = true := by decide

private def f8_1 : List (List (List ℕ)) :=
[
  [[0]],
  [[1]]
]
private theorem f8_1_valid : checkFrontierValid 1 f8_1 = true := by decide

private def f8_2 : List (List (List ℕ)) :=
[
  [[0,0]],
  [[1,1]],
  [[2,0]]
]
private theorem f8_2_valid : checkFrontierValid 2 f8_2 = true := by decide

private def f8_3 : List (List (List ℕ)) :=
[
  [[0,0,0]],
  [[1,1,1]],
  [[2,2,0]],
  [[3,1,1]],
  [[4,0,0], [2,2,2]]
]
private theorem f8_3_valid : checkFrontierValid 3 f8_3 = true := by decide

private def f8_4 : List (List (List ℕ)) :=
[
  [[0,0,0,0]],
  [[1,1,1,1]],
  [[2,2,2,0]],
  [[3,3,1,1]],
  [[4,4,0,0], [4,2,2,2]],
  [[5,3,1,1], [3,3,3,3]],
  [[6,2,2,0], [4,4,2,2]],
  [[7,1,1,1], [5,3,3,1]],
  [[8,0,0,0], [6,2,2,2], [4,4,4,0]]
]
private theorem f8_4_valid : checkFrontierValid 4 f8_4 = true := by decide

private def f8_5 : List (List (List ℕ)) :=
[
  [[0,0,0,0,0]],
  [[1,1,1,1,1]],
  [[2,2,2,2,0]],
  [[3,3,3,1,1]],
  [[4,4,4,0,0], [4,4,2,2,2]],
  [[5,5,3,1,1], [5,3,3,3,3]],
  [[6,6,2,2,0], [6,4,4,2,2], [4,4,4,4,4]],
  [[7,7,1,1,1], [7,5,3,3,1], [5,5,5,3,3]],
  [[8,8,0,0,0], [8,6,2,2,2], [8,4,4,4,0], [6,6,4,4,2]],
  [[9,7,1,1,1], [9,5,3,3,1], [7,7,3,3,3], [7,5,5,5,1]],
  [[10,6,2,2,0], [10,4,4,2,2], [8,8,2,2,2], [8,6,4,4,2], [6,6,6,6,0]],
  [[11,5,3,1,1], [11,3,3,3,3], [9,7,3,3,1], [9,5,5,3,3], [7,7,5,5,1]],
  [[12,4,4,0,0], [12,4,2,2,2], [10,6,4,2,2], [10,4,4,4,4], [8,8,4,4,0], [8,6,6,4,2]],
  [[13,3,3,1,1], [11,5,5,1,1], [11,5,3,3,3], [9,7,5,3,1], [9,5,5,5,3], [7,7,7,3,3]],
  [[14,2,2,2,0], [12,4,4,2,2], [10,6,6,2,0], [10,6,4,4,2], [8,8,6,2,2], [8,6,6,4,4]],
  [[15,1,1,1,1], [13,3,3,3,1], [11,5,5,3,1], [9,7,7,1,1], [9,7,5,3,3], [7,7,5,5,5]],
  [[16,0,0,0,0], [14,2,2,2,2], [12,4,4,4,0], [10,6,6,2,2], [8,8,8,0,0], [8,8,4,4,4], [6,6,6,6,6]]
]
private theorem f8_5_valid : checkFrontierValid 5 f8_5 = true := by decide

private def f8_6 : List (List (List ℕ)) :=
[
  [[0,0,0,0,0,0]],
  [[1,1,1,1,1,1]],
  [[2,2,2,2,2,0]],
  [[3,3,3,3,1,1]],
  [[4,4,4,4,0,0], [4,4,4,2,2,2]],
  [[5,5,5,3,1,1], [5,5,3,3,3,3]],
  [[6,6,6,2,2,0], [6,6,4,4,2,2], [6,4,4,4,4,4]],
  [[7,7,7,1,1,1], [7,7,5,3,3,1], [7,5,5,5,3,3], [5,5,5,5,5,5]],
  [[8,8,8,0,0,0], [8,8,6,2,2,2], [8,8,4,4,4,0], [8,6,6,4,4,2], [6,6,6,6,4,4]],
  [[9,9,7,1,1,1], [9,9,5,3,3,1], [9,7,7,3,3,3], [9,7,5,5,5,1], [7,7,7,5,5,3]],
  [[10,10,6,2,2,0], [10,10,4,4,2,2], [10,8,8,2,2,2], [10,8,6,4,4,2], [10,6,6,6,6,0], [8,8,8,4,4,4], [8,8,6,6,6,2]],
  [[11,11,5,3,1,1], [11,11,3,3,3,3], [11,9,7,3,3,1], [11,9,5,5,3,3], [11,7,7,5,5,1], [9,9,9,3,3,3], [9,9,7,5,5,3], [9,7,7,7,7,1]],
  [[12,12,4,4,0,0], [12,12,4,2,2,2], [12,10,6,4,2,2], [12,10,4,4,4,4], [12,8,8,4,4,0], [12,8,6,6,4,2], [10,10,8,4,4,2], [10,10,6,6,4,4], [10,8,8,6,6,2], [8,8,8,8,8,0]],
  [[13,13,3,3,1,1], [13,11,5,5,1,1], [13,11,5,3,3,3], [13,9,7,5,3,1], [13,9,5,5,5,3], [13,7,7,7,3,3], [11,11,7,5,3,3], [11,11,5,5,5,5], [11,9,9,5,5,1], [11,9,7,7,5,3], [9,9,9,7,7,1]],
  [[14,14,2,2,2,0], [14,12,4,4,2,2], [14,10,6,6,2,0], [14,10,6,4,4,2], [14,8,8,6,2,2], [14,8,6,6,4,4], [12,12,6,6,2,2], [12,12,6,4,4,4], [12,10,8,6,4,2], [12,10,6,6,6,4], [12,8,8,8,4,4], [10,10,10,6,6,0], [10,10,8,8,6,2]],
  [[15,15,1,1,1,1], [15,13,3,3,3,1], [15,11,5,5,3,1], [15,9,7,7,1,1], [15,9,7,5,3,3], [15,7,7,5,5,5], [13,13,5,5,3,3], [13,11,7,7,3,1], [13,11,7,5,5,3], [13,9,9,7,3,3], [13,9,7,7,5,5], [11,11,9,7,5,1], [11,11,7,7,7,3], [11,9,9,9,5,3]],
  [[16,16,0,0,0,0], [16,14,2,2,2,2], [16,12,4,4,4,0], [16,10,6,6,2,2], [16,8,8,8,0,0], [16,8,8,4,4,4], [16,6,6,6,6,6], [14,14,4,4,4,2], [14,12,6,6,4,2], [14,10,8,8,2,2], [14,10,8,6,4,4], [14,8,8,6,6,6], [12,12,8,8,4,0], [12,12,8,6,6,2], [12,10,10,8,4,2], [12,10,8,8,6,4], [10,10,10,10,4,4]],
  [[17,15,1,1,1,1], [17,13,3,3,3,1], [17,11,5,5,3,1], [17,9,7,7,1,1], [17,9,7,5,3,3], [17,7,7,5,5,5], [15,15,3,3,3,3], [15,13,5,5,5,1], [15,11,7,7,3,3], [15,9,9,9,1,1], [15,9,9,5,5,5], [15,7,7,7,7,7], [13,13,7,7,5,1], [13,11,9,9,3,1], [13,11,9,7,5,3], [13,9,9,7,7,5], [11,11,11,9,3,3], [11,11,9,9,5,5]]
]
private theorem f8_6_valid : checkFrontierValid 6 f8_6 = true := by decide

private def f8_7 : List (List (List ℕ)) :=
[
  [[0,0,0,0,0,0,0]],
  [[1,1,1,1,1,1,1]],
  [[2,2,2,2,2,2,0]],
  [[3,3,3,3,3,1,1]],
  [[4,4,4,4,4,0,0], [4,4,4,4,2,2,2]],
  [[5,5,5,5,3,1,1], [5,5,5,3,3,3,3]],
  [[6,6,6,6,2,2,0], [6,6,6,4,4,2,2], [6,6,4,4,4,4,4]],
  [[7,7,7,7,1,1,1], [7,7,7,5,3,3,1], [7,7,5,5,5,3,3], [7,5,5,5,5,5,5]],
  [[8,8,8,8,0,0,0], [8,8,8,6,2,2,2], [8,8,8,4,4,4,0], [8,8,6,6,4,4,2], [8,6,6,6,6,4,4], [6,6,6,6,6,6,6]],
  [[9,9,9,7,1,1,1], [9,9,9,5,3,3,1], [9,9,7,7,3,3,3], [9,9,7,5,5,5,1], [9,7,7,7,5,5,3], [7,7,7,7,7,5,5]],
  [[10,10,10,6,2,2,0], [10,10,10,4,4,2,2], [10,10,8,8,2,2,2], [10,10,8,6,4,4,2], [10,10,6,6,6,6,0], [10,8,8,8,4,4,4], [10,8,8,6,6,6,2], [8,8,8,8,6,6,4]],
  [[11,11,11,5,3,1,1], [11,11,11,3,3,3,3], [11,11,9,7,3,3,1], [11,11,9,5,5,3,3], [11,11,7,7,5,5,1], [11,9,9,9,3,3,3], [11,9,9,7,5,5,3], [11,9,7,7,7,7,1], [9,9,9,9,5,5,5], [9,9,9,7,7,7,3]],
  [[12,12,12,4,4,0,0], [12,12,12,4,2,2,2], [12,12,10,6,4,2,2], [12,12,10,4,4,4,4], [12,12,8,8,4,4,0], [12,12,8,6,6,4,2], [12,10,10,8,4,4,2], [12,10,10,6,6,4,4], [12,10,8,8,6,6,2], [12,8,8,8,8,8,0], [10,10,10,10,4,4,4], [10,10,10,8,6,6,4], [10,10,8,8,8,8,2]],
  [[13,13,13,3,3,1,1], [13,13,11,5,5,1,1], [13,13,11,5,3,3,3], [13,13,9,7,5,3,1], [13,13,9,5,5,5,3], [13,13,7,7,7,3,3], [13,11,11,7,5,3,3], [13,11,11,5,5,5,5], [13,11,9,9,5,5,1], [13,11,9,7,7,5,3], [13,9,9,9,7,7,1], [11,11,11,9,5,5,3], [11,11,11,7,7,5,5], [11,11,9,9,7,7,3], [11,9,9,9,9,9,1]],
  [[14,14,14,2,2,2,0], [14,14,12,4,4,2,2], [14,14,10,6,6,2,0], [14,14,10,6,4,4,2], [14,14,8,8,6,2,2], [14,14,8,6,6,4,4], [14,12,12,6,6,2,2], [14,12,12,6,4,4,4], [14,12,10,8,6,4,2], [14,12,10,6,6,6,4], [14,12,8,8,8,4,4], [14,10,10,10,6,6,0], [14,10,10,8,8,6,2], [12,12,12,8,6,4,4], [12,12,12,6,6,6,6], [12,12,10,10,6,6,2], [12,12,10,8,8,6,4], [12,10,10,10,8,8,2], [10,10,10,10,10,10,0]],
  [[15,15,15,1,1,1,1], [15,15,13,3,3,3,1], [15,15,11,5,5,3,1], [15,15,9,7,7,1,1], [15,15,9,7,5,3,3], [15,15,7,7,5,5,5], [15,13,13,5,5,3,3], [15,13,11,7,7,3,1], [15,13,11,7,5,5,3], [15,13,9,9,7,3,3], [15,13,9,7,7,5,5], [15,11,11,9,7,5,1], [15,11,11,7,7,7,3], [15,11,9,9,9,5,3], [13,13,13,7,7,3,3], [13,13,13,7,5,5,5], [13,13,11,9,7,5,3], [13,13,11,7,7,7,5], [13,13,9,9,9,5,5], [13,11,11,11,7,7,1], [13,11,11,9,9,7,3], [11,11,11,11,9,9,1]],
  [[16,16,16,0,0,0,0], [16,16,14,2,2,2,2], [16,16,12,4,4,4,0], [16,16,10,6,6,2,2], [16,16,8,8,8,0,0], [16,16,8,8,4,4,4], [16,16,6,6,6,6,6], [16,14,14,4,4,4,2], [16,14,12,6,6,4,2], [16,14,10,8,8,2,2], [16,14,10,8,6,4,4], [16,14,8,8,6,6,6], [16,12,12,8,8,4,0], [16,12,12,8,6,6,2], [16,12,10,10,8,4,2], [16,12,10,8,8,6,4], [16,10,10,10,10,4,4], [14,14,14,6,6,4,4], [14,14,12,8,8,4,2], [14,14,12,8,6,6,4], [14,14,10,10,8,4,4], [14,14,10,8,8,6,6], [14,12,12,10,8,6,2], [14,12,12,8,8,8,4], [14,12,10,10,10,6,4], [12,12,12,12,8,8,0], [12,12,12,10,10,8,2]],
  [[17,17,15,1,1,1,1], [17,17,13,3,3,3,1], [17,17,11,5,5,3,1], [17,17,9,7,7,1,1], [17,17,9,7,5,3,3], [17,17,7,7,5,5,5], [17,15,15,3,3,3,3], [17,15,13,5,5,5,1], [17,15,11,7,7,3,3], [17,15,9,9,9,1,1], [17,15,9,9,5,5,5], [17,15,7,7,7,7,7], [17,13,13,7,7,5,1], [17,13,11,9,9,3,1], [17,13,11,9,7,5,3], [17,13,9,9,7,7,5], [17,11,11,11,9,3,3], [17,11,11,9,9,5,5], [15,15,15,5,5,5,3], [15,15,13,7,7,5,3], [15,15,11,9,9,3,3], [15,15,11,9,7,5,5], [15,15,9,9,7,7,7], [15,13,13,9,9,5,1], [15,13,13,9,7,7,3], [15,13,11,11,9,5,3], [15,13,11,9,9,7,5], [15,11,11,11,11,5,5], [13,13,13,11,9,7,1], [13,13,13,9,9,9,3], [13,13,11,11,11,7,3]]
]
private theorem f8_7_valid : checkFrontierValid 7 f8_7 = true := by decide

private def chkDom8_1_0 : Bool :=
  checkPairList (f8_0.getD 0 []) (f8_0.getD 0 []) (f8_1.getD 0 []) 0 [0]
private theorem thmDom8_1_0 : chkDom8_1_0 = true := by decide
private def chkDom8_1_1 : Bool :=
  checkPairList (f8_0.getD 0 []) (f8_0.getD 0 []) (f8_1.getD 1 []) 1 [0]
private theorem thmDom8_1_1 : chkDom8_1_1 = true := by decide

private theorem stepDom8_1 (m a : ℕ) (hm : m ≤ 1) (ha : a ≤ m / 2) (hlo : m ≤ a + 1)
    (u : List ℕ) (hu : u ∈ f8_0.getD (min a (1 - a)) [])
    (v : List ℕ) (hv : v ∈ f8_0.getD (min (m - a) (1 - (m - a))) []) :
    ∃ w ∈ f8_1.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)) := by
  interval_cases m
  · have h := thmDom8_1_0
    simp only [chkDom8_1_0] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_1_1
    simp only [chkDom8_1_1] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h u (by simpa using hu) v (by simpa using hv)

private def chkDom8_2_0 : Bool :=
  checkPairList (f8_1.getD 0 []) (f8_1.getD 0 []) (f8_2.getD 0 []) 0 [0]
private theorem thmDom8_2_0 : chkDom8_2_0 = true := by decide
private def chkDom8_2_1 : Bool :=
  checkPairList (f8_1.getD 0 []) (f8_1.getD 1 []) (f8_2.getD 1 []) 1 [0]
private theorem thmDom8_2_1 : chkDom8_2_1 = true := by decide
private def chkDom8_2_2 : Bool :=
  checkPairList (f8_1.getD 0 []) (f8_1.getD 0 []) (f8_2.getD 2 []) 2 [0] && checkPairList (f8_1.getD 1 []) (f8_1.getD 1 []) (f8_2.getD 2 []) 0 [0]
private theorem thmDom8_2_2 : chkDom8_2_2 = true := by decide

private theorem stepDom8_2 (m a : ℕ) (hm : m ≤ 2) (ha : a ≤ m / 2) (hlo : m ≤ a + 2)
    (u : List ℕ) (hu : u ∈ f8_1.getD (min a (2 - a)) [])
    (v : List ℕ) (hv : v ∈ f8_1.getD (min (m - a) (2 - (m - a))) []) :
    ∃ w ∈ f8_2.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)) := by
  interval_cases m
  · have h := thmDom8_2_0
    simp only [chkDom8_2_0] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_2_1
    simp only [chkDom8_2_1] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_2_2
    simp only [chkDom8_2_2, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)

private def chkDom8_3_0 : Bool :=
  checkPairList (f8_2.getD 0 []) (f8_2.getD 0 []) (f8_3.getD 0 []) 0 [0]
private theorem thmDom8_3_0 : chkDom8_3_0 = true := by decide
private def chkDom8_3_1 : Bool :=
  checkPairList (f8_2.getD 0 []) (f8_2.getD 1 []) (f8_3.getD 1 []) 1 [0]
private theorem thmDom8_3_1 : chkDom8_3_1 = true := by decide
private def chkDom8_3_2 : Bool :=
  checkPairList (f8_2.getD 0 []) (f8_2.getD 2 []) (f8_3.getD 2 []) 2 [0] && checkPairList (f8_2.getD 1 []) (f8_2.getD 1 []) (f8_3.getD 2 []) 0 [0]
private theorem thmDom8_3_2 : chkDom8_3_2 = true := by decide
private def chkDom8_3_3 : Bool :=
  checkPairList (f8_2.getD 0 []) (f8_2.getD 1 []) (f8_3.getD 3 []) 3 [0] && checkPairList (f8_2.getD 1 []) (f8_2.getD 2 []) (f8_3.getD 3 []) 1 [0]
private theorem thmDom8_3_3 : chkDom8_3_3 = true := by decide
private def chkDom8_3_4 : Bool :=
  checkPairList (f8_2.getD 0 []) (f8_2.getD 0 []) (f8_3.getD 4 []) 4 [0] && checkPairList (f8_2.getD 1 []) (f8_2.getD 1 []) (f8_3.getD 4 []) 2 [1] && checkPairList (f8_2.getD 2 []) (f8_2.getD 2 []) (f8_3.getD 4 []) 0 [0]
private theorem thmDom8_3_4 : chkDom8_3_4 = true := by decide

private theorem stepDom8_3 (m a : ℕ) (hm : m ≤ 4) (ha : a ≤ m / 2) (hlo : m ≤ a + 4)
    (u : List ℕ) (hu : u ∈ f8_2.getD (min a (4 - a)) [])
    (v : List ℕ) (hv : v ∈ f8_2.getD (min (m - a) (4 - (m - a))) []) :
    ∃ w ∈ f8_3.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)) := by
  interval_cases m
  · have h := thmDom8_3_0
    simp only [chkDom8_3_0] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_3_1
    simp only [chkDom8_3_1] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_3_2
    simp only [chkDom8_3_2, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_3_3
    simp only [chkDom8_3_3, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_3_4
    simp only [chkDom8_3_4, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)

private def chkDom8_4_0 : Bool :=
  checkPairList (f8_3.getD 0 []) (f8_3.getD 0 []) (f8_4.getD 0 []) 0 [0]
private theorem thmDom8_4_0 : chkDom8_4_0 = true := by decide
private def chkDom8_4_1 : Bool :=
  checkPairList (f8_3.getD 0 []) (f8_3.getD 1 []) (f8_4.getD 1 []) 1 [0]
private theorem thmDom8_4_1 : chkDom8_4_1 = true := by decide
private def chkDom8_4_2 : Bool :=
  checkPairList (f8_3.getD 0 []) (f8_3.getD 2 []) (f8_4.getD 2 []) 2 [0] && checkPairList (f8_3.getD 1 []) (f8_3.getD 1 []) (f8_4.getD 2 []) 0 [0]
private theorem thmDom8_4_2 : chkDom8_4_2 = true := by decide
private def chkDom8_4_3 : Bool :=
  checkPairList (f8_3.getD 0 []) (f8_3.getD 3 []) (f8_4.getD 3 []) 3 [0] && checkPairList (f8_3.getD 1 []) (f8_3.getD 2 []) (f8_4.getD 3 []) 1 [0]
private theorem thmDom8_4_3 : chkDom8_4_3 = true := by decide
private def chkDom8_4_4 : Bool :=
  checkPairList (f8_3.getD 0 []) (f8_3.getD 4 []) (f8_4.getD 4 []) 4 [0,1] && checkPairList (f8_3.getD 1 []) (f8_3.getD 3 []) (f8_4.getD 4 []) 2 [1] && checkPairList (f8_3.getD 2 []) (f8_3.getD 2 []) (f8_4.getD 4 []) 0 [0]
private theorem thmDom8_4_4 : chkDom8_4_4 = true := by decide
private def chkDom8_4_5 : Bool :=
  checkPairList (f8_3.getD 0 []) (f8_3.getD 3 []) (f8_4.getD 5 []) 5 [0] && checkPairList (f8_3.getD 1 []) (f8_3.getD 4 []) (f8_4.getD 5 []) 3 [0,1] && checkPairList (f8_3.getD 2 []) (f8_3.getD 3 []) (f8_4.getD 5 []) 1 [0]
private theorem thmDom8_4_5 : chkDom8_4_5 = true := by decide
private def chkDom8_4_6 : Bool :=
  checkPairList (f8_3.getD 0 []) (f8_3.getD 2 []) (f8_4.getD 6 []) 6 [0] && checkPairList (f8_3.getD 1 []) (f8_3.getD 3 []) (f8_4.getD 6 []) 4 [1] && checkPairList (f8_3.getD 2 []) (f8_3.getD 4 []) (f8_4.getD 6 []) 2 [0,1] && checkPairList (f8_3.getD 3 []) (f8_3.getD 3 []) (f8_4.getD 6 []) 0 [0]
private theorem thmDom8_4_6 : chkDom8_4_6 = true := by decide
private def chkDom8_4_7 : Bool :=
  checkPairList (f8_3.getD 0 []) (f8_3.getD 1 []) (f8_4.getD 7 []) 7 [0] && checkPairList (f8_3.getD 1 []) (f8_3.getD 2 []) (f8_4.getD 7 []) 5 [1] && checkPairList (f8_3.getD 2 []) (f8_3.getD 3 []) (f8_4.getD 7 []) 3 [1] && checkPairList (f8_3.getD 3 []) (f8_3.getD 4 []) (f8_4.getD 7 []) 1 [0,1]
private theorem thmDom8_4_7 : chkDom8_4_7 = true := by decide
private def chkDom8_4_8 : Bool :=
  checkPairList (f8_3.getD 0 []) (f8_3.getD 0 []) (f8_4.getD 8 []) 8 [0] && checkPairList (f8_3.getD 1 []) (f8_3.getD 1 []) (f8_4.getD 8 []) 6 [1] && checkPairList (f8_3.getD 2 []) (f8_3.getD 2 []) (f8_4.getD 8 []) 4 [2] && checkPairList (f8_3.getD 3 []) (f8_3.getD 3 []) (f8_4.getD 8 []) 2 [1] && checkPairList (f8_3.getD 4 []) (f8_3.getD 4 []) (f8_4.getD 8 []) 0 [0,1,1,2]
private theorem thmDom8_4_8 : chkDom8_4_8 = true := by decide

private theorem stepDom8_4 (m a : ℕ) (hm : m ≤ 8) (ha : a ≤ m / 2) (hlo : m ≤ a + 8)
    (u : List ℕ) (hu : u ∈ f8_3.getD (min a (8 - a)) [])
    (v : List ℕ) (hv : v ∈ f8_3.getD (min (m - a) (8 - (m - a))) []) :
    ∃ w ∈ f8_4.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)) := by
  interval_cases m
  · have h := thmDom8_4_0
    simp only [chkDom8_4_0] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_4_1
    simp only [chkDom8_4_1] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_4_2
    simp only [chkDom8_4_2, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_4_3
    simp only [chkDom8_4_3, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_4_4
    simp only [chkDom8_4_4, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_4_5
    simp only [chkDom8_4_5, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_4_6
    simp only [chkDom8_4_6, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 3 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_4_7
    simp only [chkDom8_4_7, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 3 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_4_8
    simp only [chkDom8_4_8, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 4 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)

private def chkDom8_5_0 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 0 []) (f8_5.getD 0 []) 0 [0]
private theorem thmDom8_5_0 : chkDom8_5_0 = true := by decide
private def chkDom8_5_1 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 1 []) (f8_5.getD 1 []) 1 [0]
private theorem thmDom8_5_1 : chkDom8_5_1 = true := by decide
private def chkDom8_5_2 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 2 []) (f8_5.getD 2 []) 2 [0] && checkPairList (f8_4.getD 1 []) (f8_4.getD 1 []) (f8_5.getD 2 []) 0 [0]
private theorem thmDom8_5_2 : chkDom8_5_2 = true := by decide
private def chkDom8_5_3 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 3 []) (f8_5.getD 3 []) 3 [0] && checkPairList (f8_4.getD 1 []) (f8_4.getD 2 []) (f8_5.getD 3 []) 1 [0]
private theorem thmDom8_5_3 : chkDom8_5_3 = true := by decide
private def chkDom8_5_4 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 4 []) (f8_5.getD 4 []) 4 [0,1] && checkPairList (f8_4.getD 1 []) (f8_4.getD 3 []) (f8_5.getD 4 []) 2 [1] && checkPairList (f8_4.getD 2 []) (f8_4.getD 2 []) (f8_5.getD 4 []) 0 [0]
private theorem thmDom8_5_4 : chkDom8_5_4 = true := by decide
private def chkDom8_5_5 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 5 []) (f8_5.getD 5 []) 5 [0,1] && checkPairList (f8_4.getD 1 []) (f8_4.getD 4 []) (f8_5.getD 5 []) 3 [0,1] && checkPairList (f8_4.getD 2 []) (f8_4.getD 3 []) (f8_5.getD 5 []) 1 [0]
private theorem thmDom8_5_5 : chkDom8_5_5 = true := by decide
private def chkDom8_5_6 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 6 []) (f8_5.getD 6 []) 6 [0,1] && checkPairList (f8_4.getD 1 []) (f8_4.getD 5 []) (f8_5.getD 6 []) 4 [1,2] && checkPairList (f8_4.getD 2 []) (f8_4.getD 4 []) (f8_5.getD 6 []) 2 [0,1] && checkPairList (f8_4.getD 3 []) (f8_4.getD 3 []) (f8_5.getD 6 []) 0 [0]
private theorem thmDom8_5_6 : chkDom8_5_6 = true := by decide
private def chkDom8_5_7 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 7 []) (f8_5.getD 7 []) 7 [0,1] && checkPairList (f8_4.getD 1 []) (f8_4.getD 6 []) (f8_5.getD 7 []) 5 [1,2] && checkPairList (f8_4.getD 2 []) (f8_4.getD 5 []) (f8_5.getD 7 []) 3 [1,2] && checkPairList (f8_4.getD 3 []) (f8_4.getD 4 []) (f8_5.getD 7 []) 1 [0,1]
private theorem thmDom8_5_7 : chkDom8_5_7 = true := by decide
private def chkDom8_5_8 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 8 []) (f8_5.getD 8 []) 8 [0,1,2] && checkPairList (f8_4.getD 1 []) (f8_4.getD 7 []) (f8_5.getD 8 []) 6 [1,3] && checkPairList (f8_4.getD 2 []) (f8_4.getD 6 []) (f8_5.getD 8 []) 4 [2,3] && checkPairList (f8_4.getD 3 []) (f8_4.getD 5 []) (f8_5.getD 8 []) 2 [1,3] && checkPairList (f8_4.getD 4 []) (f8_4.getD 4 []) (f8_5.getD 8 []) 0 [0,1,1,2]
private theorem thmDom8_5_8 : chkDom8_5_8 = true := by decide
private def chkDom8_5_9 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 7 []) (f8_5.getD 9 []) 9 [0,1] && checkPairList (f8_4.getD 1 []) (f8_4.getD 8 []) (f8_5.getD 9 []) 7 [0,2,3] && checkPairList (f8_4.getD 2 []) (f8_4.getD 7 []) (f8_5.getD 9 []) 5 [1,3] && checkPairList (f8_4.getD 3 []) (f8_4.getD 6 []) (f8_5.getD 9 []) 3 [1,2] && checkPairList (f8_4.getD 4 []) (f8_4.getD 5 []) (f8_5.getD 9 []) 1 [0,1,1,3]
private theorem thmDom8_5_9 : chkDom8_5_9 = true := by decide
private def chkDom8_5_10 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 6 []) (f8_5.getD 10 []) 10 [0,1] && checkPairList (f8_4.getD 1 []) (f8_4.getD 7 []) (f8_5.getD 10 []) 8 [2,3] && checkPairList (f8_4.getD 2 []) (f8_4.getD 8 []) (f8_5.getD 10 []) 6 [0,3,4] && checkPairList (f8_4.getD 3 []) (f8_4.getD 7 []) (f8_5.getD 10 []) 4 [1,3] && checkPairList (f8_4.getD 4 []) (f8_4.getD 6 []) (f8_5.getD 10 []) 2 [0,2,1,3] && checkPairList (f8_4.getD 5 []) (f8_4.getD 5 []) (f8_5.getD 10 []) 0 [0,3,3,4]
private theorem thmDom8_5_10 : chkDom8_5_10 = true := by decide
private def chkDom8_5_11 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 5 []) (f8_5.getD 11 []) 11 [0,1] && checkPairList (f8_4.getD 1 []) (f8_4.getD 6 []) (f8_5.getD 11 []) 9 [2,3] && checkPairList (f8_4.getD 2 []) (f8_4.getD 7 []) (f8_5.getD 11 []) 7 [2,4] && checkPairList (f8_4.getD 3 []) (f8_4.getD 8 []) (f8_5.getD 11 []) 5 [0,3,4] && checkPairList (f8_4.getD 4 []) (f8_4.getD 7 []) (f8_5.getD 11 []) 3 [0,2,1,3] && checkPairList (f8_4.getD 5 []) (f8_4.getD 6 []) (f8_5.getD 11 []) 1 [0,2,2,4]
private theorem thmDom8_5_11 : chkDom8_5_11 = true := by decide
private def chkDom8_5_12 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 4 []) (f8_5.getD 12 []) 12 [0,1] && checkPairList (f8_4.getD 1 []) (f8_4.getD 5 []) (f8_5.getD 12 []) 10 [2,3] && checkPairList (f8_4.getD 2 []) (f8_4.getD 6 []) (f8_5.getD 12 []) 8 [4,5] && checkPairList (f8_4.getD 3 []) (f8_4.getD 7 []) (f8_5.getD 12 []) 6 [2,5] && checkPairList (f8_4.getD 4 []) (f8_4.getD 8 []) (f8_5.getD 12 []) 4 [0,2,4,1,3,5] && checkPairList (f8_4.getD 5 []) (f8_4.getD 7 []) (f8_5.getD 12 []) 2 [1,2,2,5] && checkPairList (f8_4.getD 6 []) (f8_4.getD 6 []) (f8_5.getD 12 []) 0 [0,2,2,4]
private theorem thmDom8_5_12 : chkDom8_5_12 = true := by decide
private def chkDom8_5_13 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 3 []) (f8_5.getD 13 []) 13 [0] && checkPairList (f8_4.getD 1 []) (f8_4.getD 4 []) (f8_5.getD 13 []) 11 [1,2] && checkPairList (f8_4.getD 2 []) (f8_4.getD 5 []) (f8_5.getD 13 []) 9 [3,4] && checkPairList (f8_4.getD 3 []) (f8_4.getD 6 []) (f8_5.getD 13 []) 7 [3,5] && checkPairList (f8_4.getD 4 []) (f8_4.getD 7 []) (f8_5.getD 13 []) 5 [1,3,2,4] && checkPairList (f8_4.getD 5 []) (f8_4.getD 8 []) (f8_5.getD 13 []) 3 [0,2,3,1,4,5] && checkPairList (f8_4.getD 6 []) (f8_4.getD 7 []) (f8_5.getD 13 []) 1 [0,1,1,3]
private theorem thmDom8_5_13 : chkDom8_5_13 = true := by decide
private def chkDom8_5_14 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 2 []) (f8_5.getD 14 []) 14 [0] && checkPairList (f8_4.getD 1 []) (f8_4.getD 3 []) (f8_5.getD 14 []) 12 [1] && checkPairList (f8_4.getD 2 []) (f8_4.getD 4 []) (f8_5.getD 14 []) 10 [2,3] && checkPairList (f8_4.getD 3 []) (f8_4.getD 5 []) (f8_5.getD 14 []) 8 [4,5] && checkPairList (f8_4.getD 4 []) (f8_4.getD 6 []) (f8_5.getD 14 []) 6 [2,4,3,5] && checkPairList (f8_4.getD 5 []) (f8_4.getD 7 []) (f8_5.getD 14 []) 4 [1,3,3,5] && checkPairList (f8_4.getD 6 []) (f8_4.getD 8 []) (f8_5.getD 14 []) 2 [0,1,2,1,3,4] && checkPairList (f8_4.getD 7 []) (f8_4.getD 7 []) (f8_5.getD 14 []) 0 [0,1,1,2]
private theorem thmDom8_5_14 : chkDom8_5_14 = true := by decide
private def chkDom8_5_15 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 1 []) (f8_5.getD 15 []) 15 [0] && checkPairList (f8_4.getD 1 []) (f8_4.getD 2 []) (f8_5.getD 15 []) 13 [1] && checkPairList (f8_4.getD 2 []) (f8_4.getD 3 []) (f8_5.getD 15 []) 11 [2] && checkPairList (f8_4.getD 3 []) (f8_4.getD 4 []) (f8_5.getD 15 []) 9 [3,4] && checkPairList (f8_4.getD 4 []) (f8_4.getD 5 []) (f8_5.getD 15 []) 7 [3,4,4,5] && checkPairList (f8_4.getD 5 []) (f8_4.getD 6 []) (f8_5.getD 15 []) 5 [2,4,4,5] && checkPairList (f8_4.getD 6 []) (f8_4.getD 7 []) (f8_5.getD 15 []) 3 [1,2,2,4] && checkPairList (f8_4.getD 7 []) (f8_4.getD 8 []) (f8_5.getD 15 []) 1 [0,1,2,1,2,3]
private theorem thmDom8_5_15 : chkDom8_5_15 = true := by decide
private def chkDom8_5_16 : Bool :=
  checkPairList (f8_4.getD 0 []) (f8_4.getD 0 []) (f8_5.getD 16 []) 16 [0] && checkPairList (f8_4.getD 1 []) (f8_4.getD 1 []) (f8_5.getD 16 []) 14 [1] && checkPairList (f8_4.getD 2 []) (f8_4.getD 2 []) (f8_5.getD 16 []) 12 [2] && checkPairList (f8_4.getD 3 []) (f8_4.getD 3 []) (f8_5.getD 16 []) 10 [3] && checkPairList (f8_4.getD 4 []) (f8_4.getD 4 []) (f8_5.getD 16 []) 8 [4,3,3,5] && checkPairList (f8_4.getD 5 []) (f8_4.getD 5 []) (f8_5.getD 16 []) 6 [3,5,5,6] && checkPairList (f8_4.getD 6 []) (f8_4.getD 6 []) (f8_5.getD 16 []) 4 [2,3,3,5] && checkPairList (f8_4.getD 7 []) (f8_4.getD 7 []) (f8_5.getD 16 []) 2 [1,2,2,3] && checkPairList (f8_4.getD 8 []) (f8_4.getD 8 []) (f8_5.getD 16 []) 0 [0,1,2,1,2,3,2,3,4]
private theorem thmDom8_5_16 : chkDom8_5_16 = true := by decide

private theorem stepDom8_5 (m a : ℕ) (hm : m ≤ 16) (ha : a ≤ m / 2) (hlo : m ≤ a + 16)
    (u : List ℕ) (hu : u ∈ f8_4.getD (min a (16 - a)) [])
    (v : List ℕ) (hv : v ∈ f8_4.getD (min (m - a) (16 - (m - a))) []) :
    ∃ w ∈ f8_5.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)) := by
  interval_cases m
  · have h := thmDom8_5_0
    simp only [chkDom8_5_0] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_5_1
    simp only [chkDom8_5_1] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_5_2
    simp only [chkDom8_5_2, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_5_3
    simp only [chkDom8_5_3, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_5_4
    simp only [chkDom8_5_4, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_5_5
    simp only [chkDom8_5_5, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_5_6
    simp only [chkDom8_5_6, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 3 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_5_7
    simp only [chkDom8_5_7, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 3 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_5_8
    simp only [chkDom8_5_8, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 4 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_5_9
    simp only [chkDom8_5_9, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 4 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_5_10
    simp only [chkDom8_5_10, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 5 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_5_11
    simp only [chkDom8_5_11, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 5 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_5_12
    simp only [chkDom8_5_12, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 6 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_5_13
    simp only [chkDom8_5_13, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 6 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_5_14
    simp only [chkDom8_5_14, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 7 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_5_15
    simp only [chkDom8_5_15, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 7 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_5_16
    simp only [chkDom8_5_16, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 8 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)

private def chkDom8_6_0 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 0 []) (f8_6.getD 0 []) 0 [0]
private theorem thmDom8_6_0 : chkDom8_6_0 = true := by decide
private def chkDom8_6_1 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 1 []) (f8_6.getD 1 []) 1 [0]
private theorem thmDom8_6_1 : chkDom8_6_1 = true := by decide
private def chkDom8_6_2 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 2 []) (f8_6.getD 2 []) 2 [0] && checkPairList (f8_5.getD 1 []) (f8_5.getD 1 []) (f8_6.getD 2 []) 0 [0]
private theorem thmDom8_6_2 : chkDom8_6_2 = true := by decide
private def chkDom8_6_3 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 3 []) (f8_6.getD 3 []) 3 [0] && checkPairList (f8_5.getD 1 []) (f8_5.getD 2 []) (f8_6.getD 3 []) 1 [0]
private theorem thmDom8_6_3 : chkDom8_6_3 = true := by decide
private def chkDom8_6_4 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 4 []) (f8_6.getD 4 []) 4 [0,1] && checkPairList (f8_5.getD 1 []) (f8_5.getD 3 []) (f8_6.getD 4 []) 2 [1] && checkPairList (f8_5.getD 2 []) (f8_5.getD 2 []) (f8_6.getD 4 []) 0 [0]
private theorem thmDom8_6_4 : chkDom8_6_4 = true := by decide
private def chkDom8_6_5 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 5 []) (f8_6.getD 5 []) 5 [0,1] && checkPairList (f8_5.getD 1 []) (f8_5.getD 4 []) (f8_6.getD 5 []) 3 [0,1] && checkPairList (f8_5.getD 2 []) (f8_5.getD 3 []) (f8_6.getD 5 []) 1 [0]
private theorem thmDom8_6_5 : chkDom8_6_5 = true := by decide
private def chkDom8_6_6 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 6 []) (f8_6.getD 6 []) 6 [0,1,2] && checkPairList (f8_5.getD 1 []) (f8_5.getD 5 []) (f8_6.getD 6 []) 4 [1,2] && checkPairList (f8_5.getD 2 []) (f8_5.getD 4 []) (f8_6.getD 6 []) 2 [0,1] && checkPairList (f8_5.getD 3 []) (f8_5.getD 3 []) (f8_6.getD 6 []) 0 [0]
private theorem thmDom8_6_6 : chkDom8_6_6 = true := by decide
private def chkDom8_6_7 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 7 []) (f8_6.getD 7 []) 7 [0,1,2] && checkPairList (f8_5.getD 1 []) (f8_5.getD 6 []) (f8_6.getD 7 []) 5 [1,2,3] && checkPairList (f8_5.getD 2 []) (f8_5.getD 5 []) (f8_6.getD 7 []) 3 [1,2] && checkPairList (f8_5.getD 3 []) (f8_5.getD 4 []) (f8_6.getD 7 []) 1 [0,1]
private theorem thmDom8_6_7 : chkDom8_6_7 = true := by decide
private def chkDom8_6_8 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 8 []) (f8_6.getD 8 []) 8 [0,1,2,3] && checkPairList (f8_5.getD 1 []) (f8_5.getD 7 []) (f8_6.getD 8 []) 6 [1,3,4] && checkPairList (f8_5.getD 2 []) (f8_5.getD 6 []) (f8_6.getD 8 []) 4 [2,3,4] && checkPairList (f8_5.getD 3 []) (f8_5.getD 5 []) (f8_6.getD 8 []) 2 [1,3] && checkPairList (f8_5.getD 4 []) (f8_5.getD 4 []) (f8_6.getD 8 []) 0 [0,1,1,2]
private theorem thmDom8_6_8 : chkDom8_6_8 = true := by decide
private def chkDom8_6_9 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 9 []) (f8_6.getD 9 []) 9 [0,1,2,3] && checkPairList (f8_5.getD 1 []) (f8_5.getD 8 []) (f8_6.getD 9 []) 7 [0,2,3,4] && checkPairList (f8_5.getD 2 []) (f8_5.getD 7 []) (f8_6.getD 9 []) 5 [1,3,4] && checkPairList (f8_5.getD 3 []) (f8_5.getD 6 []) (f8_6.getD 9 []) 3 [1,2,4] && checkPairList (f8_5.getD 4 []) (f8_5.getD 5 []) (f8_6.getD 9 []) 1 [0,1,1,3]
private theorem thmDom8_6_9 : chkDom8_6_9 = true := by decide
private def chkDom8_6_10 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 10 []) (f8_6.getD 10 []) 10 [0,1,2,3,4] && checkPairList (f8_5.getD 1 []) (f8_5.getD 9 []) (f8_6.getD 10 []) 8 [2,3,5,6] && checkPairList (f8_5.getD 2 []) (f8_5.getD 8 []) (f8_6.getD 10 []) 6 [0,3,4,6] && checkPairList (f8_5.getD 3 []) (f8_5.getD 7 []) (f8_6.getD 10 []) 4 [1,3,5] && checkPairList (f8_5.getD 4 []) (f8_5.getD 6 []) (f8_6.getD 10 []) 2 [0,2,3,1,3,6] && checkPairList (f8_5.getD 5 []) (f8_5.getD 5 []) (f8_6.getD 10 []) 0 [0,3,3,4]
private theorem thmDom8_6_10 : chkDom8_6_10 = true := by decide
private def chkDom8_6_11 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 11 []) (f8_6.getD 11 []) 11 [0,1,2,3,4] && checkPairList (f8_5.getD 1 []) (f8_5.getD 10 []) (f8_6.getD 11 []) 9 [2,3,5,6,7] && checkPairList (f8_5.getD 2 []) (f8_5.getD 9 []) (f8_6.getD 11 []) 7 [2,4,6,7] && checkPairList (f8_5.getD 3 []) (f8_5.getD 8 []) (f8_6.getD 11 []) 5 [0,3,4,6] && checkPairList (f8_5.getD 4 []) (f8_5.getD 7 []) (f8_6.getD 11 []) 3 [0,2,5,1,3,6] && checkPairList (f8_5.getD 5 []) (f8_5.getD 6 []) (f8_6.getD 11 []) 1 [0,2,4,2,4,7]
private theorem thmDom8_6_11 : chkDom8_6_11 = true := by decide
private def chkDom8_6_12 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 12 []) (f8_6.getD 12 []) 12 [0,1,2,3,4,5] && checkPairList (f8_5.getD 1 []) (f8_5.getD 11 []) (f8_6.getD 12 []) 10 [2,3,6,7,8] && checkPairList (f8_5.getD 2 []) (f8_5.getD 10 []) (f8_6.getD 12 []) 8 [4,5,6,8,9] && checkPairList (f8_5.getD 3 []) (f8_5.getD 9 []) (f8_6.getD 12 []) 6 [2,5,7,8] && checkPairList (f8_5.getD 4 []) (f8_5.getD 8 []) (f8_6.getD 12 []) 4 [0,2,4,6,1,3,5,7] && checkPairList (f8_5.getD 5 []) (f8_5.getD 7 []) (f8_6.getD 12 []) 2 [1,2,6,2,5,8] && checkPairList (f8_5.getD 6 []) (f8_5.getD 6 []) (f8_6.getD 12 []) 0 [0,2,4,2,4,8,4,8,9]
private theorem thmDom8_6_12 : chkDom8_6_12 = true := by decide
private def chkDom8_6_13 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 13 []) (f8_6.getD 13 []) 13 [0,1,2,3,4,5] && checkPairList (f8_5.getD 1 []) (f8_5.getD 12 []) (f8_6.getD 13 []) 11 [1,2,6,7,8,9] && checkPairList (f8_5.getD 2 []) (f8_5.getD 11 []) (f8_6.getD 13 []) 9 [3,4,8,9,10] && checkPairList (f8_5.getD 3 []) (f8_5.getD 10 []) (f8_6.getD 13 []) 7 [3,5,6,9,10] && checkPairList (f8_5.getD 4 []) (f8_5.getD 9 []) (f8_6.getD 13 []) 5 [1,3,6,8,2,4,7,9] && checkPairList (f8_5.getD 5 []) (f8_5.getD 8 []) (f8_6.getD 13 []) 3 [0,2,3,6,1,4,5,9] && checkPairList (f8_5.getD 6 []) (f8_5.getD 7 []) (f8_6.getD 13 []) 1 [0,1,3,1,3,8,3,8,10]
private theorem thmDom8_6_13 : chkDom8_6_13 = true := by decide
private def chkDom8_6_14 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 14 []) (f8_6.getD 14 []) 14 [0,1,2,3,4,5] && checkPairList (f8_5.getD 1 []) (f8_5.getD 13 []) (f8_6.getD 14 []) 12 [1,6,7,8,9,10] && checkPairList (f8_5.getD 2 []) (f8_5.getD 12 []) (f8_6.getD 14 []) 10 [2,3,8,9,11,12] && checkPairList (f8_5.getD 3 []) (f8_5.getD 11 []) (f8_6.getD 14 []) 8 [4,5,8,10,12] && checkPairList (f8_5.getD 4 []) (f8_5.getD 10 []) (f8_6.getD 14 []) 6 [2,4,6,8,11,3,5,7,9,12] && checkPairList (f8_5.getD 5 []) (f8_5.getD 9 []) (f8_6.getD 14 []) 4 [1,3,7,8,3,5,9,10] && checkPairList (f8_5.getD 6 []) (f8_5.getD 8 []) (f8_6.getD 14 []) 2 [0,1,2,6,1,3,4,8,1,8,8,12] && checkPairList (f8_5.getD 7 []) (f8_5.getD 7 []) (f8_6.getD 14 []) 0 [0,1,2,1,2,8,2,8,11]
private theorem thmDom8_6_14 : chkDom8_6_14 = true := by decide
private def chkDom8_6_15 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 15 []) (f8_6.getD 15 []) 15 [0,1,2,3,4,5] && checkPairList (f8_5.getD 1 []) (f8_5.getD 14 []) (f8_6.getD 15 []) 13 [1,6,7,8,9,10] && checkPairList (f8_5.getD 2 []) (f8_5.getD 13 []) (f8_6.getD 15 []) 11 [2,7,8,11,12,13] && checkPairList (f8_5.getD 3 []) (f8_5.getD 12 []) (f8_6.getD 15 []) 9 [3,4,9,10,11,13] && checkPairList (f8_5.getD 4 []) (f8_5.getD 11 []) (f8_6.getD 15 []) 7 [3,4,7,9,11,4,5,8,10,12] && checkPairList (f8_5.getD 5 []) (f8_5.getD 10 []) (f8_6.getD 15 []) 5 [2,4,6,8,11,4,5,8,10,13] && checkPairList (f8_5.getD 6 []) (f8_5.getD 9 []) (f8_6.getD 15 []) 3 [1,2,6,7,2,4,8,9,4,8,12,13] && checkPairList (f8_5.getD 7 []) (f8_5.getD 8 []) (f8_6.getD 15 []) 1 [0,1,2,2,1,2,3,7,1,7,7,11]
private theorem thmDom8_6_15 : chkDom8_6_15 = true := by decide
private def chkDom8_6_16 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 16 []) (f8_6.getD 16 []) 16 [0,1,2,3,4,5,6] && checkPairList (f8_5.getD 1 []) (f8_5.getD 15 []) (f8_6.getD 16 []) 14 [1,7,8,9,10,11] && checkPairList (f8_5.getD 2 []) (f8_5.getD 14 []) (f8_6.getD 16 []) 12 [2,8,12,13,14,15] && checkPairList (f8_5.getD 3 []) (f8_5.getD 13 []) (f8_6.getD 16 []) 10 [3,9,10,14,15,16] && checkPairList (f8_5.getD 4 []) (f8_5.getD 12 []) (f8_6.getD 16 []) 8 [4,3,9,10,12,14,3,5,10,11,13,15] && checkPairList (f8_5.getD 5 []) (f8_5.getD 11 []) (f8_6.getD 16 []) 6 [3,5,8,10,13,5,6,10,11,15] && checkPairList (f8_5.getD 6 []) (f8_5.getD 10 []) (f8_6.getD 16 []) 4 [2,3,7,8,12,3,5,8,10,14,5,10,10,15,16] && checkPairList (f8_5.getD 7 []) (f8_5.getD 9 []) (f8_6.getD 16 []) 2 [1,2,7,3,2,3,8,9,3,8,13,14] && checkPairList (f8_5.getD 8 []) (f8_5.getD 8 []) (f8_6.getD 16 []) 0 [0,1,2,2,1,2,3,8,2,3,4,9,2,8,9,12]
private theorem thmDom8_6_16 : chkDom8_6_16 = true := by decide
private def chkDom8_6_17 : Bool :=
  checkPairList (f8_5.getD 0 []) (f8_5.getD 15 []) (f8_6.getD 17 []) 17 [0,1,2,3,4,5] && checkPairList (f8_5.getD 1 []) (f8_5.getD 16 []) (f8_6.getD 17 []) 15 [0,6,7,8,9,10,11] && checkPairList (f8_5.getD 2 []) (f8_5.getD 15 []) (f8_6.getD 17 []) 13 [1,7,12,13,14,15] && checkPairList (f8_5.getD 3 []) (f8_5.getD 14 []) (f8_6.getD 17 []) 11 [2,8,13,14,16,17] && checkPairList (f8_5.getD 4 []) (f8_5.getD 13 []) (f8_6.getD 17 []) 9 [3,9,8,13,14,16,4,8,10,14,15,17] && checkPairList (f8_5.getD 5 []) (f8_5.getD 12 []) (f8_6.getD 17 []) 7 [3,4,8,10,12,14,4,5,10,11,14,15] && checkPairList (f8_5.getD 6 []) (f8_5.getD 11 []) (f8_6.getD 17 []) 5 [2,4,7,8,12,4,5,8,10,14,5,10,10,15,17] && checkPairList (f8_5.getD 7 []) (f8_5.getD 10 []) (f8_6.getD 17 []) 3 [1,2,6,7,8,2,4,7,8,13,4,8,8,14,16] && checkPairList (f8_5.getD 8 []) (f8_5.getD 9 []) (f8_6.getD 17 []) 1 [0,1,1,2,1,2,7,8,2,3,8,9,2,8,12,13]
private theorem thmDom8_6_17 : chkDom8_6_17 = true := by decide

private theorem stepDom8_6 (m a : ℕ) (hm : m ≤ 17) (ha : a ≤ m / 2) (hlo : m ≤ a + 32)
    (u : List ℕ) (hu : u ∈ f8_5.getD (min a (32 - a)) [])
    (v : List ℕ) (hv : v ∈ f8_5.getD (min (m - a) (32 - (m - a))) []) :
    ∃ w ∈ f8_6.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)) := by
  interval_cases m
  · have h := thmDom8_6_0
    simp only [chkDom8_6_0] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_1
    simp only [chkDom8_6_1] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_2
    simp only [chkDom8_6_2, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_3
    simp only [chkDom8_6_3, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_4
    simp only [chkDom8_6_4, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_5
    simp only [chkDom8_6_5, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_6
    simp only [chkDom8_6_6, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 3 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_7
    simp only [chkDom8_6_7, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 3 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_8
    simp only [chkDom8_6_8, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 4 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_9
    simp only [chkDom8_6_9, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 4 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_10
    simp only [chkDom8_6_10, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 5 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_11
    simp only [chkDom8_6_11, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 5 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_12
    simp only [chkDom8_6_12, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 6 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_13
    simp only [chkDom8_6_13, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 6 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_14
    simp only [chkDom8_6_14, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 7 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_15
    simp only [chkDom8_6_15, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 7 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_16
    simp only [chkDom8_6_16, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 8 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_6_17
    simp only [chkDom8_6_17, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 8 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)

private def chkDom8_7_0 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 0 []) (f8_7.getD 0 []) 0 [0]
private theorem thmDom8_7_0 : chkDom8_7_0 = true := by decide
private def chkDom8_7_1 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 1 []) (f8_7.getD 1 []) 1 [0]
private theorem thmDom8_7_1 : chkDom8_7_1 = true := by decide
private def chkDom8_7_2 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 2 []) (f8_7.getD 2 []) 2 [0] && checkPairList (f8_6.getD 1 []) (f8_6.getD 1 []) (f8_7.getD 2 []) 0 [0]
private theorem thmDom8_7_2 : chkDom8_7_2 = true := by decide
private def chkDom8_7_3 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 3 []) (f8_7.getD 3 []) 3 [0] && checkPairList (f8_6.getD 1 []) (f8_6.getD 2 []) (f8_7.getD 3 []) 1 [0]
private theorem thmDom8_7_3 : chkDom8_7_3 = true := by decide
private def chkDom8_7_4 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 4 []) (f8_7.getD 4 []) 4 [0,1] && checkPairList (f8_6.getD 1 []) (f8_6.getD 3 []) (f8_7.getD 4 []) 2 [1] && checkPairList (f8_6.getD 2 []) (f8_6.getD 2 []) (f8_7.getD 4 []) 0 [0]
private theorem thmDom8_7_4 : chkDom8_7_4 = true := by decide
private def chkDom8_7_5 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 5 []) (f8_7.getD 5 []) 5 [0,1] && checkPairList (f8_6.getD 1 []) (f8_6.getD 4 []) (f8_7.getD 5 []) 3 [0,1] && checkPairList (f8_6.getD 2 []) (f8_6.getD 3 []) (f8_7.getD 5 []) 1 [0]
private theorem thmDom8_7_5 : chkDom8_7_5 = true := by decide
private def chkDom8_7_6 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 6 []) (f8_7.getD 6 []) 6 [0,1,2] && checkPairList (f8_6.getD 1 []) (f8_6.getD 5 []) (f8_7.getD 6 []) 4 [1,2] && checkPairList (f8_6.getD 2 []) (f8_6.getD 4 []) (f8_7.getD 6 []) 2 [0,1] && checkPairList (f8_6.getD 3 []) (f8_6.getD 3 []) (f8_7.getD 6 []) 0 [0]
private theorem thmDom8_7_6 : chkDom8_7_6 = true := by decide
private def chkDom8_7_7 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 7 []) (f8_7.getD 7 []) 7 [0,1,2,3] && checkPairList (f8_6.getD 1 []) (f8_6.getD 6 []) (f8_7.getD 7 []) 5 [1,2,3] && checkPairList (f8_6.getD 2 []) (f8_6.getD 5 []) (f8_7.getD 7 []) 3 [1,2] && checkPairList (f8_6.getD 3 []) (f8_6.getD 4 []) (f8_7.getD 7 []) 1 [0,1]
private theorem thmDom8_7_7 : chkDom8_7_7 = true := by decide
private def chkDom8_7_8 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 8 []) (f8_7.getD 8 []) 8 [0,1,2,3,4] && checkPairList (f8_6.getD 1 []) (f8_6.getD 7 []) (f8_7.getD 8 []) 6 [1,3,4,5] && checkPairList (f8_6.getD 2 []) (f8_6.getD 6 []) (f8_7.getD 8 []) 4 [2,3,4] && checkPairList (f8_6.getD 3 []) (f8_6.getD 5 []) (f8_7.getD 8 []) 2 [1,3] && checkPairList (f8_6.getD 4 []) (f8_6.getD 4 []) (f8_7.getD 8 []) 0 [0,1,1,2]
private theorem thmDom8_7_8 : chkDom8_7_8 = true := by decide
private def chkDom8_7_9 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 9 []) (f8_7.getD 9 []) 9 [0,1,2,3,4] && checkPairList (f8_6.getD 1 []) (f8_6.getD 8 []) (f8_7.getD 9 []) 7 [0,2,3,4,5] && checkPairList (f8_6.getD 2 []) (f8_6.getD 7 []) (f8_7.getD 9 []) 5 [1,3,4,5] && checkPairList (f8_6.getD 3 []) (f8_6.getD 6 []) (f8_7.getD 9 []) 3 [1,2,4] && checkPairList (f8_6.getD 4 []) (f8_6.getD 5 []) (f8_7.getD 9 []) 1 [0,1,1,3]
private theorem thmDom8_7_9 : chkDom8_7_9 = true := by decide
private def chkDom8_7_10 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 10 []) (f8_7.getD 10 []) 10 [0,1,2,3,4,5,6] && checkPairList (f8_6.getD 1 []) (f8_6.getD 9 []) (f8_7.getD 10 []) 8 [2,3,5,6,7] && checkPairList (f8_6.getD 2 []) (f8_6.getD 8 []) (f8_7.getD 10 []) 6 [0,3,4,6,7] && checkPairList (f8_6.getD 3 []) (f8_6.getD 7 []) (f8_7.getD 10 []) 4 [1,3,5,7] && checkPairList (f8_6.getD 4 []) (f8_6.getD 6 []) (f8_7.getD 10 []) 2 [0,2,3,1,3,6] && checkPairList (f8_6.getD 5 []) (f8_6.getD 5 []) (f8_7.getD 10 []) 0 [0,3,3,4]
private theorem thmDom8_7_10 : chkDom8_7_10 = true := by decide
private def chkDom8_7_11 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 11 []) (f8_7.getD 11 []) 11 [0,1,2,3,4,5,6,7] && checkPairList (f8_6.getD 1 []) (f8_6.getD 10 []) (f8_7.getD 11 []) 9 [2,3,5,6,7,8,9] && checkPairList (f8_6.getD 2 []) (f8_6.getD 9 []) (f8_7.getD 11 []) 7 [2,4,6,7,9] && checkPairList (f8_6.getD 3 []) (f8_6.getD 8 []) (f8_7.getD 11 []) 5 [0,3,4,6,8] && checkPairList (f8_6.getD 4 []) (f8_6.getD 7 []) (f8_7.getD 11 []) 3 [0,2,5,6,1,3,6,9] && checkPairList (f8_6.getD 5 []) (f8_6.getD 6 []) (f8_7.getD 11 []) 1 [0,2,4,2,4,7]
private theorem thmDom8_7_11 : chkDom8_7_11 = true := by decide
private def chkDom8_7_12 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 12 []) (f8_7.getD 12 []) 12 [0,1,2,3,4,5,6,7,8,9] && checkPairList (f8_6.getD 1 []) (f8_6.getD 11 []) (f8_7.getD 12 []) 10 [2,3,6,7,8,10,11,12] && checkPairList (f8_6.getD 2 []) (f8_6.getD 10 []) (f8_7.getD 12 []) 8 [4,5,6,8,9,11,12] && checkPairList (f8_6.getD 3 []) (f8_6.getD 9 []) (f8_7.getD 12 []) 6 [2,5,7,8,11] && checkPairList (f8_6.getD 4 []) (f8_6.getD 8 []) (f8_7.getD 12 []) 4 [0,2,4,6,10,1,3,5,7,11] && checkPairList (f8_6.getD 5 []) (f8_6.getD 7 []) (f8_7.getD 12 []) 2 [1,2,6,8,2,5,8,12] && checkPairList (f8_6.getD 6 []) (f8_6.getD 6 []) (f8_7.getD 12 []) 0 [0,2,4,2,4,8,4,8,9]
private theorem thmDom8_7_12 : chkDom8_7_12 = true := by decide
private def chkDom8_7_13 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 13 []) (f8_7.getD 13 []) 13 [0,1,2,3,4,5,6,7,8,9,10] && checkPairList (f8_6.getD 1 []) (f8_6.getD 12 []) (f8_7.getD 13 []) 11 [1,2,6,7,8,9,11,12,13,14] && checkPairList (f8_6.getD 2 []) (f8_6.getD 11 []) (f8_7.getD 13 []) 9 [3,4,8,9,10,11,13,14] && checkPairList (f8_6.getD 3 []) (f8_6.getD 10 []) (f8_7.getD 13 []) 7 [3,5,6,9,10,12,13] && checkPairList (f8_6.getD 4 []) (f8_6.getD 9 []) (f8_7.getD 13 []) 5 [1,3,6,8,11,2,4,7,9,12] && checkPairList (f8_6.getD 5 []) (f8_6.getD 8 []) (f8_7.getD 13 []) 3 [0,2,3,6,11,1,4,5,9,13] && checkPairList (f8_6.getD 6 []) (f8_6.getD 7 []) (f8_7.getD 13 []) 1 [0,1,3,8,1,3,8,10,3,8,10,14]
private theorem thmDom8_7_13 : chkDom8_7_13 = true := by decide
private def chkDom8_7_14 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 14 []) (f8_7.getD 14 []) 14 [0,1,2,3,4,5,6,7,8,9,10,11,12] && checkPairList (f8_6.getD 1 []) (f8_6.getD 13 []) (f8_7.getD 14 []) 12 [1,6,7,8,9,10,13,14,15,16,17] && checkPairList (f8_6.getD 2 []) (f8_6.getD 12 []) (f8_7.getD 14 []) 10 [2,3,8,9,11,12,15,16,17,18] && checkPairList (f8_6.getD 3 []) (f8_6.getD 11 []) (f8_7.getD 14 []) 8 [4,5,8,10,12,13,16,17] && checkPairList (f8_6.getD 4 []) (f8_6.getD 10 []) (f8_7.getD 14 []) 6 [2,4,6,8,11,13,15,3,5,7,9,12,14,16] && checkPairList (f8_6.getD 5 []) (f8_6.getD 9 []) (f8_7.getD 14 []) 4 [1,3,7,8,13,3,5,9,10,16] && checkPairList (f8_6.getD 6 []) (f8_6.getD 8 []) (f8_7.getD 14 []) 2 [0,1,2,6,8,1,3,4,8,15,1,8,8,12,17] && checkPairList (f8_6.getD 7 []) (f8_6.getD 7 []) (f8_7.getD 14 []) 0 [0,1,2,8,1,2,8,11,2,8,11,17,8,11,17,18]
private theorem thmDom8_7_14 : chkDom8_7_14 = true := by decide
private def chkDom8_7_15 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 15 []) (f8_7.getD 15 []) 15 [0,1,2,3,4,5,6,7,8,9,10,11,12,13] && checkPairList (f8_6.getD 1 []) (f8_6.getD 14 []) (f8_7.getD 15 []) 13 [1,6,7,8,9,10,14,15,16,17,18,19,20] && checkPairList (f8_6.getD 2 []) (f8_6.getD 13 []) (f8_7.getD 15 []) 11 [2,7,8,11,12,13,16,17,19,20,21] && checkPairList (f8_6.getD 3 []) (f8_6.getD 12 []) (f8_7.getD 15 []) 9 [3,4,9,10,11,13,16,18,20,21] && checkPairList (f8_6.getD 4 []) (f8_6.getD 11 []) (f8_7.getD 15 []) 7 [3,4,7,9,11,14,16,19,4,5,8,10,12,15,17,20] && checkPairList (f8_6.getD 5 []) (f8_6.getD 10 []) (f8_7.getD 15 []) 5 [2,4,6,8,11,15,16,4,5,8,10,13,17,18] && checkPairList (f8_6.getD 6 []) (f8_6.getD 9 []) (f8_7.getD 15 []) 3 [1,2,6,7,14,2,4,8,9,16,4,8,12,13,20] && checkPairList (f8_6.getD 7 []) (f8_6.getD 8 []) (f8_7.getD 15 []) 1 [0,1,2,2,7,1,2,3,7,11,1,7,7,11,19,2,11,11,19,21]
private theorem thmDom8_7_15 : chkDom8_7_15 = true := by decide
private def chkDom8_7_16 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 16 []) (f8_7.getD 16 []) 16 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] && checkPairList (f8_6.getD 1 []) (f8_6.getD 15 []) (f8_7.getD 16 []) 14 [1,7,8,9,10,11,17,18,19,20,21,22,23,24] && checkPairList (f8_6.getD 2 []) (f8_6.getD 14 []) (f8_7.getD 16 []) 12 [2,8,12,13,14,15,18,19,22,23,24,25,26] && checkPairList (f8_6.getD 3 []) (f8_6.getD 13 []) (f8_7.getD 16 []) 10 [3,9,10,14,15,16,20,21,22,24,26] && checkPairList (f8_6.getD 4 []) (f8_6.getD 12 []) (f8_7.getD 16 []) 8 [4,3,9,10,12,14,18,20,22,25,3,5,10,11,13,15,19,21,23,26] && checkPairList (f8_6.getD 5 []) (f8_6.getD 11 []) (f8_7.getD 16 []) 6 [3,5,8,10,13,17,19,22,5,6,10,11,15,19,21,24] && checkPairList (f8_6.getD 6 []) (f8_6.getD 10 []) (f8_7.getD 16 []) 4 [2,3,7,8,12,17,18,3,5,8,10,14,19,20,5,10,10,15,16,23,24] && checkPairList (f8_6.getD 7 []) (f8_6.getD 9 []) (f8_7.getD 16 []) 2 [1,2,7,3,8,2,3,8,9,18,3,8,13,14,22,8,13,22,22,26] && checkPairList (f8_6.getD 8 []) (f8_6.getD 8 []) (f8_7.getD 16 []) 0 [0,1,2,2,2,1,2,3,8,12,2,3,4,9,12,2,8,9,12,22,2,12,12,22,25]
private theorem thmDom8_7_16 : chkDom8_7_16 = true := by decide
private def chkDom8_7_17 : Bool :=
  checkPairList (f8_6.getD 0 []) (f8_6.getD 17 []) (f8_7.getD 17 []) 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] && checkPairList (f8_6.getD 1 []) (f8_6.getD 16 []) (f8_7.getD 17 []) 15 [0,6,7,8,9,10,11,18,19,20,21,22,23,24,25,26,27] && checkPairList (f8_6.getD 2 []) (f8_6.getD 15 []) (f8_7.getD 17 []) 13 [1,7,12,13,14,15,19,23,24,25,26,28,29,30] && checkPairList (f8_6.getD 3 []) (f8_6.getD 14 []) (f8_7.getD 17 []) 11 [2,8,13,14,16,17,20,21,25,26,27,28,30] && checkPairList (f8_6.getD 4 []) (f8_6.getD 13 []) (f8_7.getD 17 []) 9 [3,9,8,13,14,16,20,21,23,25,28,4,8,10,14,15,17,21,22,24,26,29] && checkPairList (f8_6.getD 5 []) (f8_6.getD 12 []) (f8_7.getD 17 []) 7 [3,4,8,10,12,14,19,21,24,28,4,5,10,11,14,15,21,22,26,30] && checkPairList (f8_6.getD 6 []) (f8_6.getD 11 []) (f8_7.getD 17 []) 5 [2,4,7,8,12,18,19,23,4,5,8,10,14,19,21,25,5,10,10,15,17,21,26,27] && checkPairList (f8_6.getD 7 []) (f8_6.getD 10 []) (f8_7.getD 17 []) 3 [1,2,6,7,8,18,8,2,4,7,8,13,19,20,4,8,8,14,16,24,25,8,14,14,24,25,29,30] && checkPairList (f8_6.getD 8 []) (f8_6.getD 9 []) (f8_7.getD 17 []) 1 [0,1,1,2,2,1,2,7,8,12,2,3,8,9,13,2,8,12,13,23,7,12,23,23,28]
private theorem thmDom8_7_17 : chkDom8_7_17 = true := by decide

private theorem stepDom8_7 (m a : ℕ) (hm : m ≤ 17) (ha : a ≤ m / 2) (hlo : m ≤ a + 64)
    (u : List ℕ) (hu : u ∈ f8_6.getD (min a (64 - a)) [])
    (v : List ℕ) (hv : v ∈ f8_6.getD (min (m - a) (64 - (m - a))) []) :
    ∃ w ∈ f8_7.getD m [], Dominates w (insertDesc (addVec u v) (m - 2 * a)) := by
  interval_cases m
  · have h := thmDom8_7_0
    simp only [chkDom8_7_0] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_1
    simp only [chkDom8_7_1] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 0 := by omega
    interval_cases a
    · simpa using checkPairList_sound h u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_2
    simp only [chkDom8_7_2, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_3
    simp only [chkDom8_7_3, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 1 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_4
    simp only [chkDom8_7_4, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_5
    simp only [chkDom8_7_5, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 2 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_6
    simp only [chkDom8_7_6, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 3 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_7
    simp only [chkDom8_7_7, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 3 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_8
    simp only [chkDom8_7_8, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 4 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_9
    simp only [chkDom8_7_9, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 4 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_10
    simp only [chkDom8_7_10, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 5 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_11
    simp only [chkDom8_7_11, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 5 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_12
    simp only [chkDom8_7_12, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 6 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_13
    simp only [chkDom8_7_13, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 6 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_14
    simp only [chkDom8_7_14, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 7 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_15
    simp only [chkDom8_7_15, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 7 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_16
    simp only [chkDom8_7_16, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 8 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)
  · have h := thmDom8_7_17
    simp only [chkDom8_7_17, Bool.and_eq_true] at h
    have hmin : 0 ≤ a := by omega
    have hmax : a ≤ 8 := by omega
    interval_cases a
    · simpa using checkPairList_sound h.1.1.1.1.1.1.1.1 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.1.2 u (by simpa using hu) v (by simpa using hv)
    · simpa using checkPairList_sound h.2 u (by simpa using hu) v (by simpa using hv)

private theorem dim8_dom_0 (S : Finset (SignVec 0)) (_ : S.card ≤ 0) :
    ∃ u ∈ f8_0.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) := by
  have hc : S.card = 0 := by omega
  rw [hc]
  refine ⟨[], by decide, ?_⟩
  simp [Dominates, prefixSums, prefixSumsAux, sortDesc, absList]

private theorem dim8_dom_1 (S : Finset (SignVec 1)) (hS : S.card ≤ 1) :
    ∃ u ∈ f8_1.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) :=
  cube_dom_step_compl (d := 0) (lim := 1) (prevLim := 0)
    f8_0_valid (fun m a hm ha hlo => stepDom8_1 m a hm ha hlo)
    dim8_dom_0 (fun k hk => by omega) S hS

private theorem dim8_dom_2 (S : Finset (SignVec 2)) (hS : S.card ≤ 2) :
    ∃ u ∈ f8_2.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) :=
  cube_dom_step_compl (d := 1) (lim := 2) (prevLim := 1)
    f8_1_valid (fun m a hm ha hlo => stepDom8_2 m a hm ha hlo)
    dim8_dom_1 (fun k hk => by omega) S hS

private theorem dim8_dom_3 (S : Finset (SignVec 3)) (hS : S.card ≤ 4) :
    ∃ u ∈ f8_3.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) :=
  cube_dom_step_compl (d := 2) (lim := 4) (prevLim := 2)
    f8_2_valid (fun m a hm ha hlo => stepDom8_3 m a hm ha hlo)
    dim8_dom_2 (fun k hk => by omega) S hS

private theorem dim8_dom_4 (S : Finset (SignVec 4)) (hS : S.card ≤ 8) :
    ∃ u ∈ f8_4.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) :=
  cube_dom_step_compl (d := 3) (lim := 8) (prevLim := 4)
    f8_3_valid (fun m a hm ha hlo => stepDom8_4 m a hm ha hlo)
    dim8_dom_3 (fun k hk => by omega) S hS

private theorem dim8_dom_5 (S : Finset (SignVec 5)) (hS : S.card ≤ 16) :
    ∃ u ∈ f8_5.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) :=
  cube_dom_step_compl (d := 4) (lim := 16) (prevLim := 8)
    f8_4_valid (fun m a hm ha hlo => stepDom8_5 m a hm ha hlo)
    dim8_dom_4 (fun k hk => by omega) S hS

private theorem dim8_dom_6 (S : Finset (SignVec 6)) (hS : S.card ≤ 17) :
    ∃ u ∈ f8_6.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) :=
  cube_dom_step_compl (d := 5) (lim := 17) (prevLim := 16)
    f8_5_valid (fun m a hm ha hlo => stepDom8_6 m a hm ha hlo)
    dim8_dom_5 (fun k hk => by omega) S hS

private theorem dim8_dom_7 (S : Finset (SignVec 7)) (hS : S.card ≤ 17) :
    ∃ u ∈ f8_7.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))) := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have h0_le : S₀.card ≤ 17 := by omega
  have h1_le : S₁.card ≤ 17 := by omega
  have h1_eq : S₁.card = S.card - S₀.card := by omega
  rcases dim8_dom_6 S₀ h0_le with ⟨u, hu, hdom0⟩
  rcases dim8_dom_6 S₁ h1_le with ⟨v, hv, hdom1⟩
  have hu_v := checkFrontierValid_sound f8_6_valid S₀.card u hu
  have hv_v := checkFrontierValid_sound f8_6_valid S₁.card v hv
  have h0_min : min S₀.card (64 - S₀.card) = S₀.card := min_eq_left (by omega)
  have h1_min : min (S.card - S₀.card) (64 - (S.card - S₀.card)) = S₁.card := by omega
  have hu' : u ∈ f8_6.getD (min S₀.card (64 - S₀.card)) [] := by rwa [h0_min]
  have hv' : v ∈ f8_6.getD (min (S.card - S₀.card) (64 - (S.card - S₀.card))) [] := by rwa [h1_min]
  rcases stepDom8_7 S.card S₀.card hS (by omega) (by omega) u hu' v hv' with ⟨w, hw, hw_dom⟩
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

private theorem normSq_le_of_dom_frontier {d m bound : ℕ} {f : List (List (List ℕ))}
    (hvalid : checkFrontierValid d f = true)
    (hbound : (f.getD m []).all (fun u => decide (listNormSq u ≤ bound)) = true)
    (S : Finset (SignVec d)) (hS : S.card = m)
    (hdom : ∃ u ∈ f.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S)))) :
    listNormSq (absList (subsetSumInt S)) ≤ bound := by
  rcases hdom with ⟨u, hu, hdu⟩
  have huv := checkFrontierValid_sound hvalid S.card u hu
  have hsq := listNormSq_le_of_dominates huv.2 (sortDesc_pairwise _) hdu
  rw [sortDesc_normSq] at hsq
  simp only [List.all_eq_true, decide_eq_true_eq] at hbound
  rw [hS] at hu
  exact hsq.trans (hbound u hu)

private lemma dim8_dom_compl {d lim : ℕ} {f : List (List (List ℕ))}
    (hdom : ∀ S : Finset (SignVec d), S.card ≤ lim →
      ∃ u ∈ f.getD S.card [], Dominates u (sortDesc (absList (subsetSumInt S))))
    (hcov : ∀ k : ℕ, k ≤ 2 ^ d → min k (2 ^ d - k) ≤ lim)
    (S : Finset (SignVec d)) :
    ∃ u ∈ f.getD (min S.card (2 ^ d - S.card)) [], Dominates u (sortDesc (absList (subsetSumInt S))) := by
  have hle : S.card ≤ 2 ^ d := by
    calc S.card ≤ Fintype.card (SignVec d) := Finset.card_le_univ S
      _ = 2 ^ d := by simp [SignVec]
  by_cases h : S.card ≤ 2 ^ d - S.card
  · have hmin : min S.card (2 ^ d - S.card) = S.card := min_eq_left h
    rw [hmin]
    exact hdom S (by simpa [hmin] using hcov S.card hle)
  · have hmin : min S.card (2 ^ d - S.card) = 2 ^ d - S.card := min_eq_right (by omega)
    rw [hmin, ← card_compl_signVec S]
    rcases hdom Sᶜ (by rw [card_compl_signVec]; simpa [hmin] using hcov S.card hle) with ⟨u, hu, hd⟩
    rw [absList_compl] at hd
    exact ⟨u, hu, hd⟩

private lemma pair_normSq_le {d bound : ℕ} {u v : List ℕ} {S₀ S₁ : Finset (SignVec d)}
    (hu_len : u.length = d) (hu_desc : u.Pairwise (· ≥ ·))
    (hv_len : v.length = d) (hv_desc : v.Pairwise (· ≥ ·))
    (hdom0 : Dominates u (sortDesc (absList (subsetSumInt S₀))))
    (hdom1 : Dominates v (sortDesc (absList (subsetSumInt S₁))))
    (hsq : listNormSq (addVec u v) + (S₁.card - S₀.card) ^ 2 ≤ bound) :
    listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (S₁.card - S₀.card) * (S₁.card - S₀.card) ≤ bound := by
  have hadd := dominates_addVec_of_sum hu_len hv_len hdom0 hdom1
  have hle := listNormSq_le_of_dominates (addVec_pairwise hu_desc hv_desc) (sortDesc_pairwise _) hadd
  rw [sortDesc_normSq] at hle
  rw [← sq]
  omega

def maxSq5_tbl : List ℕ := [0,5,16,29,48,61,80,101,128,133,144,157,176,189,208,229,256]
def maxSq6_tbl : List ℕ := [0,6,20,38,64,86,116,150,192,214,244,278,320,358,404,454,512,518,532,550,576,598,628,662,704,726,756,790,832,870,916,966,1024]
def B7_tbl : List ℕ := [0,7,24,47,80,111,152,199,256,295,344,399,464,527,600,679,768,807,856,911,976,1039,1112,1191,1312,1395,1480,1567,1656,1748,1843,1943,2048,2147,2249,2353,2459,2568,2678,2792,2907,3025,3145,3267,3392,3519,3648,3779]
def floorL8Sq : List ℕ := [73,100,132,168,208,252,301,354,411,473,538,609,683,762,845,932,1024,1119,1219,1324,1433,1546,1663,1784,1910,2040,2175,2314,2457,2604,2755,2911,3072,3236,3405,3578,3755,3937,4122,4313,4507,4706,4909,5116,5328,5544,5764,5988]

private theorem chkMaxSq5 : (List.range 17).all (fun m => (f8_5.getD m []).all (fun u => decide (listNormSq u ≤ maxSq5_tbl.getD m 0))) = true := by decide
private theorem dim5_normSq_le_tbl (S : Finset (SignVec 5)) :
    listNormSq (absList (subsetSumInt S)) ≤ maxSq5_tbl.getD (min S.card (32 - S.card)) 0 := by
  have hle : S.card ≤ 32 := by
    calc S.card ≤ Fintype.card (SignVec 5) := Finset.card_le_univ S
      _ = 32 := by simp [SignVec]
  have hdom := dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S
  have hall := chkMaxSq5
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
  set m := min S.card (32 - S.card)
  have hm : m < 17 := by omega
  rcases hdom with ⟨u, hu, hdu⟩
  have huv := checkFrontierValid_sound f8_5_valid m u (by simpa [m] using hu)
  have hsq := listNormSq_le_of_dominates huv.2 (sortDesc_pairwise _) hdu
  rw [sortDesc_normSq] at hsq
  exact hsq.trans (hall m hm u (by simpa [m] using hu))

private theorem chkMaxSq6_lo : (List.range 18).all (fun m => (f8_6.getD m []).all (fun u => decide (listNormSq u ≤ maxSq6_tbl.getD m 0))) = true := by decide
private theorem dim6_normSq_le_tbl_lo (S : Finset (SignVec 6)) (hS : S.card ≤ 17) :
    listNormSq (absList (subsetSumInt S)) ≤ maxSq6_tbl.getD S.card 0 := by
  have hall := chkMaxSq6_lo
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
  rcases dim8_dom_6 S hS with ⟨u, hu, hdu⟩
  have huv := checkFrontierValid_sound f8_6_valid S.card u hu
  have hsq := listNormSq_le_of_dominates huv.2 (sortDesc_pairwise _) hdu
  rw [sortDesc_normSq] at hsq
  exact hsq.trans (hall S.card (by omega) u hu)

private def chkS3_18 : Bool :=
  triOkBool (maxSq5_tbl.getD 0 0) (maxSq5_tbl.getD 14 0) 18 532 && checkSqPairList (f8_5.getD 1 []) (f8_5.getD 15 []) 16 532 && checkSqPairList (f8_5.getD 2 []) (f8_5.getD 16 []) 14 532 && checkSqPairList (f8_5.getD 3 []) (f8_5.getD 15 []) 12 532 && checkSqPairList (f8_5.getD 4 []) (f8_5.getD 14 []) 10 532 && triOkBool (maxSq5_tbl.getD 5 0) (maxSq5_tbl.getD 13 0) 8 532 && triOkBool (maxSq5_tbl.getD 6 0) (maxSq5_tbl.getD 12 0) 6 532 && triOkBool (maxSq5_tbl.getD 7 0) (maxSq5_tbl.getD 11 0) 4 532 && checkSqPairList (f8_5.getD 8 []) (f8_5.getD 10 []) 2 532 && triOkBool (maxSq5_tbl.getD 9 0) (maxSq5_tbl.getD 9 0) 0 532
private theorem thmS3_18 : chkS3_18 = true := by decide
private def chkS3_19 : Bool :=
  triOkBool (maxSq5_tbl.getD 0 0) (maxSq5_tbl.getD 13 0) 19 550 && checkSqPairList (f8_5.getD 1 []) (f8_5.getD 14 []) 17 550 && checkSqPairList (f8_5.getD 2 []) (f8_5.getD 15 []) 15 550 && checkSqPairList (f8_5.getD 3 []) (f8_5.getD 16 []) 13 550 && checkSqPairList (f8_5.getD 4 []) (f8_5.getD 15 []) 11 550 && checkSqPairList (f8_5.getD 5 []) (f8_5.getD 14 []) 9 550 && checkSqPairList (f8_5.getD 6 []) (f8_5.getD 13 []) 7 550 && checkSqPairList (f8_5.getD 7 []) (f8_5.getD 12 []) 5 550 && checkSqPairList (f8_5.getD 8 []) (f8_5.getD 11 []) 3 550 && checkSqPairList (f8_5.getD 9 []) (f8_5.getD 10 []) 1 550
private theorem thmS3_19 : chkS3_19 = true := by decide
private def chkS3_20 : Bool :=
  triOkBool (maxSq5_tbl.getD 0 0) (maxSq5_tbl.getD 12 0) 20 576 && decide ((maxSq5_tbl.getD 1 0) + (maxSq5_tbl.getD 13 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (13 : ℤ) + (hammingTail 5 (1) : ℤ)) + 18 * 18 ≤ 576) && checkSqPairList (f8_5.getD 2 []) (f8_5.getD 14 []) 16 576 && checkSqPairList (f8_5.getD 3 []) (f8_5.getD 15 []) 14 576 && checkSqPairList (f8_5.getD 4 []) (f8_5.getD 16 []) 12 576 && checkSqPairList (f8_5.getD 5 []) (f8_5.getD 15 []) 10 576 && checkSqPairList (f8_5.getD 6 []) (f8_5.getD 14 []) 8 576 && checkSqPairList (f8_5.getD 7 []) (f8_5.getD 13 []) 6 576 && checkSqPairList (f8_5.getD 8 []) (f8_5.getD 12 []) 4 576 && checkSqPairList (f8_5.getD 9 []) (f8_5.getD 11 []) 2 576 && triOkBool (maxSq5_tbl.getD 10 0) (maxSq5_tbl.getD 10 0) 0 576
private theorem thmS3_20 : chkS3_20 = true := by decide
private def chkS3_21 : Bool :=
  triOkBool (maxSq5_tbl.getD 0 0) (maxSq5_tbl.getD 11 0) 21 598 && decide ((maxSq5_tbl.getD 1 0) + (maxSq5_tbl.getD 12 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (12 : ℤ) + (hammingTail 5 (1) : ℤ)) + 19 * 19 ≤ 598) && checkSqPairList (f8_5.getD 2 []) (f8_5.getD 13 []) 17 598 && checkSqPairList (f8_5.getD 3 []) (f8_5.getD 14 []) 15 598 && checkSqPairList (f8_5.getD 4 []) (f8_5.getD 15 []) 13 598 && checkSqPairList (f8_5.getD 5 []) (f8_5.getD 16 []) 11 598 && checkSqPairList (f8_5.getD 6 []) (f8_5.getD 15 []) 9 598 && checkSqPairList (f8_5.getD 7 []) (f8_5.getD 14 []) 7 598 && checkSqPairList (f8_5.getD 8 []) (f8_5.getD 13 []) 5 598 && checkSqPairList (f8_5.getD 9 []) (f8_5.getD 12 []) 3 598 && checkSqPairList (f8_5.getD 10 []) (f8_5.getD 11 []) 1 598
private theorem thmS3_21 : chkS3_21 = true := by decide
private def chkS3_22 : Bool :=
  triOkBool (maxSq5_tbl.getD 0 0) (maxSq5_tbl.getD 10 0) 22 628 && triOkBool (maxSq5_tbl.getD 1 0) (maxSq5_tbl.getD 11 0) 20 628 && triOkBool (maxSq5_tbl.getD 2 0) (maxSq5_tbl.getD 12 0) 18 628 && triOkBool (maxSq5_tbl.getD 3 0) (maxSq5_tbl.getD 13 0) 16 628 && checkSqPairList (f8_5.getD 4 []) (f8_5.getD 14 []) 14 628 && checkSqPairList (f8_5.getD 5 []) (f8_5.getD 15 []) 12 628 && checkSqPairList (f8_5.getD 6 []) (f8_5.getD 16 []) 10 628 && checkSqPairList (f8_5.getD 7 []) (f8_5.getD 15 []) 8 628 && checkSqPairList (f8_5.getD 8 []) (f8_5.getD 14 []) 6 628 && checkSqPairList (f8_5.getD 9 []) (f8_5.getD 13 []) 4 628 && checkSqPairList (f8_5.getD 10 []) (f8_5.getD 12 []) 2 628 && triOkBool (maxSq5_tbl.getD 11 0) (maxSq5_tbl.getD 11 0) 0 628
private theorem thmS3_22 : chkS3_22 = true := by decide
private def chkS3_23 : Bool :=
  triOkBool (maxSq5_tbl.getD 0 0) (maxSq5_tbl.getD 9 0) 23 662 && triOkBool (maxSq5_tbl.getD 1 0) (maxSq5_tbl.getD 10 0) 21 662 && triOkBool (maxSq5_tbl.getD 2 0) (maxSq5_tbl.getD 11 0) 19 662 && triOkBool (maxSq5_tbl.getD 3 0) (maxSq5_tbl.getD 12 0) 17 662 && triOkBool (maxSq5_tbl.getD 4 0) (maxSq5_tbl.getD 13 0) 15 662 && checkSqPairList (f8_5.getD 5 []) (f8_5.getD 14 []) 13 662 && checkSqPairList (f8_5.getD 6 []) (f8_5.getD 15 []) 11 662 && checkSqPairList (f8_5.getD 7 []) (f8_5.getD 16 []) 9 662 && checkSqPairList (f8_5.getD 8 []) (f8_5.getD 15 []) 7 662 && checkSqPairList (f8_5.getD 9 []) (f8_5.getD 14 []) 5 662 && checkSqPairList (f8_5.getD 10 []) (f8_5.getD 13 []) 3 662 && checkSqPairList (f8_5.getD 11 []) (f8_5.getD 12 []) 1 662
private theorem thmS3_23 : chkS3_23 = true := by decide
private def chkS3_24 : Bool :=
  triOkBool (maxSq5_tbl.getD 0 0) (maxSq5_tbl.getD 8 0) 24 704 && triOkBool (maxSq5_tbl.getD 1 0) (maxSq5_tbl.getD 9 0) 22 704 && triOkBool (maxSq5_tbl.getD 2 0) (maxSq5_tbl.getD 10 0) 20 704 && triOkBool (maxSq5_tbl.getD 3 0) (maxSq5_tbl.getD 11 0) 18 704 && triOkBool (maxSq5_tbl.getD 4 0) (maxSq5_tbl.getD 12 0) 16 704 && triOkBool (maxSq5_tbl.getD 5 0) (maxSq5_tbl.getD 13 0) 14 704 && triOkBool (maxSq5_tbl.getD 6 0) (maxSq5_tbl.getD 14 0) 12 704 && checkSqPairList (f8_5.getD 7 []) (f8_5.getD 15 []) 10 704 && checkSqPairList (f8_5.getD 8 []) (f8_5.getD 16 []) 8 704 && checkSqPairList (f8_5.getD 9 []) (f8_5.getD 15 []) 6 704 && checkSqPairList (f8_5.getD 10 []) (f8_5.getD 14 []) 4 704 && triOkBool (maxSq5_tbl.getD 11 0) (maxSq5_tbl.getD 13 0) 2 704 && triOkBool (maxSq5_tbl.getD 12 0) (maxSq5_tbl.getD 12 0) 0 704
private theorem thmS3_24 : chkS3_24 = true := by decide
private def chkS3_25 : Bool :=
  triOkBool (maxSq5_tbl.getD 0 0) (maxSq5_tbl.getD 7 0) 25 726 && triOkBool (maxSq5_tbl.getD 1 0) (maxSq5_tbl.getD 8 0) 23 726 && triOkBool (maxSq5_tbl.getD 2 0) (maxSq5_tbl.getD 9 0) 21 726 && triOkBool (maxSq5_tbl.getD 3 0) (maxSq5_tbl.getD 10 0) 19 726 && triOkBool (maxSq5_tbl.getD 4 0) (maxSq5_tbl.getD 11 0) 17 726 && triOkBool (maxSq5_tbl.getD 5 0) (maxSq5_tbl.getD 12 0) 15 726 && triOkBool (maxSq5_tbl.getD 6 0) (maxSq5_tbl.getD 13 0) 13 726 && triOkBool (maxSq5_tbl.getD 7 0) (maxSq5_tbl.getD 14 0) 11 726 && checkSqPairList (f8_5.getD 8 []) (f8_5.getD 15 []) 9 726 && checkSqPairList (f8_5.getD 9 []) (f8_5.getD 16 []) 7 726 && checkSqPairList (f8_5.getD 10 []) (f8_5.getD 15 []) 5 726 && checkSqPairList (f8_5.getD 11 []) (f8_5.getD 14 []) 3 726 && checkSqPairList (f8_5.getD 12 []) (f8_5.getD 13 []) 1 726
private theorem thmS3_25 : chkS3_25 = true := by decide
private def chkS3_26 : Bool :=
  triOkBool (maxSq5_tbl.getD 0 0) (maxSq5_tbl.getD 6 0) 26 756 && triOkBool (maxSq5_tbl.getD 1 0) (maxSq5_tbl.getD 7 0) 24 756 && triOkBool (maxSq5_tbl.getD 2 0) (maxSq5_tbl.getD 8 0) 22 756 && triOkBool (maxSq5_tbl.getD 3 0) (maxSq5_tbl.getD 9 0) 20 756 && triOkBool (maxSq5_tbl.getD 4 0) (maxSq5_tbl.getD 10 0) 18 756 && triOkBool (maxSq5_tbl.getD 5 0) (maxSq5_tbl.getD 11 0) 16 756 && triOkBool (maxSq5_tbl.getD 6 0) (maxSq5_tbl.getD 12 0) 14 756 && triOkBool (maxSq5_tbl.getD 7 0) (maxSq5_tbl.getD 13 0) 12 756 && checkSqPairList (f8_5.getD 8 []) (f8_5.getD 14 []) 10 756 && checkSqPairList (f8_5.getD 9 []) (f8_5.getD 15 []) 8 756 && checkSqPairList (f8_5.getD 10 []) (f8_5.getD 16 []) 6 756 && checkSqPairList (f8_5.getD 11 []) (f8_5.getD 15 []) 4 756 && checkSqPairList (f8_5.getD 12 []) (f8_5.getD 14 []) 2 756 && triOkBool (maxSq5_tbl.getD 13 0) (maxSq5_tbl.getD 13 0) 0 756
private theorem thmS3_26 : chkS3_26 = true := by decide
private def chkS3_27 : Bool :=
  triOkBool (maxSq5_tbl.getD 0 0) (maxSq5_tbl.getD 5 0) 27 790 && triOkBool (maxSq5_tbl.getD 1 0) (maxSq5_tbl.getD 6 0) 25 790 && triOkBool (maxSq5_tbl.getD 2 0) (maxSq5_tbl.getD 7 0) 23 790 && triOkBool (maxSq5_tbl.getD 3 0) (maxSq5_tbl.getD 8 0) 21 790 && triOkBool (maxSq5_tbl.getD 4 0) (maxSq5_tbl.getD 9 0) 19 790 && triOkBool (maxSq5_tbl.getD 5 0) (maxSq5_tbl.getD 10 0) 17 790 && triOkBool (maxSq5_tbl.getD 6 0) (maxSq5_tbl.getD 11 0) 15 790 && triOkBool (maxSq5_tbl.getD 7 0) (maxSq5_tbl.getD 12 0) 13 790 && triOkBool (maxSq5_tbl.getD 8 0) (maxSq5_tbl.getD 13 0) 11 790 && triOkBool (maxSq5_tbl.getD 9 0) (maxSq5_tbl.getD 14 0) 9 790 && triOkBool (maxSq5_tbl.getD 10 0) (maxSq5_tbl.getD 15 0) 7 790 && checkSqPairList (f8_5.getD 11 []) (f8_5.getD 16 []) 5 790 && checkSqPairList (f8_5.getD 12 []) (f8_5.getD 15 []) 3 790 && checkSqPairList (f8_5.getD 13 []) (f8_5.getD 14 []) 1 790
private theorem thmS3_27 : chkS3_27 = true := by decide
private def chkS3_28 : Bool :=
  triOkBool (maxSq5_tbl.getD 0 0) (maxSq5_tbl.getD 4 0) 28 832 && triOkBool (maxSq5_tbl.getD 1 0) (maxSq5_tbl.getD 5 0) 26 832 && triOkBool (maxSq5_tbl.getD 2 0) (maxSq5_tbl.getD 6 0) 24 832 && triOkBool (maxSq5_tbl.getD 3 0) (maxSq5_tbl.getD 7 0) 22 832 && triOkBool (maxSq5_tbl.getD 4 0) (maxSq5_tbl.getD 8 0) 20 832 && triOkBool (maxSq5_tbl.getD 5 0) (maxSq5_tbl.getD 9 0) 18 832 && triOkBool (maxSq5_tbl.getD 6 0) (maxSq5_tbl.getD 10 0) 16 832 && triOkBool (maxSq5_tbl.getD 7 0) (maxSq5_tbl.getD 11 0) 14 832 && triOkBool (maxSq5_tbl.getD 8 0) (maxSq5_tbl.getD 12 0) 12 832 && triOkBool (maxSq5_tbl.getD 9 0) (maxSq5_tbl.getD 13 0) 10 832 && triOkBool (maxSq5_tbl.getD 10 0) (maxSq5_tbl.getD 14 0) 8 832 && triOkBool (maxSq5_tbl.getD 11 0) (maxSq5_tbl.getD 15 0) 6 832 && checkSqPairList (f8_5.getD 12 []) (f8_5.getD 16 []) 4 832 && checkSqPairList (f8_5.getD 13 []) (f8_5.getD 15 []) 2 832 && triOkBool (maxSq5_tbl.getD 14 0) (maxSq5_tbl.getD 14 0) 0 832
private theorem thmS3_28 : chkS3_28 = true := by decide
private def chkS3_29 : Bool :=
  triOkBool (maxSq5_tbl.getD 0 0) (maxSq5_tbl.getD 3 0) 29 870 && triOkBool (maxSq5_tbl.getD 1 0) (maxSq5_tbl.getD 4 0) 27 870 && triOkBool (maxSq5_tbl.getD 2 0) (maxSq5_tbl.getD 5 0) 25 870 && triOkBool (maxSq5_tbl.getD 3 0) (maxSq5_tbl.getD 6 0) 23 870 && triOkBool (maxSq5_tbl.getD 4 0) (maxSq5_tbl.getD 7 0) 21 870 && triOkBool (maxSq5_tbl.getD 5 0) (maxSq5_tbl.getD 8 0) 19 870 && triOkBool (maxSq5_tbl.getD 6 0) (maxSq5_tbl.getD 9 0) 17 870 && triOkBool (maxSq5_tbl.getD 7 0) (maxSq5_tbl.getD 10 0) 15 870 && triOkBool (maxSq5_tbl.getD 8 0) (maxSq5_tbl.getD 11 0) 13 870 && triOkBool (maxSq5_tbl.getD 9 0) (maxSq5_tbl.getD 12 0) 11 870 && triOkBool (maxSq5_tbl.getD 10 0) (maxSq5_tbl.getD 13 0) 9 870 && triOkBool (maxSq5_tbl.getD 11 0) (maxSq5_tbl.getD 14 0) 7 870 && triOkBool (maxSq5_tbl.getD 12 0) (maxSq5_tbl.getD 15 0) 5 870 && checkSqPairList (f8_5.getD 13 []) (f8_5.getD 16 []) 3 870 && checkSqPairList (f8_5.getD 14 []) (f8_5.getD 15 []) 1 870
private theorem thmS3_29 : chkS3_29 = true := by decide
private def chkS3_30 : Bool :=
  triOkBool (maxSq5_tbl.getD 0 0) (maxSq5_tbl.getD 2 0) 30 916 && triOkBool (maxSq5_tbl.getD 1 0) (maxSq5_tbl.getD 3 0) 28 916 && triOkBool (maxSq5_tbl.getD 2 0) (maxSq5_tbl.getD 4 0) 26 916 && triOkBool (maxSq5_tbl.getD 3 0) (maxSq5_tbl.getD 5 0) 24 916 && triOkBool (maxSq5_tbl.getD 4 0) (maxSq5_tbl.getD 6 0) 22 916 && triOkBool (maxSq5_tbl.getD 5 0) (maxSq5_tbl.getD 7 0) 20 916 && triOkBool (maxSq5_tbl.getD 6 0) (maxSq5_tbl.getD 8 0) 18 916 && triOkBool (maxSq5_tbl.getD 7 0) (maxSq5_tbl.getD 9 0) 16 916 && triOkBool (maxSq5_tbl.getD 8 0) (maxSq5_tbl.getD 10 0) 14 916 && triOkBool (maxSq5_tbl.getD 9 0) (maxSq5_tbl.getD 11 0) 12 916 && triOkBool (maxSq5_tbl.getD 10 0) (maxSq5_tbl.getD 12 0) 10 916 && triOkBool (maxSq5_tbl.getD 11 0) (maxSq5_tbl.getD 13 0) 8 916 && triOkBool (maxSq5_tbl.getD 12 0) (maxSq5_tbl.getD 14 0) 6 916 && triOkBool (maxSq5_tbl.getD 13 0) (maxSq5_tbl.getD 15 0) 4 916 && checkSqPairList (f8_5.getD 14 []) (f8_5.getD 16 []) 2 916 && triOkBool (maxSq5_tbl.getD 15 0) (maxSq5_tbl.getD 15 0) 0 916
private theorem thmS3_30 : chkS3_30 = true := by decide
private def chkS3_31 : Bool :=
  triOkBool (maxSq5_tbl.getD 0 0) (maxSq5_tbl.getD 1 0) 31 966 && triOkBool (maxSq5_tbl.getD 1 0) (maxSq5_tbl.getD 2 0) 29 966 && triOkBool (maxSq5_tbl.getD 2 0) (maxSq5_tbl.getD 3 0) 27 966 && triOkBool (maxSq5_tbl.getD 3 0) (maxSq5_tbl.getD 4 0) 25 966 && triOkBool (maxSq5_tbl.getD 4 0) (maxSq5_tbl.getD 5 0) 23 966 && triOkBool (maxSq5_tbl.getD 5 0) (maxSq5_tbl.getD 6 0) 21 966 && triOkBool (maxSq5_tbl.getD 6 0) (maxSq5_tbl.getD 7 0) 19 966 && triOkBool (maxSq5_tbl.getD 7 0) (maxSq5_tbl.getD 8 0) 17 966 && triOkBool (maxSq5_tbl.getD 8 0) (maxSq5_tbl.getD 9 0) 15 966 && triOkBool (maxSq5_tbl.getD 9 0) (maxSq5_tbl.getD 10 0) 13 966 && triOkBool (maxSq5_tbl.getD 10 0) (maxSq5_tbl.getD 11 0) 11 966 && triOkBool (maxSq5_tbl.getD 11 0) (maxSq5_tbl.getD 12 0) 9 966 && triOkBool (maxSq5_tbl.getD 12 0) (maxSq5_tbl.getD 13 0) 7 966 && triOkBool (maxSq5_tbl.getD 13 0) (maxSq5_tbl.getD 14 0) 5 966 && triOkBool (maxSq5_tbl.getD 14 0) (maxSq5_tbl.getD 15 0) 3 966 && checkSqPairList (f8_5.getD 15 []) (f8_5.getD 16 []) 1 966
private theorem thmS3_31 : chkS3_31 = true := by decide
private def chkS3_32 : Bool :=
  triOkBool (maxSq5_tbl.getD 0 0) (maxSq5_tbl.getD 0 0) 32 1024 && triOkBool (maxSq5_tbl.getD 1 0) (maxSq5_tbl.getD 1 0) 30 1024 && triOkBool (maxSq5_tbl.getD 2 0) (maxSq5_tbl.getD 2 0) 28 1024 && triOkBool (maxSq5_tbl.getD 3 0) (maxSq5_tbl.getD 3 0) 26 1024 && triOkBool (maxSq5_tbl.getD 4 0) (maxSq5_tbl.getD 4 0) 24 1024 && triOkBool (maxSq5_tbl.getD 5 0) (maxSq5_tbl.getD 5 0) 22 1024 && triOkBool (maxSq5_tbl.getD 6 0) (maxSq5_tbl.getD 6 0) 20 1024 && triOkBool (maxSq5_tbl.getD 7 0) (maxSq5_tbl.getD 7 0) 18 1024 && triOkBool (maxSq5_tbl.getD 8 0) (maxSq5_tbl.getD 8 0) 16 1024 && triOkBool (maxSq5_tbl.getD 9 0) (maxSq5_tbl.getD 9 0) 14 1024 && triOkBool (maxSq5_tbl.getD 10 0) (maxSq5_tbl.getD 10 0) 12 1024 && triOkBool (maxSq5_tbl.getD 11 0) (maxSq5_tbl.getD 11 0) 10 1024 && triOkBool (maxSq5_tbl.getD 12 0) (maxSq5_tbl.getD 12 0) 8 1024 && triOkBool (maxSq5_tbl.getD 13 0) (maxSq5_tbl.getD 13 0) 6 1024 && triOkBool (maxSq5_tbl.getD 14 0) (maxSq5_tbl.getD 14 0) 4 1024 && triOkBool (maxSq5_tbl.getD 15 0) (maxSq5_tbl.getD 15 0) 2 1024 && triOkBool (maxSq5_tbl.getD 16 0) (maxSq5_tbl.getD 16 0) 0 1024
private theorem thmS3_32 : chkS3_32 = true := by decide

private theorem dim6_normSq_le_tbl (S : Finset (SignVec 6)) :
    listNormSq (absList (subsetSumInt S)) ≤ maxSq6_tbl.getD (min S.card (64 - S.card)) 0 := by
  have hhalf : ∀ T : Finset (SignVec 6), T.card ≤ 32 →
      listNormSq (absList (subsetSumInt T)) ≤ maxSq6_tbl.getD T.card 0 := by
    intro T hT
    by_cases h17 : T.card ≤ 17
    · exact dim6_normSq_le_tbl_lo T h17
    · rcases split_last_coord T with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
      have hsnoc : listNormSq (absList (subsetSumInt T)) =
          listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (T.card - 2 * S₀.card) * (T.card - 2 * S₀.card) := by
        have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt T) hcoord
        rw [← sortDesc_normSq (absList (subsetSumInt T)), h1, insertDesc_normSq, sortDesc_normSq, hlast]
      have h1_eq : S₁.card = T.card - S₀.card := by omega
      have hdiff_eq : T.card - 2 * S₀.card = S₁.card - S₀.card := by omega
      have hS₀_le : S₀.card ≤ 16 := by omega
      have hS₁_le : S₁.card ≤ 32 := by
        calc S₁.card ≤ Fintype.card (SignVec 5) := Finset.card_le_univ S₁
          _ = 32 := by simp [SignVec]
      have hA := dim5_normSq_le_tbl S₀
      have hB := dim5_normSq_le_tbl S₁
      rw [hsnoc]
      have hm_lo : 18 ≤ T.card := by omega
      have ha_hi : S₀.card ≤ T.card / 2 := by omega
      interval_cases hm_eq : T.card
      · have h := thmS3_18
        simp only [chkS3_18, Bool.and_eq_true] at h
        have hmax : S₀.card ≤ 9 := by omega
        interval_cases ha_eq : S₀.card
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 0 0 := by simpa [show min S₀.card (32 - S₀.card) = 0 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 14 0 := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 18 532 hA' hB' ht.1 ht.2).trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 1 [] := by simpa [show min S₀.card (32 - S₀.card) = 1 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 1 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 532) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 16 by omega]; exact hsq)
          rw [show 18 - 2 * 1 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 2 [] := by simpa [show min S₀.card (32 - S₀.card) = 2 by omega] using hu
          have hv' : v ∈ f8_5.getD 16 [] := by simpa [show min S₁.card (32 - S₁.card) = 16 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 2 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 16 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 532) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 14 by omega]; exact hsq)
          rw [show 18 - 2 * 2 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 3 [] := by simpa [show min S₀.card (32 - S₀.card) = 3 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 3 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 532) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 12 by omega]; exact hsq)
          rw [show 18 - 2 * 3 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 4 [] := by simpa [show min S₀.card (32 - S₀.card) = 4 by omega] using hu
          have hv' : v ∈ f8_5.getD 14 [] := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 4 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 14 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 532) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 10 by omega]; exact hsq)
          rw [show 18 - 2 * 4 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 5 0 := by simpa [show min S₀.card (32 - S₀.card) = 5 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 8 532 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₀.card (32 - S₀.card) = 6 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 6 532 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₀.card (32 - S₀.card) = 7 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 4 532 hA' hB' ht.1 ht.2).trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 8 [] := by simpa [show min S₀.card (32 - S₀.card) = 8 by omega] using hu
          have hv' : v ∈ f8_5.getD 10 [] := by simpa [show min S₁.card (32 - S₁.card) = 10 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 8 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 10 v hv'
          have hsq := checkSqPairList_sound h.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 532) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 2 by omega]; exact hsq)
          rw [show 18 - 2 * 8 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · have ht := triOkBool_sound h.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₀.card (32 - S₀.card) = 9 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₁.card (32 - S₁.card) = 9 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 0 532 hA' hB' ht.1 ht.2).trans (by decide)
      · have h := thmS3_19
        simp only [chkS3_19, Bool.and_eq_true] at h
        have hmax : S₀.card ≤ 9 := by omega
        interval_cases ha_eq : S₀.card
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 0 0 := by simpa [show min S₀.card (32 - S₀.card) = 0 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 19 550 hA' hB' ht.1 ht.2).trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 1 [] := by simpa [show min S₀.card (32 - S₀.card) = 1 by omega] using hu
          have hv' : v ∈ f8_5.getD 14 [] := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 1 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 14 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 550) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 17 by omega]; exact hsq)
          rw [show 19 - 2 * 1 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 2 [] := by simpa [show min S₀.card (32 - S₀.card) = 2 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 2 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 550) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 15 by omega]; exact hsq)
          rw [show 19 - 2 * 2 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 3 [] := by simpa [show min S₀.card (32 - S₀.card) = 3 by omega] using hu
          have hv' : v ∈ f8_5.getD 16 [] := by simpa [show min S₁.card (32 - S₁.card) = 16 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 3 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 16 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 550) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 13 by omega]; exact hsq)
          rw [show 19 - 2 * 3 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 4 [] := by simpa [show min S₀.card (32 - S₀.card) = 4 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 4 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 550) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 11 by omega]; exact hsq)
          rw [show 19 - 2 * 4 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 5 [] := by simpa [show min S₀.card (32 - S₀.card) = 5 by omega] using hu
          have hv' : v ∈ f8_5.getD 14 [] := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 5 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 14 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 550) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 9 by omega]; exact hsq)
          rw [show 19 - 2 * 5 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 6 [] := by simpa [show min S₀.card (32 - S₀.card) = 6 by omega] using hu
          have hv' : v ∈ f8_5.getD 13 [] := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 6 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 13 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 550) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 7 by omega]; exact hsq)
          rw [show 19 - 2 * 6 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 7 [] := by simpa [show min S₀.card (32 - S₀.card) = 7 by omega] using hu
          have hv' : v ∈ f8_5.getD 12 [] := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 7 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 12 v hv'
          have hsq := checkSqPairList_sound h.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 550) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 5 by omega]; exact hsq)
          rw [show 19 - 2 * 7 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 8 [] := by simpa [show min S₀.card (32 - S₀.card) = 8 by omega] using hu
          have hv' : v ∈ f8_5.getD 11 [] := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 8 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 11 v hv'
          have hsq := checkSqPairList_sound h.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 550) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 3 by omega]; exact hsq)
          rw [show 19 - 2 * 8 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 9 [] := by simpa [show min S₀.card (32 - S₀.card) = 9 by omega] using hu
          have hv' : v ∈ f8_5.getD 10 [] := by simpa [show min S₁.card (32 - S₁.card) = 10 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 9 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 10 v hv'
          have hsq := checkSqPairList_sound h.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 550) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 1 by omega]; exact hsq)
          rw [show 19 - 2 * 9 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
      · have h := thmS3_20
        simp only [chkS3_20, Bool.and_eq_true] at h
        have hmax : S₀.card ≤ 10 := by omega
        interval_cases ha_eq : S₀.card
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 0 0 := by simpa [show min S₀.card (32 - S₀.card) = 0 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 20 576 hA' hB' ht.1 ht.2).trans (by decide)
        · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 1 0 := by simpa [show min S₀.card (32 - S₀.card) = 1 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hB
          have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 5 - S₁.card) : ℕ) : ℤ) + (hammingTail 5 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (13 : ℤ) + (hammingTail 5 (1) : ℤ)) := by
            rw [show min S₁.card (2 ^ 5 - S₁.card) = 13 by omega]; simp
          have hD' : maxSq5_tbl.getD 1 0 + maxSq5_tbl.getD 13 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (13 : ℤ) + (hammingTail 5 (1) : ℤ)) + 18 * 18 ≤ 576 := by simpa [show S₀.card = 1 by omega] using hl
          exact (split_normSq_le_l1 S₀ S₁ _ _ 18 _ 576 (1) hA' hB' hL' hD').trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 2 [] := by simpa [show min S₀.card (32 - S₀.card) = 2 by omega] using hu
          have hv' : v ∈ f8_5.getD 14 [] := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 2 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 14 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 576) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 16 by omega]; exact hsq)
          rw [show 20 - 2 * 2 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 3 [] := by simpa [show min S₀.card (32 - S₀.card) = 3 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 3 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 576) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 14 by omega]; exact hsq)
          rw [show 20 - 2 * 3 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 4 [] := by simpa [show min S₀.card (32 - S₀.card) = 4 by omega] using hu
          have hv' : v ∈ f8_5.getD 16 [] := by simpa [show min S₁.card (32 - S₁.card) = 16 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 4 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 16 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 576) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 12 by omega]; exact hsq)
          rw [show 20 - 2 * 4 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 5 [] := by simpa [show min S₀.card (32 - S₀.card) = 5 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 5 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 576) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 10 by omega]; exact hsq)
          rw [show 20 - 2 * 5 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 6 [] := by simpa [show min S₀.card (32 - S₀.card) = 6 by omega] using hu
          have hv' : v ∈ f8_5.getD 14 [] := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 6 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 14 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 576) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 8 by omega]; exact hsq)
          rw [show 20 - 2 * 6 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 7 [] := by simpa [show min S₀.card (32 - S₀.card) = 7 by omega] using hu
          have hv' : v ∈ f8_5.getD 13 [] := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 7 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 13 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 576) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 6 by omega]; exact hsq)
          rw [show 20 - 2 * 7 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 8 [] := by simpa [show min S₀.card (32 - S₀.card) = 8 by omega] using hu
          have hv' : v ∈ f8_5.getD 12 [] := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 8 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 12 v hv'
          have hsq := checkSqPairList_sound h.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 576) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 4 by omega]; exact hsq)
          rw [show 20 - 2 * 8 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 9 [] := by simpa [show min S₀.card (32 - S₀.card) = 9 by omega] using hu
          have hv' : v ∈ f8_5.getD 11 [] := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 9 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 11 v hv'
          have hsq := checkSqPairList_sound h.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 576) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 2 by omega]; exact hsq)
          rw [show 20 - 2 * 9 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · have ht := triOkBool_sound h.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₀.card (32 - S₀.card) = 10 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₁.card (32 - S₁.card) = 10 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 0 576 hA' hB' ht.1 ht.2).trans (by decide)
      · have h := thmS3_21
        simp only [chkS3_21, Bool.and_eq_true] at h
        have hmax : S₀.card ≤ 10 := by omega
        interval_cases ha_eq : S₀.card
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 0 0 := by simpa [show min S₀.card (32 - S₀.card) = 0 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 21 598 hA' hB' ht.1 ht.2).trans (by decide)
        · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 1 0 := by simpa [show min S₀.card (32 - S₀.card) = 1 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hB
          have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 5 - S₁.card) : ℕ) : ℤ) + (hammingTail 5 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (12 : ℤ) + (hammingTail 5 (1) : ℤ)) := by
            rw [show min S₁.card (2 ^ 5 - S₁.card) = 12 by omega]; simp
          have hD' : maxSq5_tbl.getD 1 0 + maxSq5_tbl.getD 12 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (12 : ℤ) + (hammingTail 5 (1) : ℤ)) + 19 * 19 ≤ 598 := by simpa [show S₀.card = 1 by omega] using hl
          exact (split_normSq_le_l1 S₀ S₁ _ _ 19 _ 598 (1) hA' hB' hL' hD').trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 2 [] := by simpa [show min S₀.card (32 - S₀.card) = 2 by omega] using hu
          have hv' : v ∈ f8_5.getD 13 [] := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 2 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 13 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 598) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 17 by omega]; exact hsq)
          rw [show 21 - 2 * 2 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 3 [] := by simpa [show min S₀.card (32 - S₀.card) = 3 by omega] using hu
          have hv' : v ∈ f8_5.getD 14 [] := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 3 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 14 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 598) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 15 by omega]; exact hsq)
          rw [show 21 - 2 * 3 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 4 [] := by simpa [show min S₀.card (32 - S₀.card) = 4 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 4 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 598) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 13 by omega]; exact hsq)
          rw [show 21 - 2 * 4 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 5 [] := by simpa [show min S₀.card (32 - S₀.card) = 5 by omega] using hu
          have hv' : v ∈ f8_5.getD 16 [] := by simpa [show min S₁.card (32 - S₁.card) = 16 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 5 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 16 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 598) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 11 by omega]; exact hsq)
          rw [show 21 - 2 * 5 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 6 [] := by simpa [show min S₀.card (32 - S₀.card) = 6 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 6 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 598) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 9 by omega]; exact hsq)
          rw [show 21 - 2 * 6 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 7 [] := by simpa [show min S₀.card (32 - S₀.card) = 7 by omega] using hu
          have hv' : v ∈ f8_5.getD 14 [] := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 7 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 14 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 598) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 7 by omega]; exact hsq)
          rw [show 21 - 2 * 7 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 8 [] := by simpa [show min S₀.card (32 - S₀.card) = 8 by omega] using hu
          have hv' : v ∈ f8_5.getD 13 [] := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 8 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 13 v hv'
          have hsq := checkSqPairList_sound h.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 598) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 5 by omega]; exact hsq)
          rw [show 21 - 2 * 8 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 9 [] := by simpa [show min S₀.card (32 - S₀.card) = 9 by omega] using hu
          have hv' : v ∈ f8_5.getD 12 [] := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 9 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 12 v hv'
          have hsq := checkSqPairList_sound h.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 598) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 3 by omega]; exact hsq)
          rw [show 21 - 2 * 9 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 10 [] := by simpa [show min S₀.card (32 - S₀.card) = 10 by omega] using hu
          have hv' : v ∈ f8_5.getD 11 [] := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 10 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 11 v hv'
          have hsq := checkSqPairList_sound h.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 598) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 1 by omega]; exact hsq)
          rw [show 21 - 2 * 10 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
      · have h := thmS3_22
        simp only [chkS3_22, Bool.and_eq_true] at h
        have hmax : S₀.card ≤ 11 := by omega
        interval_cases ha_eq : S₀.card
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 0 0 := by simpa [show min S₀.card (32 - S₀.card) = 0 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₁.card (32 - S₁.card) = 10 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 22 628 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 1 0 := by simpa [show min S₀.card (32 - S₀.card) = 1 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 20 628 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 2 0 := by simpa [show min S₀.card (32 - S₀.card) = 2 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 18 628 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 3 0 := by simpa [show min S₀.card (32 - S₀.card) = 3 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 16 628 hA' hB' ht.1 ht.2).trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 4 [] := by simpa [show min S₀.card (32 - S₀.card) = 4 by omega] using hu
          have hv' : v ∈ f8_5.getD 14 [] := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 4 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 14 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 628) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 14 by omega]; exact hsq)
          rw [show 22 - 2 * 4 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 5 [] := by simpa [show min S₀.card (32 - S₀.card) = 5 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 5 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 628) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 12 by omega]; exact hsq)
          rw [show 22 - 2 * 5 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 6 [] := by simpa [show min S₀.card (32 - S₀.card) = 6 by omega] using hu
          have hv' : v ∈ f8_5.getD 16 [] := by simpa [show min S₁.card (32 - S₁.card) = 16 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 6 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 16 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 628) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 10 by omega]; exact hsq)
          rw [show 22 - 2 * 6 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 7 [] := by simpa [show min S₀.card (32 - S₀.card) = 7 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 7 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 628) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 8 by omega]; exact hsq)
          rw [show 22 - 2 * 7 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 8 [] := by simpa [show min S₀.card (32 - S₀.card) = 8 by omega] using hu
          have hv' : v ∈ f8_5.getD 14 [] := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 8 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 14 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 628) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 6 by omega]; exact hsq)
          rw [show 22 - 2 * 8 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 9 [] := by simpa [show min S₀.card (32 - S₀.card) = 9 by omega] using hu
          have hv' : v ∈ f8_5.getD 13 [] := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 9 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 13 v hv'
          have hsq := checkSqPairList_sound h.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 628) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 4 by omega]; exact hsq)
          rw [show 22 - 2 * 9 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 10 [] := by simpa [show min S₀.card (32 - S₀.card) = 10 by omega] using hu
          have hv' : v ∈ f8_5.getD 12 [] := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 10 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 12 v hv'
          have hsq := checkSqPairList_sound h.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 628) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 2 by omega]; exact hsq)
          rw [show 22 - 2 * 10 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · have ht := triOkBool_sound h.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₀.card (32 - S₀.card) = 11 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 0 628 hA' hB' ht.1 ht.2).trans (by decide)
      · have h := thmS3_23
        simp only [chkS3_23, Bool.and_eq_true] at h
        have hmax : S₀.card ≤ 11 := by omega
        interval_cases ha_eq : S₀.card
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 0 0 := by simpa [show min S₀.card (32 - S₀.card) = 0 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₁.card (32 - S₁.card) = 9 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 23 662 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 1 0 := by simpa [show min S₀.card (32 - S₀.card) = 1 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₁.card (32 - S₁.card) = 10 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 21 662 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 2 0 := by simpa [show min S₀.card (32 - S₀.card) = 2 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 19 662 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 3 0 := by simpa [show min S₀.card (32 - S₀.card) = 3 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 17 662 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 4 0 := by simpa [show min S₀.card (32 - S₀.card) = 4 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 15 662 hA' hB' ht.1 ht.2).trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 5 [] := by simpa [show min S₀.card (32 - S₀.card) = 5 by omega] using hu
          have hv' : v ∈ f8_5.getD 14 [] := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 5 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 14 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 662) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 13 by omega]; exact hsq)
          rw [show 23 - 2 * 5 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 6 [] := by simpa [show min S₀.card (32 - S₀.card) = 6 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 6 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 662) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 11 by omega]; exact hsq)
          rw [show 23 - 2 * 6 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 7 [] := by simpa [show min S₀.card (32 - S₀.card) = 7 by omega] using hu
          have hv' : v ∈ f8_5.getD 16 [] := by simpa [show min S₁.card (32 - S₁.card) = 16 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 7 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 16 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 662) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 9 by omega]; exact hsq)
          rw [show 23 - 2 * 7 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 8 [] := by simpa [show min S₀.card (32 - S₀.card) = 8 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 8 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 662) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 7 by omega]; exact hsq)
          rw [show 23 - 2 * 8 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 9 [] := by simpa [show min S₀.card (32 - S₀.card) = 9 by omega] using hu
          have hv' : v ∈ f8_5.getD 14 [] := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 9 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 14 v hv'
          have hsq := checkSqPairList_sound h.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 662) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 5 by omega]; exact hsq)
          rw [show 23 - 2 * 9 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 10 [] := by simpa [show min S₀.card (32 - S₀.card) = 10 by omega] using hu
          have hv' : v ∈ f8_5.getD 13 [] := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 10 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 13 v hv'
          have hsq := checkSqPairList_sound h.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 662) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 3 by omega]; exact hsq)
          rw [show 23 - 2 * 10 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 11 [] := by simpa [show min S₀.card (32 - S₀.card) = 11 by omega] using hu
          have hv' : v ∈ f8_5.getD 12 [] := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 11 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 12 v hv'
          have hsq := checkSqPairList_sound h.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 662) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 1 by omega]; exact hsq)
          rw [show 23 - 2 * 11 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
      · have h := thmS3_24
        simp only [chkS3_24, Bool.and_eq_true] at h
        have hmax : S₀.card ≤ 12 := by omega
        interval_cases ha_eq : S₀.card
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 0 0 := by simpa [show min S₀.card (32 - S₀.card) = 0 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 8 0 := by simpa [show min S₁.card (32 - S₁.card) = 8 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 24 704 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 1 0 := by simpa [show min S₀.card (32 - S₀.card) = 1 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₁.card (32 - S₁.card) = 9 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 22 704 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 2 0 := by simpa [show min S₀.card (32 - S₀.card) = 2 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₁.card (32 - S₁.card) = 10 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 20 704 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 3 0 := by simpa [show min S₀.card (32 - S₀.card) = 3 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 18 704 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 4 0 := by simpa [show min S₀.card (32 - S₀.card) = 4 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 16 704 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 5 0 := by simpa [show min S₀.card (32 - S₀.card) = 5 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 14 704 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₀.card (32 - S₀.card) = 6 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 14 0 := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 12 704 hA' hB' ht.1 ht.2).trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 7 [] := by simpa [show min S₀.card (32 - S₀.card) = 7 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 7 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 704) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 10 by omega]; exact hsq)
          rw [show 24 - 2 * 7 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 8 [] := by simpa [show min S₀.card (32 - S₀.card) = 8 by omega] using hu
          have hv' : v ∈ f8_5.getD 16 [] := by simpa [show min S₁.card (32 - S₁.card) = 16 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 8 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 16 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 704) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 8 by omega]; exact hsq)
          rw [show 24 - 2 * 8 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 9 [] := by simpa [show min S₀.card (32 - S₀.card) = 9 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 9 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 704) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 6 by omega]; exact hsq)
          rw [show 24 - 2 * 9 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 10 [] := by simpa [show min S₀.card (32 - S₀.card) = 10 by omega] using hu
          have hv' : v ∈ f8_5.getD 14 [] := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 10 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 14 v hv'
          have hsq := checkSqPairList_sound h.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 704) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 4 by omega]; exact hsq)
          rw [show 24 - 2 * 10 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · have ht := triOkBool_sound h.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₀.card (32 - S₀.card) = 11 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 2 704 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₀.card (32 - S₀.card) = 12 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 0 704 hA' hB' ht.1 ht.2).trans (by decide)
      · have h := thmS3_25
        simp only [chkS3_25, Bool.and_eq_true] at h
        have hmax : S₀.card ≤ 12 := by omega
        interval_cases ha_eq : S₀.card
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 0 0 := by simpa [show min S₀.card (32 - S₀.card) = 0 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₁.card (32 - S₁.card) = 7 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 25 726 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 1 0 := by simpa [show min S₀.card (32 - S₀.card) = 1 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 8 0 := by simpa [show min S₁.card (32 - S₁.card) = 8 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 23 726 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 2 0 := by simpa [show min S₀.card (32 - S₀.card) = 2 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₁.card (32 - S₁.card) = 9 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 21 726 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 3 0 := by simpa [show min S₀.card (32 - S₀.card) = 3 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₁.card (32 - S₁.card) = 10 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 19 726 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 4 0 := by simpa [show min S₀.card (32 - S₀.card) = 4 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 17 726 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 5 0 := by simpa [show min S₀.card (32 - S₀.card) = 5 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 15 726 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₀.card (32 - S₀.card) = 6 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 13 726 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₀.card (32 - S₀.card) = 7 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 14 0 := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 11 726 hA' hB' ht.1 ht.2).trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 8 [] := by simpa [show min S₀.card (32 - S₀.card) = 8 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 8 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 726) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 9 by omega]; exact hsq)
          rw [show 25 - 2 * 8 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 9 [] := by simpa [show min S₀.card (32 - S₀.card) = 9 by omega] using hu
          have hv' : v ∈ f8_5.getD 16 [] := by simpa [show min S₁.card (32 - S₁.card) = 16 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 9 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 16 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 726) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 7 by omega]; exact hsq)
          rw [show 25 - 2 * 9 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 10 [] := by simpa [show min S₀.card (32 - S₀.card) = 10 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 10 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 726) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 5 by omega]; exact hsq)
          rw [show 25 - 2 * 10 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 11 [] := by simpa [show min S₀.card (32 - S₀.card) = 11 by omega] using hu
          have hv' : v ∈ f8_5.getD 14 [] := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 11 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 14 v hv'
          have hsq := checkSqPairList_sound h.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 726) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 3 by omega]; exact hsq)
          rw [show 25 - 2 * 11 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 12 [] := by simpa [show min S₀.card (32 - S₀.card) = 12 by omega] using hu
          have hv' : v ∈ f8_5.getD 13 [] := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 12 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 13 v hv'
          have hsq := checkSqPairList_sound h.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 726) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 1 by omega]; exact hsq)
          rw [show 25 - 2 * 12 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
      · have h := thmS3_26
        simp only [chkS3_26, Bool.and_eq_true] at h
        have hmax : S₀.card ≤ 13 := by omega
        interval_cases ha_eq : S₀.card
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 0 0 := by simpa [show min S₀.card (32 - S₀.card) = 0 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₁.card (32 - S₁.card) = 6 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 26 756 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 1 0 := by simpa [show min S₀.card (32 - S₀.card) = 1 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₁.card (32 - S₁.card) = 7 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 24 756 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 2 0 := by simpa [show min S₀.card (32 - S₀.card) = 2 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 8 0 := by simpa [show min S₁.card (32 - S₁.card) = 8 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 22 756 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 3 0 := by simpa [show min S₀.card (32 - S₀.card) = 3 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₁.card (32 - S₁.card) = 9 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 20 756 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 4 0 := by simpa [show min S₀.card (32 - S₀.card) = 4 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₁.card (32 - S₁.card) = 10 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 18 756 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 5 0 := by simpa [show min S₀.card (32 - S₀.card) = 5 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 16 756 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₀.card (32 - S₀.card) = 6 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 14 756 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₀.card (32 - S₀.card) = 7 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 12 756 hA' hB' ht.1 ht.2).trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 8 [] := by simpa [show min S₀.card (32 - S₀.card) = 8 by omega] using hu
          have hv' : v ∈ f8_5.getD 14 [] := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 8 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 14 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 756) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 10 by omega]; exact hsq)
          rw [show 26 - 2 * 8 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 9 [] := by simpa [show min S₀.card (32 - S₀.card) = 9 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 9 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 756) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 8 by omega]; exact hsq)
          rw [show 26 - 2 * 9 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 10 [] := by simpa [show min S₀.card (32 - S₀.card) = 10 by omega] using hu
          have hv' : v ∈ f8_5.getD 16 [] := by simpa [show min S₁.card (32 - S₁.card) = 16 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 10 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 16 v hv'
          have hsq := checkSqPairList_sound h.1.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 756) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 6 by omega]; exact hsq)
          rw [show 26 - 2 * 10 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 11 [] := by simpa [show min S₀.card (32 - S₀.card) = 11 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 11 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 756) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 4 by omega]; exact hsq)
          rw [show 26 - 2 * 11 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 12 [] := by simpa [show min S₀.card (32 - S₀.card) = 12 by omega] using hu
          have hv' : v ∈ f8_5.getD 14 [] := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 12 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 14 v hv'
          have hsq := checkSqPairList_sound h.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 756) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 2 by omega]; exact hsq)
          rw [show 26 - 2 * 12 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · have ht := triOkBool_sound h.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₀.card (32 - S₀.card) = 13 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 0 756 hA' hB' ht.1 ht.2).trans (by decide)
      · have h := thmS3_27
        simp only [chkS3_27, Bool.and_eq_true] at h
        have hmax : S₀.card ≤ 13 := by omega
        interval_cases ha_eq : S₀.card
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 0 0 := by simpa [show min S₀.card (32 - S₀.card) = 0 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 5 0 := by simpa [show min S₁.card (32 - S₁.card) = 5 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 27 790 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 1 0 := by simpa [show min S₀.card (32 - S₀.card) = 1 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₁.card (32 - S₁.card) = 6 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 25 790 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 2 0 := by simpa [show min S₀.card (32 - S₀.card) = 2 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₁.card (32 - S₁.card) = 7 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 23 790 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 3 0 := by simpa [show min S₀.card (32 - S₀.card) = 3 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 8 0 := by simpa [show min S₁.card (32 - S₁.card) = 8 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 21 790 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 4 0 := by simpa [show min S₀.card (32 - S₀.card) = 4 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₁.card (32 - S₁.card) = 9 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 19 790 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 5 0 := by simpa [show min S₀.card (32 - S₀.card) = 5 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₁.card (32 - S₁.card) = 10 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 17 790 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₀.card (32 - S₀.card) = 6 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 15 790 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₀.card (32 - S₀.card) = 7 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 13 790 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 8 0 := by simpa [show min S₀.card (32 - S₀.card) = 8 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 11 790 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₀.card (32 - S₀.card) = 9 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 14 0 := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 9 790 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₀.card (32 - S₀.card) = 10 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 15 0 := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 7 790 hA' hB' ht.1 ht.2).trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 11 [] := by simpa [show min S₀.card (32 - S₀.card) = 11 by omega] using hu
          have hv' : v ∈ f8_5.getD 16 [] := by simpa [show min S₁.card (32 - S₁.card) = 16 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 11 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 16 v hv'
          have hsq := checkSqPairList_sound h.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 790) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 5 by omega]; exact hsq)
          rw [show 27 - 2 * 11 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 12 [] := by simpa [show min S₀.card (32 - S₀.card) = 12 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 12 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 790) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 3 by omega]; exact hsq)
          rw [show 27 - 2 * 12 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 13 [] := by simpa [show min S₀.card (32 - S₀.card) = 13 by omega] using hu
          have hv' : v ∈ f8_5.getD 14 [] := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 13 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 14 v hv'
          have hsq := checkSqPairList_sound h.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 790) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 1 by omega]; exact hsq)
          rw [show 27 - 2 * 13 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
      · have h := thmS3_28
        simp only [chkS3_28, Bool.and_eq_true] at h
        have hmax : S₀.card ≤ 14 := by omega
        interval_cases ha_eq : S₀.card
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 0 0 := by simpa [show min S₀.card (32 - S₀.card) = 0 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 4 0 := by simpa [show min S₁.card (32 - S₁.card) = 4 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 28 832 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 1 0 := by simpa [show min S₀.card (32 - S₀.card) = 1 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 5 0 := by simpa [show min S₁.card (32 - S₁.card) = 5 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 26 832 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 2 0 := by simpa [show min S₀.card (32 - S₀.card) = 2 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₁.card (32 - S₁.card) = 6 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 24 832 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 3 0 := by simpa [show min S₀.card (32 - S₀.card) = 3 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₁.card (32 - S₁.card) = 7 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 22 832 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 4 0 := by simpa [show min S₀.card (32 - S₀.card) = 4 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 8 0 := by simpa [show min S₁.card (32 - S₁.card) = 8 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 20 832 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 5 0 := by simpa [show min S₀.card (32 - S₀.card) = 5 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₁.card (32 - S₁.card) = 9 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 18 832 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₀.card (32 - S₀.card) = 6 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₁.card (32 - S₁.card) = 10 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 16 832 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₀.card (32 - S₀.card) = 7 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 14 832 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 8 0 := by simpa [show min S₀.card (32 - S₀.card) = 8 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 12 832 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₀.card (32 - S₀.card) = 9 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 10 832 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₀.card (32 - S₀.card) = 10 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 14 0 := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 8 832 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₀.card (32 - S₀.card) = 11 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 15 0 := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 6 832 hA' hB' ht.1 ht.2).trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 12 [] := by simpa [show min S₀.card (32 - S₀.card) = 12 by omega] using hu
          have hv' : v ∈ f8_5.getD 16 [] := by simpa [show min S₁.card (32 - S₁.card) = 16 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 12 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 16 v hv'
          have hsq := checkSqPairList_sound h.1.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 832) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 4 by omega]; exact hsq)
          rw [show 28 - 2 * 12 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 13 [] := by simpa [show min S₀.card (32 - S₀.card) = 13 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 13 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 832) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 2 by omega]; exact hsq)
          rw [show 28 - 2 * 13 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · have ht := triOkBool_sound h.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 14 0 := by simpa [show min S₀.card (32 - S₀.card) = 14 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 14 0 := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 0 832 hA' hB' ht.1 ht.2).trans (by decide)
      · have h := thmS3_29
        simp only [chkS3_29, Bool.and_eq_true] at h
        have hmax : S₀.card ≤ 14 := by omega
        interval_cases ha_eq : S₀.card
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 0 0 := by simpa [show min S₀.card (32 - S₀.card) = 0 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 3 0 := by simpa [show min S₁.card (32 - S₁.card) = 3 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 29 870 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 1 0 := by simpa [show min S₀.card (32 - S₀.card) = 1 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 4 0 := by simpa [show min S₁.card (32 - S₁.card) = 4 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 27 870 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 2 0 := by simpa [show min S₀.card (32 - S₀.card) = 2 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 5 0 := by simpa [show min S₁.card (32 - S₁.card) = 5 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 25 870 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 3 0 := by simpa [show min S₀.card (32 - S₀.card) = 3 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₁.card (32 - S₁.card) = 6 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 23 870 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 4 0 := by simpa [show min S₀.card (32 - S₀.card) = 4 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₁.card (32 - S₁.card) = 7 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 21 870 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 5 0 := by simpa [show min S₀.card (32 - S₀.card) = 5 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 8 0 := by simpa [show min S₁.card (32 - S₁.card) = 8 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 19 870 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₀.card (32 - S₀.card) = 6 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₁.card (32 - S₁.card) = 9 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 17 870 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₀.card (32 - S₀.card) = 7 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₁.card (32 - S₁.card) = 10 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 15 870 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 8 0 := by simpa [show min S₀.card (32 - S₀.card) = 8 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 13 870 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₀.card (32 - S₀.card) = 9 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 11 870 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₀.card (32 - S₀.card) = 10 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 9 870 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₀.card (32 - S₀.card) = 11 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 14 0 := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 7 870 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₀.card (32 - S₀.card) = 12 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 15 0 := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 5 870 hA' hB' ht.1 ht.2).trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 13 [] := by simpa [show min S₀.card (32 - S₀.card) = 13 by omega] using hu
          have hv' : v ∈ f8_5.getD 16 [] := by simpa [show min S₁.card (32 - S₁.card) = 16 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 13 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 16 v hv'
          have hsq := checkSqPairList_sound h.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 870) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 3 by omega]; exact hsq)
          rw [show 29 - 2 * 13 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 14 [] := by simpa [show min S₀.card (32 - S₀.card) = 14 by omega] using hu
          have hv' : v ∈ f8_5.getD 15 [] := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 14 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 15 v hv'
          have hsq := checkSqPairList_sound h.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 870) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 1 by omega]; exact hsq)
          rw [show 29 - 2 * 14 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
      · have h := thmS3_30
        simp only [chkS3_30, Bool.and_eq_true] at h
        have hmax : S₀.card ≤ 15 := by omega
        interval_cases ha_eq : S₀.card
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 0 0 := by simpa [show min S₀.card (32 - S₀.card) = 0 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 2 0 := by simpa [show min S₁.card (32 - S₁.card) = 2 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 30 916 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 1 0 := by simpa [show min S₀.card (32 - S₀.card) = 1 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 3 0 := by simpa [show min S₁.card (32 - S₁.card) = 3 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 28 916 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 2 0 := by simpa [show min S₀.card (32 - S₀.card) = 2 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 4 0 := by simpa [show min S₁.card (32 - S₁.card) = 4 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 26 916 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 3 0 := by simpa [show min S₀.card (32 - S₀.card) = 3 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 5 0 := by simpa [show min S₁.card (32 - S₁.card) = 5 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 24 916 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 4 0 := by simpa [show min S₀.card (32 - S₀.card) = 4 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₁.card (32 - S₁.card) = 6 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 22 916 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 5 0 := by simpa [show min S₀.card (32 - S₀.card) = 5 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₁.card (32 - S₁.card) = 7 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 20 916 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₀.card (32 - S₀.card) = 6 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 8 0 := by simpa [show min S₁.card (32 - S₁.card) = 8 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 18 916 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₀.card (32 - S₀.card) = 7 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₁.card (32 - S₁.card) = 9 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 16 916 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 8 0 := by simpa [show min S₀.card (32 - S₀.card) = 8 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₁.card (32 - S₁.card) = 10 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 14 916 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₀.card (32 - S₀.card) = 9 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 12 916 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₀.card (32 - S₀.card) = 10 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 10 916 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₀.card (32 - S₀.card) = 11 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 8 916 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₀.card (32 - S₀.card) = 12 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 14 0 := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 6 916 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₀.card (32 - S₀.card) = 13 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 15 0 := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 4 916 hA' hB' ht.1 ht.2).trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 14 [] := by simpa [show min S₀.card (32 - S₀.card) = 14 by omega] using hu
          have hv' : v ∈ f8_5.getD 16 [] := by simpa [show min S₁.card (32 - S₁.card) = 16 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 14 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 16 v hv'
          have hsq := checkSqPairList_sound h.1.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 916) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 2 by omega]; exact hsq)
          rw [show 30 - 2 * 14 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
        · have ht := triOkBool_sound h.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 15 0 := by simpa [show min S₀.card (32 - S₀.card) = 15 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 15 0 := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 0 916 hA' hB' ht.1 ht.2).trans (by decide)
      · have h := thmS3_31
        simp only [chkS3_31, Bool.and_eq_true] at h
        have hmax : S₀.card ≤ 15 := by omega
        interval_cases ha_eq : S₀.card
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 0 0 := by simpa [show min S₀.card (32 - S₀.card) = 0 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 1 0 := by simpa [show min S₁.card (32 - S₁.card) = 1 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 31 966 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 1 0 := by simpa [show min S₀.card (32 - S₀.card) = 1 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 2 0 := by simpa [show min S₁.card (32 - S₁.card) = 2 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 29 966 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 2 0 := by simpa [show min S₀.card (32 - S₀.card) = 2 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 3 0 := by simpa [show min S₁.card (32 - S₁.card) = 3 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 27 966 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 3 0 := by simpa [show min S₀.card (32 - S₀.card) = 3 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 4 0 := by simpa [show min S₁.card (32 - S₁.card) = 4 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 25 966 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 4 0 := by simpa [show min S₀.card (32 - S₀.card) = 4 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 5 0 := by simpa [show min S₁.card (32 - S₁.card) = 5 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 23 966 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 5 0 := by simpa [show min S₀.card (32 - S₀.card) = 5 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₁.card (32 - S₁.card) = 6 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 21 966 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₀.card (32 - S₀.card) = 6 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₁.card (32 - S₁.card) = 7 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 19 966 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₀.card (32 - S₀.card) = 7 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 8 0 := by simpa [show min S₁.card (32 - S₁.card) = 8 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 17 966 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 8 0 := by simpa [show min S₀.card (32 - S₀.card) = 8 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₁.card (32 - S₁.card) = 9 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 15 966 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₀.card (32 - S₀.card) = 9 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₁.card (32 - S₁.card) = 10 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 13 966 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₀.card (32 - S₀.card) = 10 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 11 966 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₀.card (32 - S₀.card) = 11 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 9 966 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₀.card (32 - S₀.card) = 12 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 7 966 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₀.card (32 - S₀.card) = 13 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 14 0 := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 5 966 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 14 0 := by simpa [show min S₀.card (32 - S₀.card) = 14 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 15 0 := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 3 966 hA' hB' ht.1 ht.2).trans (by decide)
        · rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₀ with ⟨u, hu, hdu⟩
          rcases dim8_dom_compl (d := 5) (lim := 16) dim8_dom_5 (fun k hk => by omega) S₁ with ⟨v, hv, hdv⟩
          have hu' : u ∈ f8_5.getD 15 [] := by simpa [show min S₀.card (32 - S₀.card) = 15 by omega] using hu
          have hv' : v ∈ f8_5.getD 16 [] := by simpa [show min S₁.card (32 - S₁.card) = 16 by omega] using hv
          have huv := checkFrontierValid_sound f8_5_valid 15 u hu'
          have hvv := checkFrontierValid_sound f8_5_valid 16 v hv'
          have hsq := checkSqPairList_sound h.2 u hu' v hv'
          have hres := pair_normSq_le (bound := 966) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 1 by omega]; exact hsq)
          rw [show 31 - 2 * 15 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
      · have h := thmS3_32
        simp only [chkS3_32, Bool.and_eq_true] at h
        have hmax : S₀.card ≤ 16 := by omega
        interval_cases ha_eq : S₀.card
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 0 0 := by simpa [show min S₀.card (32 - S₀.card) = 0 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 0 0 := by simpa [show min S₁.card (32 - S₁.card) = 0 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 32 1024 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 1 0 := by simpa [show min S₀.card (32 - S₀.card) = 1 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 1 0 := by simpa [show min S₁.card (32 - S₁.card) = 1 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 30 1024 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 2 0 := by simpa [show min S₀.card (32 - S₀.card) = 2 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 2 0 := by simpa [show min S₁.card (32 - S₁.card) = 2 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 28 1024 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 3 0 := by simpa [show min S₀.card (32 - S₀.card) = 3 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 3 0 := by simpa [show min S₁.card (32 - S₁.card) = 3 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 26 1024 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 4 0 := by simpa [show min S₀.card (32 - S₀.card) = 4 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 4 0 := by simpa [show min S₁.card (32 - S₁.card) = 4 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 24 1024 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 5 0 := by simpa [show min S₀.card (32 - S₀.card) = 5 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 5 0 := by simpa [show min S₁.card (32 - S₁.card) = 5 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 22 1024 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₀.card (32 - S₀.card) = 6 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 6 0 := by simpa [show min S₁.card (32 - S₁.card) = 6 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 20 1024 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₀.card (32 - S₀.card) = 7 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 7 0 := by simpa [show min S₁.card (32 - S₁.card) = 7 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 18 1024 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 8 0 := by simpa [show min S₀.card (32 - S₀.card) = 8 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 8 0 := by simpa [show min S₁.card (32 - S₁.card) = 8 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 16 1024 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₀.card (32 - S₀.card) = 9 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 9 0 := by simpa [show min S₁.card (32 - S₁.card) = 9 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 14 1024 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₀.card (32 - S₀.card) = 10 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 10 0 := by simpa [show min S₁.card (32 - S₁.card) = 10 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 12 1024 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₀.card (32 - S₀.card) = 11 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 11 0 := by simpa [show min S₁.card (32 - S₁.card) = 11 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 10 1024 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₀.card (32 - S₀.card) = 12 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 12 0 := by simpa [show min S₁.card (32 - S₁.card) = 12 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 8 1024 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₀.card (32 - S₀.card) = 13 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 13 0 := by simpa [show min S₁.card (32 - S₁.card) = 13 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 6 1024 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 14 0 := by simpa [show min S₀.card (32 - S₀.card) = 14 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 14 0 := by simpa [show min S₁.card (32 - S₁.card) = 14 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 4 1024 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.1.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 15 0 := by simpa [show min S₀.card (32 - S₀.card) = 15 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 15 0 := by simpa [show min S₁.card (32 - S₁.card) = 15 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 2 1024 hA' hB' ht.1 ht.2).trans (by decide)
        · have ht := triOkBool_sound h.2
          have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq5_tbl.getD 16 0 := by simpa [show min S₀.card (32 - S₀.card) = 16 by omega] using hA
          have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq5_tbl.getD 16 0 := by simpa [show min S₁.card (32 - S₁.card) = 16 by omega] using hB
          exact (split_normSq_le_tri S₀ S₁ _ _ 0 1024 hA' hB' ht.1 ht.2).trans (by decide)
  have hSle : S.card ≤ 64 := by
    calc S.card ≤ Fintype.card (SignVec 6) := Finset.card_le_univ S
      _ = 64 := by simp [SignVec]
  by_cases h32 : S.card ≤ 32
  · have hmin : min S.card (64 - S.card) = S.card := min_eq_left (by omega)
    rw [hmin]; exact hhalf S h32
  · have hmin : min S.card (64 - S.card) = 64 - S.card := min_eq_right (by omega)
    rw [hmin, show (64 : ℕ) = 2 ^ 6 by norm_num, ← card_compl_signVec S]
    have h := hhalf Sᶜ (by rw [card_compl_signVec]; omega)
    rwa [absList_compl] at h

private def chkS2_24 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 24 0) 24 1312 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 23 0) 22 1312 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 22 0) 20 1312 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 21 0) 18 1312 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 20 0) 16 1312 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 19 0) 14 1312 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 18 0) 12 1312 && checkSqPairList (f8_6.getD 7 []) (f8_6.getD 17 []) 10 1312 && checkSqPairList (f8_6.getD 8 []) (f8_6.getD 16 []) 8 1312 && checkSqPairList (f8_6.getD 9 []) (f8_6.getD 15 []) 6 1312 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 14 0) 4 1312 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 13 0) 2 1312 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 12 0) 0 1312
private theorem thmS2_24 : chkS2_24 = true := by decide
private def chkS2_25 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 25 0) 25 1395 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 24 0) 23 1395 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 23 0) 21 1395 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 22 0) 19 1395 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 21 0) 17 1395 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 20 0) 15 1395 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 19 0) 13 1395 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 18 0) 11 1395 && checkSqPairList (f8_6.getD 8 []) (f8_6.getD 17 []) 9 1395 && checkSqPairList (f8_6.getD 9 []) (f8_6.getD 16 []) 7 1395 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 15 0) 5 1395 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 14 0) 3 1395 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 13 0) 1 1395
private theorem thmS2_25 : chkS2_25 = true := by decide
private def chkS2_26 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 26 0) 26 1480 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 25 0) 24 1480 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 24 0) 22 1480 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 23 0) 20 1480 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 22 0) 18 1480 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 21 0) 16 1480 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 20 0) 14 1480 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 19 0) 12 1480 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 18 0) 10 1480 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 17 0) 8 1480 && checkSqPairList (f8_6.getD 10 []) (f8_6.getD 16 []) 6 1480 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 15 0) 4 1480 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 14 0) 2 1480 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 13 0) 0 1480
private theorem thmS2_26 : chkS2_26 = true := by decide
private def chkS2_27 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 27 0) 27 1567 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 26 0) 25 1567 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 25 0) 23 1567 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 24 0) 21 1567 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 23 0) 19 1567 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 22 0) 17 1567 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 21 0) 15 1567 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 20 0) 13 1567 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 19 0) 11 1567 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 18 0) 9 1567 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 17 0) 7 1567 && checkSqPairList (f8_6.getD 11 []) (f8_6.getD 16 []) 5 1567 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 15 0) 3 1567 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 14 0) 1 1567
private theorem thmS2_27 : chkS2_27 = true := by decide
private def chkS2_28 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 28 0) 28 1656 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 27 0) 26 1656 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 26 0) 24 1656 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 25 0) 22 1656 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 24 0) 20 1656 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 23 0) 18 1656 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 22 0) 16 1656 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 21 0) 14 1656 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 20 0) 12 1656 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 19 0) 10 1656 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 18 0) 8 1656 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 17 0) 6 1656 && checkSqPairList (f8_6.getD 12 []) (f8_6.getD 16 []) 4 1656 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 15 0) 2 1656 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 14 0) 0 1656
private theorem thmS2_28 : chkS2_28 = true := by decide
private def chkS2_29 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 29 0) 29 1748 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 28 0) 27 1748 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 27 0) 25 1748 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 26 0) 23 1748 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 25 0) 21 1748 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 24 0) 19 1748 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 23 0) 17 1748 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 22 0) 15 1748 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 21 0) 13 1748 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 20 0) 11 1748 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 19 0) 9 1748 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 18 0) 7 1748 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 17 0) 5 1748 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 16 0) 3 1748 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 15 0) 1 1748
private theorem thmS2_29 : chkS2_29 = true := by decide
private def chkS2_30 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 30 0) 30 1843 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 29 0) 28 1843 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 28 0) 26 1843 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 27 0) 24 1843 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 26 0) 22 1843 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 25 0) 20 1843 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 24 0) 18 1843 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 23 0) 16 1843 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 22 0) 14 1843 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 21 0) 12 1843 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 20 0) 10 1843 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 19 0) 8 1843 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 18 0) 6 1843 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 17 0) 4 1843 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 16 0) 2 1843 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 15 0) 0 1843
private theorem thmS2_30 : chkS2_30 = true := by decide
private def chkS2_31 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 31 0) 31 1943 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 30 0) 29 1943 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 29 0) 27 1943 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 28 0) 25 1943 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 27 0) 23 1943 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 26 0) 21 1943 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 25 0) 19 1943 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 24 0) 17 1943 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 23 0) 15 1943 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 22 0) 13 1943 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 21 0) 11 1943 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 20 0) 9 1943 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 19 0) 7 1943 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 18 0) 5 1943 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 17 0) 3 1943 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 16 0) 1 1943
private theorem thmS2_31 : chkS2_31 = true := by decide
private def chkS2_32 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 32 0) 32 2048 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 31 0) 30 2048 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 30 0) 28 2048 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 29 0) 26 2048 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 28 0) 24 2048 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 27 0) 22 2048 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 26 0) 20 2048 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 25 0) 18 2048 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 24 0) 16 2048 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 23 0) 14 2048 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 22 0) 12 2048 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 21 0) 10 2048 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 20 0) 8 2048 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 19 0) 6 2048 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 18 0) 4 2048 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 17 0) 2 2048 && triOkBool (maxSq6_tbl.getD 16 0) (maxSq6_tbl.getD 16 0) 0 2048
private theorem thmS2_32 : chkS2_32 = true := by decide
private def chkS2_33 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 31 0) 33 2147 && decide ((maxSq6_tbl.getD 1 0) + (maxSq6_tbl.getD 32 0) + 2 * 1 * Int.toNat ((0 : ℤ) * (32 : ℤ) + (hammingTail 6 (0) : ℤ)) + 31 * 31 ≤ 2147) && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 31 0) 29 2147 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 30 0) 27 2147 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 29 0) 25 2147 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 28 0) 23 2147 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 27 0) 21 2147 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 26 0) 19 2147 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 25 0) 17 2147 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 24 0) 15 2147 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 23 0) 13 2147 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 22 0) 11 2147 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 21 0) 9 2147 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 20 0) 7 2147 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 19 0) 5 2147 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 18 0) 3 2147 && triOkBool (maxSq6_tbl.getD 16 0) (maxSq6_tbl.getD 17 0) 1 2147
private theorem thmS2_33 : chkS2_33 = true := by decide
private def chkS2_34 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 30 0) 34 2249 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 31 0) 32 2249 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 32 0) 30 2249 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 31 0) 28 2249 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 30 0) 26 2249 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 29 0) 24 2249 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 28 0) 22 2249 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 27 0) 20 2249 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 26 0) 18 2249 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 25 0) 16 2249 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 24 0) 14 2249 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 23 0) 12 2249 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 22 0) 10 2249 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 21 0) 8 2249 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 20 0) 6 2249 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 19 0) 4 2249 && triOkBool (maxSq6_tbl.getD 16 0) (maxSq6_tbl.getD 18 0) 2 2249 && triOkBool (maxSq6_tbl.getD 17 0) (maxSq6_tbl.getD 17 0) 0 2249
private theorem thmS2_34 : chkS2_34 = true := by decide
private def chkS2_35 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 29 0) 35 2353 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 30 0) 33 2353 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 31 0) 31 2353 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 32 0) 29 2353 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 31 0) 27 2353 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 30 0) 25 2353 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 29 0) 23 2353 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 28 0) 21 2353 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 27 0) 19 2353 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 26 0) 17 2353 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 25 0) 15 2353 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 24 0) 13 2353 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 23 0) 11 2353 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 22 0) 9 2353 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 21 0) 7 2353 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 20 0) 5 2353 && triOkBool (maxSq6_tbl.getD 16 0) (maxSq6_tbl.getD 19 0) 3 2353 && triOkBool (maxSq6_tbl.getD 17 0) (maxSq6_tbl.getD 18 0) 1 2353
private theorem thmS2_35 : chkS2_35 = true := by decide
private def chkS2_36 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 28 0) 36 2459 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 29 0) 34 2459 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 30 0) 32 2459 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 31 0) 30 2459 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 32 0) 28 2459 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 31 0) 26 2459 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 30 0) 24 2459 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 29 0) 22 2459 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 28 0) 20 2459 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 27 0) 18 2459 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 26 0) 16 2459 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 25 0) 14 2459 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 24 0) 12 2459 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 23 0) 10 2459 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 22 0) 8 2459 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 21 0) 6 2459 && triOkBool (maxSq6_tbl.getD 16 0) (maxSq6_tbl.getD 20 0) 4 2459 && triOkBool (maxSq6_tbl.getD 17 0) (maxSq6_tbl.getD 19 0) 2 2459 && triOkBool (maxSq6_tbl.getD 18 0) (maxSq6_tbl.getD 18 0) 0 2459
private theorem thmS2_36 : chkS2_36 = true := by decide
private def chkS2_37 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 27 0) 37 2568 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 28 0) 35 2568 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 29 0) 33 2568 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 30 0) 31 2568 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 31 0) 29 2568 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 32 0) 27 2568 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 31 0) 25 2568 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 30 0) 23 2568 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 29 0) 21 2568 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 28 0) 19 2568 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 27 0) 17 2568 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 26 0) 15 2568 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 25 0) 13 2568 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 24 0) 11 2568 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 23 0) 9 2568 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 22 0) 7 2568 && triOkBool (maxSq6_tbl.getD 16 0) (maxSq6_tbl.getD 21 0) 5 2568 && triOkBool (maxSq6_tbl.getD 17 0) (maxSq6_tbl.getD 20 0) 3 2568 && triOkBool (maxSq6_tbl.getD 18 0) (maxSq6_tbl.getD 19 0) 1 2568
private theorem thmS2_37 : chkS2_37 = true := by decide
private def chkS2_38 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 26 0) 38 2678 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 27 0) 36 2678 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 28 0) 34 2678 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 29 0) 32 2678 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 30 0) 30 2678 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 31 0) 28 2678 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 32 0) 26 2678 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 31 0) 24 2678 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 30 0) 22 2678 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 29 0) 20 2678 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 28 0) 18 2678 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 27 0) 16 2678 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 26 0) 14 2678 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 25 0) 12 2678 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 24 0) 10 2678 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 23 0) 8 2678 && triOkBool (maxSq6_tbl.getD 16 0) (maxSq6_tbl.getD 22 0) 6 2678 && triOkBool (maxSq6_tbl.getD 17 0) (maxSq6_tbl.getD 21 0) 4 2678 && triOkBool (maxSq6_tbl.getD 18 0) (maxSq6_tbl.getD 20 0) 2 2678 && triOkBool (maxSq6_tbl.getD 19 0) (maxSq6_tbl.getD 19 0) 0 2678
private theorem thmS2_38 : chkS2_38 = true := by decide
private def chkS2_39 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 25 0) 39 2792 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 26 0) 37 2792 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 27 0) 35 2792 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 28 0) 33 2792 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 29 0) 31 2792 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 30 0) 29 2792 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 31 0) 27 2792 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 32 0) 25 2792 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 31 0) 23 2792 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 30 0) 21 2792 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 29 0) 19 2792 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 28 0) 17 2792 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 27 0) 15 2792 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 26 0) 13 2792 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 25 0) 11 2792 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 24 0) 9 2792 && triOkBool (maxSq6_tbl.getD 16 0) (maxSq6_tbl.getD 23 0) 7 2792 && triOkBool (maxSq6_tbl.getD 17 0) (maxSq6_tbl.getD 22 0) 5 2792 && triOkBool (maxSq6_tbl.getD 18 0) (maxSq6_tbl.getD 21 0) 3 2792 && triOkBool (maxSq6_tbl.getD 19 0) (maxSq6_tbl.getD 20 0) 1 2792
private theorem thmS2_39 : chkS2_39 = true := by decide
private def chkS2_40 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 24 0) 40 2907 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 25 0) 38 2907 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 26 0) 36 2907 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 27 0) 34 2907 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 28 0) 32 2907 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 29 0) 30 2907 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 30 0) 28 2907 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 31 0) 26 2907 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 32 0) 24 2907 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 31 0) 22 2907 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 30 0) 20 2907 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 29 0) 18 2907 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 28 0) 16 2907 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 27 0) 14 2907 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 26 0) 12 2907 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 25 0) 10 2907 && triOkBool (maxSq6_tbl.getD 16 0) (maxSq6_tbl.getD 24 0) 8 2907 && triOkBool (maxSq6_tbl.getD 17 0) (maxSq6_tbl.getD 23 0) 6 2907 && triOkBool (maxSq6_tbl.getD 18 0) (maxSq6_tbl.getD 22 0) 4 2907 && triOkBool (maxSq6_tbl.getD 19 0) (maxSq6_tbl.getD 21 0) 2 2907 && triOkBool (maxSq6_tbl.getD 20 0) (maxSq6_tbl.getD 20 0) 0 2907
private theorem thmS2_40 : chkS2_40 = true := by decide
private def chkS2_41 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 23 0) 41 3025 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 24 0) 39 3025 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 25 0) 37 3025 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 26 0) 35 3025 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 27 0) 33 3025 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 28 0) 31 3025 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 29 0) 29 3025 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 30 0) 27 3025 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 31 0) 25 3025 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 32 0) 23 3025 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 31 0) 21 3025 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 30 0) 19 3025 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 29 0) 17 3025 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 28 0) 15 3025 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 27 0) 13 3025 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 26 0) 11 3025 && triOkBool (maxSq6_tbl.getD 16 0) (maxSq6_tbl.getD 25 0) 9 3025 && triOkBool (maxSq6_tbl.getD 17 0) (maxSq6_tbl.getD 24 0) 7 3025 && triOkBool (maxSq6_tbl.getD 18 0) (maxSq6_tbl.getD 23 0) 5 3025 && triOkBool (maxSq6_tbl.getD 19 0) (maxSq6_tbl.getD 22 0) 3 3025 && triOkBool (maxSq6_tbl.getD 20 0) (maxSq6_tbl.getD 21 0) 1 3025
private theorem thmS2_41 : chkS2_41 = true := by decide
private def chkS2_42 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 22 0) 42 3145 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 23 0) 40 3145 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 24 0) 38 3145 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 25 0) 36 3145 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 26 0) 34 3145 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 27 0) 32 3145 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 28 0) 30 3145 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 29 0) 28 3145 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 30 0) 26 3145 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 31 0) 24 3145 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 32 0) 22 3145 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 31 0) 20 3145 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 30 0) 18 3145 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 29 0) 16 3145 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 28 0) 14 3145 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 27 0) 12 3145 && triOkBool (maxSq6_tbl.getD 16 0) (maxSq6_tbl.getD 26 0) 10 3145 && triOkBool (maxSq6_tbl.getD 17 0) (maxSq6_tbl.getD 25 0) 8 3145 && triOkBool (maxSq6_tbl.getD 18 0) (maxSq6_tbl.getD 24 0) 6 3145 && triOkBool (maxSq6_tbl.getD 19 0) (maxSq6_tbl.getD 23 0) 4 3145 && triOkBool (maxSq6_tbl.getD 20 0) (maxSq6_tbl.getD 22 0) 2 3145 && triOkBool (maxSq6_tbl.getD 21 0) (maxSq6_tbl.getD 21 0) 0 3145
private theorem thmS2_42 : chkS2_42 = true := by decide
private def chkS2_43 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 21 0) 43 3267 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 22 0) 41 3267 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 23 0) 39 3267 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 24 0) 37 3267 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 25 0) 35 3267 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 26 0) 33 3267 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 27 0) 31 3267 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 28 0) 29 3267 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 29 0) 27 3267 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 30 0) 25 3267 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 31 0) 23 3267 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 32 0) 21 3267 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 31 0) 19 3267 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 30 0) 17 3267 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 29 0) 15 3267 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 28 0) 13 3267 && triOkBool (maxSq6_tbl.getD 16 0) (maxSq6_tbl.getD 27 0) 11 3267 && triOkBool (maxSq6_tbl.getD 17 0) (maxSq6_tbl.getD 26 0) 9 3267 && triOkBool (maxSq6_tbl.getD 18 0) (maxSq6_tbl.getD 25 0) 7 3267 && triOkBool (maxSq6_tbl.getD 19 0) (maxSq6_tbl.getD 24 0) 5 3267 && triOkBool (maxSq6_tbl.getD 20 0) (maxSq6_tbl.getD 23 0) 3 3267 && triOkBool (maxSq6_tbl.getD 21 0) (maxSq6_tbl.getD 22 0) 1 3267
private theorem thmS2_43 : chkS2_43 = true := by decide
private def chkS2_44 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 20 0) 44 3392 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 21 0) 42 3392 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 22 0) 40 3392 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 23 0) 38 3392 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 24 0) 36 3392 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 25 0) 34 3392 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 26 0) 32 3392 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 27 0) 30 3392 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 28 0) 28 3392 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 29 0) 26 3392 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 30 0) 24 3392 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 31 0) 22 3392 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 32 0) 20 3392 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 31 0) 18 3392 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 30 0) 16 3392 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 29 0) 14 3392 && triOkBool (maxSq6_tbl.getD 16 0) (maxSq6_tbl.getD 28 0) 12 3392 && triOkBool (maxSq6_tbl.getD 17 0) (maxSq6_tbl.getD 27 0) 10 3392 && triOkBool (maxSq6_tbl.getD 18 0) (maxSq6_tbl.getD 26 0) 8 3392 && triOkBool (maxSq6_tbl.getD 19 0) (maxSq6_tbl.getD 25 0) 6 3392 && triOkBool (maxSq6_tbl.getD 20 0) (maxSq6_tbl.getD 24 0) 4 3392 && triOkBool (maxSq6_tbl.getD 21 0) (maxSq6_tbl.getD 23 0) 2 3392 && triOkBool (maxSq6_tbl.getD 22 0) (maxSq6_tbl.getD 22 0) 0 3392
private theorem thmS2_44 : chkS2_44 = true := by decide
private def chkS2_45 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 19 0) 45 3519 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 20 0) 43 3519 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 21 0) 41 3519 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 22 0) 39 3519 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 23 0) 37 3519 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 24 0) 35 3519 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 25 0) 33 3519 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 26 0) 31 3519 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 27 0) 29 3519 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 28 0) 27 3519 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 29 0) 25 3519 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 30 0) 23 3519 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 31 0) 21 3519 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 32 0) 19 3519 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 31 0) 17 3519 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 30 0) 15 3519 && triOkBool (maxSq6_tbl.getD 16 0) (maxSq6_tbl.getD 29 0) 13 3519 && triOkBool (maxSq6_tbl.getD 17 0) (maxSq6_tbl.getD 28 0) 11 3519 && triOkBool (maxSq6_tbl.getD 18 0) (maxSq6_tbl.getD 27 0) 9 3519 && triOkBool (maxSq6_tbl.getD 19 0) (maxSq6_tbl.getD 26 0) 7 3519 && triOkBool (maxSq6_tbl.getD 20 0) (maxSq6_tbl.getD 25 0) 5 3519 && triOkBool (maxSq6_tbl.getD 21 0) (maxSq6_tbl.getD 24 0) 3 3519 && triOkBool (maxSq6_tbl.getD 22 0) (maxSq6_tbl.getD 23 0) 1 3519
private theorem thmS2_45 : chkS2_45 = true := by decide
private def chkS2_46 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 18 0) 46 3648 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 19 0) 44 3648 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 20 0) 42 3648 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 21 0) 40 3648 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 22 0) 38 3648 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 23 0) 36 3648 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 24 0) 34 3648 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 25 0) 32 3648 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 26 0) 30 3648 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 27 0) 28 3648 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 28 0) 26 3648 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 29 0) 24 3648 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 30 0) 22 3648 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 31 0) 20 3648 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 32 0) 18 3648 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 31 0) 16 3648 && triOkBool (maxSq6_tbl.getD 16 0) (maxSq6_tbl.getD 30 0) 14 3648 && triOkBool (maxSq6_tbl.getD 17 0) (maxSq6_tbl.getD 29 0) 12 3648 && triOkBool (maxSq6_tbl.getD 18 0) (maxSq6_tbl.getD 28 0) 10 3648 && triOkBool (maxSq6_tbl.getD 19 0) (maxSq6_tbl.getD 27 0) 8 3648 && triOkBool (maxSq6_tbl.getD 20 0) (maxSq6_tbl.getD 26 0) 6 3648 && triOkBool (maxSq6_tbl.getD 21 0) (maxSq6_tbl.getD 25 0) 4 3648 && triOkBool (maxSq6_tbl.getD 22 0) (maxSq6_tbl.getD 24 0) 2 3648 && triOkBool (maxSq6_tbl.getD 23 0) (maxSq6_tbl.getD 23 0) 0 3648
private theorem thmS2_46 : chkS2_46 = true := by decide
private def chkS2_47 : Bool :=
  triOkBool (maxSq6_tbl.getD 0 0) (maxSq6_tbl.getD 17 0) 47 3779 && triOkBool (maxSq6_tbl.getD 1 0) (maxSq6_tbl.getD 18 0) 45 3779 && triOkBool (maxSq6_tbl.getD 2 0) (maxSq6_tbl.getD 19 0) 43 3779 && triOkBool (maxSq6_tbl.getD 3 0) (maxSq6_tbl.getD 20 0) 41 3779 && triOkBool (maxSq6_tbl.getD 4 0) (maxSq6_tbl.getD 21 0) 39 3779 && triOkBool (maxSq6_tbl.getD 5 0) (maxSq6_tbl.getD 22 0) 37 3779 && triOkBool (maxSq6_tbl.getD 6 0) (maxSq6_tbl.getD 23 0) 35 3779 && triOkBool (maxSq6_tbl.getD 7 0) (maxSq6_tbl.getD 24 0) 33 3779 && triOkBool (maxSq6_tbl.getD 8 0) (maxSq6_tbl.getD 25 0) 31 3779 && triOkBool (maxSq6_tbl.getD 9 0) (maxSq6_tbl.getD 26 0) 29 3779 && triOkBool (maxSq6_tbl.getD 10 0) (maxSq6_tbl.getD 27 0) 27 3779 && triOkBool (maxSq6_tbl.getD 11 0) (maxSq6_tbl.getD 28 0) 25 3779 && triOkBool (maxSq6_tbl.getD 12 0) (maxSq6_tbl.getD 29 0) 23 3779 && triOkBool (maxSq6_tbl.getD 13 0) (maxSq6_tbl.getD 30 0) 21 3779 && triOkBool (maxSq6_tbl.getD 14 0) (maxSq6_tbl.getD 31 0) 19 3779 && triOkBool (maxSq6_tbl.getD 15 0) (maxSq6_tbl.getD 32 0) 17 3779 && triOkBool (maxSq6_tbl.getD 16 0) (maxSq6_tbl.getD 31 0) 15 3779 && triOkBool (maxSq6_tbl.getD 17 0) (maxSq6_tbl.getD 30 0) 13 3779 && triOkBool (maxSq6_tbl.getD 18 0) (maxSq6_tbl.getD 29 0) 11 3779 && triOkBool (maxSq6_tbl.getD 19 0) (maxSq6_tbl.getD 28 0) 9 3779 && triOkBool (maxSq6_tbl.getD 20 0) (maxSq6_tbl.getD 27 0) 7 3779 && triOkBool (maxSq6_tbl.getD 21 0) (maxSq6_tbl.getD 26 0) 5 3779 && triOkBool (maxSq6_tbl.getD 22 0) (maxSq6_tbl.getD 25 0) 3 3779 && triOkBool (maxSq6_tbl.getD 23 0) (maxSq6_tbl.getD 24 0) 1 3779
private theorem thmS2_47 : chkS2_47 = true := by decide

private theorem B7_tbl_eq_maxSq7_lo (m : ℕ) (hm : m ≤ 23) :
    maxSq7.getD m 0 = B7_tbl.getD m 0 := by
  interval_cases m <;> decide

private theorem dim7_row_24 (S : Finset (SignVec 7)) (hm_eq : S.card = 24) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 24 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (24 - 2 * S₀.card) * (24 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_24
  simp only [chkS2_24, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 12 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 1312 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 1312 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 1312 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 1312 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 1312 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 1312 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₁.card (64 - S₁.card) = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 1312 hA' hB' ht.1 ht.2).trans (by decide)
  · rcases dim8_dom_6 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_6 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_6.getD 7 [] := by simpa [show S₀.card = 7 by omega] using hu
    have hv' : v ∈ f8_6.getD 17 [] := by simpa [show S₁.card = 17 by omega] using hv
    have huv := checkFrontierValid_sound f8_6_valid 7 u hu'
    have hvv := checkFrontierValid_sound f8_6_valid 17 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1312) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 10 by omega]; exact hsq)
    rw [show 24 - 2 * 7 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · rcases dim8_dom_6 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_6 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_6.getD 8 [] := by simpa [show S₀.card = 8 by omega] using hu
    have hv' : v ∈ f8_6.getD 16 [] := by simpa [show S₁.card = 16 by omega] using hv
    have huv := checkFrontierValid_sound f8_6_valid 8 u hu'
    have hvv := checkFrontierValid_sound f8_6_valid 16 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1312) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 8 by omega]; exact hsq)
    rw [show 24 - 2 * 8 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · rcases dim8_dom_6 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_6 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_6.getD 9 [] := by simpa [show S₀.card = 9 by omega] using hu
    have hv' : v ∈ f8_6.getD 15 [] := by simpa [show S₁.card = 15 by omega] using hv
    have huv := checkFrontierValid_sound f8_6_valid 9 u hu'
    have hvv := checkFrontierValid_sound f8_6_valid 15 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1312) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 6 by omega]; exact hsq)
    rw [show 24 - 2 * 9 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₁.card (64 - S₁.card) = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 1312 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₁.card (64 - S₁.card) = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 1312 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₁.card (64 - S₁.card) = 12 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 1312 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_25 (S : Finset (SignVec 7)) (hm_eq : S.card = 25) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 25 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (25 - 2 * S₀.card) * (25 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_25
  simp only [chkS2_25, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 12 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 1395 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 1395 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 1395 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 1395 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 1395 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 1395 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 1395 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₁.card (64 - S₁.card) = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 1395 hA' hB' ht.1 ht.2).trans (by decide)
  · rcases dim8_dom_6 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_6 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_6.getD 8 [] := by simpa [show S₀.card = 8 by omega] using hu
    have hv' : v ∈ f8_6.getD 17 [] := by simpa [show S₁.card = 17 by omega] using hv
    have huv := checkFrontierValid_sound f8_6_valid 8 u hu'
    have hvv := checkFrontierValid_sound f8_6_valid 17 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1395) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 9 by omega]; exact hsq)
    rw [show 25 - 2 * 8 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · rcases dim8_dom_6 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_6 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_6.getD 9 [] := by simpa [show S₀.card = 9 by omega] using hu
    have hv' : v ∈ f8_6.getD 16 [] := by simpa [show S₁.card = 16 by omega] using hv
    have huv := checkFrontierValid_sound f8_6_valid 9 u hu'
    have hvv := checkFrontierValid_sound f8_6_valid 16 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1395) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 7 by omega]; exact hsq)
    rw [show 25 - 2 * 9 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₁.card (64 - S₁.card) = 15 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 1395 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₁.card (64 - S₁.card) = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 1395 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₁.card (64 - S₁.card) = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 1395 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_26 (S : Finset (SignVec 7)) (hm_eq : S.card = 26) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 26 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (26 - 2 * S₀.card) * (26 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_26
  simp only [chkS2_26, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 13 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 1480 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 1480 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 1480 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 1480 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 1480 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 1480 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 1480 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 1480 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₁.card (64 - S₁.card) = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 1480 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₁.card (64 - S₁.card) = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 1480 hA' hB' ht.1 ht.2).trans (by decide)
  · rcases dim8_dom_6 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_6 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_6.getD 10 [] := by simpa [show S₀.card = 10 by omega] using hu
    have hv' : v ∈ f8_6.getD 16 [] := by simpa [show S₁.card = 16 by omega] using hv
    have huv := checkFrontierValid_sound f8_6_valid 10 u hu'
    have hvv := checkFrontierValid_sound f8_6_valid 16 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1480) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 6 by omega]; exact hsq)
    rw [show 26 - 2 * 10 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₁.card (64 - S₁.card) = 15 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 1480 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₁.card (64 - S₁.card) = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 1480 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₁.card (64 - S₁.card) = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 1480 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_27 (S : Finset (SignVec 7)) (hm_eq : S.card = 27) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 27 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (27 - 2 * S₀.card) * (27 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_27
  simp only [chkS2_27, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 13 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 1567 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 1567 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 1567 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 1567 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 1567 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 1567 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 1567 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 1567 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 1567 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₁.card (64 - S₁.card) = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 1567 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₁.card (64 - S₁.card) = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 1567 hA' hB' ht.1 ht.2).trans (by decide)
  · rcases dim8_dom_6 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_6 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_6.getD 11 [] := by simpa [show S₀.card = 11 by omega] using hu
    have hv' : v ∈ f8_6.getD 16 [] := by simpa [show S₁.card = 16 by omega] using hv
    have huv := checkFrontierValid_sound f8_6_valid 11 u hu'
    have hvv := checkFrontierValid_sound f8_6_valid 16 v hv'
    have hsq := checkSqPairList_sound h.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1567) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 5 by omega]; exact hsq)
    rw [show 27 - 2 * 11 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₁.card (64 - S₁.card) = 15 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 1567 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₁.card (64 - S₁.card) = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 1567 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_28 (S : Finset (SignVec 7)) (hm_eq : S.card = 28) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 28 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (28 - 2 * S₀.card) * (28 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_28
  simp only [chkS2_28, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 14 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 1656 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 1656 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 1656 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 1656 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 1656 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 1656 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 1656 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 1656 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 1656 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 1656 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₁.card (64 - S₁.card) = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 1656 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₁.card (64 - S₁.card) = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 1656 hA' hB' ht.1 ht.2).trans (by decide)
  · rcases dim8_dom_6 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_6 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_6.getD 12 [] := by simpa [show S₀.card = 12 by omega] using hu
    have hv' : v ∈ f8_6.getD 16 [] := by simpa [show S₁.card = 16 by omega] using hv
    have huv := checkFrontierValid_sound f8_6_valid 12 u hu'
    have hvv := checkFrontierValid_sound f8_6_valid 16 v hv'
    have hsq := checkSqPairList_sound h.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1656) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 4 by omega]; exact hsq)
    rw [show 28 - 2 * 12 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₁.card (64 - S₁.card) = 15 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 1656 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₁.card (64 - S₁.card) = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 1656 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_29 (S : Finset (SignVec 7)) (hm_eq : S.card = 29) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 29 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (29 - 2 * S₀.card) * (29 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_29
  simp only [chkS2_29, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 14 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 1748 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 1748 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 1748 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 1748 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 1748 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 1748 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 1748 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 1748 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 1748 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 1748 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 1748 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₁.card (64 - S₁.card) = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 1748 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₁.card (64 - S₁.card) = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 1748 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₁.card (64 - S₁.card) = 16 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 1748 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₁.card (64 - S₁.card) = 15 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 1748 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_30 (S : Finset (SignVec 7)) (hm_eq : S.card = 30) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 30 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (30 - 2 * S₀.card) * (30 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_30
  simp only [chkS2_30, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 15 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 30 1843 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 1843 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 1843 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 1843 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 1843 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 1843 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 1843 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 1843 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 1843 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 1843 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 1843 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 1843 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₁.card (64 - S₁.card) = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 1843 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₁.card (64 - S₁.card) = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 1843 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₁.card (64 - S₁.card) = 16 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 1843 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₁.card (64 - S₁.card) = 15 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 1843 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_31 (S : Finset (SignVec 7)) (hm_eq : S.card = 31) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 31 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (31 - 2 * S₀.card) * (31 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_31
  simp only [chkS2_31, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 15 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 31 1943 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 1943 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 1943 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 1943 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 1943 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 1943 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 1943 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 1943 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 1943 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 1943 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 1943 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 1943 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 1943 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₁.card (64 - S₁.card) = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 1943 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₁.card (64 - S₁.card) = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 1943 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₁.card (64 - S₁.card) = 16 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 1943 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_32 (S : Finset (SignVec 7)) (hm_eq : S.card = 32) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 32 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (32 - 2 * S₀.card) * (32 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_32
  simp only [chkS2_32, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 16 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 32 0 := by simpa [show min S₁.card (64 - S₁.card) = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 32 2048 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 30 2048 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 2048 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 2048 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 2048 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 2048 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 2048 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 2048 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 2048 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 2048 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 2048 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 2048 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 2048 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 2048 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₁.card (64 - S₁.card) = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 2048 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₁.card (64 - S₁.card) = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 2048 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₀.card (64 - S₀.card) = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₁.card (64 - S₁.card) = 16 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 2048 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_33 (S : Finset (SignVec 7)) (hm_eq : S.card = 33) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 33 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (33 - 2 * S₀.card) * (33 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_33
  simp only [chkS2_33, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 16 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 33 2147 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 32 0 := by simpa [show min S₁.card (64 - S₁.card) = 32 by omega] using hB
    have hL' : Int.toNat ((0 : ℤ) * ((min S₁.card (2 ^ 6 - S₁.card) : ℕ) : ℤ) + (hammingTail 6 (0) : ℤ)) ≤ Int.toNat ((0 : ℤ) * (32 : ℤ) + (hammingTail 6 (0) : ℤ)) := by
      rw [show min S₁.card (2 ^ 6 - S₁.card) = 32 by omega]; simp
    have hD' : maxSq6_tbl.getD 1 0 + maxSq6_tbl.getD 32 0 + 2 * S₀.card * Int.toNat ((0 : ℤ) * (32 : ℤ) + (hammingTail 6 (0) : ℤ)) + 31 * 31 ≤ 2147 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 31 _ 2147 (0) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 2147 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 2147 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 2147 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 2147 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 2147 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 2147 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 2147 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 2147 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 2147 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 2147 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 2147 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 2147 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 2147 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₁.card (64 - S₁.card) = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 2147 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₀.card (64 - S₀.card) = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₁.card (64 - S₁.card) = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 2147 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_34 (S : Finset (SignVec 7)) (hm_eq : S.card = 34) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 34 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (34 - 2 * S₀.card) * (34 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_34
  simp only [chkS2_34, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 17 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 34 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 32 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 32 0 := by simpa [show min S₁.card (64 - S₁.card) = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 30 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₀.card (64 - S₀.card) = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₁.card (64 - S₁.card) = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 2249 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₀.card (64 - S₀.card) = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₁.card (64 - S₁.card) = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 2249 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_35 (S : Finset (SignVec 7)) (hm_eq : S.card = 35) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 35 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (35 - 2 * S₀.card) * (35 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_35
  simp only [chkS2_35, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 17 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 35 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 33 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 31 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 32 0 := by simpa [show min S₁.card (64 - S₁.card) = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₀.card (64 - S₀.card) = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 2353 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₀.card (64 - S₀.card) = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₁.card (64 - S₁.card) = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 2353 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_36 (S : Finset (SignVec 7)) (hm_eq : S.card = 36) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 36 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (36 - 2 * S₀.card) * (36 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_36
  simp only [chkS2_36, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 18 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 36 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 34 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 32 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 30 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 32 0 := by simpa [show min S₁.card (64 - S₁.card) = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₀.card (64 - S₀.card) = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₀.card (64 - S₀.card) = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 2459 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₀.card (64 - S₀.card) = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₁.card (64 - S₁.card) = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 2459 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_37 (S : Finset (SignVec 7)) (hm_eq : S.card = 37) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 37 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (37 - 2 * S₀.card) * (37 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_37
  simp only [chkS2_37, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 18 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 37 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 35 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 33 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 31 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 32 0 := by simpa [show min S₁.card (64 - S₁.card) = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₀.card (64 - S₀.card) = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₀.card (64 - S₀.card) = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 2568 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₀.card (64 - S₀.card) = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 2568 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_38 (S : Finset (SignVec 7)) (hm_eq : S.card = 38) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 38 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (38 - 2 * S₀.card) * (38 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_38
  simp only [chkS2_38, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 19 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 38 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 36 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 34 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 32 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 30 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 32 0 := by simpa [show min S₁.card (64 - S₁.card) = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₀.card (64 - S₀.card) = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₀.card (64 - S₀.card) = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₀.card (64 - S₀.card) = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 2678 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₀.card (64 - S₀.card) = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 2678 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_39 (S : Finset (SignVec 7)) (hm_eq : S.card = 39) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 39 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (39 - 2 * S₀.card) * (39 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_39
  simp only [chkS2_39, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 19 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 39 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 37 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 35 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 33 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 31 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 32 0 := by simpa [show min S₁.card (64 - S₁.card) = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₀.card (64 - S₀.card) = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₀.card (64 - S₀.card) = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₀.card (64 - S₀.card) = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 2792 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₀.card (64 - S₀.card) = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 2792 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_40 (S : Finset (SignVec 7)) (hm_eq : S.card = 40) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 40 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (40 - 2 * S₀.card) * (40 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_40
  simp only [chkS2_40, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 20 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 40 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 38 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 36 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 34 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 32 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 30 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 32 0 := by simpa [show min S₁.card (64 - S₁.card) = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₀.card (64 - S₀.card) = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₀.card (64 - S₀.card) = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₀.card (64 - S₀.card) = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₀.card (64 - S₀.card) = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 2907 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₀.card (64 - S₀.card) = 20 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 2907 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_41 (S : Finset (SignVec 7)) (hm_eq : S.card = 41) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 41 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (41 - 2 * S₀.card) * (41 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_41
  simp only [chkS2_41, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 20 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 41 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 39 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 37 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 35 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 33 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 31 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 32 0 := by simpa [show min S₁.card (64 - S₁.card) = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₀.card (64 - S₀.card) = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₀.card (64 - S₀.card) = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₀.card (64 - S₀.card) = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₀.card (64 - S₀.card) = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 3025 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₀.card (64 - S₀.card) = 20 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 3025 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_42 (S : Finset (SignVec 7)) (hm_eq : S.card = 42) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 42 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (42 - 2 * S₀.card) * (42 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_42
  simp only [chkS2_42, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 21 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 42 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 40 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 38 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 36 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 34 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 32 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 30 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 32 0 := by simpa [show min S₁.card (64 - S₁.card) = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₀.card (64 - S₀.card) = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₀.card (64 - S₀.card) = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₀.card (64 - S₀.card) = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₀.card (64 - S₀.card) = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₀.card (64 - S₀.card) = 20 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 3145 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₀.card (64 - S₀.card) = 21 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 3145 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_43 (S : Finset (SignVec 7)) (hm_eq : S.card = 43) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 43 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (43 - 2 * S₀.card) * (43 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_43
  simp only [chkS2_43, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 21 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 43 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 41 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 39 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 37 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 35 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 33 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 31 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 32 0 := by simpa [show min S₁.card (64 - S₁.card) = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₀.card (64 - S₀.card) = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₀.card (64 - S₀.card) = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₀.card (64 - S₀.card) = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₀.card (64 - S₀.card) = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₀.card (64 - S₀.card) = 20 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 3267 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₀.card (64 - S₀.card) = 21 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 3267 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_44 (S : Finset (SignVec 7)) (hm_eq : S.card = 44) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 44 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (44 - 2 * S₀.card) * (44 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_44
  simp only [chkS2_44, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 22 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 44 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 42 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 40 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 38 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 36 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 34 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 32 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 30 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 32 0 := by simpa [show min S₁.card (64 - S₁.card) = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₀.card (64 - S₀.card) = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₀.card (64 - S₀.card) = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₀.card (64 - S₀.card) = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₀.card (64 - S₀.card) = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₀.card (64 - S₀.card) = 20 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₀.card (64 - S₀.card) = 21 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 3392 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₀.card (64 - S₀.card) = 22 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 3392 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_45 (S : Finset (SignVec 7)) (hm_eq : S.card = 45) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 45 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (45 - 2 * S₀.card) * (45 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_45
  simp only [chkS2_45, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 22 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 45 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 43 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 41 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 39 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 37 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 35 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 33 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 31 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 32 0 := by simpa [show min S₁.card (64 - S₁.card) = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₀.card (64 - S₀.card) = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₀.card (64 - S₀.card) = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₀.card (64 - S₀.card) = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₀.card (64 - S₀.card) = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₀.card (64 - S₀.card) = 20 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₀.card (64 - S₀.card) = 21 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 3519 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₀.card (64 - S₀.card) = 22 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 3519 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_46 (S : Finset (SignVec 7)) (hm_eq : S.card = 46) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 46 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (46 - 2 * S₀.card) * (46 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_46
  simp only [chkS2_46, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 23 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₁.card (64 - S₁.card) = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 46 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 44 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 42 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 40 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 38 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 36 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 34 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 32 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 30 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 32 0 := by simpa [show min S₁.card (64 - S₁.card) = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₀.card (64 - S₀.card) = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₀.card (64 - S₀.card) = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₀.card (64 - S₀.card) = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₀.card (64 - S₀.card) = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₀.card (64 - S₀.card) = 20 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₀.card (64 - S₀.card) = 21 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₀.card (64 - S₀.card) = 22 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 3648 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₀.card (64 - S₀.card) = 23 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 3648 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_row_47 (S : Finset (SignVec 7)) (hm_eq : S.card = 47) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD 47 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (47 - 2 * S₀.card) * (47 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim6_normSq_le_tbl S₀
  have hB := dim6_normSq_le_tbl S₁
  rw [hsnoc]
  have h := thmS2_47
  simp only [chkS2_47, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 23 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 0 0 := by simpa [show min S₀.card (64 - S₀.card) = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₁.card (64 - S₁.card) = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 47 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 1 0 := by simpa [show min S₀.card (64 - S₀.card) = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₁.card (64 - S₁.card) = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 45 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 2 0 := by simpa [show min S₀.card (64 - S₀.card) = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₁.card (64 - S₁.card) = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 43 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 3 0 := by simpa [show min S₀.card (64 - S₀.card) = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₁.card (64 - S₁.card) = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 41 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 4 0 := by simpa [show min S₀.card (64 - S₀.card) = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₁.card (64 - S₁.card) = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 39 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 5 0 := by simpa [show min S₀.card (64 - S₀.card) = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₁.card (64 - S₁.card) = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 37 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 6 0 := by simpa [show min S₀.card (64 - S₀.card) = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₁.card (64 - S₁.card) = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 35 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 7 0 := by simpa [show min S₀.card (64 - S₀.card) = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 33 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 8 0 := by simpa [show min S₀.card (64 - S₀.card) = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 31 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 9 0 := by simpa [show min S₀.card (64 - S₀.card) = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 10 0 := by simpa [show min S₀.card (64 - S₀.card) = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 11 0 := by simpa [show min S₀.card (64 - S₀.card) = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 12 0 := by simpa [show min S₀.card (64 - S₀.card) = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 13 0 := by simpa [show min S₀.card (64 - S₀.card) = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 14 0 := by simpa [show min S₀.card (64 - S₀.card) = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 15 0 := by simpa [show min S₀.card (64 - S₀.card) = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 32 0 := by simpa [show min S₁.card (64 - S₁.card) = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 16 0 := by simpa [show min S₀.card (64 - S₀.card) = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 31 0 := by simpa [show min S₁.card (64 - S₁.card) = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 17 0 := by simpa [show min S₀.card (64 - S₀.card) = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 30 0 := by simpa [show min S₁.card (64 - S₁.card) = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 18 0 := by simpa [show min S₀.card (64 - S₀.card) = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 29 0 := by simpa [show min S₁.card (64 - S₁.card) = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 19 0 := by simpa [show min S₀.card (64 - S₀.card) = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 28 0 := by simpa [show min S₁.card (64 - S₁.card) = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 20 0 := by simpa [show min S₀.card (64 - S₀.card) = 20 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 27 0 := by simpa [show min S₁.card (64 - S₁.card) = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 21 0 := by simpa [show min S₀.card (64 - S₀.card) = 21 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 26 0 := by simpa [show min S₁.card (64 - S₁.card) = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 22 0 := by simpa [show min S₀.card (64 - S₀.card) = 22 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 25 0 := by simpa [show min S₁.card (64 - S₁.card) = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 3779 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ maxSq6_tbl.getD 23 0 := by simpa [show min S₀.card (64 - S₀.card) = 23 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ maxSq6_tbl.getD 24 0 := by simpa [show min S₁.card (64 - S₁.card) = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 3779 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim7_normSq_le_B7 (S : Finset (SignVec 7)) (hS : S.card ≤ 47) :
    listNormSq (absList (subsetSumInt S)) ≤ B7_tbl.getD S.card 0 := by
  by_cases h23 : S.card ≤ 23
  · rw [← B7_tbl_eq_maxSq7_lo S.card h23]
    exact dim7_normSq_le_maxSq7 S h23
  · have hm_lo : 24 ≤ S.card := by omega
    interval_cases hm_eq : S.card
    · exact dim7_row_24 S hm_eq
    · exact dim7_row_25 S hm_eq
    · exact dim7_row_26 S hm_eq
    · exact dim7_row_27 S hm_eq
    · exact dim7_row_28 S hm_eq
    · exact dim7_row_29 S hm_eq
    · exact dim7_row_30 S hm_eq
    · exact dim7_row_31 S hm_eq
    · exact dim7_row_32 S hm_eq
    · exact dim7_row_33 S hm_eq
    · exact dim7_row_34 S hm_eq
    · exact dim7_row_35 S hm_eq
    · exact dim7_row_36 S hm_eq
    · exact dim7_row_37 S hm_eq
    · exact dim7_row_38 S hm_eq
    · exact dim7_row_39 S hm_eq
    · exact dim7_row_40 S hm_eq
    · exact dim7_row_41 S hm_eq
    · exact dim7_row_42 S hm_eq
    · exact dim7_row_43 S hm_eq
    · exact dim7_row_44 S hm_eq
    · exact dim7_row_45 S hm_eq
    · exact dim7_row_46 S hm_eq
    · exact dim7_row_47 S hm_eq

private def chkS1_0 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 0 0) 0 73
private theorem thmS1_0 : chkS1_0 = true := by decide
private def chkS1_1 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 1 0) 1 100
private theorem thmS1_1 : chkS1_1 = true := by decide
private def chkS1_2 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 2 0) 2 132 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 1 0) 0 132
private theorem thmS1_2 : chkS1_2 = true := by decide
private def chkS1_3 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 3 0) 3 168 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 2 0) 1 168
private theorem thmS1_3 : chkS1_3 = true := by decide
private def chkS1_4 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 4 0) 4 208 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 3 0) 2 208 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 2 0) 0 208
private theorem thmS1_4 : chkS1_4 = true := by decide
private def chkS1_5 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 5 0) 5 252 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 4 0) 3 252 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 3 0) 1 252
private theorem thmS1_5 : chkS1_5 = true := by decide
private def chkS1_6 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 6 0) 6 301 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 5 0) 4 301 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 4 0) 2 301 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 3 0) 0 301
private theorem thmS1_6 : chkS1_6 = true := by decide
private def chkS1_7 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 7 0) 7 354 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 6 0) 5 354 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 5 0) 3 354 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 4 0) 1 354
private theorem thmS1_7 : chkS1_7 = true := by decide
private def chkS1_8 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 8 0) 8 411 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 7 0) 6 411 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 6 0) 4 411 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 5 0) 2 411 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 4 0) 0 411
private theorem thmS1_8 : chkS1_8 = true := by decide
private def chkS1_9 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 9 0) 9 473 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 8 0) 7 473 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 7 0) 5 473 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 6 0) 3 473 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 5 0) 1 473
private theorem thmS1_9 : chkS1_9 = true := by decide
private def chkS1_10 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 10 0) 10 538 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 9 0) 8 538 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 8 0) 6 538 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 7 0) 4 538 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 6 0) 2 538 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 5 0) 0 538
private theorem thmS1_10 : chkS1_10 = true := by decide
private def chkS1_11 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 11 0) 11 609 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 10 0) 9 609 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 9 0) 7 609 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 8 0) 5 609 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 7 0) 3 609 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 6 0) 1 609
private theorem thmS1_11 : chkS1_11 = true := by decide
private def chkS1_12 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 12 0) 12 683 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 11 0) 10 683 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 10 0) 8 683 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 9 0) 6 683 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 8 0) 4 683 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 7 0) 2 683 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 6 0) 0 683
private theorem thmS1_12 : chkS1_12 = true := by decide
private def chkS1_13 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 13 0) 13 762 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 12 0) 11 762 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 11 0) 9 762 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 10 0) 7 762 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 9 0) 5 762 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 8 0) 3 762 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 7 0) 1 762
private theorem thmS1_13 : chkS1_13 = true := by decide
private def chkS1_14 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 14 0) 14 845 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 13 0) 12 845 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 12 0) 10 845 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 11 0) 8 845 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 10 0) 6 845 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 9 0) 4 845 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 8 0) 2 845 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 7 0) 0 845
private theorem thmS1_14 : chkS1_14 = true := by decide
private def chkS1_15 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 15 0) 15 932 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 14 0) 13 932 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 13 0) 11 932 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 12 0) 9 932 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 11 0) 7 932 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 10 0) 5 932 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 9 0) 3 932 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 8 0) 1 932
private theorem thmS1_15 : chkS1_15 = true := by decide
private def chkS1_16 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 16 0) 16 1024 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 15 0) 14 1024 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 14 0) 12 1024 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 13 0) 10 1024 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 12 0) 8 1024 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 11 0) 6 1024 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 10 0) 4 1024 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 9 0) 2 1024 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 8 0) 0 1024
private theorem thmS1_16 : chkS1_16 = true := by decide
private def chkS1_17 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 17 0) 17 1119 && checkSqPairList (f8_7.getD 1 []) (f8_7.getD 16 []) 15 1119 && checkSqPairList (f8_7.getD 2 []) (f8_7.getD 15 []) 13 1119 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 14 0) 11 1119 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 13 0) 9 1119 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 12 0) 7 1119 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 11 0) 5 1119 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 10 0) 3 1119 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 9 0) 1 1119
private theorem thmS1_17 : chkS1_17 = true := by decide
private def chkS1_18 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 18 0) 18 1219 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 17 0) + 2 * 1 * Int.toNat ((3 : ℤ) * (17 : ℤ) + (hammingTail 7 (3) : ℤ)) + 16 * 16 ≤ 1219) && checkSqPairList (f8_7.getD 2 []) (f8_7.getD 16 []) 14 1219 && checkSqPairList (f8_7.getD 3 []) (f8_7.getD 15 []) 12 1219 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 14 0) 10 1219 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 13 0) 8 1219 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 12 0) 6 1219 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 11 0) 4 1219 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 10 0) 2 1219 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 9 0) 0 1219
private theorem thmS1_18 : chkS1_18 = true := by decide
private def chkS1_19 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 19 0) 19 1324 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 18 0) 17 1324 && checkSqPairList (f8_7.getD 2 []) (f8_7.getD 17 []) 15 1324 && checkSqPairList (f8_7.getD 3 []) (f8_7.getD 16 []) 13 1324 && checkSqPairList (f8_7.getD 4 []) (f8_7.getD 15 []) 11 1324 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 14 0) 9 1324 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 13 0) 7 1324 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 12 0) 5 1324 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 11 0) 3 1324 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 10 0) 1 1324
private theorem thmS1_19 : chkS1_19 = true := by decide
private def chkS1_20 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 20 0) 20 1433 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 19 0) 18 1433 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 18 0) 16 1433 && checkSqPairList (f8_7.getD 3 []) (f8_7.getD 17 []) 14 1433 && checkSqPairList (f8_7.getD 4 []) (f8_7.getD 16 []) 12 1433 && checkSqPairList (f8_7.getD 5 []) (f8_7.getD 15 []) 10 1433 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 14 0) 8 1433 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 13 0) 6 1433 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 12 0) 4 1433 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 11 0) 2 1433 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 10 0) 0 1433
private theorem thmS1_20 : chkS1_20 = true := by decide
private def chkS1_21 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 21 0) 21 1546 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 20 0) 19 1546 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 19 0) 17 1546 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 18 0) 15 1546 && checkSqPairList (f8_7.getD 4 []) (f8_7.getD 17 []) 13 1546 && checkSqPairList (f8_7.getD 5 []) (f8_7.getD 16 []) 11 1546 && checkSqPairList (f8_7.getD 6 []) (f8_7.getD 15 []) 9 1546 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 14 0) 7 1546 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 13 0) 5 1546 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 12 0) 3 1546 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 11 0) 1 1546
private theorem thmS1_21 : chkS1_21 = true := by decide
private def chkS1_22 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 22 0) 22 1663 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 21 0) 20 1663 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 20 0) 18 1663 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 19 0) 16 1663 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 18 0) 14 1663 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 17 0) 12 1663 && checkSqPairList (f8_7.getD 6 []) (f8_7.getD 16 []) 10 1663 && checkSqPairList (f8_7.getD 7 []) (f8_7.getD 15 []) 8 1663 && checkSqPairList (f8_7.getD 8 []) (f8_7.getD 14 []) 6 1663 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 13 0) 4 1663 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 12 0) 2 1663 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 11 0) 0 1663
private theorem thmS1_22 : chkS1_22 = true := by decide
private def chkS1_23 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 23 0) 23 1784 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 22 0) 21 1784 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 21 0) 19 1784 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 20 0) 17 1784 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 19 0) 15 1784 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 18 0) 13 1784 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 17 0) 11 1784 && checkSqPairList (f8_7.getD 7 []) (f8_7.getD 16 []) 9 1784 && checkSqPairList (f8_7.getD 8 []) (f8_7.getD 15 []) 7 1784 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 14 0) 5 1784 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 13 0) 3 1784 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 12 0) 1 1784
private theorem thmS1_23 : chkS1_23 = true := by decide
private def chkS1_24 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 24 0) 24 1910 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 23 0) 22 1910 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 22 0) 20 1910 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 21 0) 18 1910 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 20 0) 16 1910 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 19 0) 14 1910 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 18 0) 12 1910 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 17 0) 10 1910 && checkSqPairList (f8_7.getD 8 []) (f8_7.getD 16 []) 8 1910 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 15 0) 6 1910 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 14 0) 4 1910 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 13 0) 2 1910 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 12 0) 0 1910
private theorem thmS1_24 : chkS1_24 = true := by decide
private def chkS1_25 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 25 0) 25 2040 && triOkBool (B7_tbl.getD 1 0) (B7_tbl.getD 24 0) 23 2040 && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 23 0) 21 2040 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 22 0) 19 2040 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 21 0) 17 2040 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 20 0) 15 2040 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 19 0) 13 2040 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 18 0) 11 2040 && checkSqPairList (f8_7.getD 8 []) (f8_7.getD 17 []) 9 2040 && checkSqPairList (f8_7.getD 9 []) (f8_7.getD 16 []) 7 2040 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 15 0) 5 2040 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 14 0) 3 2040 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 13 0) 1 2040
private theorem thmS1_25 : chkS1_25 = true := by decide
private def chkS1_26 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 26 0) 26 2175 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 25 0) + 2 * 1 * Int.toNat ((3 : ℤ) * (25 : ℤ) + (hammingTail 7 (3) : ℤ)) + 24 * 24 ≤ 2175) && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 24 0) 22 2175 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 23 0) 20 2175 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 22 0) 18 2175 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 21 0) 16 2175 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 20 0) 14 2175 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 19 0) 12 2175 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 18 0) 10 2175 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 17 0) 8 2175 && checkSqPairList (f8_7.getD 10 []) (f8_7.getD 16 []) 6 2175 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 15 0) 4 2175 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 14 0) 2 2175 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 13 0) 0 2175
private theorem thmS1_26 : chkS1_26 = true := by decide
private def chkS1_27 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 27 0) 27 2314 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 26 0) + 2 * 1 * Int.toNat ((3 : ℤ) * (26 : ℤ) + (hammingTail 7 (3) : ℤ)) + 25 * 25 ≤ 2314) && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 25 0) 23 2314 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 24 0) 21 2314 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 23 0) 19 2314 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 22 0) 17 2314 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 21 0) 15 2314 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 20 0) 13 2314 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 19 0) 11 2314 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 18 0) 9 2314 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 17 0) 7 2314 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 16 0) 5 2314 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 15 0) 3 2314 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 14 0) 1 2314
private theorem thmS1_27 : chkS1_27 = true := by decide
private def chkS1_28 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 28 0) 28 2457 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 27 0) + 2 * 1 * Int.toNat ((3 : ℤ) * (27 : ℤ) + (hammingTail 7 (3) : ℤ)) + 26 * 26 ≤ 2457) && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 26 0) 24 2457 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 25 0) 22 2457 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 24 0) 20 2457 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 23 0) 18 2457 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 22 0) 16 2457 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 21 0) 14 2457 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 20 0) 12 2457 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 19 0) 10 2457 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 18 0) 8 2457 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 17 0) 6 2457 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 16 0) 4 2457 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 15 0) 2 2457 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 14 0) 0 2457
private theorem thmS1_28 : chkS1_28 = true := by decide
private def chkS1_29 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 29 0) 29 2604 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 28 0) + 2 * 1 * Int.toNat ((3 : ℤ) * (28 : ℤ) + (hammingTail 7 (3) : ℤ)) + 27 * 27 ≤ 2604) && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 27 0) 25 2604 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 26 0) 23 2604 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 25 0) 21 2604 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 24 0) 19 2604 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 23 0) 17 2604 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 22 0) 15 2604 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 21 0) 13 2604 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 20 0) 11 2604 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 19 0) 9 2604 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 18 0) 7 2604 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 17 0) 5 2604 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 16 0) 3 2604 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 15 0) 1 2604
private theorem thmS1_29 : chkS1_29 = true := by decide
private def chkS1_30 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 30 0) 30 2755 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 29 0) + 2 * 1 * Int.toNat ((3 : ℤ) * (29 : ℤ) + (hammingTail 7 (3) : ℤ)) + 28 * 28 ≤ 2755) && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 28 0) 26 2755 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 27 0) 24 2755 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 26 0) 22 2755 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 25 0) 20 2755 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 24 0) 18 2755 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 23 0) 16 2755 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 22 0) 14 2755 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 21 0) 12 2755 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 20 0) 10 2755 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 19 0) 8 2755 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 18 0) 6 2755 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 17 0) 4 2755 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 16 0) 2 2755 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 15 0) 0 2755
private theorem thmS1_30 : chkS1_30 = true := by decide
private def chkS1_31 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 31 0) 31 2911 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 30 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (30 : ℤ) + (hammingTail 7 (1) : ℤ)) + 29 * 29 ≤ 2911) && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 29 0) 27 2911 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 28 0) 25 2911 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 27 0) 23 2911 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 26 0) 21 2911 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 25 0) 19 2911 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 24 0) 17 2911 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 23 0) 15 2911 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 22 0) 13 2911 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 21 0) 11 2911 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 20 0) 9 2911 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 19 0) 7 2911 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 18 0) 5 2911 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 17 0) 3 2911 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 16 0) 1 2911
private theorem thmS1_31 : chkS1_31 = true := by decide
private def chkS1_32 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 32 0) 32 3072 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 31 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (31 : ℤ) + (hammingTail 7 (1) : ℤ)) + 30 * 30 ≤ 3072) && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 30 0) 28 3072 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 29 0) 26 3072 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 28 0) 24 3072 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 27 0) 22 3072 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 26 0) 20 3072 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 25 0) 18 3072 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 24 0) 16 3072 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 23 0) 14 3072 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 22 0) 12 3072 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 21 0) 10 3072 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 20 0) 8 3072 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 19 0) 6 3072 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 18 0) 4 3072 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 17 0) 2 3072 && triOkBool (B7_tbl.getD 16 0) (B7_tbl.getD 16 0) 0 3072
private theorem thmS1_32 : chkS1_32 = true := by decide
private def chkS1_33 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 33 0) 33 3236 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 32 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (32 : ℤ) + (hammingTail 7 (1) : ℤ)) + 31 * 31 ≤ 3236) && decide ((B7_tbl.getD 2 0) + (B7_tbl.getD 31 0) + 2 * 2 * Int.toNat ((1 : ℤ) * (31 : ℤ) + (hammingTail 7 (1) : ℤ)) + 29 * 29 ≤ 3236) && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 30 0) 27 3236 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 29 0) 25 3236 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 28 0) 23 3236 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 27 0) 21 3236 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 26 0) 19 3236 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 25 0) 17 3236 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 24 0) 15 3236 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 23 0) 13 3236 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 22 0) 11 3236 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 21 0) 9 3236 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 20 0) 7 3236 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 19 0) 5 3236 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 18 0) 3 3236 && triOkBool (B7_tbl.getD 16 0) (B7_tbl.getD 17 0) 1 3236
private theorem thmS1_33 : chkS1_33 = true := by decide
private def chkS1_34 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 34 0) 34 3405 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 33 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (33 : ℤ) + (hammingTail 7 (1) : ℤ)) + 32 * 32 ≤ 3405) && decide ((B7_tbl.getD 2 0) + (B7_tbl.getD 32 0) + 2 * 2 * Int.toNat ((1 : ℤ) * (32 : ℤ) + (hammingTail 7 (1) : ℤ)) + 30 * 30 ≤ 3405) && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 31 0) 28 3405 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 30 0) 26 3405 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 29 0) 24 3405 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 28 0) 22 3405 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 27 0) 20 3405 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 26 0) 18 3405 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 25 0) 16 3405 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 24 0) 14 3405 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 23 0) 12 3405 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 22 0) 10 3405 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 21 0) 8 3405 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 20 0) 6 3405 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 19 0) 4 3405 && triOkBool (B7_tbl.getD 16 0) (B7_tbl.getD 18 0) 2 3405 && triOkBool (B7_tbl.getD 17 0) (B7_tbl.getD 17 0) 0 3405
private theorem thmS1_34 : chkS1_34 = true := by decide
private def chkS1_35 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 35 0) 35 3578 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 34 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (34 : ℤ) + (hammingTail 7 (1) : ℤ)) + 33 * 33 ≤ 3578) && decide ((B7_tbl.getD 2 0) + (B7_tbl.getD 33 0) + 2 * 2 * Int.toNat ((1 : ℤ) * (33 : ℤ) + (hammingTail 7 (1) : ℤ)) + 31 * 31 ≤ 3578) && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 32 0) 29 3578 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 31 0) 27 3578 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 30 0) 25 3578 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 29 0) 23 3578 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 28 0) 21 3578 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 27 0) 19 3578 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 26 0) 17 3578 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 25 0) 15 3578 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 24 0) 13 3578 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 23 0) 11 3578 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 22 0) 9 3578 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 21 0) 7 3578 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 20 0) 5 3578 && triOkBool (B7_tbl.getD 16 0) (B7_tbl.getD 19 0) 3 3578 && triOkBool (B7_tbl.getD 17 0) (B7_tbl.getD 18 0) 1 3578
private theorem thmS1_35 : chkS1_35 = true := by decide
private def chkS1_36 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 36 0) 36 3755 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 35 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (35 : ℤ) + (hammingTail 7 (1) : ℤ)) + 34 * 34 ≤ 3755) && decide ((B7_tbl.getD 2 0) + (B7_tbl.getD 34 0) + 2 * 2 * Int.toNat ((1 : ℤ) * (34 : ℤ) + (hammingTail 7 (1) : ℤ)) + 32 * 32 ≤ 3755) && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 33 0) 30 3755 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 32 0) 28 3755 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 31 0) 26 3755 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 30 0) 24 3755 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 29 0) 22 3755 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 28 0) 20 3755 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 27 0) 18 3755 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 26 0) 16 3755 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 25 0) 14 3755 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 24 0) 12 3755 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 23 0) 10 3755 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 22 0) 8 3755 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 21 0) 6 3755 && triOkBool (B7_tbl.getD 16 0) (B7_tbl.getD 20 0) 4 3755 && triOkBool (B7_tbl.getD 17 0) (B7_tbl.getD 19 0) 2 3755 && triOkBool (B7_tbl.getD 18 0) (B7_tbl.getD 18 0) 0 3755
private theorem thmS1_36 : chkS1_36 = true := by decide
private def chkS1_37 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 37 0) 37 3937 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 36 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (36 : ℤ) + (hammingTail 7 (1) : ℤ)) + 35 * 35 ≤ 3937) && decide ((B7_tbl.getD 2 0) + (B7_tbl.getD 35 0) + 2 * 2 * Int.toNat ((1 : ℤ) * (35 : ℤ) + (hammingTail 7 (1) : ℤ)) + 33 * 33 ≤ 3937) && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 34 0) 31 3937 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 33 0) 29 3937 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 32 0) 27 3937 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 31 0) 25 3937 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 30 0) 23 3937 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 29 0) 21 3937 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 28 0) 19 3937 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 27 0) 17 3937 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 26 0) 15 3937 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 25 0) 13 3937 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 24 0) 11 3937 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 23 0) 9 3937 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 22 0) 7 3937 && triOkBool (B7_tbl.getD 16 0) (B7_tbl.getD 21 0) 5 3937 && triOkBool (B7_tbl.getD 17 0) (B7_tbl.getD 20 0) 3 3937 && triOkBool (B7_tbl.getD 18 0) (B7_tbl.getD 19 0) 1 3937
private theorem thmS1_37 : chkS1_37 = true := by decide
private def chkS1_38 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 38 0) 38 4122 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 37 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (37 : ℤ) + (hammingTail 7 (1) : ℤ)) + 36 * 36 ≤ 4122) && decide ((B7_tbl.getD 2 0) + (B7_tbl.getD 36 0) + 2 * 2 * Int.toNat ((1 : ℤ) * (36 : ℤ) + (hammingTail 7 (1) : ℤ)) + 34 * 34 ≤ 4122) && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 35 0) 32 4122 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 34 0) 30 4122 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 33 0) 28 4122 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 32 0) 26 4122 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 31 0) 24 4122 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 30 0) 22 4122 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 29 0) 20 4122 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 28 0) 18 4122 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 27 0) 16 4122 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 26 0) 14 4122 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 25 0) 12 4122 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 24 0) 10 4122 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 23 0) 8 4122 && triOkBool (B7_tbl.getD 16 0) (B7_tbl.getD 22 0) 6 4122 && triOkBool (B7_tbl.getD 17 0) (B7_tbl.getD 21 0) 4 4122 && triOkBool (B7_tbl.getD 18 0) (B7_tbl.getD 20 0) 2 4122 && triOkBool (B7_tbl.getD 19 0) (B7_tbl.getD 19 0) 0 4122
private theorem thmS1_38 : chkS1_38 = true := by decide
private def chkS1_39 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 39 0) 39 4313 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 38 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (38 : ℤ) + (hammingTail 7 (1) : ℤ)) + 37 * 37 ≤ 4313) && decide ((B7_tbl.getD 2 0) + (B7_tbl.getD 37 0) + 2 * 2 * Int.toNat ((1 : ℤ) * (37 : ℤ) + (hammingTail 7 (1) : ℤ)) + 35 * 35 ≤ 4313) && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 36 0) 33 4313 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 35 0) 31 4313 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 34 0) 29 4313 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 33 0) 27 4313 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 32 0) 25 4313 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 31 0) 23 4313 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 30 0) 21 4313 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 29 0) 19 4313 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 28 0) 17 4313 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 27 0) 15 4313 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 26 0) 13 4313 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 25 0) 11 4313 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 24 0) 9 4313 && triOkBool (B7_tbl.getD 16 0) (B7_tbl.getD 23 0) 7 4313 && triOkBool (B7_tbl.getD 17 0) (B7_tbl.getD 22 0) 5 4313 && triOkBool (B7_tbl.getD 18 0) (B7_tbl.getD 21 0) 3 4313 && triOkBool (B7_tbl.getD 19 0) (B7_tbl.getD 20 0) 1 4313
private theorem thmS1_39 : chkS1_39 = true := by decide
private def chkS1_40 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 40 0) 40 4507 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 39 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (39 : ℤ) + (hammingTail 7 (1) : ℤ)) + 38 * 38 ≤ 4507) && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 38 0) 36 4507 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 37 0) 34 4507 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 36 0) 32 4507 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 35 0) 30 4507 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 34 0) 28 4507 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 33 0) 26 4507 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 32 0) 24 4507 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 31 0) 22 4507 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 30 0) 20 4507 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 29 0) 18 4507 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 28 0) 16 4507 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 27 0) 14 4507 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 26 0) 12 4507 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 25 0) 10 4507 && triOkBool (B7_tbl.getD 16 0) (B7_tbl.getD 24 0) 8 4507 && triOkBool (B7_tbl.getD 17 0) (B7_tbl.getD 23 0) 6 4507 && triOkBool (B7_tbl.getD 18 0) (B7_tbl.getD 22 0) 4 4507 && triOkBool (B7_tbl.getD 19 0) (B7_tbl.getD 21 0) 2 4507 && triOkBool (B7_tbl.getD 20 0) (B7_tbl.getD 20 0) 0 4507
private theorem thmS1_40 : chkS1_40 = true := by decide
private def chkS1_41 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 41 0) 41 4706 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 40 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (40 : ℤ) + (hammingTail 7 (1) : ℤ)) + 39 * 39 ≤ 4706) && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 39 0) 37 4706 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 38 0) 35 4706 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 37 0) 33 4706 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 36 0) 31 4706 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 35 0) 29 4706 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 34 0) 27 4706 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 33 0) 25 4706 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 32 0) 23 4706 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 31 0) 21 4706 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 30 0) 19 4706 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 29 0) 17 4706 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 28 0) 15 4706 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 27 0) 13 4706 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 26 0) 11 4706 && triOkBool (B7_tbl.getD 16 0) (B7_tbl.getD 25 0) 9 4706 && triOkBool (B7_tbl.getD 17 0) (B7_tbl.getD 24 0) 7 4706 && triOkBool (B7_tbl.getD 18 0) (B7_tbl.getD 23 0) 5 4706 && triOkBool (B7_tbl.getD 19 0) (B7_tbl.getD 22 0) 3 4706 && triOkBool (B7_tbl.getD 20 0) (B7_tbl.getD 21 0) 1 4706
private theorem thmS1_41 : chkS1_41 = true := by decide
private def chkS1_42 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 42 0) 42 4909 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 41 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (41 : ℤ) + (hammingTail 7 (1) : ℤ)) + 40 * 40 ≤ 4909) && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 40 0) 38 4909 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 39 0) 36 4909 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 38 0) 34 4909 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 37 0) 32 4909 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 36 0) 30 4909 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 35 0) 28 4909 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 34 0) 26 4909 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 33 0) 24 4909 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 32 0) 22 4909 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 31 0) 20 4909 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 30 0) 18 4909 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 29 0) 16 4909 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 28 0) 14 4909 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 27 0) 12 4909 && triOkBool (B7_tbl.getD 16 0) (B7_tbl.getD 26 0) 10 4909 && triOkBool (B7_tbl.getD 17 0) (B7_tbl.getD 25 0) 8 4909 && triOkBool (B7_tbl.getD 18 0) (B7_tbl.getD 24 0) 6 4909 && triOkBool (B7_tbl.getD 19 0) (B7_tbl.getD 23 0) 4 4909 && triOkBool (B7_tbl.getD 20 0) (B7_tbl.getD 22 0) 2 4909 && triOkBool (B7_tbl.getD 21 0) (B7_tbl.getD 21 0) 0 4909
private theorem thmS1_42 : chkS1_42 = true := by decide
private def chkS1_43 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 43 0) 43 5116 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 42 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (42 : ℤ) + (hammingTail 7 (1) : ℤ)) + 41 * 41 ≤ 5116) && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 41 0) 39 5116 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 40 0) 37 5116 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 39 0) 35 5116 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 38 0) 33 5116 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 37 0) 31 5116 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 36 0) 29 5116 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 35 0) 27 5116 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 34 0) 25 5116 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 33 0) 23 5116 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 32 0) 21 5116 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 31 0) 19 5116 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 30 0) 17 5116 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 29 0) 15 5116 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 28 0) 13 5116 && triOkBool (B7_tbl.getD 16 0) (B7_tbl.getD 27 0) 11 5116 && triOkBool (B7_tbl.getD 17 0) (B7_tbl.getD 26 0) 9 5116 && triOkBool (B7_tbl.getD 18 0) (B7_tbl.getD 25 0) 7 5116 && triOkBool (B7_tbl.getD 19 0) (B7_tbl.getD 24 0) 5 5116 && triOkBool (B7_tbl.getD 20 0) (B7_tbl.getD 23 0) 3 5116 && triOkBool (B7_tbl.getD 21 0) (B7_tbl.getD 22 0) 1 5116
private theorem thmS1_43 : chkS1_43 = true := by decide
private def chkS1_44 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 44 0) 44 5328 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 43 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (43 : ℤ) + (hammingTail 7 (1) : ℤ)) + 42 * 42 ≤ 5328) && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 42 0) 40 5328 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 41 0) 38 5328 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 40 0) 36 5328 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 39 0) 34 5328 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 38 0) 32 5328 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 37 0) 30 5328 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 36 0) 28 5328 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 35 0) 26 5328 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 34 0) 24 5328 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 33 0) 22 5328 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 32 0) 20 5328 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 31 0) 18 5328 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 30 0) 16 5328 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 29 0) 14 5328 && triOkBool (B7_tbl.getD 16 0) (B7_tbl.getD 28 0) 12 5328 && triOkBool (B7_tbl.getD 17 0) (B7_tbl.getD 27 0) 10 5328 && triOkBool (B7_tbl.getD 18 0) (B7_tbl.getD 26 0) 8 5328 && triOkBool (B7_tbl.getD 19 0) (B7_tbl.getD 25 0) 6 5328 && triOkBool (B7_tbl.getD 20 0) (B7_tbl.getD 24 0) 4 5328 && triOkBool (B7_tbl.getD 21 0) (B7_tbl.getD 23 0) 2 5328 && triOkBool (B7_tbl.getD 22 0) (B7_tbl.getD 22 0) 0 5328
private theorem thmS1_44 : chkS1_44 = true := by decide
private def chkS1_45 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 45 0) 45 5544 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 44 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (44 : ℤ) + (hammingTail 7 (1) : ℤ)) + 43 * 43 ≤ 5544) && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 43 0) 41 5544 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 42 0) 39 5544 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 41 0) 37 5544 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 40 0) 35 5544 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 39 0) 33 5544 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 38 0) 31 5544 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 37 0) 29 5544 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 36 0) 27 5544 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 35 0) 25 5544 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 34 0) 23 5544 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 33 0) 21 5544 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 32 0) 19 5544 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 31 0) 17 5544 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 30 0) 15 5544 && triOkBool (B7_tbl.getD 16 0) (B7_tbl.getD 29 0) 13 5544 && triOkBool (B7_tbl.getD 17 0) (B7_tbl.getD 28 0) 11 5544 && triOkBool (B7_tbl.getD 18 0) (B7_tbl.getD 27 0) 9 5544 && triOkBool (B7_tbl.getD 19 0) (B7_tbl.getD 26 0) 7 5544 && triOkBool (B7_tbl.getD 20 0) (B7_tbl.getD 25 0) 5 5544 && triOkBool (B7_tbl.getD 21 0) (B7_tbl.getD 24 0) 3 5544 && triOkBool (B7_tbl.getD 22 0) (B7_tbl.getD 23 0) 1 5544
private theorem thmS1_45 : chkS1_45 = true := by decide
private def chkS1_46 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 46 0) 46 5764 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 45 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (45 : ℤ) + (hammingTail 7 (1) : ℤ)) + 44 * 44 ≤ 5764) && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 44 0) 42 5764 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 43 0) 40 5764 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 42 0) 38 5764 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 41 0) 36 5764 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 40 0) 34 5764 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 39 0) 32 5764 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 38 0) 30 5764 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 37 0) 28 5764 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 36 0) 26 5764 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 35 0) 24 5764 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 34 0) 22 5764 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 33 0) 20 5764 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 32 0) 18 5764 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 31 0) 16 5764 && triOkBool (B7_tbl.getD 16 0) (B7_tbl.getD 30 0) 14 5764 && triOkBool (B7_tbl.getD 17 0) (B7_tbl.getD 29 0) 12 5764 && triOkBool (B7_tbl.getD 18 0) (B7_tbl.getD 28 0) 10 5764 && triOkBool (B7_tbl.getD 19 0) (B7_tbl.getD 27 0) 8 5764 && triOkBool (B7_tbl.getD 20 0) (B7_tbl.getD 26 0) 6 5764 && triOkBool (B7_tbl.getD 21 0) (B7_tbl.getD 25 0) 4 5764 && triOkBool (B7_tbl.getD 22 0) (B7_tbl.getD 24 0) 2 5764 && triOkBool (B7_tbl.getD 23 0) (B7_tbl.getD 23 0) 0 5764
private theorem thmS1_46 : chkS1_46 = true := by decide
private def chkS1_47 : Bool :=
  triOkBool (B7_tbl.getD 0 0) (B7_tbl.getD 47 0) 47 5988 && decide ((B7_tbl.getD 1 0) + (B7_tbl.getD 46 0) + 2 * 1 * Int.toNat ((1 : ℤ) * (46 : ℤ) + (hammingTail 7 (1) : ℤ)) + 45 * 45 ≤ 5988) && triOkBool (B7_tbl.getD 2 0) (B7_tbl.getD 45 0) 43 5988 && triOkBool (B7_tbl.getD 3 0) (B7_tbl.getD 44 0) 41 5988 && triOkBool (B7_tbl.getD 4 0) (B7_tbl.getD 43 0) 39 5988 && triOkBool (B7_tbl.getD 5 0) (B7_tbl.getD 42 0) 37 5988 && triOkBool (B7_tbl.getD 6 0) (B7_tbl.getD 41 0) 35 5988 && triOkBool (B7_tbl.getD 7 0) (B7_tbl.getD 40 0) 33 5988 && triOkBool (B7_tbl.getD 8 0) (B7_tbl.getD 39 0) 31 5988 && triOkBool (B7_tbl.getD 9 0) (B7_tbl.getD 38 0) 29 5988 && triOkBool (B7_tbl.getD 10 0) (B7_tbl.getD 37 0) 27 5988 && triOkBool (B7_tbl.getD 11 0) (B7_tbl.getD 36 0) 25 5988 && triOkBool (B7_tbl.getD 12 0) (B7_tbl.getD 35 0) 23 5988 && triOkBool (B7_tbl.getD 13 0) (B7_tbl.getD 34 0) 21 5988 && triOkBool (B7_tbl.getD 14 0) (B7_tbl.getD 33 0) 19 5988 && triOkBool (B7_tbl.getD 15 0) (B7_tbl.getD 32 0) 17 5988 && triOkBool (B7_tbl.getD 16 0) (B7_tbl.getD 31 0) 15 5988 && triOkBool (B7_tbl.getD 17 0) (B7_tbl.getD 30 0) 13 5988 && triOkBool (B7_tbl.getD 18 0) (B7_tbl.getD 29 0) 11 5988 && triOkBool (B7_tbl.getD 19 0) (B7_tbl.getD 28 0) 9 5988 && triOkBool (B7_tbl.getD 20 0) (B7_tbl.getD 27 0) 7 5988 && triOkBool (B7_tbl.getD 21 0) (B7_tbl.getD 26 0) 5 5988 && triOkBool (B7_tbl.getD 22 0) (B7_tbl.getD 25 0) 3 5988 && triOkBool (B7_tbl.getD 23 0) (B7_tbl.getD 24 0) 1 5988
private theorem thmS1_47 : chkS1_47 = true := by decide

private theorem dim8_row_0 (S : Finset (SignVec 8)) (hm_eq : S.card = 0) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 0 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (0 - 2 * S₀.card) * (0 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_0
  simp only [chkS1_0] at h
  have hmax : S₀.card ≤ 0 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 0 0 := by simpa [show S₁.card = 0 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 73 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_1 (S : Finset (SignVec 8)) (hm_eq : S.card = 1) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 1 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (1 - 2 * S₀.card) * (1 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_1
  simp only [chkS1_1] at h
  have hmax : S₀.card ≤ 0 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 1 0 := by simpa [show S₁.card = 1 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 100 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_2 (S : Finset (SignVec 8)) (hm_eq : S.card = 2) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 2 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (2 - 2 * S₀.card) * (2 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_2
  simp only [chkS1_2, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 1 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 2 0 := by simpa [show S₁.card = 2 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 132 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 1 0 := by simpa [show S₁.card = 1 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 132 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_3 (S : Finset (SignVec 8)) (hm_eq : S.card = 3) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 3 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (3 - 2 * S₀.card) * (3 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_3
  simp only [chkS1_3, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 1 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 3 0 := by simpa [show S₁.card = 3 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 168 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 2 0 := by simpa [show S₁.card = 2 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 168 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_4 (S : Finset (SignVec 8)) (hm_eq : S.card = 4) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 4 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (4 - 2 * S₀.card) * (4 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_4
  simp only [chkS1_4, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 2 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 4 0 := by simpa [show S₁.card = 4 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 208 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 3 0 := by simpa [show S₁.card = 3 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 208 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 2 0 := by simpa [show S₁.card = 2 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 208 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_5 (S : Finset (SignVec 8)) (hm_eq : S.card = 5) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 5 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (5 - 2 * S₀.card) * (5 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_5
  simp only [chkS1_5, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 2 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 5 0 := by simpa [show S₁.card = 5 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 252 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 4 0 := by simpa [show S₁.card = 4 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 252 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 3 0 := by simpa [show S₁.card = 3 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 252 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_6 (S : Finset (SignVec 8)) (hm_eq : S.card = 6) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 6 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (6 - 2 * S₀.card) * (6 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_6
  simp only [chkS1_6, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 3 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 6 0 := by simpa [show S₁.card = 6 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 301 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 5 0 := by simpa [show S₁.card = 5 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 301 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 4 0 := by simpa [show S₁.card = 4 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 301 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 3 0 := by simpa [show S₁.card = 3 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 301 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_7 (S : Finset (SignVec 8)) (hm_eq : S.card = 7) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 7 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (7 - 2 * S₀.card) * (7 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_7
  simp only [chkS1_7, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 3 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 7 0 := by simpa [show S₁.card = 7 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 354 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 6 0 := by simpa [show S₁.card = 6 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 354 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 5 0 := by simpa [show S₁.card = 5 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 354 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 4 0 := by simpa [show S₁.card = 4 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 354 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_8 (S : Finset (SignVec 8)) (hm_eq : S.card = 8) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 8 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (8 - 2 * S₀.card) * (8 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_8
  simp only [chkS1_8, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 4 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 8 0 := by simpa [show S₁.card = 8 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 411 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 7 0 := by simpa [show S₁.card = 7 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 411 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 6 0 := by simpa [show S₁.card = 6 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 411 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 5 0 := by simpa [show S₁.card = 5 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 411 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 4 0 := by simpa [show S₁.card = 4 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 411 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_9 (S : Finset (SignVec 8)) (hm_eq : S.card = 9) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 9 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (9 - 2 * S₀.card) * (9 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_9
  simp only [chkS1_9, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 4 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 9 0 := by simpa [show S₁.card = 9 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 473 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 8 0 := by simpa [show S₁.card = 8 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 473 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 7 0 := by simpa [show S₁.card = 7 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 473 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 6 0 := by simpa [show S₁.card = 6 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 473 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 5 0 := by simpa [show S₁.card = 5 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 473 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_10 (S : Finset (SignVec 8)) (hm_eq : S.card = 10) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 10 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (10 - 2 * S₀.card) * (10 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_10
  simp only [chkS1_10, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 5 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 10 0 := by simpa [show S₁.card = 10 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 538 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 9 0 := by simpa [show S₁.card = 9 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 538 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 8 0 := by simpa [show S₁.card = 8 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 538 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 7 0 := by simpa [show S₁.card = 7 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 538 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 6 0 := by simpa [show S₁.card = 6 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 538 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 5 0 := by simpa [show S₁.card = 5 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 538 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_11 (S : Finset (SignVec 8)) (hm_eq : S.card = 11) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 11 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (11 - 2 * S₀.card) * (11 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_11
  simp only [chkS1_11, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 5 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 11 0 := by simpa [show S₁.card = 11 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 609 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 10 0 := by simpa [show S₁.card = 10 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 609 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 9 0 := by simpa [show S₁.card = 9 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 609 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 8 0 := by simpa [show S₁.card = 8 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 609 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 7 0 := by simpa [show S₁.card = 7 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 609 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 6 0 := by simpa [show S₁.card = 6 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 609 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_12 (S : Finset (SignVec 8)) (hm_eq : S.card = 12) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 12 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (12 - 2 * S₀.card) * (12 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_12
  simp only [chkS1_12, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 6 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 12 0 := by simpa [show S₁.card = 12 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 683 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 11 0 := by simpa [show S₁.card = 11 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 683 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 10 0 := by simpa [show S₁.card = 10 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 683 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 9 0 := by simpa [show S₁.card = 9 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 683 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 8 0 := by simpa [show S₁.card = 8 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 683 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 7 0 := by simpa [show S₁.card = 7 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 683 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 6 0 := by simpa [show S₁.card = 6 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 683 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_13 (S : Finset (SignVec 8)) (hm_eq : S.card = 13) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 13 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (13 - 2 * S₀.card) * (13 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_13
  simp only [chkS1_13, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 6 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 13 0 := by simpa [show S₁.card = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 762 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 12 0 := by simpa [show S₁.card = 12 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 762 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 11 0 := by simpa [show S₁.card = 11 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 762 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 10 0 := by simpa [show S₁.card = 10 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 762 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 9 0 := by simpa [show S₁.card = 9 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 762 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 8 0 := by simpa [show S₁.card = 8 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 762 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 7 0 := by simpa [show S₁.card = 7 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 762 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_14 (S : Finset (SignVec 8)) (hm_eq : S.card = 14) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 14 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (14 - 2 * S₀.card) * (14 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_14
  simp only [chkS1_14, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 7 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 14 0 := by simpa [show S₁.card = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 845 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 13 0 := by simpa [show S₁.card = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 845 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 12 0 := by simpa [show S₁.card = 12 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 845 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 11 0 := by simpa [show S₁.card = 11 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 845 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 10 0 := by simpa [show S₁.card = 10 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 845 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 9 0 := by simpa [show S₁.card = 9 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 845 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 8 0 := by simpa [show S₁.card = 8 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 845 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 7 0 := by simpa [show S₁.card = 7 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 845 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_15 (S : Finset (SignVec 8)) (hm_eq : S.card = 15) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 15 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (15 - 2 * S₀.card) * (15 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_15
  simp only [chkS1_15, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 7 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 15 0 := by simpa [show S₁.card = 15 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 932 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 14 0 := by simpa [show S₁.card = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 932 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 13 0 := by simpa [show S₁.card = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 932 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 12 0 := by simpa [show S₁.card = 12 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 932 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 11 0 := by simpa [show S₁.card = 11 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 932 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 10 0 := by simpa [show S₁.card = 10 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 932 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 9 0 := by simpa [show S₁.card = 9 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 932 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 8 0 := by simpa [show S₁.card = 8 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 932 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_16 (S : Finset (SignVec 8)) (hm_eq : S.card = 16) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 16 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (16 - 2 * S₀.card) * (16 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_16
  simp only [chkS1_16, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 8 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 16 0 := by simpa [show S₁.card = 16 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 1024 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 15 0 := by simpa [show S₁.card = 15 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 1024 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 14 0 := by simpa [show S₁.card = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 1024 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 13 0 := by simpa [show S₁.card = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 1024 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 12 0 := by simpa [show S₁.card = 12 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 1024 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 11 0 := by simpa [show S₁.card = 11 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 1024 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 10 0 := by simpa [show S₁.card = 10 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 1024 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 9 0 := by simpa [show S₁.card = 9 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 1024 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 8 0 := by simpa [show S₁.card = 8 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 1024 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_17 (S : Finset (SignVec 8)) (hm_eq : S.card = 17) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 17 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (17 - 2 * S₀.card) * (17 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_17
  simp only [chkS1_17, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 8 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 17 0 := by simpa [show S₁.card = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 1119 hA' hB' ht.1 ht.2).trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 1 [] := by simpa [show S₀.card = 1 by omega] using hu
    have hv' : v ∈ f8_7.getD 16 [] := by simpa [show S₁.card = 16 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 1 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 16 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1119) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 15 by omega]; exact hsq)
    rw [show 17 - 2 * 1 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 2 [] := by simpa [show S₀.card = 2 by omega] using hu
    have hv' : v ∈ f8_7.getD 15 [] := by simpa [show S₁.card = 15 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 2 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 15 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1119) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 13 by omega]; exact hsq)
    rw [show 17 - 2 * 2 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 14 0 := by simpa [show S₁.card = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 1119 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 13 0 := by simpa [show S₁.card = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 1119 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 12 0 := by simpa [show S₁.card = 12 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 1119 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 11 0 := by simpa [show S₁.card = 11 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 1119 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 10 0 := by simpa [show S₁.card = 10 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 1119 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 9 0 := by simpa [show S₁.card = 9 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 1119 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_18 (S : Finset (SignVec 8)) (hm_eq : S.card = 18) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 18 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (18 - 2 * S₀.card) * (18 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_18
  simp only [chkS1_18, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 9 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 1219 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 17 0 := by simpa [show S₁.card = 17 by omega] using hB
    have hL' : Int.toNat ((3 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (3) : ℤ)) ≤ Int.toNat ((3 : ℤ) * (17 : ℤ) + (hammingTail 7 (3) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 17 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 17 0 + 2 * S₀.card * Int.toNat ((3 : ℤ) * (17 : ℤ) + (hammingTail 7 (3) : ℤ)) + 16 * 16 ≤ 1219 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 16 _ 1219 (3) hA' hB' hL' hD').trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 2 [] := by simpa [show S₀.card = 2 by omega] using hu
    have hv' : v ∈ f8_7.getD 16 [] := by simpa [show S₁.card = 16 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 2 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 16 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1219) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 14 by omega]; exact hsq)
    rw [show 18 - 2 * 2 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 3 [] := by simpa [show S₀.card = 3 by omega] using hu
    have hv' : v ∈ f8_7.getD 15 [] := by simpa [show S₁.card = 15 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 3 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 15 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1219) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 12 by omega]; exact hsq)
    rw [show 18 - 2 * 3 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 14 0 := by simpa [show S₁.card = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 1219 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 13 0 := by simpa [show S₁.card = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 1219 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 12 0 := by simpa [show S₁.card = 12 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 1219 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 11 0 := by simpa [show S₁.card = 11 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 1219 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 10 0 := by simpa [show S₁.card = 10 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 1219 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 9 0 := by simpa [show S₁.card = 9 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 1219 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_19 (S : Finset (SignVec 8)) (hm_eq : S.card = 19) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 19 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (19 - 2 * S₀.card) * (19 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_19
  simp only [chkS1_19, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 9 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 1324 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 1324 hA' hB' ht.1 ht.2).trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 2 [] := by simpa [show S₀.card = 2 by omega] using hu
    have hv' : v ∈ f8_7.getD 17 [] := by simpa [show S₁.card = 17 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 2 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 17 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1324) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 15 by omega]; exact hsq)
    rw [show 19 - 2 * 2 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 3 [] := by simpa [show S₀.card = 3 by omega] using hu
    have hv' : v ∈ f8_7.getD 16 [] := by simpa [show S₁.card = 16 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 3 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 16 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1324) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 13 by omega]; exact hsq)
    rw [show 19 - 2 * 3 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 4 [] := by simpa [show S₀.card = 4 by omega] using hu
    have hv' : v ∈ f8_7.getD 15 [] := by simpa [show S₁.card = 15 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 4 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 15 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1324) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 11 by omega]; exact hsq)
    rw [show 19 - 2 * 4 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 14 0 := by simpa [show S₁.card = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 1324 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 13 0 := by simpa [show S₁.card = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 1324 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 12 0 := by simpa [show S₁.card = 12 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 1324 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 11 0 := by simpa [show S₁.card = 11 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 1324 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 10 0 := by simpa [show S₁.card = 10 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 1324 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_20 (S : Finset (SignVec 8)) (hm_eq : S.card = 20) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 20 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (20 - 2 * S₀.card) * (20 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_20
  simp only [chkS1_20, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 10 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 1433 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 1433 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 1433 hA' hB' ht.1 ht.2).trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 3 [] := by simpa [show S₀.card = 3 by omega] using hu
    have hv' : v ∈ f8_7.getD 17 [] := by simpa [show S₁.card = 17 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 3 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 17 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1433) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 14 by omega]; exact hsq)
    rw [show 20 - 2 * 3 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 4 [] := by simpa [show S₀.card = 4 by omega] using hu
    have hv' : v ∈ f8_7.getD 16 [] := by simpa [show S₁.card = 16 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 4 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 16 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1433) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 12 by omega]; exact hsq)
    rw [show 20 - 2 * 4 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 5 [] := by simpa [show S₀.card = 5 by omega] using hu
    have hv' : v ∈ f8_7.getD 15 [] := by simpa [show S₁.card = 15 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 5 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 15 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1433) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 10 by omega]; exact hsq)
    rw [show 20 - 2 * 5 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 14 0 := by simpa [show S₁.card = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 1433 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 13 0 := by simpa [show S₁.card = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 1433 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 12 0 := by simpa [show S₁.card = 12 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 1433 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 11 0 := by simpa [show S₁.card = 11 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 1433 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 10 0 := by simpa [show S₁.card = 10 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 1433 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_21 (S : Finset (SignVec 8)) (hm_eq : S.card = 21) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 21 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (21 - 2 * S₀.card) * (21 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_21
  simp only [chkS1_21, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 10 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 1546 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 1546 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 1546 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 1546 hA' hB' ht.1 ht.2).trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 4 [] := by simpa [show S₀.card = 4 by omega] using hu
    have hv' : v ∈ f8_7.getD 17 [] := by simpa [show S₁.card = 17 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 4 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 17 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1546) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 13 by omega]; exact hsq)
    rw [show 21 - 2 * 4 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 5 [] := by simpa [show S₀.card = 5 by omega] using hu
    have hv' : v ∈ f8_7.getD 16 [] := by simpa [show S₁.card = 16 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 5 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 16 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1546) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 11 by omega]; exact hsq)
    rw [show 21 - 2 * 5 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 6 [] := by simpa [show S₀.card = 6 by omega] using hu
    have hv' : v ∈ f8_7.getD 15 [] := by simpa [show S₁.card = 15 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 6 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 15 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1546) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 9 by omega]; exact hsq)
    rw [show 21 - 2 * 6 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 14 0 := by simpa [show S₁.card = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 1546 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 13 0 := by simpa [show S₁.card = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 1546 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 12 0 := by simpa [show S₁.card = 12 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 1546 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 11 0 := by simpa [show S₁.card = 11 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 1546 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_22 (S : Finset (SignVec 8)) (hm_eq : S.card = 22) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 22 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (22 - 2 * S₀.card) * (22 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_22
  simp only [chkS1_22, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 11 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 1663 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 1663 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 1663 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 1663 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 1663 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 17 0 := by simpa [show S₁.card = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 1663 hA' hB' ht.1 ht.2).trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 6 [] := by simpa [show S₀.card = 6 by omega] using hu
    have hv' : v ∈ f8_7.getD 16 [] := by simpa [show S₁.card = 16 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 6 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 16 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1663) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 10 by omega]; exact hsq)
    rw [show 22 - 2 * 6 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 7 [] := by simpa [show S₀.card = 7 by omega] using hu
    have hv' : v ∈ f8_7.getD 15 [] := by simpa [show S₁.card = 15 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 7 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 15 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1663) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 8 by omega]; exact hsq)
    rw [show 22 - 2 * 7 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 8 [] := by simpa [show S₀.card = 8 by omega] using hu
    have hv' : v ∈ f8_7.getD 14 [] := by simpa [show S₁.card = 14 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 8 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 14 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1663) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 6 by omega]; exact hsq)
    rw [show 22 - 2 * 8 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 13 0 := by simpa [show S₁.card = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 1663 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 12 0 := by simpa [show S₁.card = 12 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 1663 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 11 0 := by simpa [show S₁.card = 11 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 1663 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_23 (S : Finset (SignVec 8)) (hm_eq : S.card = 23) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 23 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (23 - 2 * S₀.card) * (23 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_23
  simp only [chkS1_23, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 11 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 1784 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 1784 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 1784 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 1784 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 1784 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 1784 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 17 0 := by simpa [show S₁.card = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 1784 hA' hB' ht.1 ht.2).trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 7 [] := by simpa [show S₀.card = 7 by omega] using hu
    have hv' : v ∈ f8_7.getD 16 [] := by simpa [show S₁.card = 16 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 7 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 16 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1784) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 9 by omega]; exact hsq)
    rw [show 23 - 2 * 7 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 8 [] := by simpa [show S₀.card = 8 by omega] using hu
    have hv' : v ∈ f8_7.getD 15 [] := by simpa [show S₁.card = 15 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 8 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 15 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1784) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 7 by omega]; exact hsq)
    rw [show 23 - 2 * 8 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 14 0 := by simpa [show S₁.card = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 1784 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 13 0 := by simpa [show S₁.card = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 1784 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 12 0 := by simpa [show S₁.card = 12 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 1784 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_24 (S : Finset (SignVec 8)) (hm_eq : S.card = 24) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 24 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (24 - 2 * S₀.card) * (24 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_24
  simp only [chkS1_24, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 12 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 1910 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 1910 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 1910 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 1910 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 1910 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 1910 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 1910 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 17 0 := by simpa [show S₁.card = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 1910 hA' hB' ht.1 ht.2).trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 8 [] := by simpa [show S₀.card = 8 by omega] using hu
    have hv' : v ∈ f8_7.getD 16 [] := by simpa [show S₁.card = 16 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 8 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 16 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 1910) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 8 by omega]; exact hsq)
    rw [show 24 - 2 * 8 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 15 0 := by simpa [show S₁.card = 15 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 1910 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 14 0 := by simpa [show S₁.card = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 1910 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 13 0 := by simpa [show S₁.card = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 1910 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 12 0 := by simpa [show S₁.card = 12 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 1910 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_25 (S : Finset (SignVec 8)) (hm_eq : S.card = 25) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 25 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (25 - 2 * S₀.card) * (25 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_25
  simp only [chkS1_25, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 12 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 2040 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 2040 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 2040 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 2040 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 2040 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 2040 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 2040 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 2040 hA' hB' ht.1 ht.2).trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 8 [] := by simpa [show S₀.card = 8 by omega] using hu
    have hv' : v ∈ f8_7.getD 17 [] := by simpa [show S₁.card = 17 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 8 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 17 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 2040) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 9 by omega]; exact hsq)
    rw [show 25 - 2 * 8 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 9 [] := by simpa [show S₀.card = 9 by omega] using hu
    have hv' : v ∈ f8_7.getD 16 [] := by simpa [show S₁.card = 16 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 9 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 16 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 2040) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 7 by omega]; exact hsq)
    rw [show 25 - 2 * 9 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 15 0 := by simpa [show S₁.card = 15 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 2040 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 14 0 := by simpa [show S₁.card = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 2040 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 13 0 := by simpa [show S₁.card = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 2040 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_26 (S : Finset (SignVec 8)) (hm_eq : S.card = 26) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 26 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (26 - 2 * S₀.card) * (26 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_26
  simp only [chkS1_26, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 13 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 2175 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    have hL' : Int.toNat ((3 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (3) : ℤ)) ≤ Int.toNat ((3 : ℤ) * (25 : ℤ) + (hammingTail 7 (3) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 25 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 25 0 + 2 * S₀.card * Int.toNat ((3 : ℤ) * (25 : ℤ) + (hammingTail 7 (3) : ℤ)) + 24 * 24 ≤ 2175 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 24 _ 2175 (3) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 2175 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 2175 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 2175 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 2175 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 2175 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 2175 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 2175 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 17 0 := by simpa [show S₁.card = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 2175 hA' hB' ht.1 ht.2).trans (by decide)
  · rcases dim8_dom_7 S₀ (by omega) with ⟨u, hu, hdu⟩
    rcases dim8_dom_7 S₁ (by omega) with ⟨v, hv, hdv⟩
    have hu' : u ∈ f8_7.getD 10 [] := by simpa [show S₀.card = 10 by omega] using hu
    have hv' : v ∈ f8_7.getD 16 [] := by simpa [show S₁.card = 16 by omega] using hv
    have huv := checkFrontierValid_sound f8_7_valid 10 u hu'
    have hvv := checkFrontierValid_sound f8_7_valid 16 v hv'
    have hsq := checkSqPairList_sound h.1.1.1.2 u hu' v hv'
    have hres := pair_normSq_le (bound := 2175) huv.1 huv.2 hvv.1 hvv.2 hdu hdv (by rw [show S₁.card - S₀.card = 6 by omega]; exact hsq)
    rw [show 26 - 2 * 10 = S₁.card - S₀.card by omega]; exact hres.trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 15 0 := by simpa [show S₁.card = 15 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 2175 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 14 0 := by simpa [show S₁.card = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 2175 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 13 0 := by simpa [show S₁.card = 13 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 2175 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_27 (S : Finset (SignVec 8)) (hm_eq : S.card = 27) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 27 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (27 - 2 * S₀.card) * (27 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_27
  simp only [chkS1_27, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 13 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 2314 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    have hL' : Int.toNat ((3 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (3) : ℤ)) ≤ Int.toNat ((3 : ℤ) * (26 : ℤ) + (hammingTail 7 (3) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 26 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 26 0 + 2 * S₀.card * Int.toNat ((3 : ℤ) * (26 : ℤ) + (hammingTail 7 (3) : ℤ)) + 25 * 25 ≤ 2314 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 25 _ 2314 (3) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 2314 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 2314 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 2314 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 2314 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 2314 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 2314 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 2314 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 2314 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 17 0 := by simpa [show S₁.card = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 2314 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 16 0 := by simpa [show S₁.card = 16 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 2314 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 15 0 := by simpa [show S₁.card = 15 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 2314 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 14 0 := by simpa [show S₁.card = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 2314 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_28 (S : Finset (SignVec 8)) (hm_eq : S.card = 28) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 28 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (28 - 2 * S₀.card) * (28 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_28
  simp only [chkS1_28, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 14 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 2457 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    have hL' : Int.toNat ((3 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (3) : ℤ)) ≤ Int.toNat ((3 : ℤ) * (27 : ℤ) + (hammingTail 7 (3) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 27 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 27 0 + 2 * S₀.card * Int.toNat ((3 : ℤ) * (27 : ℤ) + (hammingTail 7 (3) : ℤ)) + 26 * 26 ≤ 2457 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 26 _ 2457 (3) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 2457 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 2457 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 2457 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 2457 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 2457 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 2457 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 2457 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 2457 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 2457 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 17 0 := by simpa [show S₁.card = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 2457 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 16 0 := by simpa [show S₁.card = 16 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 2457 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 15 0 := by simpa [show S₁.card = 15 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 2457 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 14 0 := by simpa [show S₁.card = 14 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 2457 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_29 (S : Finset (SignVec 8)) (hm_eq : S.card = 29) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 29 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (29 - 2 * S₀.card) * (29 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_29
  simp only [chkS1_29, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 14 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 2604 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    have hL' : Int.toNat ((3 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (3) : ℤ)) ≤ Int.toNat ((3 : ℤ) * (28 : ℤ) + (hammingTail 7 (3) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 28 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 28 0 + 2 * S₀.card * Int.toNat ((3 : ℤ) * (28 : ℤ) + (hammingTail 7 (3) : ℤ)) + 27 * 27 ≤ 2604 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 27 _ 2604 (3) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 2604 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 2604 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 2604 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 2604 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 2604 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 2604 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 2604 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 2604 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 2604 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 2604 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 17 0 := by simpa [show S₁.card = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 2604 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 16 0 := by simpa [show S₁.card = 16 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 2604 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 15 0 := by simpa [show S₁.card = 15 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 2604 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_30 (S : Finset (SignVec 8)) (hm_eq : S.card = 30) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 30 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (30 - 2 * S₀.card) * (30 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_30
  simp only [chkS1_30, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 15 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 30 2755 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    have hL' : Int.toNat ((3 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (3) : ℤ)) ≤ Int.toNat ((3 : ℤ) * (29 : ℤ) + (hammingTail 7 (3) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 29 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 29 0 + 2 * S₀.card * Int.toNat ((3 : ℤ) * (29 : ℤ) + (hammingTail 7 (3) : ℤ)) + 28 * 28 ≤ 2755 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 28 _ 2755 (3) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 2755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 2755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 2755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 2755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 2755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 2755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 2755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 2755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 2755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 2755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 2755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 17 0 := by simpa [show S₁.card = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 2755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 16 0 := by simpa [show S₁.card = 16 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 2755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 15 0 := by simpa [show S₁.card = 15 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 2755 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_31 (S : Finset (SignVec 8)) (hm_eq : S.card = 31) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 31 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (31 - 2 * S₀.card) * (31 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_31
  simp only [chkS1_31, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 15 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 31 2911 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (30 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 30 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 30 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (30 : ℤ) + (hammingTail 7 (1) : ℤ)) + 29 * 29 ≤ 2911 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 29 _ 2911 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 2911 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 2911 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 2911 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 2911 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 2911 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 2911 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 2911 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 2911 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 2911 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 2911 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 2911 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 2911 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 17 0 := by simpa [show S₁.card = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 2911 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 16 0 := by simpa [show S₁.card = 16 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 2911 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_32 (S : Finset (SignVec 8)) (hm_eq : S.card = 32) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 32 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (32 - 2 * S₀.card) * (32 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_32
  simp only [chkS1_32, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 16 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 32 0 := by simpa [show S₁.card = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 32 3072 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (31 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 31 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 31 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (31 : ℤ) + (hammingTail 7 (1) : ℤ)) + 30 * 30 ≤ 3072 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 30 _ 3072 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 3072 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 3072 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 3072 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 3072 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 3072 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 3072 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 3072 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 3072 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 3072 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 3072 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 3072 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 3072 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 3072 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 17 0 := by simpa [show S₁.card = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 3072 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 16 0 := by simpa [show S₀.card = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 16 0 := by simpa [show S₁.card = 16 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 3072 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_33 (S : Finset (SignVec 8)) (hm_eq : S.card = 33) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 33 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (33 - 2 * S₀.card) * (33 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_33
  simp only [chkS1_33, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 16 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 33 0 := by simpa [show S₁.card = 33 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 33 3236 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 32 0 := by simpa [show S₁.card = 32 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (32 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 32 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 32 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (32 : ℤ) + (hammingTail 7 (1) : ℤ)) + 31 * 31 ≤ 3236 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 31 _ 3236 (1) hA' hB' hL' hD').trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (31 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 31 by omega]; simp
    have hD' : B7_tbl.getD 2 0 + B7_tbl.getD 31 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (31 : ℤ) + (hammingTail 7 (1) : ℤ)) + 29 * 29 ≤ 3236 := by simpa [show S₀.card = 2 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 29 _ 3236 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 3236 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 3236 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 3236 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 3236 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 3236 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 3236 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 3236 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 3236 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 3236 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 3236 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 3236 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 3236 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 3236 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 16 0 := by simpa [show S₀.card = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 17 0 := by simpa [show S₁.card = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 3236 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_34 (S : Finset (SignVec 8)) (hm_eq : S.card = 34) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 34 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (34 - 2 * S₀.card) * (34 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_34
  simp only [chkS1_34, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 17 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 34 0 := by simpa [show S₁.card = 34 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 34 3405 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 33 0 := by simpa [show S₁.card = 33 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (33 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 33 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 33 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (33 : ℤ) + (hammingTail 7 (1) : ℤ)) + 32 * 32 ≤ 3405 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 32 _ 3405 (1) hA' hB' hL' hD').trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 32 0 := by simpa [show S₁.card = 32 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (32 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 32 by omega]; simp
    have hD' : B7_tbl.getD 2 0 + B7_tbl.getD 32 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (32 : ℤ) + (hammingTail 7 (1) : ℤ)) + 30 * 30 ≤ 3405 := by simpa [show S₀.card = 2 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 30 _ 3405 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 3405 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 3405 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 3405 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 3405 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 3405 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 3405 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 3405 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 3405 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 3405 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 3405 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 3405 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 3405 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 3405 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 16 0 := by simpa [show S₀.card = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 3405 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 17 0 := by simpa [show S₀.card = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 17 0 := by simpa [show S₁.card = 17 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 3405 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_35 (S : Finset (SignVec 8)) (hm_eq : S.card = 35) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 35 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (35 - 2 * S₀.card) * (35 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_35
  simp only [chkS1_35, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 17 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 35 0 := by simpa [show S₁.card = 35 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 35 3578 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 34 0 := by simpa [show S₁.card = 34 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (34 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 34 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 34 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (34 : ℤ) + (hammingTail 7 (1) : ℤ)) + 33 * 33 ≤ 3578 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 33 _ 3578 (1) hA' hB' hL' hD').trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 33 0 := by simpa [show S₁.card = 33 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (33 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 33 by omega]; simp
    have hD' : B7_tbl.getD 2 0 + B7_tbl.getD 33 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (33 : ℤ) + (hammingTail 7 (1) : ℤ)) + 31 * 31 ≤ 3578 := by simpa [show S₀.card = 2 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 31 _ 3578 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 32 0 := by simpa [show S₁.card = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 3578 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 3578 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 3578 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 3578 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 3578 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 3578 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 3578 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 3578 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 3578 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 3578 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 3578 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 3578 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 3578 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 16 0 := by simpa [show S₀.card = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 3578 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 17 0 := by simpa [show S₀.card = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 3578 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_36 (S : Finset (SignVec 8)) (hm_eq : S.card = 36) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 36 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (36 - 2 * S₀.card) * (36 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_36
  simp only [chkS1_36, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 18 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 36 0 := by simpa [show S₁.card = 36 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 36 3755 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 35 0 := by simpa [show S₁.card = 35 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (35 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 35 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 35 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (35 : ℤ) + (hammingTail 7 (1) : ℤ)) + 34 * 34 ≤ 3755 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 34 _ 3755 (1) hA' hB' hL' hD').trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 34 0 := by simpa [show S₁.card = 34 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (34 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 34 by omega]; simp
    have hD' : B7_tbl.getD 2 0 + B7_tbl.getD 34 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (34 : ℤ) + (hammingTail 7 (1) : ℤ)) + 32 * 32 ≤ 3755 := by simpa [show S₀.card = 2 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 32 _ 3755 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 33 0 := by simpa [show S₁.card = 33 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 30 3755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 32 0 := by simpa [show S₁.card = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 3755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 3755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 3755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 3755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 3755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 3755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 3755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 3755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 3755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 3755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 3755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 3755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 16 0 := by simpa [show S₀.card = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 3755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 17 0 := by simpa [show S₀.card = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 3755 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 18 0 := by simpa [show S₀.card = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 18 0 := by simpa [show S₁.card = 18 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 3755 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_37 (S : Finset (SignVec 8)) (hm_eq : S.card = 37) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 37 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (37 - 2 * S₀.card) * (37 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_37
  simp only [chkS1_37, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 18 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 37 0 := by simpa [show S₁.card = 37 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 37 3937 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 36 0 := by simpa [show S₁.card = 36 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (36 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 36 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 36 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (36 : ℤ) + (hammingTail 7 (1) : ℤ)) + 35 * 35 ≤ 3937 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 35 _ 3937 (1) hA' hB' hL' hD').trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 35 0 := by simpa [show S₁.card = 35 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (35 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 35 by omega]; simp
    have hD' : B7_tbl.getD 2 0 + B7_tbl.getD 35 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (35 : ℤ) + (hammingTail 7 (1) : ℤ)) + 33 * 33 ≤ 3937 := by simpa [show S₀.card = 2 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 33 _ 3937 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 34 0 := by simpa [show S₁.card = 34 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 31 3937 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 33 0 := by simpa [show S₁.card = 33 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 3937 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 32 0 := by simpa [show S₁.card = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 3937 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 3937 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 3937 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 3937 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 3937 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 3937 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 3937 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 3937 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 3937 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 3937 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 3937 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 16 0 := by simpa [show S₀.card = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 3937 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 17 0 := by simpa [show S₀.card = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 3937 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 18 0 := by simpa [show S₀.card = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 3937 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_38 (S : Finset (SignVec 8)) (hm_eq : S.card = 38) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 38 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (38 - 2 * S₀.card) * (38 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_38
  simp only [chkS1_38, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 19 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 38 0 := by simpa [show S₁.card = 38 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 38 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 37 0 := by simpa [show S₁.card = 37 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (37 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 37 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 37 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (37 : ℤ) + (hammingTail 7 (1) : ℤ)) + 36 * 36 ≤ 4122 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 36 _ 4122 (1) hA' hB' hL' hD').trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 36 0 := by simpa [show S₁.card = 36 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (36 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 36 by omega]; simp
    have hD' : B7_tbl.getD 2 0 + B7_tbl.getD 36 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (36 : ℤ) + (hammingTail 7 (1) : ℤ)) + 34 * 34 ≤ 4122 := by simpa [show S₀.card = 2 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 34 _ 4122 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 35 0 := by simpa [show S₁.card = 35 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 32 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 34 0 := by simpa [show S₁.card = 34 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 30 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 33 0 := by simpa [show S₁.card = 33 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 32 0 := by simpa [show S₁.card = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 16 0 := by simpa [show S₀.card = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 17 0 := by simpa [show S₀.card = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 18 0 := by simpa [show S₀.card = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 4122 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 19 0 := by simpa [show S₀.card = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 19 0 := by simpa [show S₁.card = 19 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 4122 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_39 (S : Finset (SignVec 8)) (hm_eq : S.card = 39) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 39 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (39 - 2 * S₀.card) * (39 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_39
  simp only [chkS1_39, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 19 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 39 0 := by simpa [show S₁.card = 39 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 39 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 38 0 := by simpa [show S₁.card = 38 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (38 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 38 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 38 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (38 : ℤ) + (hammingTail 7 (1) : ℤ)) + 37 * 37 ≤ 4313 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 37 _ 4313 (1) hA' hB' hL' hD').trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 37 0 := by simpa [show S₁.card = 37 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (37 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 37 by omega]; simp
    have hD' : B7_tbl.getD 2 0 + B7_tbl.getD 37 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (37 : ℤ) + (hammingTail 7 (1) : ℤ)) + 35 * 35 ≤ 4313 := by simpa [show S₀.card = 2 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 35 _ 4313 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 36 0 := by simpa [show S₁.card = 36 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 33 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 35 0 := by simpa [show S₁.card = 35 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 31 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 34 0 := by simpa [show S₁.card = 34 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 33 0 := by simpa [show S₁.card = 33 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 32 0 := by simpa [show S₁.card = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 16 0 := by simpa [show S₀.card = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 17 0 := by simpa [show S₀.card = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 18 0 := by simpa [show S₀.card = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 4313 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 19 0 := by simpa [show S₀.card = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 4313 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_40 (S : Finset (SignVec 8)) (hm_eq : S.card = 40) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 40 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (40 - 2 * S₀.card) * (40 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_40
  simp only [chkS1_40, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 20 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 40 0 := by simpa [show S₁.card = 40 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 40 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 39 0 := by simpa [show S₁.card = 39 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (39 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 39 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 39 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (39 : ℤ) + (hammingTail 7 (1) : ℤ)) + 38 * 38 ≤ 4507 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 38 _ 4507 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 38 0 := by simpa [show S₁.card = 38 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 36 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 37 0 := by simpa [show S₁.card = 37 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 34 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 36 0 := by simpa [show S₁.card = 36 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 32 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 35 0 := by simpa [show S₁.card = 35 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 30 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 34 0 := by simpa [show S₁.card = 34 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 33 0 := by simpa [show S₁.card = 33 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 32 0 := by simpa [show S₁.card = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 16 0 := by simpa [show S₀.card = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 17 0 := by simpa [show S₀.card = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 18 0 := by simpa [show S₀.card = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 19 0 := by simpa [show S₀.card = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 4507 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 20 0 := by simpa [show S₀.card = 20 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 20 0 := by simpa [show S₁.card = 20 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 4507 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_41 (S : Finset (SignVec 8)) (hm_eq : S.card = 41) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 41 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (41 - 2 * S₀.card) * (41 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_41
  simp only [chkS1_41, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 20 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 41 0 := by simpa [show S₁.card = 41 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 41 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 40 0 := by simpa [show S₁.card = 40 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (40 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 40 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 40 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (40 : ℤ) + (hammingTail 7 (1) : ℤ)) + 39 * 39 ≤ 4706 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 39 _ 4706 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 39 0 := by simpa [show S₁.card = 39 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 37 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 38 0 := by simpa [show S₁.card = 38 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 35 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 37 0 := by simpa [show S₁.card = 37 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 33 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 36 0 := by simpa [show S₁.card = 36 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 31 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 35 0 := by simpa [show S₁.card = 35 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 34 0 := by simpa [show S₁.card = 34 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 33 0 := by simpa [show S₁.card = 33 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 32 0 := by simpa [show S₁.card = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 16 0 := by simpa [show S₀.card = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 17 0 := by simpa [show S₀.card = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 18 0 := by simpa [show S₀.card = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 19 0 := by simpa [show S₀.card = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 4706 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 20 0 := by simpa [show S₀.card = 20 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 4706 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_42 (S : Finset (SignVec 8)) (hm_eq : S.card = 42) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 42 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (42 - 2 * S₀.card) * (42 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_42
  simp only [chkS1_42, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 21 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 42 0 := by simpa [show S₁.card = 42 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 42 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 41 0 := by simpa [show S₁.card = 41 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (41 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 41 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 41 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (41 : ℤ) + (hammingTail 7 (1) : ℤ)) + 40 * 40 ≤ 4909 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 40 _ 4909 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 40 0 := by simpa [show S₁.card = 40 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 38 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 39 0 := by simpa [show S₁.card = 39 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 36 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 38 0 := by simpa [show S₁.card = 38 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 34 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 37 0 := by simpa [show S₁.card = 37 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 32 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 36 0 := by simpa [show S₁.card = 36 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 30 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 35 0 := by simpa [show S₁.card = 35 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 34 0 := by simpa [show S₁.card = 34 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 33 0 := by simpa [show S₁.card = 33 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 32 0 := by simpa [show S₁.card = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 16 0 := by simpa [show S₀.card = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 17 0 := by simpa [show S₀.card = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 18 0 := by simpa [show S₀.card = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 19 0 := by simpa [show S₀.card = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 20 0 := by simpa [show S₀.card = 20 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 4909 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 21 0 := by simpa [show S₀.card = 21 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 21 0 := by simpa [show S₁.card = 21 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 4909 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_43 (S : Finset (SignVec 8)) (hm_eq : S.card = 43) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 43 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (43 - 2 * S₀.card) * (43 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_43
  simp only [chkS1_43, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 21 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 43 0 := by simpa [show S₁.card = 43 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 43 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 42 0 := by simpa [show S₁.card = 42 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (42 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 42 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 42 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (42 : ℤ) + (hammingTail 7 (1) : ℤ)) + 41 * 41 ≤ 5116 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 41 _ 5116 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 41 0 := by simpa [show S₁.card = 41 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 39 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 40 0 := by simpa [show S₁.card = 40 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 37 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 39 0 := by simpa [show S₁.card = 39 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 35 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 38 0 := by simpa [show S₁.card = 38 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 33 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 37 0 := by simpa [show S₁.card = 37 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 31 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 36 0 := by simpa [show S₁.card = 36 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 35 0 := by simpa [show S₁.card = 35 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 34 0 := by simpa [show S₁.card = 34 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 33 0 := by simpa [show S₁.card = 33 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 32 0 := by simpa [show S₁.card = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 16 0 := by simpa [show S₀.card = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 17 0 := by simpa [show S₀.card = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 18 0 := by simpa [show S₀.card = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 19 0 := by simpa [show S₀.card = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 20 0 := by simpa [show S₀.card = 20 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 5116 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 21 0 := by simpa [show S₀.card = 21 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 5116 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_44 (S : Finset (SignVec 8)) (hm_eq : S.card = 44) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 44 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (44 - 2 * S₀.card) * (44 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_44
  simp only [chkS1_44, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 22 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 44 0 := by simpa [show S₁.card = 44 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 44 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 43 0 := by simpa [show S₁.card = 43 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (43 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 43 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 43 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (43 : ℤ) + (hammingTail 7 (1) : ℤ)) + 42 * 42 ≤ 5328 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 42 _ 5328 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 42 0 := by simpa [show S₁.card = 42 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 40 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 41 0 := by simpa [show S₁.card = 41 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 38 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 40 0 := by simpa [show S₁.card = 40 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 36 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 39 0 := by simpa [show S₁.card = 39 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 34 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 38 0 := by simpa [show S₁.card = 38 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 32 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 37 0 := by simpa [show S₁.card = 37 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 30 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 36 0 := by simpa [show S₁.card = 36 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 35 0 := by simpa [show S₁.card = 35 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 34 0 := by simpa [show S₁.card = 34 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 33 0 := by simpa [show S₁.card = 33 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 32 0 := by simpa [show S₁.card = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 16 0 := by simpa [show S₀.card = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 17 0 := by simpa [show S₀.card = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 18 0 := by simpa [show S₀.card = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 19 0 := by simpa [show S₀.card = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 20 0 := by simpa [show S₀.card = 20 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 21 0 := by simpa [show S₀.card = 21 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 5328 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 22 0 := by simpa [show S₀.card = 22 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 22 0 := by simpa [show S₁.card = 22 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 5328 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_45 (S : Finset (SignVec 8)) (hm_eq : S.card = 45) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 45 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (45 - 2 * S₀.card) * (45 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_45
  simp only [chkS1_45, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 22 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 45 0 := by simpa [show S₁.card = 45 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 45 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 44 0 := by simpa [show S₁.card = 44 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (44 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 44 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 44 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (44 : ℤ) + (hammingTail 7 (1) : ℤ)) + 43 * 43 ≤ 5544 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 43 _ 5544 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 43 0 := by simpa [show S₁.card = 43 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 41 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 42 0 := by simpa [show S₁.card = 42 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 39 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 41 0 := by simpa [show S₁.card = 41 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 37 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 40 0 := by simpa [show S₁.card = 40 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 35 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 39 0 := by simpa [show S₁.card = 39 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 33 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 38 0 := by simpa [show S₁.card = 38 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 31 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 37 0 := by simpa [show S₁.card = 37 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 36 0 := by simpa [show S₁.card = 36 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 35 0 := by simpa [show S₁.card = 35 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 34 0 := by simpa [show S₁.card = 34 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 33 0 := by simpa [show S₁.card = 33 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 32 0 := by simpa [show S₁.card = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 16 0 := by simpa [show S₀.card = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 17 0 := by simpa [show S₀.card = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 18 0 := by simpa [show S₀.card = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 19 0 := by simpa [show S₀.card = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 20 0 := by simpa [show S₀.card = 20 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 21 0 := by simpa [show S₀.card = 21 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 5544 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 22 0 := by simpa [show S₀.card = 22 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 5544 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_46 (S : Finset (SignVec 8)) (hm_eq : S.card = 46) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 46 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (46 - 2 * S₀.card) * (46 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_46
  simp only [chkS1_46, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 23 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 46 0 := by simpa [show S₁.card = 46 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 46 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 45 0 := by simpa [show S₁.card = 45 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (45 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 45 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 45 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (45 : ℤ) + (hammingTail 7 (1) : ℤ)) + 44 * 44 ≤ 5764 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 44 _ 5764 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 44 0 := by simpa [show S₁.card = 44 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 42 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 43 0 := by simpa [show S₁.card = 43 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 40 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 42 0 := by simpa [show S₁.card = 42 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 38 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 41 0 := by simpa [show S₁.card = 41 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 36 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 40 0 := by simpa [show S₁.card = 40 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 34 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 39 0 := by simpa [show S₁.card = 39 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 32 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 38 0 := by simpa [show S₁.card = 38 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 30 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 37 0 := by simpa [show S₁.card = 37 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 28 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 36 0 := by simpa [show S₁.card = 36 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 26 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 35 0 := by simpa [show S₁.card = 35 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 24 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 34 0 := by simpa [show S₁.card = 34 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 22 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 33 0 := by simpa [show S₁.card = 33 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 20 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 32 0 := by simpa [show S₁.card = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 18 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 16 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 16 0 := by simpa [show S₀.card = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 14 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 17 0 := by simpa [show S₀.card = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 12 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 18 0 := by simpa [show S₀.card = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 10 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 19 0 := by simpa [show S₀.card = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 8 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 20 0 := by simpa [show S₀.card = 20 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 6 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 21 0 := by simpa [show S₀.card = 21 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 4 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 22 0 := by simpa [show S₀.card = 22 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 2 5764 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 23 0 := by simpa [show S₀.card = 23 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 23 0 := by simpa [show S₁.card = 23 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 0 5764 hA' hB' ht.1 ht.2).trans (by decide)

private theorem dim8_row_47 (S : Finset (SignVec 8)) (hm_eq : S.card = 47) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD 47 0 := by
  rcases split_last_coord S with ⟨S₀, S₁, hsum, hle, hcoord, hlast⟩
  have hsnoc : listNormSq (absList (subsetSumInt S)) =
      listNormSq (absList (subsetSumInt S₀ + subsetSumInt S₁)) + (47 - 2 * S₀.card) * (47 - 2 * S₀.card) := by
    have h1 := absList_snoc (subsetSumInt S₀ + subsetSumInt S₁) (subsetSumInt S) hcoord
    rw [← sortDesc_normSq (absList (subsetSumInt S)), h1, insertDesc_normSq, sortDesc_normSq, hlast, hm_eq]
  have hA := dim7_normSq_le_B7 S₀ (by omega)
  have hB := dim7_normSq_le_B7 S₁ (by omega)
  rw [hsnoc]
  have h := thmS1_47
  simp only [chkS1_47, Bool.and_eq_true] at h
  have hmax : S₀.card ≤ 23 := by omega
  interval_cases ha_eq : S₀.card
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 0 0 := by simpa [show S₀.card = 0 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 47 0 := by simpa [show S₁.card = 47 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 47 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have hl := of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 1 0 := by simpa [show S₀.card = 1 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 46 0 := by simpa [show S₁.card = 46 by omega] using hB
    have hL' : Int.toNat ((1 : ℤ) * ((min S₁.card (2 ^ 7 - S₁.card) : ℕ) : ℤ) + (hammingTail 7 (1) : ℤ)) ≤ Int.toNat ((1 : ℤ) * (46 : ℤ) + (hammingTail 7 (1) : ℤ)) := by
      rw [show min S₁.card (2 ^ 7 - S₁.card) = 46 by omega]; simp
    have hD' : B7_tbl.getD 1 0 + B7_tbl.getD 46 0 + 2 * S₀.card * Int.toNat ((1 : ℤ) * (46 : ℤ) + (hammingTail 7 (1) : ℤ)) + 45 * 45 ≤ 5988 := by simpa [show S₀.card = 1 by omega] using hl
    exact (split_normSq_le_l1 S₀ S₁ _ _ 45 _ 5988 (1) hA' hB' hL' hD').trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 2 0 := by simpa [show S₀.card = 2 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 45 0 := by simpa [show S₁.card = 45 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 43 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 3 0 := by simpa [show S₀.card = 3 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 44 0 := by simpa [show S₁.card = 44 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 41 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 4 0 := by simpa [show S₀.card = 4 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 43 0 := by simpa [show S₁.card = 43 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 39 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 5 0 := by simpa [show S₀.card = 5 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 42 0 := by simpa [show S₁.card = 42 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 37 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 6 0 := by simpa [show S₀.card = 6 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 41 0 := by simpa [show S₁.card = 41 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 35 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 7 0 := by simpa [show S₀.card = 7 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 40 0 := by simpa [show S₁.card = 40 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 33 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 8 0 := by simpa [show S₀.card = 8 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 39 0 := by simpa [show S₁.card = 39 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 31 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 9 0 := by simpa [show S₀.card = 9 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 38 0 := by simpa [show S₁.card = 38 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 29 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 10 0 := by simpa [show S₀.card = 10 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 37 0 := by simpa [show S₁.card = 37 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 27 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 11 0 := by simpa [show S₀.card = 11 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 36 0 := by simpa [show S₁.card = 36 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 25 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 12 0 := by simpa [show S₀.card = 12 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 35 0 := by simpa [show S₁.card = 35 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 23 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 13 0 := by simpa [show S₀.card = 13 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 34 0 := by simpa [show S₁.card = 34 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 21 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 14 0 := by simpa [show S₀.card = 14 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 33 0 := by simpa [show S₁.card = 33 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 19 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 15 0 := by simpa [show S₀.card = 15 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 32 0 := by simpa [show S₁.card = 32 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 17 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 16 0 := by simpa [show S₀.card = 16 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 31 0 := by simpa [show S₁.card = 31 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 15 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 17 0 := by simpa [show S₀.card = 17 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 30 0 := by simpa [show S₁.card = 30 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 13 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 18 0 := by simpa [show S₀.card = 18 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 29 0 := by simpa [show S₁.card = 29 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 11 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 19 0 := by simpa [show S₀.card = 19 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 28 0 := by simpa [show S₁.card = 28 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 9 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 20 0 := by simpa [show S₀.card = 20 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 27 0 := by simpa [show S₁.card = 27 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 7 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 21 0 := by simpa [show S₀.card = 21 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 26 0 := by simpa [show S₁.card = 26 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 5 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.1.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 22 0 := by simpa [show S₀.card = 22 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 25 0 := by simpa [show S₁.card = 25 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 3 5988 hA' hB' ht.1 ht.2).trans (by decide)
  · have ht := triOkBool_sound h.2
    have hA' : listNormSq (absList (subsetSumInt S₀)) ≤ B7_tbl.getD 23 0 := by simpa [show S₀.card = 23 by omega] using hA
    have hB' : listNormSq (absList (subsetSumInt S₁)) ≤ B7_tbl.getD 24 0 := by simpa [show S₁.card = 24 by omega] using hB
    exact (split_normSq_le_tri S₀ S₁ _ _ 1 5988 hA' hB' ht.1 ht.2).trans (by decide)

theorem dim8_normSq_le_floorL8Sq (S : Finset (SignVec 8)) (hS : S.card ≤ 47) :
    listNormSq (absList (subsetSumInt S)) ≤ floorL8Sq.getD S.card 0 := by
  interval_cases hm_eq : S.card
  · exact dim8_row_0 S hm_eq
  · exact dim8_row_1 S hm_eq
  · exact dim8_row_2 S hm_eq
  · exact dim8_row_3 S hm_eq
  · exact dim8_row_4 S hm_eq
  · exact dim8_row_5 S hm_eq
  · exact dim8_row_6 S hm_eq
  · exact dim8_row_7 S hm_eq
  · exact dim8_row_8 S hm_eq
  · exact dim8_row_9 S hm_eq
  · exact dim8_row_10 S hm_eq
  · exact dim8_row_11 S hm_eq
  · exact dim8_row_12 S hm_eq
  · exact dim8_row_13 S hm_eq
  · exact dim8_row_14 S hm_eq
  · exact dim8_row_15 S hm_eq
  · exact dim8_row_16 S hm_eq
  · exact dim8_row_17 S hm_eq
  · exact dim8_row_18 S hm_eq
  · exact dim8_row_19 S hm_eq
  · exact dim8_row_20 S hm_eq
  · exact dim8_row_21 S hm_eq
  · exact dim8_row_22 S hm_eq
  · exact dim8_row_23 S hm_eq
  · exact dim8_row_24 S hm_eq
  · exact dim8_row_25 S hm_eq
  · exact dim8_row_26 S hm_eq
  · exact dim8_row_27 S hm_eq
  · exact dim8_row_28 S hm_eq
  · exact dim8_row_29 S hm_eq
  · exact dim8_row_30 S hm_eq
  · exact dim8_row_31 S hm_eq
  · exact dim8_row_32 S hm_eq
  · exact dim8_row_33 S hm_eq
  · exact dim8_row_34 S hm_eq
  · exact dim8_row_35 S hm_eq
  · exact dim8_row_36 S hm_eq
  · exact dim8_row_37 S hm_eq
  · exact dim8_row_38 S hm_eq
  · exact dim8_row_39 S hm_eq
  · exact dim8_row_40 S hm_eq
  · exact dim8_row_41 S hm_eq
  · exact dim8_row_42 S hm_eq
  · exact dim8_row_43 S hm_eq
  · exact dim8_row_44 S hm_eq
  · exact dim8_row_45 S hm_eq
  · exact dim8_row_46 S hm_eq
  · exact dim8_row_47 S hm_eq

end Dim8Frontiers

section Dim8Exact

/-- Fonction affine de borne en dimension 8 : `L_8(m) = 2(32 - m) + 2√3 (m - 16)`. -/
noncomputable def L8 (m : ℝ) : ℝ := 2 * (32 - m) + 2 * √3 * (m - 16)

lemma L8_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ L8 m := by
  unfold L8
  have hlo := sqrt3_gt
  have hhi := sqrt3_lt
  have h1 : 0 ≤ (2 * √3 - 2) * m := mul_nonneg (by linarith) hm
  have h2 : 0 ≤ 64 - 32 * √3 := by linarith
  linarith

private lemma floorL8Sq_le_surd (m : ℕ) (hm : m ≤ 47) :
    if 0 ≤ (2 * (2 * (32 - (m : ℤ))) * (2 * ((m : ℤ) - 16))) then
      (2 * (32 - (m : ℤ))) * (2 * (32 - (m : ℤ))) + 3 * (2 * ((m : ℤ) - 16)) * (2 * ((m : ℤ) - 16)) ≤ (floorL8Sq.getD m 0 : ℤ) ∧
      ((floorL8Sq.getD m 0 : ℤ) - ((2 * (32 - (m : ℤ))) * (2 * (32 - (m : ℤ))) + 3 * (2 * ((m : ℤ) - 16)) * (2 * ((m : ℤ) - 16)))) ^ 2 ≤
        3 * (2 * (2 * (32 - (m : ℤ))) * (2 * ((m : ℤ) - 16))) ^ 2
    else
      (floorL8Sq.getD m 0 : ℤ) ≤ (2 * (32 - (m : ℤ))) * (2 * (32 - (m : ℤ))) + 3 * (2 * ((m : ℤ) - 16)) * (2 * ((m : ℤ) - 16)) ∧
      3 * (2 * (2 * (32 - (m : ℤ))) * (2 * ((m : ℤ) - 16))) ^ 2 ≤
        (((2 * (32 - (m : ℤ))) * (2 * (32 - (m : ℤ))) + 3 * (2 * ((m : ℤ) - 16)) * (2 * ((m : ℤ) - 16))) - (floorL8Sq.getD m 0 : ℤ)) ^ 2 := by
  interval_cases m <;> decide

theorem floorL8Sq_le_L8_sq (m : ℕ) (hm : m ≤ 47) :
    (floorL8Sq.getD m 0 : ℝ) ≤ L8 (m : ℝ) ^ 2 := by
  have hsurd := floorL8Sq_le_surd m hm
  set p : ℤ := 2 * (32 - (m : ℤ))
  set q : ℤ := 2 * ((m : ℤ) - 16)
  set a : ℤ := p * p + 3 * q * q
  set b : ℤ := 2 * p * q
  set v : ℤ := (floorL8Sq.getD m 0 : ℤ)
  have hsurd0 : if 0 ≤ b then a ≤ v ∧ (v - a) ^ 2 ≤ 3 * b ^ 2
      else v ≤ a ∧ 3 * b ^ 2 ≤ (a - v) ^ 2 := hsurd
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3nn : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hLsq : L8 (m : ℝ) ^ 2 = (a : ℝ) + (b : ℝ) * √3 := by
    have hp : (p : ℝ) = 2 * (32 - (m : ℝ)) := by simp [p]
    have hq : (q : ℝ) = 2 * ((m : ℝ) - 16) := by simp [q]
    have ha : (a : ℝ) = (p : ℝ) * (p : ℝ) + 3 * (q : ℝ) * (q : ℝ) := by simp [a]
    have hb : (b : ℝ) = 2 * (p : ℝ) * (q : ℝ) := by simp [b]
    rw [ha, hb, hp, hq]
    unfold L8
    nlinarith [h3]
  have hv_eq : (floorL8Sq.getD m 0 : ℝ) = (v : ℝ) := by simp [v]
  rw [hv_eq, hLsq]
  by_cases hb : 0 ≤ b
  · rw [ite_eq_left hb] at hsurd0
    have h1 : (a : ℝ) ≤ (v : ℝ) := by exact_mod_cast hsurd0.1
    have h2 : ((v : ℝ) - (a : ℝ)) ^ 2 ≤ ((b : ℝ) * √3) ^ 2 := by
      rw [mul_pow, h3]
      have hcast : ((v - a) ^ 2 : ℝ) ≤ 3 * (b : ℝ) ^ 2 := by exact_mod_cast hsurd0.2
      linarith
    have hbn : 0 ≤ (b : ℝ) * √3 := mul_nonneg (by exact_mod_cast hb) h3nn
    nlinarith
  · rw [ite_eq_right hb] at hsurd0
    have h1 : (v : ℝ) ≤ (a : ℝ) := by exact_mod_cast hsurd0.1
    have h2 : ((-(b : ℝ)) * √3) ^ 2 ≤ ((a : ℝ) - (v : ℝ)) ^ 2 := by
      rw [mul_pow, h3]
      have hcast : 3 * (b : ℝ) ^ 2 ≤ ((a - v) ^ 2 : ℝ) := by exact_mod_cast hsurd0.2
      linarith
    have hblt : (b : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hb
    have hbn : 0 ≤ (-(b : ℝ)) * √3 := mul_nonneg (by linarith) h3nn
    nlinarith

theorem sqrt128_le_L8 {m : ℝ} (hm : 48 ≤ m) : √(128 * m) ≤ L8 m := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlo := sqrt3_gt
  have hhi := sqrt3_lt
  have hLnn : 0 ≤ L8 m := L8_nonneg (by linarith)
  refine (Real.sqrt_le_iff).mpr ⟨hLnn, ?_⟩
  unfold L8
  have hd : 0 ≤ m - 48 := by linarith
  have h1 : 2 * (32 - m) + 2 * √3 * (m - 16) =
      (64 * √3 - 32) + (2 * √3 - 2) * (m - 48) := by ring
  rw [h1]
  have hval48 : 128 * 48 < (64 * √3 - 32) ^ 2 := by nlinarith [h3, hlo, hhi]
  have hslope : 128 < 2 * (64 * √3 - 32) * (2 * √3 - 2) := by nlinarith [h3, hlo, hhi]
  nlinarith [sq_nonneg ((2 * √3 - 2) * (m - 48))]

/-- Borne affine en dimension 8 pour toute classe orientée de `HalfSignVec 8`. -/
theorem dim8_class_vecNorm_le_L8 (S : Finset (HalfSignVec 8)) (σ : HalfSignVec 8 → Bool) :
    vecNorm (classSum S σ) ≤ L8 (S.card : ℝ) := by
  by_cases h47 : S.card ≤ 47
  · let f : HalfSignVec 8 → SignVec 8 := fun x => if σ x then x.1 else fun j => !(x.1 j)
    have hinj : Set.InjOn f S := by
      intro x hx y hy hxy
      apply Subtype.ext
      dsimp only [f] at hxy
      cases hxσ : σ x <;> cases hyσ : σ y <;> simp [hxσ, hyσ] at hxy
      · ext j; exact Bool.not_inj (congrFun hxy j)
      · exfalso
        have h0 := congrFun hxy 0
        simp [x.2, y.2] at h0
      · exfalso
        have h0 := congrFun hxy 0
        simp [x.2, y.2] at h0
      · exact hxy
    let T : Finset (SignVec 8) := S.image f
    have hTcard : T.card = S.card := Finset.card_image_of_injOn hinj
    have hsum_eq : ∀ j : Fin 8, classSum S σ j = (subsetSumInt T j : ℝ) := by
      intro j
      unfold classSum subsetSumInt
      rw [Finset.sum_image hinj]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [signVal_eq_cast]
      dsimp only [f]
      cases hσ : σ x <;> cases hx : x.1 j <;> simp [signInt, signVal, hx]
    have hnorm : vecNorm (classSum S σ) = √(listNormSq (absList (subsetSumInt T)) : ℝ) := by
      simp only [vecNorm, rowNormSq, hsum_eq, absList_normSq]
    rw [hnorm]
    refine (Real.sqrt_le_iff).mpr ⟨L8_nonneg (Nat.cast_nonneg _), ?_⟩
    have hc : listNormSq (absList (subsetSumInt T)) ≤ floorL8Sq.getD S.card 0 := by
      rw [← hTcard]; exact dim8_normSq_le_floorL8Sq T (by omega)
    exact (show (listNormSq (absList (subsetSumInt T)) : ℝ) ≤ (floorL8Sq.getD S.card 0 : ℝ) by exact_mod_cast hc).trans
      (floorL8Sq_le_L8_sq S.card h47)
  · calc vecNorm (classSum S σ)
        ≤ √(((2 ^ (8 - 1) : ℕ) : ℝ) * (S.card : ℝ)) := class_vecNorm_le S σ
      _ = √(128 * (S.card : ℝ)) := by norm_num
      _ ≤ L8 (S.card : ℝ) := sqrt128_le_L8 (by exact_mod_cast (by omega : 48 ≤ S.card))

/-- **Théorème exact en dimension 8 (inconditionnel)** : `M_8 = 2`. -/
theorem M8_exact :
    IsGreatest { v : ℝ | ∃ A : UnitRowMat 8, expectedNormInf A.1 = v } 2 :=
  M8_exact_cond dim8_class_vecNorm_le_L8

end Dim8Exact

end Open100.Open065
