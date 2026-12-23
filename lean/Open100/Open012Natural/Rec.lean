import Open100.Open012Natural.Interfaces
namespace Open100.Natural012
open Open100.Open012 Finset
private def good (a k : ℕ) (w : List Bool) : Prop :=
  isValidAux a w = true ∧ listDes (w.map Bool.not) = k

private instance (a k : ℕ) (w : List Bool) : Decidable (good a k w) := by
  unfold good
  infer_instance

private lemma good_false (a k : ℕ) (w : List Bool) :
    good a k (false :: w) ↔ good (a+1) k w := by
  simp [good, isValidAux, listDes_cons_true]

private lemma prefix_step (p q a k : ℕ) :
    F (p+1) (q+1) a k =
      F p (q+1) (a+1) k +
      (((words (p+1) q).filter fun w ↦ good a k (true :: w)).card : ℤ) := by
  change (((words (p+1) (q+1)).filter (good a k)).card : ℤ) = _
  rw [words, filter_union, filter_image, filter_image, card_union_of_disjoint]
  · rw [card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
      card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)]
    push_cast
    congr 2
    exact congrArg Finset.card (filter_congr fun w _ ↦ good_false a k w)
  · rw [disjoint_left]
    simp only [mem_image]
    rintro _ ⟨u, _, rfl⟩ ⟨v, _, h⟩
    cases h

private lemma card_false_head (p q : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    (((words (p+1) q).filter P).filter fun w ↦ w.head? = some false).card =
      ((words p q).filter fun w ↦ P (false :: w)).card := by
  have h : ((words (p+1) q).filter P).filter (fun w ↦ w.head? = some false) =
      ((words p q).filter fun w ↦ P (false :: w)).image (false :: ·) := by
    ext w
    cases w with
    | nil => simp
    | cons b w =>
      cases b <;> simp [mem_words_iff]
  rw [h, card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)]

private lemma true_step (p q a k : ℕ) :
    (((words (p+1) q).filter fun w ↦ good (a+1) (k+1) (true :: w)).card : ℤ) +
      F p q (a+1) (k+1) = F (p+1) q a (k+1) + F p q (a+1) k := by
  let S := (words (p+1) q).filter fun w ↦ good (a+1) (k+1) (true :: w)
  let T := (words (p+1) q).filter (good a (k+1))
  let H := fun w : List Bool ↦ w.head? = some false
  have hc : S.filter (fun w ↦ ¬ H w) = T.filter (fun w ↦ ¬ H w) := by
    ext w
    cases w with
    | nil => simp [S, T, mem_words_iff]
    | cons b w =>
      cases b <;> simp [S, T, H, good, isValidAux, listDes]
  have hs : (S.filter H).card = ((words p q).filter (good (a+1) k)).card := by
    dsimp [S, H]
    rw [card_false_head]
    congr 1
    ext w
    simp [good, isValidAux, listDes, listDes_cons_true]
    omega
  have ht : (T.filter H).card = ((words p q).filter (good (a+1) (k+1))).card := by
    dsimp [T, H]
    rw [card_false_head]
    congr 1
    exact filter_congr fun w _ ↦ good_false a (k+1) w
  have hS := card_filter_add_card_filter_not (s := S) H
  have hT := card_filter_add_card_filter_not (s := T) H
  rw [hc, hs] at hS
  rw [ht] at hT
  change (S.card : ℤ) + (((words p q).filter (good (a+1) (k+1))).card : ℤ) =
    (T.card : ℤ) + (((words p q).filter (good (a+1) k)).card : ℤ)
  omega

theorem recF (p q a k : ℕ) :
    F (p+1) (q+1) (a+1) (k+1) =
    F p (q+1) (a+2) (k+1) + F (p+1) q a (k+1) + F p q (a+1) k -
    F p q (a+1) (k+1) := by
  rw [prefix_step]
  rw [show a + 1 + 1 = a + 2 by rfl]
  have h := true_step p q a k
  omega
theorem zeroBal (p q k : ℕ) : F (p+1) (q+1) 0 k = F p (q+1) 1 k := by
  rw [prefix_step]
  simp [good, isValidAux]
end Open100.Natural012
