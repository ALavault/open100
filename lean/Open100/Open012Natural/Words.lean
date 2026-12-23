import Open100.Open012Natural.Interfaces
namespace Open100.Natural012
open Open100.Open012 Polynomial Finset
lemma rises_word {a b c : ℕ} (T : SYT (skew2Row a b c)) :
    listDes ((sytToWord T).map Bool.not) = rises T := by
  rw [listDes_getElem_eq]
  unfold rises
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, sytToWord, List.length_map, List.getElem_map, List.length_ofFn,
    List.getElem_ofFn]
  refine and_congr_right fun hi => ?_
  by_cases hlt : i + 1 < (skew2Row a b c).size
  · simp only [hlt, dite_true]
    have h1 := (mem_cells_skew2Row a b c (T.pos ⟨i, by omega⟩)).mp (T.mem ⟨i, by omega⟩)
    have h2 := (mem_cells_skew2Row a b c (T.pos ⟨i + 1, hlt⟩)).mp (T.mem ⟨i + 1, hlt⟩)
    rcases h1 with ⟨hr1, _⟩ | ⟨hr1, _⟩ <;> rcases h2 with ⟨hr2, _⟩ | ⟨hr2, _⟩ <;>
      simp [hr1, hr2]
  · simp [hlt]

theorem coeffF (a b c k : ℕ) : (N (skew2Row a b c)).coeff k = F (b+c) (a+b) a k := by
  unfold N
  change (Polynomial.lcoeff ℤ k) (∑ T : SYT (skew2Row a b c), Polynomial.X ^ (rises T)) = _
  rw [map_sum]
  change ∑ T : SYT (skew2Row a b c), (Polynomial.X ^ (rises T) : Polynomial ℤ).coeff k = _
  have hsum : ∑ T : SYT (skew2Row a b c), (Polynomial.X ^ (rises T) : Polynomial ℤ).coeff k =
      (((Finset.univ : Finset (SYT (skew2Row a b c))).filter fun T => (rises T) = k).card : ℤ) := by
    simp [Polynomial.coeff_X_pow, eq_comm, Finset.sum_boole]
  rw [hsum]
  have hbij : ((Finset.univ : Finset (SYT (skew2Row a b c))).filter fun T => (rises T) = k).card =
      ((words (b + c) (a + b)).filter fun w => isValidAux a w = true ∧ listDes (w.map Bool.not) = k).card := by
    refine Finset.card_bij (fun T _ => sytToWord T) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      exact ⟨(sytToWord_mem T).1, (sytToWord_mem T).2, by rw [rises_word, hT]⟩
    · intro T₁ _ T₂ _ h
      have heq : syt2RowEquiv a b c T₁ = syt2RowEquiv a b c T₂ := Subtype.ext h
      exact (syt2RowEquiv a b c).injective heq
    · intro w hw
      simp only [Finset.mem_filter] at hw
      let T := wordToSYT w hw.1 hw.2.1
      have hsw : sytToWord T = w :=
        congrArg Subtype.val ((syt2RowEquiv a b c).apply_symm_apply ⟨w, Finset.mem_filter.mpr ⟨hw.1, hw.2.1⟩⟩)
      exact ⟨T, by simp [← rises_word, hsw, hw.2.2], hsw⟩
  rw [hbij]
  rfl

lemma trivialBal (p q a k : ℕ) (h : q ≤ a) : F p q a k = (p.choose k : ℤ) * q.choose k := by
  have eq : ((words p q).filter fun w ↦ isValidAux a w = true ∧
      listDes (w.map Bool.not) = k).card =
      ((words q p).filter fun w ↦ listDes w = k).card := by
    have swap (w : List Bool) (x y : ℕ) (hw : w ∈ words x y) :
        w.map Bool.not ∈ words y x := by
      rw [mem_words_iff] at *
      simp [count_false_map_not, count_true_map_not, hw]
    refine card_bij (fun w _ ↦ w.map Bool.not) ?_ ?_ ?_
    · intro w hw
      rw [mem_filter] at *
      exact ⟨swap _ _ _ hw.1, hw.2.2⟩
    · intro u _ v _ e
      simpa [List.map_map, Function.comp_def] using congrArg (List.map Bool.not) e
    · intro w hw
      rw [mem_filter] at hw
      have hm := swap _ _ _ hw.1
      refine ⟨_, mem_filter.mpr ⟨hm, ?_, ?_⟩, ?_⟩
      · rw [isValidAux_iff]
        intro i
        rw [mem_words_iff] at hm
        have hle := (List.take_sublist i (w.map Bool.not)).count_le true
        omega
      · simpa [List.map_map, Function.comp_def] using hw.2
      · simp [List.map_map, Function.comp_def]
  unfold F
  rw [eq, card_words_des, Nat.cast_mul, mul_comm]

lemma Fzero (p q a : ℕ) (h : q ≤ p+a) : F p q a 0 = 1 := by
  apply le_antisymm
  · have eq : F p q q 0 = 1 := by simp [trivialBal p q q 0 le_rfl]
    rw [← eq]
    unfold F
    apply Int.ofNat_le.mpr
    apply card_le_card
    intro w hw
    rw [mem_filter] at hw ⊢
    refine ⟨hw.1, (isValidAux_iff _ _).mpr ?_, hw.2.2⟩
    intro i
    have hc := ((mem_words_iff w p q).mp hw.1).2
    have := (List.take_sublist i w).count_le true
    omega
  · unfold F
    suffices 0 < ((words p q).filter fun w ↦ isValidAux a w = true ∧
        listDes (w.map Bool.not) = 0).card by omega
    apply card_pos.mpr
    refine ⟨List.replicate p false ++ List.replicate q true, mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
    · simp [mem_words_iff, List.count_replicate]
    · induction p generalizing a with
      | zero =>
        simp only [List.replicate_zero, List.nil_append]
        induction q generalizing a with
        | zero => simp [isValidAux]
        | succ q ih =>
          obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
          rw [List.replicate_succ, isValidAux]
          exact ih _ (by omega)
      | succ p ih =>
        rw [List.replicate_succ, List.cons_append, isValidAux]
        exact ih _ (by omega)
    · simp only [List.map_append, List.map_replicate, Bool.not_false, Bool.not_true]
      clear * - p q
      induction p with
      | zero => simp [listDes_replicate_false]
      | succ p ih => rw [List.replicate_succ, List.cons_append, listDes_cons_true, ih]
end Open100.Natural012
