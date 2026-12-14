import OMAStatements.S_mo_511509
/-- Cauchy-Schwarz over the support gives the support bound; the support has at most M*M entries, and for coordinate projections the support of P - Q lies on the diagonal over S ∪ T, of size at most 2K. -/
theorem OMA.solution : type_of% @OMA.S_mo_511509.main := by
  intro M
  have part1 : ∀ A : Matrix (Fin M) (Fin M) ℝ,
      (OMA.S_mo_511509.l11 A) ^ 2 ≤
        (OMA.S_mo_511509.suppSize A : ℝ) * OMA.S_mo_511509.frobSq A := by
    intro A
    set S := Finset.univ.filter (fun p : Fin M × Fin M => A p.1 p.2 ≠ 0) with hS
    have h1 : OMA.S_mo_511509.l11 A = ∑ p ∈ S, |A p.1 p.2| := by
      unfold OMA.S_mo_511509.l11
      refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
      intro p _ hp
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
      simp [hp]
    have h2 : ∑ p ∈ S, |A p.1 p.2| ^ 2 ≤ OMA.S_mo_511509.frobSq A := by
      unfold OMA.S_mo_511509.frobSq
      simp only [sq_abs]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ => sq_nonneg _)
    have h3 : (OMA.S_mo_511509.suppSize A : ℝ) = (S.card : ℝ) := rfl
    rw [h1, h3]
    calc (∑ p ∈ S, |A p.1 p.2|) ^ 2 ≤ (S.card : ℝ) * ∑ p ∈ S, |A p.1 p.2| ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have frob_nn : ∀ A : Matrix (Fin M) (Fin M) ℝ, 0 ≤ OMA.S_mo_511509.frobSq A := fun A =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨part1, ?_, ?_⟩
  · intro A
    refine (part1 A).trans (mul_le_mul_of_nonneg_right ?_ (frob_nn A))
    have : OMA.S_mo_511509.suppSize A ≤ M * M := by
      unfold OMA.S_mo_511509.suppSize
      calc _ ≤ (Finset.univ : Finset (Fin M × Fin M)).card := Finset.card_le_univ _
        _ = M * M := by simp
    exact_mod_cast this
  · rintro K P Q ⟨S, hSc, hP⟩ ⟨T, hTc, hQ⟩
    refine (part1 _).trans (mul_le_mul_of_nonneg_right ?_ (frob_nn _))
    have : OMA.S_mo_511509.suppSize (P - Q) ≤ 2 * K := by
      unfold OMA.S_mo_511509.suppSize
      calc _ ≤ ((S ∪ T).image (fun i => (i, i))).card := by
            apply Finset.card_le_card
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.sub_apply,
              hP, hQ] at hp
            simp only [Finset.mem_image, Finset.mem_union]
            by_cases h : p.1 = p.2
            · refine ⟨p.1, ?_, Prod.ext rfl h⟩
              by_contra hc
              push Not at hc
              simp [hc.1, hc.2] at hp
            · simp [h] at hp
        _ ≤ (S ∪ T).card := Finset.card_image_le
        _ ≤ S.card + T.card := Finset.card_union_le _ _
        _ = 2 * K := by omega
    exact_mod_cast this
