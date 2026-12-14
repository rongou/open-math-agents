import OMAStatements.S_mo_265382
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_265382.main := by
  intro K _ _ _ hng α β _ hconj hgen ⟨b, c, hp⟩
  have ha := minpoly.aeval ℚ α
  have hb := hconj.aeval_eq_zero
  rw [hp] at ha hb; simp at ha hb
  have hs : β = α ∨ β = -α := by
    by_contra! h
    have hd : α ^ 2 - β ^ 2 ≠ 0 := by
      rw [sq_sub_sq]; exact mul_ne_zero (fun e => h.2 (by linear_combination e)) (sub_ne_zero.2 h.1.symm)
    have hsum := (mul_eq_zero.1 (show (α ^ 2 - β ^ 2) * (α ^ 2 + β ^ 2 + b) = 0 by linear_combination ha - hb)).resolve_left hd
    have hb' : (b : K) = -(α ^ 2 + β ^ 2) := by linear_combination hsum
    have hc' : (c : K) = α ^ 2 * β ^ 2 := by rw [hb'] at ha; linear_combination ha
    have hf : (minpoly ℚ α).map (algebraMap ℚ K) =
        (X - C α) * (X - C (-α)) *
        (X - C β) * (X - C (-β)) := by
      rw [hp]; simp [map_X, map_C]
      change X ^ 4 + C (b : K) * X ^ 2 + C (c : K) = _
      rw [hb', hc']; simp; ring
    have : (minpoly ℚ α).IsSplittingField ℚ K := isSplittingField_iff_intermediateField.2
      ⟨hf ▸ (((Splits.X_sub_C _).mul (.X_sub_C _)).mul (.X_sub_C _)).mul (.X_sub_C _), by
        apply top_unique; rw [← hgen]; apply IntermediateField.adjoin.mono
        exact Set.singleton_subset_iff.2
          ((mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α))).2 (minpoly.aeval ℚ α))⟩
    exact hng (isGalois_iff.2 ⟨inferInstance, Normal.of_isSplittingField (minpoly ℚ α)⟩)
  refine ⟨hs, ?_⟩
  rcases hs with rfl | rfl
  · simp
  · exact le_antisymm (Algebra.adjoin_le <| by
      rintro _ (rfl | rfl)
      · exact Algebra.subset_adjoin rfl
      · exact neg_mem (Algebra.subset_adjoin rfl)) (Algebra.adjoin_mono (by simp))

