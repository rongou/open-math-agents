import OMAStatements.S_mo_395363

namespace OMA.P_mo_395363

open OMA.S_mo_395363 IntermediateField

private theorem same_norm (K : Type*) [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {C : Type*} [NormedField C] [NormedAlgebra K C]
    [Algebra.IsAlgebraic K C] (E : IntermediateField K C) (f : E →ₐ[K] C) (z : E) :
    ‖f z‖ = ‖(z : C)‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm K, NormedAlgebra.norm_eq_spectralNorm K]
  change spectralValue (minpoly K (f z)) = spectralValue (minpoly K (E.val z))
  rw [minpoly.algHom_eq f f.injective, minpoly.algHom_eq E.val E.val.injective]

private theorem matrix_formula (K : Type*) [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [CharZero K] {C : Type*} [NormedField C] [NormedAlgebra K C]
    [IsAlgClosure K C] (x y : C) :
    ‖y-x‖ = ‖(matrixData K x y).2‖ ^ (1 / ((matrixData K x y).1 : ℝ)) := by
  classical
  letI : IsAlgClosed C := IsAlgClosure.isAlgClosed K
  let E := IntermediateField.adjoin K ({x, y} : Set C)
  letI : FiniteDimensional K E := finiteDimensional_adjoin_pair
    (Algebra.IsIntegral.isIntegral x) (Algebra.IsIntegral.isIntegral y)
  let d : E := ⟨y-x, E.sub_mem (subset_adjoin K _ (by simp)) (subset_adjoin K _ (by simp))⟩
  change ‖y-x‖ = ‖(Algebra.leftMulMatrix (Module.finBasis K E) d).det‖ ^ (1 / (Module.finrank K E : ℝ))
  rw [← Algebra.norm_eq_matrix_det, one_div, Real.eq_rpow_inv (norm_nonneg _) (norm_nonneg _)]
  · rw [Real.rpow_natCast, ← norm_algebraMap' C (Algebra.norm K d), Algebra.norm_eq_prod_embeddings K C,
      norm_prod]
    have hn : Fintype.card (E →ₐ[K] C) = Module.finrank K E := by
      rw [Fintype.card_eq_nat_card, ← Field.finSepDegree_eq_of_isAlgClosed K E C,
        Field.finSepDegree_eq_finrank_of_isSeparable]
    simp_rw [same_norm K E _ d]
    simp [d, hn]
  · exact_mod_cast (Module.finrank_pos (R := K) (M := E)).ne'

private theorem near (K : Type*) [NormedField K] [IsUltrametricDist K] (a b : K)
    (h : ‖a-b‖ < max ‖a‖ ‖b‖) : ‖a‖ = ‖b‖ := by
  simpa using (IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := a) (y := -b)
    (by simpa [sub_eq_add_neg] using h))

end OMA.P_mo_395363

open OMA.S_mo_395363 OMA.P_mo_395363 in
theorem OMA.solution : type_of% @OMA.S_mo_395363.main := by
  intro k _ _ _ _ _ p hp hres K _ _ _ _ _ dense hgauss C _ _ _ α hpure σ hσ
  dsimp only
  let z := (matrixData K α (σ α)).2
  have hformula := matrix_formula K α (σ α)
  have hz : z ≠ 0 := by
    intro h
    have hd : (matrixData K α (σ α)).1 ≠ 0 := by
      classical
      let E := IntermediateField.adjoin K ({α, σ α} : Set C)
      letI : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin_pair
        (Algebra.IsIntegral.isIntegral α) (Algebra.IsIntegral.isIntegral (σ α))
      exact (Module.finrank_pos (R := K) (M := E)).ne'
    change (matrixData K α (σ α)).2 = 0 at h
    rw [h, norm_zero, Real.zero_rpow (by positivity : (1 / ((matrixData K α (σ α)).1 : ℝ)) ≠ 0),
      norm_eq_zero, sub_eq_zero] at hformula
    exact hσ hformula
  refine ⟨hformula, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := dense.exists_dist_lt z (norm_pos_iff.mpr hz)
    let a := algebraMap (RatFunc k) K r
    have hlt : ‖a-z‖ < ‖z‖ := by simpa [a, dist_eq_norm, norm_sub_rev] using hr
    have heq := near K a z (hlt.trans_le (le_max_right _ _))
    refine ⟨r, ?_⟩
    rw [← hgauss]
    exact hlt.trans_eq heq.symm
  · intro r hr
    rw [← hgauss] at hr ⊢
    have heq := near K (algebraMap (RatFunc k) K r) z (hr.trans_le (le_max_left _ _))
    exact hformula.trans (by rw [← heq])

