import OMAStatements.S_mo_389573
open MeasureTheory InnerProductSpace
-- Term-mode proof: Riesz map via toDual, fun_prop for measurability, one simp for the integral identity.
theorem OMA.solution : type_of% @OMA.S_mo_389573.main := fun H _ _ _ Z _ _ _ μ v =>
  ⟨⟨fun h f => h (toDual ℂ H f), fun h ℓ => by simpa using h ((toDual ℂ H).symm ℓ)⟩,
   fun hv ℓ => (ℓ.cont.comp hv).measurable, fun h f => by fun_prop, fun f hi => by
   simp [← integral_inner hi, inner_smul_right, ← Complex.conj_mul']⟩
