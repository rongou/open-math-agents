import OMAStatements.S_mo_263337

open scoped ComplexOrder InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_263337.main := by
  intro X _ _ _ H K _ _ _ _ _ _ _ _ _ _ T _ _ _ _ _
  let e := T.quotKerEquivRange
  let n : NormedAddCommGroup (H ⧸ LinearMap.ker T) :=
    NormedAddCommGroup.induced _ _ e.toAddEquiv.toAddMonoidHom e.injective
  let : Module ℂ (H ⧸ LinearMap.ker T) :=
    Module.compHom _ (algebraMap ℂ C(X, ℂ))
  let innerStructure : CStarModule C(X, ℂ) (H ⧸ LinearMap.ker T) :=
    { inner := fun x y => ⟪e x, e y⟫_C(X, ℂ)
      inner_add_right := by
        intro x y z
        rw [map_add, CStarModule.inner_add_right]
      inner_self_nonneg := CStarModule.inner_self_nonneg
      inner_self := by
        intro x
        rw [CStarModule.inner_self, ← map_zero e, e.injective.eq_iff]
      inner_op_smul_right := by
        intro a x y
        rw [map_smul, CStarModule.inner_op_smul_right]
      inner_smul_right_complex := by
        intro z x y
        change ⟪e x, e ((algebraMap ℂ C(X, ℂ) z) • y)⟫_C(X, ℂ) = _
        rw [map_smul, algebraMap_smul, CStarModule.inner_smul_right_complex]
      star_inner x y := CStarModule.star_inner (e x) (e y)
      norm_eq_sqrt_norm_inner_self x :=
        CStarModule.norm_eq_sqrt_norm_inner_self (A := C(X, ℂ)) (e x) }
  let iso : @IsometryEquiv _ _ n.toPseudoMetricSpace.toPseudoEMetricSpace _ :=
    ⟨e.toEquiv, fun _ _ => rfl⟩
  exact ⟨e, n, innerStructure, T.quotKerEquivRange_apply_mk, fun _ _ => rfl,
    iso.isometry, iso.completeSpace⟩
