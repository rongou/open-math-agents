import OMAStatements.S_mo_150703
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150703.main := by
  intro G _ _ _ _
  let _ := IsTopologicalAddGroup.rightUniformSpace G
  let _ : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  refine ⟨inferInstance, ?_⟩
  set C := UniformSpace.Completion G
  have hemb := UniformSpace.Completion.isUniformEmbedding_coe C
  have hsurj : Function.Surjective ((↑) : C → UniformSpace.Completion C) := by
    have hd := (UniformSpace.Completion.denseRange_coe (α := C)).closure_range
    rwa [hemb.isUniformInducing.isComplete_range.isClosed.closure_eq, Set.range_eq_univ] at hd
  let e : C ≃+ UniformSpace.Completion C :=
    { Equiv.ofBijective _ ⟨hemb.injective, hsurj⟩ with
      map_add' := fun x y => UniformSpace.Completion.coe_add x y }
  refine ⟨e, UniformSpace.Completion.continuous_coe C, ?_⟩
  rw [hemb.isUniformInducing.isInducing.continuous_iff]
  exact continuous_id.congr fun x => (e.apply_symm_apply x).symm
