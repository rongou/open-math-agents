import OMAStatements.S_mo_351559

open OMA.S_mo_351559

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_351559.main := by
  intro C _ _ _
  let F := (skeletonEquivalence C).functor
  let h : BraidedCategory (Skeleton C) := BraidedCategory.ofFullyFaithful F
  let hb : F.Braided := {
    braided := fun X Y => by
      simp +instances [F, h, BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful] }
  refine ⟨SymmetricCategory.ofFaithful F, ⟨hb⟩, skeleton_skeletal C, ?_, rfl⟩
  intro X Y
  exact Skeleton.toSkeleton_tensorObj X Y
