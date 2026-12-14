import OMAStatements.S_arxiv_2311_00200
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_00200.main := by
  intro C _ X A B
  apply IsPushout.of_forall_isPushout_app
  intro U
  exact Types.isPushout_of_bicartSq
    (show Lattice.BicartSq (A.obj U ⊓ B.obj U) (A.obj U) (B.obj U)
      (A.obj U ⊔ B.obj U) from ⟨rfl, rfl⟩)
