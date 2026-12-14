import OMAStatements.S_mo_430848
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_430848.main := by
  intro A B
  have hc := CommRingCat.coproductCoconeIsColimit A B
  let l : IsLimit (BinaryFan.mk (Spec.map (CommRingCat.coproductCocone A B).inl)
      (Spec.map (CommRingCat.coproductCocone A B).inr)) :=
    mapIsLimitOfPreservesOfIsLimit Scheme.Spec _ _ (BinaryCofan.IsColimit.op hc)
  let e := l.conePointUniqueUpToIso (prodIsProd (Spec A) (Spec B))
  refine ⟨e, e ≪≫ prod.braiding (Spec A) (Spec B), ?_, ?_, rfl⟩
  · exact l.conePointUniqueUpToIso_hom_comp (prodIsProd (Spec A) (Spec B)) ⟨WalkingPair.left⟩
  · exact l.conePointUniqueUpToIso_hom_comp (prodIsProd (Spec A) (Spec B)) ⟨WalkingPair.right⟩
