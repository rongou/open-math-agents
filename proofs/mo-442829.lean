import OMAStatements.S_mo_442829

open OMA.S_mo_442829

namespace OMA.P_mo_442829

open CategoryTheory AlgebraicTopology

theorem cc_le_betti0 (Y : Type) [TopologicalSpace Y] :
    Cardinal.mk (_root_.ConnectedComponents Y) ≤ betti (TopCat.of Y) 0 := by
  have h1 : Cardinal.mk (_root_.ConnectedComponents Y) ≤
      Cardinal.mk (ZerothHomotopy Y) :=
    Cardinal.mk_le_of_surjective ZerothHomotopy.toConnectedComponents_surjective
  refine h1.trans (le_of_eq ?_)
  classical
  let e := (TopCat.singularHomology₀Iso (TopCat.of Y)
      (ModuleCat.of (ZMod 2) (ZMod 2))) ≪≫
    ModuleCat.coprodIsoDirectSum (fun (_ : ZerothHomotopy (TopCat.of Y)) ↦
      ModuleCat.of (ZMod 2) (ZMod 2))
  unfold betti
  rw [e.toLinearEquiv.rank_eq]
  simp

end OMA.P_mo_442829

theorem OMA.solution : type_of% @OMA.S_mo_442829.main := by
  intro m p k f _ hsum
  exact (OMA.P_mo_442829.cc_le_betti0 _).trans
    ((Cardinal.le_sum (betti (TopCat.of (zeroSet m p f))) 0).trans hsum)
