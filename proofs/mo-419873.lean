import OMAStatements.S_mo_419873

open CategoryTheory CategoryTheory.PreGaloisCategory

theorem OMA.solution : type_of% @OMA.S_mo_419873.main := by
  constructor
  · intro C D _ _ _ _ F G _ _ e h
    let restrict : Aut G ≃* Aut (e.functor ⋙ G) :=
      (e.congrLeft (E := FintypeCat)).fullyFaithfulInverse.autMulEquivOfFullyFaithful G
    let equiv : Aut G ≃* Aut F := restrict.trans (Aut.autMulEquivOfIso h)
    have continuousEquiv : Continuous equiv := by
      rw [(autEmbedding_isClosedEmbedding F).isInducing.continuous_iff, continuous_pi_iff]
      intro X
      change Continuous (fun σ : Aut G ↦
        Aut.autMulEquivOfIso (h.app X) (autEmbedding G σ (e.functor.obj X)))
      exact continuous_of_discreteTopology.comp
        ((continuous_apply (e.functor.obj X)).comp continuous_induced_dom)
    exact ⟨{ toMulEquiv := equiv
             continuous_toFun := continuousEquiv
             continuous_invFun :=
               Continuous.continuous_symm_of_equiv_compact_to_t2
                 (f := equiv.toEquiv) continuousEquiv }⟩
  · exact ProfiniteGrp.isIso_toLimit _
