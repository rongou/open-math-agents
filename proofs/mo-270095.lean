import OMAStatements.S_mo_270095

-- Problem: Functors between categories of equivariant sheaves are equivariant sheaves on the product?
-- Upstream: formal-conjectures statements/mo-270095.lean:0 (declaration OMA.S_mo_270095.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo270095

open CategoryTheory Limits S_mo_270095

universe u

variable {A B : Type u} [Groupoid.{u} A] [Groupoid.{u} B]

theorem realizeKernel (K : Aᵒᵖ ⥤ Presheaves B) :
    ∃ L, Realizes K L ∧ ∀ L', Realizes K L' → Nonempty (L' ≅ L) := by
  let F := (Groupoid.invEquivalence A).functor ⋙ K
  refine ⟨uliftYoneda.{u}.leftKanExtension F, ⟨?_, ?_⟩, ?_⟩
  · exact Presheaf.preservesColimitsOfSize_leftKanExtension.{u, u, u, u, u, u+1, u} F
  · exact ⟨(Presheaf.isExtensionAlongULiftYoneda.{u, u, u, u, u+1} F).symm⟩
  · rintro L ⟨hL, ⟨i⟩⟩
    let := hL
    exact ⟨Presheaf.uniqueExtensionAlongULiftYoneda.{u, u, u, u, u+1} L i⟩

theorem recoverKernel (L : Presheaves A ⥤ Presheaves B)
    (hL : PreservesColimitsOfSize.{u, u} L) : ∃ K, Realizes K L := by
  let E := Groupoid.invEquivalence A
  let F := uliftYoneda.{u} ⋙ L
  refine ⟨E.inverse ⋙ F, hL, ⟨?_⟩⟩
  exact (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.unitIso.symm F ≪≫ Functor.leftUnitor F

end OMA.Mo270095

open CategoryTheory Limits OMA.Mo270095

theorem OMA.solution : type_of% @OMA.S_mo_270095.main := by
  intro G H X Y _ _ _ _ _ _
  dsimp only
  refine ⟨?_, recoverKernel, ?_⟩
  · intro K
    exact ⟨realizeKernel K, realizeKernel K.flip⟩
  · intro R hR
    obtain ⟨K, hK⟩ := recoverKernel R hR
    exact ⟨K.flip, hK⟩
