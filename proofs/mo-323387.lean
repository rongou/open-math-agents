import OMAStatements.S_mo_323387
import Mathlib

namespace OMA.S_mo_323387

def U : TopologicalSpace.Opens (OnePoint ℕ) :=
  ⟨Set.range OnePoint.some, OnePoint.isOpenEmbedding_coe.isOpen_range⟩

noncomputable def hU : ℕ ≃ₜ U :=
  OnePoint.isOpenEmbedding_coe.toIsEmbedding.toHomeomorph

noncomputable def tab (s : Set ℕ) : LocallyConstant U ℕ := by
  classical
  letI : DiscreteTopology U := hU.symm.isEmbedding.discreteTopology
  exact ⟨fun u => if hU.symm u ∈ s then 1 else 0, IsLocallyConstant.of_discrete _⟩

theorem tab_inj : Function.Injective tab := by
  classical
  intro s t h
  ext n
  have e := congrArg (fun f : LocallyConstant U ℕ => f (hU n)) h
  by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;>
    simp [tab, hs, ht] at e ⊢

end OMA.S_mo_323387

open OMA.S_mo_323387 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323387.main) := by
  intro h
  obtain ⟨p, _, ⟨e⟩⟩ := h ℕ U
    ⟨fun _ => True, ⟨fun _ => isTrue trivial, Computable.const true⟩,
      ⟨(Equiv.subtypeUnivEquiv (fun _ => trivial)).symm⟩⟩
  exact Function.cantor_injective _ ((Subtype.val_injective.comp e.injective).comp tab_inj)

