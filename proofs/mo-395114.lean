import OMAStatements.S_mo_395114
import Mathlib.Topology.Baire.BaireMeasurable

open Topology Filter

lemma oma395114_iff {X : Type} [TopologicalSpace X] (A U : Set X) :
    (symmDiff A U)ᶜ ∈ residual X ↔ A =ᵇ U := by
  rw [Filter.eventuallyEq_set]
  show _ ↔ {x | (x ∈ A ↔ x ∈ U)} ∈ residual X
  have : (symmDiff A U)ᶜ = {x | (x ∈ A ↔ x ∈ U)} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_symmDiff, Set.mem_ofPred_eq]
    tauto
  rw [this]

theorem OMA.solution : type_of% @OMA.S_mo_395114.main := by
  intro X _
  refine ⟨fun U hU => ⟨U, hU, ?_⟩, ?_, ?_⟩
  · exact (oma395114_iff U U).2 EventuallyEq.rfl
  · rintro A ⟨U, hU, h⟩
    rw [oma395114_iff] at h
    refine ⟨(closure U)ᶜ, isClosed_closure.isOpen_compl, ?_⟩
    rw [oma395114_iff]
    exact .compl <| h.trans <| .symm <| closure_residualEq hU.isLocallyClosed
  · intro A hA
    choose u uo su using hA
    refine ⟨⋃ i, u i, isOpen_iUnion uo, ?_⟩
    rw [oma395114_iff]
    exact .countable_iUnion (fun i => (oma395114_iff _ _).1 (su i))
