-- Upstream: statements/mo-333717.lean (declaration OMA.S_mo_333717.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_333717
import Mathlib

open OMA.S_mo_333717

theorem OMA.solution : type_of% @OMA.S_mo_333717.main := by
  intro X _ R _ _ _ _ hX
  classical
  have hX' : ¬ PreconnectedSpace X := fun h => hX (preconnectedSpace_iff_univ.mp h)
  rw [preconnectedSpace_iff_clopen] at hX'
  push_neg at hX'
  obtain ⟨s, hs, hne, huniv⟩ := hX'
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 ∉ s := by
    by_contra h
    push_neg at h
    exact huniv (Set.eq_univ_of_forall h)
  have hc : Continuous (fun x => if x ∈ s then (1 : R) else 0) :=
    Continuous.if (fun a ha => by
      rw [Set.setOf_mem_eq, hs.frontier_eq] at ha
      exact absurd ha (Set.notMem_empty a)) continuous_const continuous_const
  refine ⟨⟨_, hc⟩, ?_, ?_, ?_⟩
  · ext x
    by_cases h : x ∈ s <;> simp [h]
  · intro k hk h
    have := congrArg (fun f : C(X, R) => f x0) h
    simp [hx0] at this
  · rintro ⟨r, h⟩
    have a := congrArg (fun f : C(X, R) => f x0) h
    have b := congrArg (fun f : C(X, R) => f x1) h
    simp [hx0, hx1] at a b
    exact one_ne_zero (a.trans b.symm)
