-- Upstream: statements/mo-473987.lean (declaration OMA.S_mo_473987.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_473987
import Mathlib

open OMA.S_mo_473987

theorem OMA.solution : type_of% @OMA.S_mo_473987.main := by
  constructor
  · intro X _ f hf hint
    have hcl : IsClosed (f ⁻¹' ({OnePoint.infty} : Set (OnePoint ℂ))) :=
      isClosed_singleton.preimage hf
    have hr : Set.range ((↑) : ℂ → OnePoint ℂ) = ({OnePoint.infty} : Set (OnePoint ℂ))ᶜ := by
      ext z
      induction z using OnePoint.rec <;> simp
    rw [hr, Set.preimage_compl]
    refine ⟨hcl.isOpen_compl, ?_⟩
    exact interior_eq_empty_iff_dense_compl.mp (by rwa [hcl.closure_eq] at hint)
  · intro X _
    constructor
    · intro h U V hU hV hd
      have h1 : Disjoint (closure U) V := hd.closure_left hV
      exact h1.closure_right (h.open_closure U hU)
    · intro h
      refine ⟨fun U hU => ?_⟩
      have hW : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
      have hd : Disjoint U (closure U)ᶜ :=
        Set.disjoint_left.mpr fun x hx hx' => hx' (subset_closure hx)
      have h2 := h _ _ hU hW hd
      have : closure U = (closure (closure U)ᶜ)ᶜ := by
        apply Set.Subset.antisymm
        · intro x hx hx'
          exact Set.disjoint_left.mp h2 hx hx'
        · intro x hx
          by_contra hx'
          exact hx (subset_closure hx')
      rw [this]
      exact isClosed_closure.isOpen_compl

