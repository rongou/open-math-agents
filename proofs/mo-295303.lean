-- Upstream: statements/mo-295303.lean (declaration OMA.S_mo_295303.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_295303
import Mathlib

open OMA.S_mo_295303

theorem OMA.solution : type_of% @OMA.S_mo_295303.main := by
  intro p _
  have hp0 : (p : ℤ_[p]) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : ¬ ∃ K : Ideal ℤ_[p], IsCompl (Ideal.span {(p : ℤ_[p])}) K := by
    rintro ⟨K, hK⟩
    by_cases hKb : K = ⊥
    · subst hKb
      have h1 : Ideal.span {(p : ℤ_[p])} = ⊤ := by
        have := hK.sup_eq_top
        rwa [sup_bot_eq] at this
      rw [Ideal.span_singleton_eq_top] at h1
      exact PadicInt.p_nonunit h1
    · obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKb
      have hmem : (p : ℤ_[p]) * k ∈ Ideal.span {(p : ℤ_[p])} ⊓ K :=
        ⟨Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _), Ideal.mul_mem_left _ _ hkK⟩
      rw [hK.inf_eq_bot, Ideal.mem_bot] at hmem
      exact mul_ne_zero hp0 hk0 hmem
  refine ⟨key, fun h => key ?_⟩
  haveI := h
  exact exists_isCompl (Ideal.span {(p : ℤ_[p])})
