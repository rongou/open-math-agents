import OMAStatements.S_mo_444133
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_444133.main := by
  intro A _ n M
  constructor
  · intro h
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨a, ha, he⟩ := h x hx
    change x = 0
    funext i
    have hi : a * x i = 0 := congrFun he i
    exact (mem_nonZeroDivisors_iff.mp ha).1 _ hi
  · intro hr h
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    funext i
    have hh : x i ∈ sInf (minimalPrimes A) := by
      apply Ideal.mem_sInf.mpr
      intro p hp
      obtain ⟨a, ha, he⟩ := h p hp x hx
      have hi : a * x i = 0 := congrFun he i
      exact (hp.1.1.mem_or_mem (hi ▸ p.zero_mem)).resolve_left ha
    change x i ∈ sInf (⊥ : Ideal A).minimalPrimes at hh
    rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced] at hh
    exact Ideal.mem_bot.mp hh
