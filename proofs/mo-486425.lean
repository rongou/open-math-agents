-- Upstream: statements/mo-486425.lean (declaration OMA.S_mo_486425.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_486425
import Mathlib

open OMA.S_mo_486425

theorem OMA.solution : type_of% @OMA.S_mo_486425.main := by
  refine ⟨?_, ?_⟩
  · intro N K k hKN M lam f hanti hf hlam
    unfold kPointSum topKPointSum
    symm
    apply Finset.sum_subset
    · intro τ hτ
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hτ).2.1⟩
    · intro τ hτ hnot
      have hinj : Function.Injective τ := (Finset.mem_filter.1 hτ).2
      have hex : ∃ r, ¬ (τ r).val < K := by
        by_contra h
        push_neg at h
        exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hinj, h⟩)
      obtain ⟨r, hr⟩ := hex
      apply hf
      refine ⟨r, ?_⟩
      have h1 : (⟨K, hKN⟩ : Fin N) ≤ τ r := not_lt.1 hr
      have h2 := hanti h1
      linarith
  · intro E_full E_trunc L_trunc L hT hL hu
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := hu (ε / 3) (by positivity)
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 hL (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hT (max K₀ K₁)) (ε / 3) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have a := hK₀ (max K₀ K₁) (le_max_left _ _) n
    have b := hN n hn
    have c := hK₁ (max K₀ K₁) (le_max_right _ _)
    rw [abs_le] at a
    rw [Real.dist_eq, abs_lt] at b c
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
