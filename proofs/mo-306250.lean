-- Upstream: statements/mo-306250.lean (declaration OMA.S_mo_306250.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_306250
import Mathlib

open OMA.S_mo_306250

theorem OMA.solution : type_of% @OMA.S_mo_306250.main := by
  intro G _ _ K R _
  have hconv : ∀ f h : G → R, IsBiInvariant K f → IsBiInvariant K h →
      IsBiInvariant K (conv f h) := by
    intro f h hf hh k₁ k₂ g
    unfold conv
    refine (Fintype.sum_equiv (Equiv.mulLeft k₁.val) _ _ fun z => ?_).symm
    have e1 : f (k₁.val * z) = f z := by simpa using hf k₁ 1 z
    have e2 : h ((k₁.val * z)⁻¹ * (k₁.val * g * k₂.val)) = h (z⁻¹ * g) := by
      have := hh 1 k₂ (z⁻¹ * g)
      simp only [OneMemClass.coe_one, one_mul] at this
      rw [← this]; congr 1; group
    simp only [Equiv.coe_mulLeft, e1, e2]
  have hinv : ∀ f : G → R, IsBiInvariant K f →
      (∀ g : G, ∃ k₁ k₂ : K, g⁻¹ = k₁.val * g * k₂.val) → ∀ g, f g⁻¹ = f g := by
    intro f hf hK g
    obtain ⟨k₁, k₂, e⟩ := hK g
    rw [e, hf]
  refine ⟨fun f h hf hh => ⟨fun k₁ k₂ g => by simp only [hf k₁ k₂ g, hh k₁ k₂ g],
    fun r k₁ k₂ g => by simp only [hf k₁ k₂ g], hconv f h hf hh⟩, ?_⟩
  intro hK f h hf hh
  funext x
  rw [← hinv _ (hconv f h hf hh) hK x]
  unfold conv
  refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun y => ?_
  simp only [Equiv.coe_mulLeft]
  have a1 : (x * y)⁻¹ * x = y⁻¹ := by group
  rw [a1, hinv f hf hK, ← hinv h hh hK (x * y), mul_inv_rev]
  exact mul_comm _ _
