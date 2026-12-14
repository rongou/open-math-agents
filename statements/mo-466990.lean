import Mathlib

/-!
# Continuity of Kernel Mean Embeddings

Source: https://mathoverflow.net/questions/466990
Credit: @marcusbuffett

Use the weak-star topology from C₀(X) for finite signed Radon measures.
A uniformly bounded kernel feature map whose scalar pairings belong
to C₀(X) has a Pettis mean embedding continuous into the weak Hilbert
topology, with a separate total variation to Hilbert norm bound.
The feature map need only satisfy scalar continuity and scalar
vanishing at infinity.
-/

namespace OMA.S_mo_466990

open scoped InnerProductSpace ZeroAtInfty

theorem main :
    ∀ (X H : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (feature : X → H) (B : ℝ), 0 ≤ B → (∀ x, ‖feature x‖ ≤ B) →
      ∀ (test : H → C₀(X, ℝ)), (∀ h x, test h x = ⟪feature x, h⟫_ℝ) →
      ∃ mean : StrongDual ℝ C₀(X, ℝ) →L[ℝ] H,
        (∀ μ h, ⟪mean μ, h⟫_ℝ = μ (test h)) ∧
        (∀ μ, ‖mean μ‖ ≤ ‖μ‖ * B) ∧
        Continuous (fun μ : WeakDual ℝ C₀(X, ℝ) =>
          toWeakSpace ℝ H (mean μ.toStrongDual)) := by
  sorry

end OMA.S_mo_466990
