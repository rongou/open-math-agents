import Mathlib
/-! # The Converse Schur Lemma and direct integrals of representations
https://mathoverflow.net/questions/514910

Use a common ambient Hilbert space for the measurable field. A multiplicity change
on a null set is a special case of replacing the entire fiber and action there.
The two direct-integral realizations have unitarily conjugate actions, hence the
same scalar-commutant condition. -/
namespace OMA.S_mo_514910
open MeasureTheory
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
noncomputable def sections (μ : Measure X) (V : X → ClosedSubmodule ℂ H) : Set (Lp H 2 μ) :=
  {f | ∀ᵐ x ∂μ, f x ∈ V x}

theorem main : ∀ (μ : Measure X) (N : Set X), μ N = 0 →
    ∀ (V W : X → ClosedSubmodule ℂ H), (∀ x ∉ N, V x = W x) →
    ∀ (G : Type*) [Group G] (A B : G → X → H → H),
    (∀ g x, x ∉ N → ∀ v ∈ V x, A g x v = B g x v) →
    ∀ (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (i : E →ₗᵢ[ℂ] Lp H 2 μ) (j : F →ₗᵢ[ℂ] Lp H 2 μ),
    Set.range i = sections μ V → Set.range j = sections μ W →
    ∀ (ρ : G →* E ≃ₗᵢ[ℂ] E) (σ : G →* F ≃ₗᵢ[ℂ] F),
    (∀ g e, ∀ᵐ x ∂μ, i (ρ g e) x = A g x (i e x)) →
    (∀ g f, ∀ᵐ x ∂μ, j (σ g f) x = B g x (j f x)) →
    ∃ U : E ≃ₗᵢ[ℂ] F, (∀ e, j (U e) = i e) ∧ ∀ g e, U (ρ g e) = σ g (U e) := by sorry
end OMA.S_mo_514910
