import Mathlib

/-!
# Positive-definite functions on discrete groups

Source: https://mathoverflow.net/questions/459222
Credit: T. P (MathOverflow question); uses the Gelfand–Naimark–Segal
construction for groups.
See https://doi.org/10.1007/s00208-022-02531-4.

A normalized positive-definite function on a discrete group is the
coefficient of a unit cyclic vector in a unitary representation. It
also determines a unique positive normalized functional on the complex
group algebra by its values on the group elements. The functional
extends to a state on the full group C*-algebra, which is the
noncommutative counterpart of the measure in Bochner's theorem.
-/

namespace OMA.S_mo_459222

def PositiveDefinite {G : Type} [Group G] (φ : G → ℂ) : Prop :=
  ∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
    let value := ∑ i, ∑ j, star (c i) * c j * φ ((g i)⁻¹ * g j)
    value.im = 0 ∧ 0 ≤ value.re

def HasCyclicRepresentation {G : Type} [Group G] (φ : G → ℂ) : Prop :=
  ∃ (V : Type) (normed : NormedAddCommGroup V),
    letI := normed
    ∃ (hilbert : InnerProductSpace ℂ V),
      letI := hilbert
      ∃ (_ : CompleteSpace V) (ρ : G → V ≃ₗᵢ[ℂ] V) (v : V),
        ρ 1 = LinearIsometryEquiv.refl ℂ V ∧
        (∀ g h, ρ (g * h) = (ρ h).trans (ρ g)) ∧
        ‖v‖ = 1 ∧ Dense (Submodule.span ℂ (Set.range fun g => ρ g v) : Set V) ∧
        ∀ g, φ g = inner ℂ v (ρ g v)

theorem main :
    ∀ (G : Type) [Group G] (φ : G → ℂ), φ 1 = 1 →
      (PositiveDefinite φ ↔
        ∃! ω : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ,
          ω 1 = 1 ∧
          (∀ b : G →₀ ℂ,
            let a : MonoidAlgebra ℂ G := ∑ g ∈ b.support, MonoidAlgebra.single g (b g)
            let aStar : MonoidAlgebra ℂ G := ∑ g ∈ b.support, MonoidAlgebra.single g⁻¹ (star (b g))
            (ω (aStar * a)).im = 0 ∧ 0 ≤ (ω (aStar * a)).re) ∧
          ∀ g, ω (MonoidAlgebra.single g 1) = φ g) ∧
      (PositiveDefinite φ ↔ HasCyclicRepresentation φ) := by
  sorry

end OMA.S_mo_459222
