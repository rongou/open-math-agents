import Mathlib

/-!
# Restriction of finite-dimensional unitary representations from compact groups to finite subgroups

Source: https://mathoverflow.net/questions/7097
Credit: @mjsechrest2

The question asks when a subgroup `H` of a compact group `G` has the property that every
finite-dimensional unitary representation of `H` is obtainable (up to unitary equivalence) by
restricting a finite-dimensional continuous unitary representation of `G`—i.e., when the
restriction functor is essentially surjective—and in the edit specifically asks about finite
subgroups of compact groups.

Conventions:
* `G` is a compact Hausdorff topological group (`CompactSpace G`, `T2Space G`, `IsTopologicalGroup G`).
* `H : Subgroup G` is a finite subgroup (`Finite H`).
* A finite-dimensional continuous unitary representation of a topological group `K` of dimension `n`
  is a group homomorphism `ρ : K →* (EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))`
  such that the action `(k, v) ↦ ρ k v` is jointly continuous.
* `main` states the universal affirmative question for finite subgroups of compact groups: does
  every finite-dimensional unitary representation of `H` arise (up to unitary equivalence) as the
  restriction of a continuous finite-dimensional unitary representation of `G`?
-/

namespace OMA.S_mo_7097

/-- A continuous unitary representation of a topological group `K` on `ℂ^n`. -/
def IsContinuousUnitaryRep {K : Type} [Group K] [TopologicalSpace K] {n : ℕ}
    (ρ : K →* (EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))) : Prop :=
  Continuous (fun p : K × EuclideanSpace ℂ (Fin n) => ρ p.1 p.2)

/-- Two unitary representations of `H` on `ℂ^n` are unitarily equivalent. -/
def UnitaryEquiv {H : Type} [Group H] {n : ℕ}
    (ρ₁ ρ₂ : H →* (EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))) : Prop :=
  ∃ U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
    ∀ (h : H) (v : EuclideanSpace ℂ (Fin n)), U (ρ₁ h v) = ρ₂ h (U v)

/-- Does every finite subgroup `H` of a compact Hausdorff group `G` have every finite-dimensional
unitary representation unitarily equivalent to the restriction of a continuous finite-dimensional
unitary representation of `G`? -/
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
      (H : Subgroup G) [Finite H] (n : ℕ)
      (ρ : H →* (EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))),
      ∃ (π : G →* (EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))),
        IsContinuousUnitaryRep π ∧ UnitaryEquiv (π.comp H.subtype) ρ := by
  sorry

end OMA.S_mo_7097
