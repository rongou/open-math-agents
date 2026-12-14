import Mathlib

namespace OMA.S_mo_424220

/-- First homology `H₁(X; R)` of the infinite-genus, one-ended surface (Loch Ness monster surface),
modeled as the free `R`-module on the standard symplectic basis `{aₙ, bₙ}_{n ∈ ℕ}` where
`(n, false)` represents `aₙ` and `(n, true)` represents `bₙ`. -/
abbrev H1 (R : Type*) [CommRing R] := (ℕ × Bool) →₀ R

/-- Pairing of a single basis cycle `(n, b)` with a homology class `y`:
`⟨aₙ, y⟩ = y(bₙ)` and `⟨bₙ, y⟩ = -y(aₙ)`. -/
noncomputable def basisPairing (R : Type*) [CommRing R] (p : ℕ × Bool) : H1 R →ₗ[R] R :=
  if p.2 then -(Finsupp.lapply (p.1, false)) else Finsupp.lapply (p.1, true)

/-- The algebraic intersection pairing `H₁(X; R) →ₗ[R] Hom_R(H₁(X; R), R)` on the
infinite-genus, one-ended surface. -/
noncomputable def intersectionPairing (R : Type*) [CommRing R] : H1 R →ₗ[R] H1 R →ₗ[R] R :=
  Finsupp.linearCombination R (basisPairing R)

/-- For any nontrivial commutative ring `R`, the intersection pairing on the infinite-genus,
one-ended surface is nondegenerate (injective) but not perfect (not surjective onto the dual). -/
theorem main : ∀ (R : Type) [CommRing R] [Nontrivial R],
    Function.Injective (intersectionPairing R) ∧
    ¬ Function.Surjective (intersectionPairing R) := by
  sorry

end OMA.S_mo_424220
