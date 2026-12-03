import Mathlib
/-! # Transverse intersection of two divisors
https://mathoverflow.net/questions/281887

Stalkwise Cartier-frame formulation. R is a local ring of the smooth divisor D₂
(hence factorial), and f is the image of a local equation of D₁. Off the
intersection f is a unit; on it transversality says its cotangent class is
nonzero. The radical ideal is the ideal of the reduced intersection. In a
restricted Cartier frame the source is R, and a change of frame by u changes
the image of its generator to u*f. Specifying the underlying multiplication
map identifies the canonical sheaf map, not just the abstract stalk modules.
-/
namespace OMA.S_mo_281887
noncomputable def red {R : Type*} [CommRing R] (f : R) : Ideal R := (Ideal.span {f}).radical
theorem main : ∀ (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R] [UniqueFactorizationMonoid R]
    (f : R), (IsUnit f ∨ f ∉ IsLocalRing.maximalIdeal R ^ 2) → ∀ u : Rˣ,
    ∃ e : R ≃ₗ[R] red f, ∀ b : R, (e b : R) = b * (u : R) * f := by sorry
end OMA.S_mo_281887
