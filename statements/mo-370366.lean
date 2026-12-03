import Mathlib

/-!
# Identity representations of a two-vertex complete quiver
For the complete quiver with two vertices and one arrow in each direction,
a representation on two copies of a vector space is isomorphic to the
identity representation exactly when the two arrow maps are mutual inverses.
This is the two-vertex case of the requested classification.
Source: https://mathoverflow.net/questions/370366
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_370366

theorem main : ∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (f g : V →ₗ[K] V),
    ((∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x)) ↔
    (∃ e₀ e₁ : V ≃ₗ[K] V, (∀ x, e₁ (f x) = e₀ x) ∧
      (∀ x, e₀ (g x) = e₁ x)) := by sorry
end OMA.S_mo_370366