import Mathlib

/-!
# Spatial domination of a finite-dimensional tensor product representation

Source: https://mathoverflow.net/questions/265814

Let π be a *-representation of the algebraic tensor product on a finite
dimensional Hilbert space H. Both factor representations can act on H.
On vectors π(c⊗d)z define α(a) by left multiplication of c by a, and
β(b) by left multiplication of d by b. Extend linearly on their span
and set both operators to zero on the orthogonal complement. The adjoint
pairing shows that this rule respects all relations between generators.

The factors commute, give back π on elementary tensors, and their spatial
tensor product dominates the norm of π exactly, for every tensor at once.
This also applies to nonunital algebras and degenerate representations.

In finite dimension the linear map sending S⊗T to ST on operators
extends continuously from decomposable operators to all of End(H⊗H).
This first gives an estimate with a fixed constant. Applying it repeatedly
to x* x and using the C*-identity removes the constant.
-/

noncomputable section
open TensorProduct
open scoped TensorProduct InnerProductSpace
namespace OMA.S_mo_265814

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

section
variable {A B H : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The tensor of the two representations on the Hilbert tensor square of H. -/
def spatial (a : A →⋆ₙₐ[ℂ] Op H) (b : B →⋆ₙₐ[ℂ] Op H) :
    A ⊗[ℂ] B →ₗ[ℂ] Op (H ⊗[ℂ] H) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun i j => mapL (a i) (b j))
    (fun i k j => by rw [map_add,mapL_add_left])
    (fun r i j => by rw [map_smul,mapL_smul_left])
    (fun i j k => by rw [map_add,mapL_add_right])
    (fun r i j => by rw [map_smul,mapL_smul_right]))

end

theorem main : ∀ (A B H : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (π : A ⊗[ℂ] B →ₗ[ℂ] Op H),
    (∀ a b c d, π ((a*c) ⊗ₜ[ℂ] (b*d)) = π (a ⊗ₜ[ℂ] b) * π (c ⊗ₜ[ℂ] d)) →
    (∀ a b, π (star a ⊗ₜ[ℂ] star b) = star (π (a ⊗ₜ[ℂ] b))) →
    ∃ (α : A →⋆ₙₐ[ℂ] Op H) (β : B →⋆ₙₐ[ℂ] Op H),
      (∀ a c d (z : H), α a (π (c ⊗ₜ[ℂ] d) z) = π ((a*c) ⊗ₜ[ℂ] d) z) ∧
      (∀ b c d (z : H), β b (π (c ⊗ₜ[ℂ] d) z) = π (c ⊗ₜ[ℂ] (b*d)) z) ∧
      (∀ (z : H), (∀ a b y, inner ℂ z (π (a ⊗ₜ[ℂ] b) y) = 0) →
        (∀ a, α a z=0) ∧ (∀ b, β b z=0)) ∧
      (∀ a b, Commute (α a) (β b) ∧ α a * β b = π (a ⊗ₜ[ℂ] b)) ∧
      (∀ x : A ⊗[ℂ] B, ‖π x‖ ≤ ‖spatial α β x‖) := by
  sorry

end OMA.S_mo_265814
