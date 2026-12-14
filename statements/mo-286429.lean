import Mathlib
/-!
# Existence of right adjoint for a certain functor from rings to bimodules
Source: https://mathoverflow.net/questions/286429
Credit: @Aryan-Poonacha
The first ask is: Does it have a right adjoint? I omit the questions about
the derived functor. No answer was accepted on 2026-11-29. Todd Trimble's
2017-11-19 comment gives the obstruction at the initial object. Only the Lean
formalization of this argument is this submission's own.

Rings are unital. The balanced tensor is presented as a quotient of the enveloping ring.
Multiplication by a pure enveloping-ring tensor gives every balancing relation.
A map over R induces the identity on representatives in the two quotients.
Existence of the ordinary right adjoint is expressed by its universal arrow at every bimodule.
-/
namespace OMA.S_mo_286429

open scoped TensorProduct

abbrev Enveloping (R : Type) [Ring R] := R ⊗[ℤ] Rᵐᵒᵖ

noncomputable def balancing {S R : Type} [Ring S] [Ring R] (p : S →+* R) :
    Submodule (Enveloping R) (Enveloping R) :=
  Submodule.span (Enveloping R) (Set.range fun s : S =>
    TensorProduct.tmul ℤ (p s) (1 : Rᵐᵒᵖ) -
    TensorProduct.tmul ℤ (1 : R) (MulOpposite.op (p s)))

def hasRightAdjoint (R : RingCat.{0}) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module (Enveloping R) M],
    ∃ (T : RingCat.{0}) (p : T →+* R)
      (ε : (Enveloping R ⧸ balancing p) →ₗ[Enveloping R] M),
      ∀ (S : RingCat.{0}) (s : S →+* R)
        (v : (Enveloping R ⧸ balancing s) →ₗ[Enveloping R] M),
        ∃! h : S →+* T, p.comp h = s ∧ ∀ z : Enveloping R,
          ε ((balancing p).mkQ z) = v ((balancing s).mkQ z)

theorem main : ¬ (∀ R : RingCat.{0}, hasRightAdjoint R) := by
  sorry
end OMA.S_mo_286429
