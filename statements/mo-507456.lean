import Mathlib

/-!
# Néron models over higher dimension

MathOverflow question by prochet at https://mathoverflow.net/questions/507456.

Does there exist a regular local ring whose fraction field admits a torus with no
smooth affine model over that ring?

The sentence beginning with *If R is a regular local ring* supplies the regular
local base and its fraction field. The request for *an example* quantifies
existentially over the base and the torus. The domain instance records the
standard fact that regular local rings are domains.

In *a torus T over K*, a torus is an affine group scheme that becomes a finite
power of the multiplicative group over a separable closure. Its coordinate ring
is a commutative Hopf algebra. The character lattice of the split rank-`n` torus
is `Fin n → ℤ`, with its additive law written multiplicatively for the group
algebra. A bialgebra isomorphism of Hopf algebras preserves the antipode by
uniqueness.

In *a smooth affine model over R*, the model is the spectrum of a smooth
commutative `R`-algebra whose generic fibre is isomorphic to the underlying
`K`-scheme of the torus. This uses the usual flat finite type model convention
(https://stacks.math.columbia.edu/tag/0C2R), with smoothness supplying flatness
and finite presentation.

For a field base the coordinate algebra itself gives the model. For the split
torus of rank one, the Laurent polynomial algebra over `R` is smooth and its
generic fibre is the Laurent polynomial algebra over `K`. To check the model
conditions with a nonempty special fibre, take the norm-one torus
`Y² - u X² = 1` over the fraction field of `ℂ[u,v]₍ᵤ,ᵥ₎`. Substituting
`X = u x` and `Y = 1 + u y` gives the model `2y + u y² - u² x² = 0`.
The substitution is invertible over the fraction field. Over `u = 0` the
derivative with respect to `y` is `2`, and over `u ≠ 0` the equation is the
smooth norm-one equation after the same invertible substitution. Exact integer
substitution on the 343 triples `(u,x,y)` in `[-3,3]³` compared the transformed
norm equation with `u` times the model equation and checked the derivative at
the seven sampled points on the model over `u = 0`.
-/

namespace OMA.S_mo_507456

open scoped TensorProduct

universe u

/-- The coordinate Hopf algebra of a torus, tested over a separable closure. -/
def IsTorus (K A : Type u) [Field K] [CommRing A] [HopfAlgebra K A] : Prop :=
  Algebra.Smooth K A ∧
    ∃ n : ℕ,
      Nonempty ((SeparableClosure K ⊗[K] A) ≃ₐc[SeparableClosure K]
        MonoidAlgebra (SeparableClosure K) (Multiplicative (Fin n → ℤ)))

/-- Existence of a smooth affine model of the underlying generic-fibre scheme. -/
def HasSmoothAffineModel (R A : Type u) [CommRing R] [IsDomain R]
    [CommRing A] [Algebra (FractionRing R) A] : Prop :=
  ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B),
    Algebra.Smooth R B ∧
      Nonempty ((FractionRing R ⊗[R] B) ≃ₐ[FractionRing R] A)

theorem main :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsRegularLocalRing R)
      (A : Type u) (_ : CommRing A) (_ : HopfAlgebra (FractionRing R) A),
      IsTorus (FractionRing R) A ∧ ¬ HasSmoothAffineModel R A := by
  sorry

end OMA.S_mo_507456
