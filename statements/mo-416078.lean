import Mathlib

/-! # The O-module dual preserves equivariance?
Source: https://mathoverflow.net/questions/416078

We formulate the necessary special case of a point with the multiplicative group.
Rational representations of this group are described by their integer weight
projections: each vector is the sum of its finitely many components, and the
k-th component is a weight-k vector. These are the counit and coassociativity
identities in the Laurent monomial basis of the coordinate Hopf algebra.
-/
namespace OMA.S_mo_416078

/-- A weight decomposition, encoded by the coefficient map of the coaction. -/
structure Weights (V : Type) [AddCommGroup V] [Module ℂ V] where
  comp : V →ₗ[ℂ] (ℤ →₀ V)
  total : ∀ v, (comp v).sum (fun _ w => w) = v
  proj : ∀ v i j, comp (comp v i) j = if j = i then comp v i else 0

/-- Action of a complex point of the multiplicative group. -/
noncomputable def act {V : Type} [AddCommGroup V] [Module ℂ V]
    (D : Weights V) (t : ℂˣ) (v : V) : V :=
  (D.comp v).sum (fun i w => ((t : ℂ) ^ i) • w)

/-- On a point the O-module dual is the full complex linear dual. The induced
contragredient equivariance must make its evaluation pairing invariant. -/
theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (D : Weights V),
    ∃ E : Weights (V →ₗ[ℂ] ℂ), ∀ (t : ℂˣ) (f : V →ₗ[ℂ] ℂ) (v : V),
      act E t f (act D t v) = f v := by sorry

end OMA.S_mo_416078
