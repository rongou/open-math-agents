import Mathlib

namespace OMA.S_mo_420960

open scoped BigOperators

universe u

section

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L]

/-- The negative eigenspace of the symmetry at the base point. -/
def tangentSpace (θ : L ≃ₗ⁅ℝ⁆ L) : Submodule ℝ L :=
  LinearMap.ker (θ.toLinearEquiv.toLinearMap + LinearMap.id)

def isotropyAction (θ : L ≃ₗ⁅ℝ⁆ L) (a : L) (ha : θ a = a)
    (x : tangentSpace θ) : tangentSpace θ :=
  ⟨⁅a, x.val⁆, by
    have hx : θ x.val + x.val = 0 := x.property
    have hneg : θ x.val = -x.val := eq_neg_of_add_eq_zero_left hx
    change θ ⁅a, x.val⁆ + ⁅a, x.val⁆ = 0
    rw [LieEquiv.map_lie, ha, hneg, lie_neg, neg_add_cancel]⟩

def isSymmetricMetric (θ : L ≃ₗ⁅ℝ⁆ L)
    (g : LinearMap.BilinForm ℝ (tangentSpace θ)) : Prop :=
  (∀ x y, g x y = g y x) ∧
  (∀ x, x ≠ 0 → 0 < g x x) ∧
  (∀ (a : L) (ha : θ a = a) (x y : tangentSpace θ),
    g (isotropyAction θ a ha x) y + g x (isotropyAction θ a ha y) = 0)

def curvaturePairing (θ : L ≃ₗ⁅ℝ⁆ L)
    (g : LinearMap.BilinForm ℝ (tangentSpace θ))
    (x y z w : tangentSpace θ) : ℝ :=
  let a := ⁅x.val, y.val⁆
  have ha : θ a = a := by
    have hx : θ x.val + x.val = 0 := x.property
    have hy : θ y.val + y.val = 0 := y.property
    dsimp [a]
    rw [LieEquiv.map_lie, eq_neg_of_add_eq_zero_left hx,
      eq_neg_of_add_eq_zero_left hy, neg_lie, lie_neg, neg_neg]
  Neg.neg (g (isotropyAction θ a ha w) z)

end

/--
Radeha Longa asks in part (1) at https://mathoverflow.net/questions/420960
why the curvature operator of a Riemannian symmetric space of compact type is
nonnegative.

The phrase “symmetric space M = G/K of compact type” is represented by its
infinitesimal symmetric pair. The involution is the symmetry at the identity
coset, its positive eigenspace is the isotropy Lie algebra, and its negative
eigenspace is the tangent space. Compact type uses negative definiteness of
the Killing form of the finite-dimensional real Lie algebra of the pair.
One can take this to be the transvection Lie algebra of M.
The metric at the base point is a positive definite symmetric bilinear form
invariant under infinitesimal isotropy. Every symmetric metric has these
properties, and the infinitesimal data can be realized using connected isotropy,
so the formulation allows arbitrary symmetric metrics and all global forms.
Homogeneity transports the base-point inequality to every point.

The notation R^M ≥ 0 is read as nonnegativity of the curvature operator on
the second exterior power. The sign convention is
R(x,y)w = −[[x,y],w] and the curvature pairing on x ∧ y and z ∧ w is
g(R(x,y)w,z). The double sum tests the quadratic form on every bivector
expressed as a finite sum of wedges. Scalar coefficients can be absorbed
into the first vector of each wedge. The double-bracket formula is given
in Proposition 5.0.4 at
https://math.univ-cotedazur.fr/u/pecastaing/symmetric_spaces.pdf
and curvature operator nonnegativity is treated in Section 2.4 at
https://arxiv.org/abs/2508.11236.

The numerical checks computed the double-bracket pairing on standard wedge
bases. The unit round two-sphere gave curvature operator eigenvalue 1.
The product of two such spheres with metrics scaled by two and three gave
operator eigenvalues 1/2 and 1/3 on the factor wedges and zero on all four
mixed wedges, in agreement with the round and product curvature formulas.

Not stated here: part (2) asks a separate Euler characteristic and rank
question, and part (3) asks a separate Kervaire semi-characteristic and rank
question. The reference request is bibliographic.
-/
theorem main :
    ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
      (θ : L ≃ₗ⁅ℝ⁆ L), Function.Involutive θ →
    (∀ a : L, a ≠ 0 → killingForm ℝ L a a < 0) →
    ∀ (g : LinearMap.BilinForm ℝ (tangentSpace θ)), isSymmetricMetric θ g →
    ∀ (n : ℕ) (x y : Fin n → tangentSpace θ),
      0 ≤ ∑ i, ∑ j, curvaturePairing θ g (x i) (y i) (x j) (y j) := by
  sorry

end OMA.S_mo_420960
