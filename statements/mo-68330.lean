import Mathlib

/-!
Source: https://mathoverflow.net/questions/68330

We formalize the free-orbit test for the question of whether ordinary equivariant
cohomology with arbitrary ℤG-module coefficients is a special case of ordinary
representation-graded cohomology with trivial coefficients. A natural identification
would have to agree on the free orbit G and on all its equivariant automorphisms.

In degree zero, cellular cohomology of the free orbit with module coefficients M is
Hom_{ℤG}(ℤG, M), identified with M by evaluating at the identity. Right translation
by g on the orbit acts by precomposition, hence on M by the given action of g.

In grade V − W on the free orbit, restriction to the identity identifies equivariant
cohomology with ordinary reduced cohomology of S^(dim W) in degree dim V,
with values in the trivial coefficient group A. For nonzero M, agreement
requires dim V = dim W. On this value A the orbit automorphism acts by the product
of the orientation signs of V and W. An inverse on either side has the same
orientation sign. We use coordinates on the real representations, allowing V and W
to be any representations of the same finite dimension.

The exact claim is that on each free orbit, the two values can be identified by
an additive equivalence that intertwines every right translation.
-/

namespace OMA.S_mo_68330

/-- The action of right translation on the trivially acted-on coefficients in an
equal-dimension representation grade on the free orbit. -/
noncomputable def orientationAction {G : Type} [Group G] {d : ℕ}
    (V W : Representation ℝ G (Fin d → ℝ)) (g : G) {A : Type}
    [AddCommGroup A] (a : A) : A :=
  if 0 < LinearMap.det (V g) * LinearMap.det (W g) then a else -a

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (M : Type) [AddCommGroup M] [Nontrivial M]
      (ρ : Representation ℤ G M),
      ∃ (d : ℕ) (V W : Representation ℝ G (Fin d → ℝ))
        (A : AddCommGrpCat.{0}) (e : M ≃+ A),
        ∀ g m, e (ρ g m) = orientationAction V W g (e m) := by
  sorry

end OMA.S_mo_68330
