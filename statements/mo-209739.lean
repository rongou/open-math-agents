import Mathlib

namespace OMA.S_mo_209739

open scoped TensorProduct

section

variable {k H A : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A]

/-- Multiplication of points of the affine group represented by its coordinate Hopf algebra. -/
def mulPoint (g h : H →ₐ[k] k) : H →ₐ[k] k :=
  (Algebra.TensorProduct.productMap g h).comp (Bialgebra.comulAlgHom k H)

/-- The identity and associativity diagrams for a left action, dualized to coordinate rings. -/
def IsSchemeAction (ρ : A →ₐ[k] H ⊗[k] A) : Prop :=
  ((Algebra.TensorProduct.lid k A).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k A))).comp ρ =
      AlgHom.id k A ∧
  ((Algebra.TensorProduct.assoc k k k H H A).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k A))).comp ρ =
      (Algebra.TensorProduct.map (AlgHom.id k H) ρ).comp ρ

end

/--
Matthew Titsworth, https://mathoverflow.net/questions/209739.

The first question asks whether a rational action of a linear algebraic group on an
affine algebraic set always extends to a scheme action on the spectrum of its
coordinate ring and agrees with the original action on ordinary points.

The opening paragraph specifies an algebraically closed field of characteristic zero
and describes `G` as a smooth connected group scheme. Its coordinate ring `H` is a
reduced finite type commutative Hopf algebra, with smoothness over `k` and connected
prime spectrum. The same paragraph identifies `X/k` with the spectrum of `R(X)`.
The asker describes `X` in a comment as a common zero set in affine space, so its
coordinate ring `A` is reduced and of finite type, with no irreducibility condition.

In the phrase rationally acting via a map on all of `G × X`, rational means a regular
action in the classical sense. The hypotheses give the identity and associativity
laws on the classical points and require each coordinate function pulled back by
`m` to be a regular function on the classical product. This is expressed by a tensor
whose evaluations give that function. The ordinary points in the first bullet are
the `k`-points, represented by algebra maps into `k`. In the conclusion, `ρ` is the
comorphism of the action on schemes, since the coordinate ring of the affine fiber
product is `H ⊗[k] A`. The final equality expresses agreement on ordinary points.

Not stated here: the proposed prescription for generic points, closedness of
actions, and comparison of categorical and geometric quotients are separate
questions about the extension or its applications.

Controls used exact rational arithmetic to compare evaluation of the coordinate
tensors with the classical formulas and test the identity and associativity laws.
For additive translations of the affine line, the coordinate tensor was
`t ⊗ 1 + 1 ⊗ x` and 216 triples were checked. For multiplicative scaling of the
first coordinate on the union of the two axes, the tensors were `t ⊗ x` and
`1 ⊗ y` and 275 triples were checked, also checking preservation of `xy = 0`.
-/
theorem main :
    ∀ (k H A : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsReduced H]
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsReduced A]
    (m : (H →ₐ[k] k) → (A →ₐ[k] k) → (A →ₐ[k] k))
    (h_unit : ∀ x, m (Bialgebra.counitAlgHom k H) x = x)
    (h_assoc : ∀ g h x, m (mulPoint g h) x = m g (m h x))
    (h_regular : ∀ a : A, ∃ f : H ⊗[k] A,
      ∀ g x, Algebra.TensorProduct.productMap g x f = m g x a),
    ∃ ρ : A →ₐ[k] H ⊗[k] A, IsSchemeAction ρ ∧
      ∀ g x, (Algebra.TensorProduct.productMap g x).comp ρ = m g x := by
  sorry

end OMA.S_mo_209739
