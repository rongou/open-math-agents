import Mathlib

namespace OMA.S_mo_492722

open TrivSqZeroExt

abbrev DualNumbers (k : Type*) [CommRing k] := TrivSqZeroExt k k

def TangentPoints {Λ k R : Type*} [CommRing Λ] [Field k] [CommRing R]
    [Algebra Λ k] [Algebra Λ R] (point : R →ₐ[Λ] k) :=
  { lift : R →ₐ[Λ] DualNumbers k // ∀ r, (lift r).fst = point r }

def InJacobianKernel {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
    {n m : ℕ} (relations : Fin m → MvPowerSeries (Fin n) Λ) (v : Fin n → k) : Prop :=
  ∀ j, (∑ i, algebraMap Λ k
    (MvPowerSeries.coeff (Finsupp.single i 1) (relations j)) * v i) = 0

/--
https://mathoverflow.net/questions/492722, asked by Catherine Ray.

Specific Question 1 asks what the tangent space of the representing ring means for its
deformation functor. At the marked point, evaluation on the dual numbers identifies the
functor's classical tangent points with the kernel of the Jacobian of the relations at zero.
The identification reads off the epsilon coefficients of the images of the coordinate variables.

The phrase “in mixed characteristic” is interpreted in the usual category over a complete
Noetherian local coefficient ring Λ with residue field k. In the field-base case Λ is k.
The phrase “represented by smooth complete k-algebras” is interpreted as formal smoothness
in the adic sense with fixed residue field. In this setting the representing algebra has the
finite-variable power series normal form used in Ivan Chen's answer. The question's reference
to the Jacobi matrix “evaluated at 0” uses a power series presentation carrying the origin
to the marked point. The entries are the linear coefficients of the relations reduced to k.
The notation k[e]/e² in Specific Question 2 fixes the dual-number test object. Evaluation
of a represented groupoid-valued functor there is equivalent to the discrete groupoid of
maps lifting the marked point, so its isomorphism classes are modeled by `TangentPoints`.
See also https://stacks.math.columbia.edu/tag/06I2 for the relative tangent-space convention.

For the numerical check, all nine pairs of epsilon coefficients over F₃ were tested
against the dual-number equations and compared with the Jacobian kernel. The pairs agreed
for y = x² and y = x + 2x² over F₃, and for y = 3 + 3x + x² over the 3-adic integers
with coefficients reduced to F₃ in the dual-number test.

Not stated here: the derived tangent-complex comparison, the broad equivalence question,
and Specific Question 2 about maps and smoothness. This statement addresses the classical
tangent-space comparison in Specific Question 1.
-/
theorem main : ∀ {Λ : Type*} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
    {R : Type*} [CommRing R] [Algebra Λ R]
    (point : R →ₐ[Λ] IsLocalRing.ResidueField Λ)
    (smooth : ∃ d : ℕ, Nonempty (R ≃ₐ[Λ] MvPowerSeries (Fin d) Λ))
    {n m : ℕ} (presentation : MvPowerSeries (Fin n) Λ →ₐ[Λ] R)
    (surjective : Function.Surjective presentation)
    (relations : Fin m → MvPowerSeries (Fin n) Λ)
    (relations_present : Ideal.span (Set.range relations) = RingHom.ker presentation.toRingHom)
    (origin : ∀ f, point (presentation f) = algebraMap Λ (IsLocalRing.ResidueField Λ)
      (MvPowerSeries.constantCoeff f)),
    ∃ e : TangentPoints point ≃ { v // InJacobianKernel relations v },
      ∀ lift i, (e lift).val i = (lift.val (presentation (MvPowerSeries.X i))).snd := by
  sorry

end OMA.S_mo_492722
