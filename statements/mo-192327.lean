import Mathlib

/-!
# Finiteness of the set of p-adic rational periodic points

Vesselin Dimitrov, https://mathoverflow.net/questions/192327

Every endomorphism of projective space over the p-adic integers of degree greater
than one has only finitely many periodic points over the p-adic rationals.

The sentence beginning *Let φ* specifies projective space over the p-adic
integers and degree greater than one. We use its homogeneous coordinate
description. Over the local ring ℤ_[p], an endomorphism of positive degree in
positive dimension has a presentation by r + 1 forms of that degree, since the
pullback of the twisting sheaf is a twist up to a line bundle from the base
and every line bundle on the base is trivial. The coordinate forms have no
common zero on projective space over the base precisely when the radical of
their ideal contains every coordinate variable. This expresses the good
reduction required in the following paragraph of the question. We allow all
natural dimensions, as in the displayed claim. In dimension zero any
admissible presentation acts on a singleton, regardless of its degree.

The phrase *p-adic rational periodic points* refers to projective points over
ℚ_[p] for the induced map, with periodicity meaning return after a positive
number of iterations. The coefficient map in the evaluation is the canonical
inclusion ℤ_[p] → ℚ_[p].

Numerical controls: For [X²:Y²] on the projective line modulo 2⁴ and 7⁴,
the points fixed by two iterations numbered 3 and 5, respectively. In each
case the list agreed with the roots of x⁴ − x in the affine chart together
with infinity. Modulo 2 the coordinate squares have no common projective
zero, while the question's bad-reduction example [X² − XY:2Y²] vanishes
at [1:1].

Not stated here: The equal-characteristic analogue asked in a follow-up
comment is a separate question. The literature request in the post is
represented by the precise finiteness claim that the first comment resolves.
-/

namespace OMA.S_mo_192327

open MvPolynomial
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime] {r d : ℕ}

/-- A homogeneous coordinate presentation of a projective endomorphism over ℤ_[p]. -/
structure ProjectiveEndomorphism (p : ℕ) [Fact p.Prime] (r d : ℕ) where
  forms : Fin (r + 1) → MvPolynomial (Fin (r + 1)) ℤ_[p]
  homogeneous : ∀ i, (forms i).IsHomogeneous d
  noBasePoints : ∀ i, X i ∈ (Ideal.span (Set.range forms)).radical

/-- Evaluate the coordinate forms over the p-adic field on a coordinate vector. -/
noncomputable def ProjectiveEndomorphism.evaluate (φ : ProjectiveEndomorphism p r d)
    (v : Fin (r + 1) → ℚ_[p]) : Fin (r + 1) → ℚ_[p] :=
  fun i ↦ eval₂Hom (algebraMap ℤ_[p] ℚ_[p]) v (φ.forms i)

/-- The self-map on p-adic rational points induced by the coordinate presentation. -/
noncomputable def ProjectiveEndomorphism.onRationalPoints (φ : ProjectiveEndomorphism p r d) :
    Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p]) →
    Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p]) := by
  have nonzero (v : Fin (r + 1) → ℚ_[p]) (hv : v ≠ 0) : φ.evaluate v ≠ 0 := by
    intro h
    let ev := eval₂Hom (algebraMap ℤ_[p] ℚ_[p]) v
    have hspan : Ideal.span (Set.range φ.forms) ≤ RingHom.ker ev :=
      Ideal.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact congrFun h i)
    apply hv
    funext i
    obtain ⟨n, hn⟩ := φ.noBasePoints i
    have hz : ev (X i ^ n) = 0 := hspan hn
    change v i = 0
    by_contra hvi
    exact pow_ne_zero n hvi (by simpa [ev] using hz)
  refine Projectivization.lift (fun v ↦ Projectivization.mk _ (φ.evaluate v) (nonzero v v.2)) ?_
  intro a b t hab
  apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2
  refine ⟨t ^ d, ?_⟩
  funext i
  change t ^ d * (eval₂Hom (algebraMap ℤ_[p] ℚ_[p]) b.val (φ.forms i)) =
    eval₂Hom (algebraMap ℤ_[p] ℚ_[p]) a.val (φ.forms i)
  rw [hab]
  conv_lhs => rw [MvPolynomial.as_sum (φ.forms i)]
  conv_rhs => rw [MvPolynomial.as_sum (φ.forms i)]
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdegree : (∑ j ∈ m.support, m j) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using φ.homogeneous i (mem_support_iff.mp hm)
  simp only [eval₂Hom_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegree]
  ac_rfl

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), 1 < d →
      ∀ φ : ProjectiveEndomorphism p r d,
        (Function.periodicPts φ.onRationalPoints).Finite := by
  sorry

end OMA.S_mo_192327
