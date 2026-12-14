import Mathlib

namespace OMA.S_mo_410679

open Filter Topology
open scoped BigOperators

/-- The ring of integers of a finite extension of the p-adic field. -/
noncomputable abbrev integers (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K] :=
  letI : Algebra ℤ_[p] K := Algebra.compHom K (algebraMap ℤ_[p] ℚ_[p])
  integralClosure ℤ_[p] K

/-- Formal composition iterates, with the identity series at level zero. -/
noncomputable def iterateSeries {R : Type*} [CommRing R] (f : PowerSeries R) :
    ℕ → PowerSeries R
  | 0 => PowerSeries.X
  | n + 1 => PowerSeries.subst (iterateSeries f n) f

/-- The roots in the open unit ball of the algebraic closure. Vanishing means that the
norms of the partial sums tend to zero in the p-adic spectral norm. -/
def iterateRoots (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    (f : PowerSeries (integers p K)) (n : ℕ) : Set (AlgebraicClosure K) :=
  letI : Algebra ℚ_[p] (AlgebraicClosure K) :=
    Algebra.compHom (AlgebraicClosure K) (algebraMap ℚ_[p] K)
  { x | spectralNorm ℚ_[p] (AlgebraicClosure K) x < 1 ∧
      Tendsto (fun N : ℕ =>
        spectralNorm ℚ_[p] (AlgebraicClosure K)
          (∑ i ∈ Finset.range N,
            algebraMap K (AlgebraicClosure K)
              ((PowerSeries.coeff (R := integers p K) i (iterateSeries f n)) : K) * x ^ i))
        atTop (𝓝 0) }

/--
MathOverflow question by MAS. https://mathoverflow.net/questions/410679

Given the finite Galois extensions and group isomorphisms of (1) at every level,
is the absolute Galois group of K isomorphic as a group to the Galois group of
the field generated over K by all roots of all iterates of f in the open unit ball?

The opening paragraph specifies a finite extension of the p-adic field, its ring
of integers, and a uniformizer. We use the integral closure of the p-adic integers
and specify the uniformizer by its nonzero value and its generating a maximal ideal.
The sentence defining the roots in the integral closure of the maximal ideal uses
the open unit ball of the algebraic closure. We evaluate there by convergence of
partial sums in the extended p-adic norm. The sentence specifying f means its
constant coefficient is zero, its linear coefficient is a nonunit (noninvertible
for composition), and some coefficient is a unit (finite Weierstrass degree).
The nth iterate and the union over n use natural indices. At zero the identity
series has only the root zero, and the level-zero unit group is trivial.
The title asks for an isomorphism of groups, with no designated map. Equation (2)
is a proposed deduction, corrected by the asker in comment 1053845.

Not stated here: The extension of the action given by a second series g, and the
question raised in the comments about adjoining roots from all power series.
Both concern different assertions from the isomorphism in the title.

Controls: For K = ℚ₃ and f = (1 + X)^3 - 1, computed the coefficients of the
shifted cyclotomic polynomials at levels 1 through 3. They pass the Eisenstein
test at 3 and their degrees 2, 6, and 18 agree with the counts of units modulo
3, 9, and 27. Level zero gives the trivial group. For this example all positive
levels are cyclotomic, whereas the splitting field of X^3 - 3 over ℚ₃ has
nonabelian Galois group by Eisenstein and its nonsquare discriminant.
-/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
      [FiniteDimensional ℚ_[p] K]
      (π : integers p K) (hπ₀ : π ≠ 0)
      (hπ : (Ideal.span ({π} : Set (integers p K))).IsMaximal)
      (f : PowerSeries (integers p K))
      (hzero : PowerSeries.constantCoeff f = 0)
      (hnoninv : ¬ IsUnit (PowerSeries.coeff 1 f))
      (hWeierstrass : ∃ i : ℕ, IsUnit (PowerSeries.coeff i f))
      (hGalois : ∀ n : ℕ, IsGalois K (IntermediateField.adjoin K (iterateRoots p K f n)))
      (hlevel : ∀ n : ℕ,
        Nonempty
          (Gal((IntermediateField.adjoin K (iterateRoots p K f n))/K) ≃*
            (integers p K ⧸ Ideal.span ({π ^ n} : Set (integers p K)))ˣ)),
      Nonempty
        (Field.absoluteGaloisGroup K ≃*
          Gal((IntermediateField.adjoin K (⋃ n : ℕ, iterateRoots p K f n))/K)) := by
  sorry

end OMA.S_mo_410679
