import Mathlib

/-!
# Is a variety always contained in a hypersurface of smaller or equal degree?

Source: https://mathoverflow.net/questions/452617
Asked by H A Helfgott. Formalization credit: @evnsnclr.

Part (a) asks whether every nonempty proper affine variety is contained in a
hypersurface of degree at most the sum of the degrees of its irreducible components.

The note about arbitrary fields is represented by quantifying over all fields.
A variety over K is represented by its radical defining ideal over K, so points
over extensions are retained. The generic-projection comment uses a projection
from an irreducible component of dimension d to affine space of dimension d + 1,
which presupposes that V is proper. The same discussion starts with an
irreducible component, so V is taken to be nonempty.

The sentence defining deg(V) calls for all minimal primes of the defining ideal.
Each component has its usual degree over K, computed from the Hilbert polynomial
of the total-degree filtration of its affine coordinate ring. This is the
Hilbert polynomial of its projective closure.

Helfgott's final comment explicitly permits W to be defined over the algebraic
closure. Containment is tested on the base change to that closure.
https://mathoverflow.net/questions/452617#comment1170660_452617

Helfgott also explicitly permits reducible hypersurfaces. A reduced hypersurface
has a nonconstant squarefree defining equation, whose total degree is its degree.
https://mathoverflow.net/questions/452617#comment1170612_452617

Controls checked by enumeration over the two-element field. In filtration degrees
1 through 6, the standard monomial counts for a point, a line, and the
hypersurface x^2 + x + 1 were 1, m + 1, and 2m + 1 respectively. For the line
x = 0 together with the point (1, 0), the component degree sum is 2. Checking
all nonconstant affine linear equations found none containing both, while xy vanishes on
both. The variety x(x + 1) = 0 has degree 2 and contains every rational point
of the affine plane over this field, confirming the need for geometric
containment.

Not stated here: part (b), which additionally asks to avoid containing Z.
-/

namespace OMA.S_mo_452617

abbrev Coord (K : Type*) [Field K] (n : ℕ) := MvPolynomial (Fin n) K

noncomputable def filteredDimension {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (Coord K n)) (m : ℕ) : ℕ :=
  Module.finrank K
    ((MvPolynomial.restrictTotalDegree (Fin n) K m).map (Ideal.Quotient.mkₐ K I).toLinearMap)

noncomputable def componentDegree {K : Type*} [Field K] {n : ℕ}
    (P : Ideal (Coord K n)) : ℕ :=
  sInf {e : ℕ | ∃ H : Polynomial ℚ,
    H.leadingCoeff * (H.natDegree.factorial : ℚ) = (e : ℚ) ∧
      ∃ m₀ : ℕ, ∀ m ≥ m₀, H.eval (m : ℚ) = (filteredDimension P m : ℚ)}

noncomputable def varietyDegree {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (Coord K n)) : ℕ :=
  ∑ P ∈ I.finite_minimalPrimes_of_isNoetherianRing.toFinset, componentDegree P

theorem main :
    ∀ (K : Type*) [Field K] (n : ℕ) (I : Ideal (Coord K n)),
    I.IsRadical → I ≠ ⊤ → I ≠ ⊥ →
    ∃ f : Coord (AlgebraicClosure K) n,
      Squarefree f ∧ 0 < f.totalDegree ∧
        f ∈ (I.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))).radical ∧
          f.totalDegree ≤ varietyDegree I := by
  sorry

end OMA.S_mo_452617
