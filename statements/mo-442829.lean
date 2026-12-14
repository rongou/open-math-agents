import Mathlib

/-!
# Does Thom-Milnor theorem provide a bound for the number of connected components of a zero set of a polynomial system?

Source: https://mathoverflow.net/questions/442829
Credit: @marcusbuffett
-/

namespace OMA.S_mo_442829

open scoped BigOperators

open CategoryTheory AlgebraicTopology

/-- The singular Betti ranks with coefficients in the two-element field. -/
noncomputable def betti (X : TopCat.{0}) (i : ℕ) : Cardinal.{0} :=
  Module.rank (ZMod 2)
    (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) i).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj X)

/-- The zero set of a finite polynomial system, with its subspace topology. -/
abbrev zeroSet (m p : ℕ) (f : Fin p → MvPolynomial (Fin m) ℝ) :=
  {x : Fin m → ℝ // ∀ j, MvPolynomial.eval x (f j) = 0}

/-- The implication in the question from the Thom–Milnor Betti bound to the
connected-component bound, using Theorem 2 of Milnor (1964),
DOI 10.1090/S0002-9939-1964-0161339-9, as the Betti estimate. It needs no irreducibility hypothesis: the rank of
zeroth singular homology counts path components, which surject onto connected
components. -/
theorem main :
    ∀ (m p k : ℕ) (f : Fin p → MvPolynomial (Fin m) ℝ),
      (∀ j, (f j).totalDegree ≤ k) →
      Cardinal.sum (betti (TopCat.of (zeroSet m p f))) ≤
        (↑(k * (2 * k - 1) ^ (m - 1)) : Cardinal) →
      Cardinal.mk (_root_.ConnectedComponents (zeroSet m p f)) ≤
        (↑(k * (2 * k - 1) ^ (m - 1)) : Cardinal) := by sorry

end OMA.S_mo_442829
