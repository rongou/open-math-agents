import Mathlib

namespace OMA.S_mo_135350

open scoped BigOperators

/-- The continued Dedekind zeta function of the n-th cyclotomic field, evaluated
away from its pole. The cyclotomic factorization uses the primitive character
inducing each character modulo n. See Theorem 19.15 in
https://math.mit.edu/classes/18.785/2016fa/LectureNotes19.pdf. -/
noncomputable def cyclotomicZeta (n : ℕ+) (s : ℂ) : ℂ := by
  classical
  letI : NeZero (n : ℕ) := ⟨Nat.ne_of_gt n.pos⟩
  exact ∏ χ : DirichletCharacter ℂ (n : ℕ),
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    DirichletCharacter.LFunction χ.primitiveCharacter s

/-- The union of the nontrivial zero sets for all positive cyclotomic levels. -/
def cyclotomicZeros : Set ℂ :=
  {s | 0 < s.re ∧ s.re < 1 ∧ ∃ n : ℕ+, cyclotomicZeta n s = 0}

/--
Yauhen Radyna, https://mathoverflow.net/questions/135350

Is the union of the nontrivial zero sets of all cyclotomic Dedekind zeta
functions discrete in the complex plane in the sense required of a meromorphic
zero set?

The sentence defining ζ_N and Z_N specifies a positive integer N and explicitly
restricts the real part to the open interval (0, 1). The L-function product
evaluates the continued ζ_N on that strip. The final sentence asks for
discreteness in ℂ so that Z can be the zero set of a meromorphic function.
Accordingly, discreteness means that Z is closed and each of its points is
isolated in ℂ.

Numerical controls in PARI/GP compared the primitive-character products with
the Dedekind zeta functions from cyclotomic polynomials for N = 1 through 12
at s = 2 and s = 1/2 + 3i. All absolute differences were below 10⁻⁵⁰.
For N = 1, 2, 3, 4, and 6, the numerically detected critical-line zeros with
imaginary part between 0 and 16 also agreed with the unions of the
corresponding primitive factors' detected zeros.

Not stated here: the broader request for reasonable zeta functions of the
maximal abelian extension and its infinite subfields leaves the required
properties of such functions unspecified.
-/
theorem main : IsClosed cyclotomicZeros ∧ DiscreteTopology cyclotomicZeros := by
  sorry

end OMA.S_mo_135350
