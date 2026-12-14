import Mathlib

/-!
# Deciding values represented by hyperbolic integral quadratic forms

Source: https://mathoverflow.net/questions/403657
Credit: @markbentzjr

The question asks whether there is an algorithm which, given an integral quadratic form `q`
on `ℤⁿ` of signature `(n-1,1)` and an integer `λ`, decides whether the Diophantine equation
`q(x) = λ` has a solution `x ∈ ℤⁿ`.

The proposition below asserts the positive uniform computability statement. The dimension,
the entries of the Gram matrix, and the target integer are all part of one encoded input, and
the representation predicate is required to be computable in Mathlib's Turing-computability
sense.

## Conventions

* An input is `(n, entries, target) : ℕ × (List ℤ × ℤ)`. The list `entries` is the row-major
  flattening of the Gram matrix: the `(i,j)` entry is at position `i*n+j`.
* Inputs whose list length is not `n*n` are malformed. They are excluded by the hyperbolicity
  hypothesis in the predicate; padding by zero in `encodedEntry` is only a totalization and is
  never used for valid inputs.
* “Integral” is interpreted as integrality of the symmetric Gram-matrix entries, matching the
  matrix integrality used in the question's motivating application.
* The quadratic form is the full bilinear form `xᵀGx`, including cross terms. Symmetry of the
  Gram matrix is part of being a valid hyperbolic input.
* Instead of using eigenvalue notation, signature `(n-1,1)` is encoded by nondegeneracy and
  the existence of a negative vector on whose orthogonal complement the form is positive
  definite. Over a finite-dimensional real vector space this is equivalent to the stated
  inertia.
* The computable predicate is the conjunction “the input is a well-formed hyperbolic form
  and the target is represented”. On inputs already known to be hyperbolic, this agrees
  exactly with the representation question. This formulation avoids prescribing arbitrary
  output on malformed or non-hyperbolic input.
* `ComputablePred` is Mathlib's genuine computability notion for predicates on countable
  coded types, not merely classical propositional decidability.
-/

namespace OMA.S_mo_403657

/-- A uniformly encoded integral quadratic-form representation problem. -/
abbrev EncodedQuadraticInput : Type := ℕ × (List ℤ × ℤ)

/-- The row-major `(i,j)` Gram-matrix entry of an encoded input, totalized by zero outside
the supplied list. -/
def encodedEntry (input : EncodedQuadraticInput) (i j : Fin input.1) : ℤ :=
  input.2.1.getD (i.1 * input.1 + j.1) 0

/-- The integer quadratic form represented by an encoded Gram matrix. -/
def encodedIntegerQuadraticForm (input : EncodedQuadraticInput)
    (x : Fin input.1 → ℤ) : ℤ :=
  ∑ i : Fin input.1, ∑ j : Fin input.1, encodedEntry input i j * x i * x j

/-- The real bilinear form represented by an encoded Gram matrix. -/
noncomputable def encodedRealBilinearForm (input : EncodedQuadraticInput)
    (x y : Fin input.1 → ℝ) : ℝ :=
  ∑ i : Fin input.1, ∑ j : Fin input.1,
    (encodedEntry input i j : ℝ) * x i * y j

/-- The real quadratic form represented by an encoded Gram matrix. -/
noncomputable def encodedRealQuadraticForm (input : EncodedQuadraticInput)
    (x : Fin input.1 → ℝ) : ℝ :=
  encodedRealBilinearForm input x x

/-- The input contains exactly the `n²` entries of an `n × n` Gram matrix. -/
def IsWellFormedEncodedInput (input : EncodedQuadraticInput) : Prop :=
  input.2.1.length = input.1 * input.1

/-- Symmetry of the encoded Gram matrix. -/
def IsSymmetricEncodedInput (input : EncodedQuadraticInput) : Prop :=
  ∀ i j : Fin input.1, encodedEntry input i j = encodedEntry input j i

/-- Nondegeneracy of the associated real bilinear form. -/
def IsNondegenerateEncodedInput (input : EncodedQuadraticInput) : Prop :=
  ∀ x : Fin input.1 → ℝ,
    (∀ y : Fin input.1 → ℝ, encodedRealBilinearForm input x y = 0) → x = 0

/-- A negative vector whose orthogonal complement is positive definite. -/
def HasPositiveDefiniteNegativePolar (input : EncodedQuadraticInput) : Prop :=
  ∃ v : Fin input.1 → ℝ, encodedRealQuadraticForm input v < 0 ∧
    ∀ x : Fin input.1 → ℝ, x ≠ 0 → encodedRealBilinearForm input x v = 0 →
      0 < encodedRealQuadraticForm input x

/-- Coordinate encoding of a well-formed integral quadratic form of signature `(n-1,1)`. -/
def IsEncodedHyperbolicInput (input : EncodedQuadraticInput) : Prop :=
  IsWellFormedEncodedInput input ∧ IsSymmetricEncodedInput input ∧
    IsNondegenerateEncodedInput input ∧ HasPositiveDefiniteNegativePolar input

/-- The target integer is represented over `ℤⁿ` by the encoded quadratic form. -/
def EncodedRepresentsTarget (input : EncodedQuadraticInput) : Prop :=
  ∃ x : Fin input.1 → ℤ, encodedIntegerQuadraticForm input x = input.2.2

/-- Uniform positive computability form of the MathOverflow question. -/
def HyperbolicRepresentationIsComputable : Prop :=
  ComputablePred fun input : EncodedQuadraticInput =>
    IsEncodedHyperbolicInput input ∧ EncodedRepresentsTarget input

/-- Main formal statement of the question. -/
theorem main : HyperbolicRepresentationIsComputable := by
  sorry

end OMA.S_mo_403657
