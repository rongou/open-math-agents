import Mathlib

/-!
# A006991: primitive congruent numbers and Tunnell's criterion

Source: https://oeis.org/A006991 , https://oeis.org/A072068 , https://oeis.org/A072069 ,
https://oeis.org/A072070 , https://oeis.org/A072071
Credit: @markbentzjr

The OEIS page states: "Assuming the Birch and Swinnerton-Dyer conjecture, determining whether a
number n is congruent requires counting the solutions to a pair of equations. For odd n, see
A072068 and A072069; for even n see A072070 and A072071." The linked entries make the criterion
explicit: for odd squarefree `n`, the two solution counts satisfy `A072068 = 2 * A072069`; for
even squarefree `n = 2m`, they satisfy `A072070(m) = 2 * A072071(m)`.

Conventions:
- A congruent number is the area of a right triangle whose three side lengths are positive
  rational numbers. This is encoded directly with rational legs `x`, `y` and rational hypotenuse
  `z`; positivity excludes the degenerate zero-area triangle.
- `quadraticCount a b c m` is the number of integer triples `(x, y, z)` solving
  `a*x^2 + b*y^2 + c*z^2 = m`. The coefficients used here are positive, so every solution lies in
  the finite cube `[-m, m]^3`; the definition counts solutions in that cube.
- A072068 and A072069 are indexed there by `(m + 1) / 2` for odd `m`. Here the odd-`n` counts are
  written directly at `n`, without that reindexing. Thus the odd equations are
  `2*x^2 + y^2 + 8*z^2 = n` and `2*x^2 + y^2 + 32*z^2 = n`.
- For even `n`, the linked equations are evaluated at `n / 2`: `4*x^2 + y^2 + 8*z^2 = n / 2`
  and `4*x^2 + y^2 + 32*z^2 = n / 2`.
- A006991 consists of the squarefree congruent numbers. The theorem is the conjectural
  Tunnell/Birch-Swinnerton-Dyer equivalence for positive squarefree `n`; one implication is
  Tunnell's theorem, while the reverse implication is the part dependent on BSD.
-/

namespace OMA.S_oeis_a006991

/-- A positive rational-sided right triangle with area `n`. -/
def IsCongruentNumber (n : ℕ) : Prop :=
  ∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    x ^ 2 + y ^ 2 = z ^ 2 ∧ x * y / 2 = (n : ℚ)

/-- The finite integer cube `[-m, m]` used as a search box. -/
noncomputable def integerBox (m : ℕ) : Finset ℤ :=
  Finset.Icc (-(m : ℤ)) (m : ℤ)

/-- The number of integer triples in the exact finite search box solving
`a*x^2 + b*y^2 + c*z^2 = m`. -/
noncomputable def quadraticCount (a b c m : ℕ) : ℕ :=
  let cube := (integerBox m).product ((integerBox m).product (integerBox m))
  (cube.filter fun t =>
    (a : ℤ) * t.1 ^ 2 + (b : ℤ) * t.2.1 ^ 2 + (c : ℤ) * t.2.2 ^ 2 = (m : ℤ)).card

/-- Tunnell's count criterion for odd `n`. -/
def OddTunnellCriterion (n : ℕ) : Prop :=
  quadraticCount 2 1 8 n = 2 * quadraticCount 2 1 32 n

/-- Tunnell's count criterion for even `n`, with the linked equations evaluated at `n / 2`. -/
def EvenTunnellCriterion (n : ℕ) : Prop :=
  quadraticCount 4 1 8 (n / 2) = 2 * quadraticCount 4 1 32 (n / 2)

/-- The parity-dependent pair of solution-count equations. -/
def TunnellCriterion (n : ℕ) : Prop :=
  if n % 2 = 0 then EvenTunnellCriterion n else OddTunnellCriterion n

/-- The conjectural solution-count characterization of primitive congruent numbers. -/
theorem main : ∀ n : ℕ, 0 < n → Squarefree n →
    IsCongruentNumber n ↔ TunnellCriterion n := by
  sorry

end OMA.S_oeis_a006991
