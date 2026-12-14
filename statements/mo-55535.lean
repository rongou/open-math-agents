import Mathlib

/-!
# inferring the slope of a digitized line

Source: https://mathoverflow.net/questions/55535
Credit: @jagraj28

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

James Propp (MathOverflow): Given real numbers a and b, and an integer n ≥ 2, let f(n,a,b) be
the minimum of (nint(ja+b)-nint(ia+b)+1)/(j-i) (for 1 ≤ i < j ≤ n) minus the maximum of
(nint(ja+b)-nint(ia+b)-1)/(j-i) (for 1 ≤ i < j ≤ n), where nint is the nearest integer function.
What is known about the rate at which f(n,a,b) goes to 0 as n goes to infinity, for generic
real numbers a, b? (That is, real numbers whose continued fractions have convergents that grow
as dictated by Khinchin's law.) Experiments suggest that f(n,a,b) = O(1/n^2).

Interpretation choices:
- The precise claim in the source is the experimentally suggested rate f(n,a,b) = O(1/n^2);
  this is what is formalized. The requests for literature and for an efficient algorithm are
  not part of this statement.
- Generic is read in the measure-theoretic sense the source points to (Khinchin's law is an
  almost-everywhere law): the claim is asserted for Lebesgue-almost every pair (a, b) in ℝ².
- O(1/n^2) means: there is a constant C (depending on a and b) with f(n,a,b) ≤ C/n^2 for all
  large n, i.e. `Asymptotics.IsBigO` along `atTop` on ℕ.
- nint is Mathlib's `round` (ties x + 1/2 are rounded up); the tie convention only matters on a
  null set of pairs (a, b), so it does not affect the almost-everywhere statement.
- The minimum and maximum range over the pairs 1 ≤ i < j ≤ n; the set of pairs is nonempty
  exactly when n ≥ 2, and f is given the dummy value 0 for n < 2 (irrelevant as n → ∞).
-/

namespace OMA.S_mo_55535

/-- The index pairs `(i, j)` with `1 ≤ i < j ≤ n`. -/
def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 < p.2)

/-- The upper slope bound `(nint(ja+b) - nint(ia+b) + 1)/(j - i)` from the pair `(i, j)`. -/
noncomputable def upper (a b : ℝ) (p : ℕ × ℕ) : ℝ :=
  ((round ((p.2 : ℝ) * a + b) - round ((p.1 : ℝ) * a + b) : ℤ) + 1) / ((p.2 : ℝ) - p.1)

/-- The lower slope bound `(nint(ja+b) - nint(ia+b) - 1)/(j - i)` from the pair `(i, j)`. -/
noncomputable def lower (a b : ℝ) (p : ℕ × ℕ) : ℝ :=
  ((round ((p.2 : ℝ) * a + b) - round ((p.1 : ℝ) * a + b) : ℤ) - 1) / ((p.2 : ℝ) - p.1)

/-- `f n a b`: the minimum of the upper bounds minus the maximum of the lower bounds over
`1 ≤ i < j ≤ n` (dummy value `0` when there is no such pair, i.e. `n < 2`). -/
noncomputable def f (n : ℕ) (a b : ℝ) : ℝ :=
  if h : (pairs n).Nonempty then
    (pairs n).inf' h (upper a b) - (pairs n).sup' h (lower a b)
  else 0

theorem main : ∀ᵐ ab : ℝ × ℝ ∂MeasureTheory.volume,
    (fun n : ℕ => f n ab.1 ab.2) =O[Filter.atTop] (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
  sorry

end OMA.S_mo_55535
