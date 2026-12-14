import Mathlib

/-!
# A223730: primitive sums of three nonzero squares

Source: https://oeis.org/A223730
Credit: @markbentzjr

The OEIS comments cite a corollary of Halter-Koch: among positive integers not congruent to
`0`, `4`, or `7` modulo `8`, the only numbers that are not primitive sums of three positive
squares should be
`1, 2, 5, 10, 13, 25, 37, 58, 85, 130`.
In the original citation there is a possible eleventh exceptional value; the conjecture is that
this extra value is absent.

Conventions:
- A nonzero square means the square of a positive natural number. A representation is primitive
  when the greatest common divisor of its three positive entries is `1`.
- Representations are counted up to permutation, as in the OEIS programs and data. The finite
  enumeration below therefore uses nondecreasing triples `x ≤ y ≤ z`.
- Searching each entry in `Finset.Icc 1 n` is only a convenient finite overestimation: if
  `x ^ 2 + y ^ 2 + z ^ 2 = n` with positive entries, each entry is at most `n`.
- `a n` is the exact multiplicity sequence A223730. At the out-of-range input `0` it is `0`.
- The main theorem is the "no eleventh exception" reading described above. The excluded residue
  classes are written literally as `n % 8 ∉ {0, 4, 7}`.
-/

namespace OMA.S_oeis_a223730

/-- A primitive representation of `n` as a sum of three positive squares. -/
def IsPrimitiveRep (n x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧
    x ^ 2 + y ^ 2 + z ^ 2 = n ∧
      Nat.gcd (Nat.gcd x y) z = 1

/-- A primitive representation in the canonical nondecreasing order, packaged as a nested
triple from the finite Cartesian product below. -/
def IsSortedPrimitiveRep (n : ℕ) (t : (ℕ × ℕ) × ℕ) : Prop :=
  t.1.1 ≤ t.1.2 ∧ t.1.2 ≤ t.2 ∧ IsPrimitiveRep n t.1.1 t.1.2 t.2

/-- The finite search cube `[1, n] ^ 3`, in nested-pair form. -/
def candidateTriples (n : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  Finset.product
    (Finset.product (Finset.Icc 1 n) (Finset.Icc 1 n))
    (Finset.Icc 1 n)

/-- The nondecreasing primitive representations of `n`. -/
noncomputable def primitiveReps (n : ℕ) : Finset ((ℕ × ℕ) × ℕ) := by
  classical
  exact (candidateTriples n).filter (IsSortedPrimitiveRep n)

/-- A223730: the number of nondecreasing primitive representations of `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (primitiveReps n).card

/-- The Halter-Koch exceptional-set conjecture: outside the excluded congruence classes and the
ten known exceptions, a primitive representation exists. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    n % 8 ∉ ({0, 4, 7} : Finset ℕ) →
      n ∉ ({1, 2, 5, 10, 13, 25, 37, 58, 85, 130} : Finset ℕ) →
        0 < a n := by
  sorry

end OMA.S_oeis_a223730
