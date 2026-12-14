import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Sums of Squares Lengths in Coordinate Rings of Plane Curves (MO 331480)

For a plane algebraic curve `C = V(F) ⊆ ℙ²` defined by a homogeneous polynomial
`F ∈ ℝ[x, y, z] = MvPolynomial (Fin 3) ℝ`, let `ℝ[C] = ℝ[x, y, z] / (F)` be its homogeneous
coordinate ring. A degree-`2d` element `h ∈ ℝ[C]` is a sum of `k` squares of degree-`d` forms if
`h = ∑_{i < k} (mk (f i))²` with each `f i` homogeneous of degree `d`.

We establish:
1. Universal Gram-matrix upper bound: for every `F` and `d ≥ 1`, every sum of squares in
   `ℝ[C]_{2d}` is a sum of at most `(d + 2).choose 2` squares.
2. Hilbert-function upper bound for `d ≥ deg(C)`: for every nonzero homogeneous `F` of degree
   `m ≥ 1` and every `d ≥ m`, every sum of squares in `ℝ[C]_{2d}` is a sum of at most
   `(d + 2).choose 2 - (d - m + 2).choose 2` squares (linear in `d`).
3. Ambient exactness in degree `2`: for `F = 0` (`ℝ[x, y, z]`), `p(1) = 3` (upper bound `3`,
   and `x² + y² + z²` is not a sum of `2` squares).
4. Projective line exactness: for `C = V(z)` (`F = X 2`) and every `d ≥ 1`, `p(d) = 2`
   (every sum of squares in `ℝ[x, y]_{2d}` is a sum of `2` squares, and `x^(2d) + y^(2d)`
   is not a single square).
-/

namespace OMA.S_mo_331480

abbrev PlaneCoordRing (F : MvPolynomial (Fin 3) ℝ) : Type :=
  MvPolynomial (Fin 3) ℝ ⧸ Ideal.span ({F} : Set (MvPolynomial (Fin 3) ℝ))

def IsSumOfKSquares (F : MvPolynomial (Fin 3) ℝ) (d k : ℕ) (h : PlaneCoordRing F) : Prop :=
  ∃ f : Fin k → MvPolynomial (Fin 3) ℝ,
    (∀ i, (f i).IsHomogeneous d) ∧
    h = ∑ i : Fin k,
      (Ideal.Quotient.mk (Ideal.span ({F} : Set (MvPolynomial (Fin 3) ℝ))) (f i)) ^ 2

def IsSumOfSquares (F : MvPolynomial (Fin 3) ℝ) (d : ℕ) (h : PlaneCoordRing F) : Prop :=
  ∃ N : ℕ, IsSumOfKSquares F d N h

def PythagorasBound (F : MvPolynomial (Fin 3) ℝ) (d m : ℕ) : Prop :=
  ∀ h : PlaneCoordRing F, IsSumOfSquares F d h → IsSumOfKSquares F d m h

def part1_ambient_pythagoras_upper_bound : Prop :=
  ∀ (F : MvPolynomial (Fin 3) ℝ) (d : ℕ), 1 ≤ d →
    PythagorasBound F d (Nat.choose (d + 2) 2)

def part2_curve_hilbert_pythagoras_upper_bound : Prop :=
  ∀ (F : MvPolynomial (Fin 3) ℝ) (m d : ℕ),
    F ≠ 0 → F.IsHomogeneous m → 1 ≤ m → m ≤ d →
    PythagorasBound F d (Nat.choose (d + 2) 2 - Nat.choose (d - m + 2) 2)

def part3_ambient_deg1_exact_three : Prop :=
  PythagorasBound 0 1 3 ∧ ¬ PythagorasBound 0 1 2

def part4_line_exact_two : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    PythagorasBound (MvPolynomial.X (2 : Fin 3)) d 2 ∧
      ¬ PythagorasBound (MvPolynomial.X (2 : Fin 3)) d 1

theorem main :
    part1_ambient_pythagoras_upper_bound ∧
    part2_curve_hilbert_pythagoras_upper_bound ∧
    part3_ambient_deg1_exact_three ∧
    part4_line_exact_two := by
  sorry

end OMA.S_mo_331480
