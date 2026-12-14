import Mathlib

/-!
# Number of degree d curves passing through d points in the projective plane over a finite field

Source: https://mathoverflow.net/questions/332079
Credit: @marcusbuffett
-/

namespace OMA.S_mo_332079

open scoped BigOperators

open Polynomial

/-- The coefficients of the degree-`d` monomials divisible by the third coordinate.
The two indices encode the third coordinate's exponent minus one, and the second
coordinate's exponent. The first coordinate completes their total degree to `d`. -/
abbrev OffLine (d : ℕ) := Σ j : Fin d, Fin (d - j.val)

/-- Evaluation at the affine chart of the chosen line. -/
noncomputable def evalPoints (K : Type) [Field K] (s : Finset K) (b : ℕ) :
    degreeLT K b →ₗ[K] (s → K) :=
  LinearMap.pi fun x : s => (leval x.val).comp (degreeLT K b).subtype

/-- Choose coordinates making the line the vanishing set of the third coordinate.
On that line the homogeneous restriction corresponds to a univariate polynomial of
degree at most `d`. If infinity is among the prescribed points, its coefficient
of degree `d` vanishes. The remaining incidences are ordinary evaluations. -/
abbrev CurveForms (K : Type) [Field K] (d : ℕ) (s : Finset K) (infinity : Bool) :=
  (OffLine d → K) × LinearMap.ker (evalPoints K s (d + 1 - infinity.toNat))

/-- Count degree-`d` plane curves up to scalar, allowing reducible curves, through
any collection of rational points on a line. The point at infinity may be
included in addition to the finite coordinates in `s`. -/
theorem main :
    ∀ (K : Type) [Field K] [Finite K] (d : ℕ) (s : Finset K) (infinity : Bool),
      Nat.card (Projectivization K (CurveForms K d s infinity)) =
        (Nat.card K ^ ((d + 1).choose 2 + (d + 1 - (s.card + infinity.toNat))) - 1) /
          (Nat.card K - 1) := by sorry

end OMA.S_mo_332079
