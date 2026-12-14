import OMAStatements.S_mo_258124
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Reduction of mo-258124: split by the number of variables

Credit: @bigdegenenergy

Source: https://mathoverflow.net/questions/258124

Mathematical content.
* H1 (provable now): the case of at most one variable, n ≤ 1. For n = 0 the ring is the
  division ring D, and Gaussian elimination over a division ring writes every invertible
  matrix as a diagonal unit matrix times transvections. For n = 1 the ring is D[t], with t
  central. D[t] is a left and right Euclidean domain, because the leading coefficients are
  units of D. Elementary row operations therefore reduce the first column to (a, 0, …, 0)
  with a a unit. Column operations then clear the first row, and induction on m finishes.
  Moving the diagonal factor to the left uses
  E · diag(u) = diag(u) · E' with E' again a transvection.
* H2 (the open remainder): the same statement when n ≥ 2. Over a noncommutative D this
  is exactly the case not covered by Suslin's stability theorem.

Combination: given n, either n ≤ 1, and H1 applies, or 2 ≤ n, and H2 applies.
-/

namespace OMA.R_mo_258124_R1

open OMA.S_mo_258124

/-- The case of at most one central variable: D or D[t]. These rings are Euclidean. -/
def H1 : Prop :=
  ∀ (D : Type) [DivisionRing D] (n m : ℕ), n ≤ 1 → 3 ≤ m →
    ∀ X : (Matrix (Fin m) (Fin m) (CentralPolynomial D n))ˣ,
      ∃ (d : Fin m → (CentralPolynomial D n)ˣ)
        (factors : List (Matrix (Fin m) (Fin m) (CentralPolynomial D n))),
        (∀ T ∈ factors, ∃ (i j : Fin m) (c : CentralPolynomial D n),
          i ≠ j ∧ T = 1 + Matrix.of (fun a b => if a = i ∧ b = j then c else 0)) ∧
        (X : Matrix (Fin m) (Fin m) (CentralPolynomial D n)) =
          Matrix.diagonal (fun i => (d i : CentralPolynomial D n)) * factors.prod

/-- The open remainder: at least two central variables. -/
def H2 : Prop :=
  ∀ (D : Type) [DivisionRing D] (n m : ℕ), 2 ≤ n → 3 ≤ m →
    ∀ X : (Matrix (Fin m) (Fin m) (CentralPolynomial D n))ˣ,
      ∃ (d : Fin m → (CentralPolynomial D n)ˣ)
        (factors : List (Matrix (Fin m) (Fin m) (CentralPolynomial D n))),
        (∀ T ∈ factors, ∃ (i j : Fin m) (c : CentralPolynomial D n),
          i ≠ j ∧ T = 1 + Matrix.of (fun a b => if a = i ∧ b = j then c else 0)) ∧
        (X : Matrix (Fin m) (Fin m) (CentralPolynomial D n)) =
          Matrix.diagonal (fun i => (d i : CentralPolynomial D n)) * factors.prod

theorem main : H1 → H2 → type_of% @OMA.S_mo_258124.main := by
  intro h1 h2 D _ n m hm X
  rcases Nat.lt_or_ge n 2 with h | h
  · exact h1 D n m (by omega) hm X
  · exact h2 D n m h hm X

end OMA.R_mo_258124_R1
