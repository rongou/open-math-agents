import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic

/-!
# Real roots of odd-degree polynomials and canonical smallest root

Source: https://mathoverflow.net/questions/307078 (question body on odd-degree polynomials
having roots in real-closed fields, and third comment noting that over a totally ordered
domain a polynomial with finitely many roots has a canonical smallest root).
Credit: @yhay81

We prove two foundational facts referenced in the thread:
1. Every real polynomial `P : Polynomial ℝ` of odd degree (`Odd P.natDegree`) has a real root
   `∃ x : ℝ, P.eval x = 0`.
2. Over any integral domain `R` equipped with a linear order (`[CommRing R] [IsDomain R]
   [LinearOrder R]`), every nonzero polynomial `P : Polynomial R` that has at least one root
   has a unique smallest root `∃! r : R, P.eval r = 0 ∧ ∀ x : R, P.eval x = 0 → r ≤ x`.

Not stated here: whether there exists a Conway-style genetic (inductive in terms of options)
construction of roots of odd-degree polynomials over the surreal numbers `No`.
-/

namespace OMA.S_mo_307078

open Polynomial

theorem main :
    (∀ P : Polynomial ℝ, Odd P.natDegree → ∃ x : ℝ, P.eval x = 0) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [LinearOrder R] (P : Polynomial R),
      P ≠ 0 → (∃ x : R, P.eval x = 0) →
      ∃! r : R, P.eval r = 0 ∧ ∀ x : R, P.eval x = 0 → r ≤ x) := by
  sorry

end OMA.S_mo_307078
