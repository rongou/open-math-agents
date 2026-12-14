import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# MathOverflow 504074: Many degree `d` nilpotent elements with non-vanishing product

Source: https://mathoverflow.net/questions/504074 (Question 2).

Generalizing MathOverflow 461192 to `k` variables, `m` integer polynomial relations
`f₁, …, fₘ ∈ ℤ[x₁, …, xₖ]`, and nilpotency exponent `d ≥ 2`, consider the quotient ring
`K = (ℤ / nℤ)[x₁, …, xₖ] / ⟨f₁, …, fₘ⟩` and the set `S = {g ∈ K | g ^ d = 0}`.
Question 2 asks whether there exists a finite subset `S' ⊆ S` with non-vanishing product
`∏ g ∈ S', g ≠ 0` whose cardinality strictly exceeds the monomial bound `(d - 1) * (k + 1)`.
-/

namespace OMA.S_mo_504074

/-- The quotient ring `K = (ℤ / nℤ)[x₁, …, xₖ] / ⟨f₁, …, fₘ⟩` defined by integer polynomials `f`. -/
abbrev PolyQuot (n k m : ℕ) (f : Fin m → MvPolynomial (Fin k) ℤ) : Type :=
  MvPolynomial (Fin k) (ZMod n) ⧸
    Ideal.span (Set.range (fun i => MvPolynomial.map (Int.castRingHom (ZMod n)) (f i)))

/-- Question 2 of MathOverflow 504074: there exist positive integers `n, k, m`, an integer `d ≥ 2`,
polynomials `f : Fin m → ℤ[x₁, …, xₖ]`, and a finite subset `S'` of degree-`d` nilpotent elements
in `PolyQuot n k m f` with non-vanishing product and `|S'| > (d - 1) * (k + 1)`
(written without natural-number subtraction as `d * (k + 1) < S'.card + (k + 1)`). -/
theorem main :
    ∃ (n k d m : ℕ) (f : Fin m → MvPolynomial (Fin k) ℤ)
      (S' : Finset (PolyQuot n k m f)),
      1 ≤ n ∧ 1 ≤ k ∧ 2 ≤ d ∧ 1 ≤ m ∧
      (∀ g ∈ S', g ^ d = 0) ∧
      S'.prod id ≠ 0 ∧
      d * (k + 1) < S'.card + (k + 1) := by
  sorry

end OMA.S_mo_504074
