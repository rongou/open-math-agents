import Mathlib

/-! # Processes Defined by Realizable Higher-Order Operators
https://mathoverflow.net/questions/321623

Use the test-function-algebra definition of pointwise differential order: at x,
order at most n means annihilating the (n+1)st power of the ideal of functions
vanishing at x. In smooth coordinates these products test the Taylor coefficients
(e.g. products of centered coordinate functions, localized if needed).
The test algebra can consist of bounded smooth functions. No assumption about
polynomials belonging to the domain is needed.
-/
namespace OMA.S_mo_321623
open Set

def orderAt {S : Type*} (A : Subalgebra ℝ (S → ℝ)) (L : A →ₗ[ℝ] ℝ) (x : S) (n : ℕ) : Prop :=
  ∀ l : List A, n < l.length → (∀ f ∈ l, (f : S → ℝ) x = 0) → L l.prod = 0

theorem main : ∀ (S : Type*) (A : Subalgebra ℝ (S → ℝ)) (P : ℝ → A → S → ℝ)
    (L : S → A →ₗ[ℝ] ℝ), (∀ t > 0, ∀ f : A, (∀ x, 0 ≤ (f : S → ℝ) x) → ∀ x, 0 ≤ P t f x) →
    (∀ f x, P 0 f x = (f : S → ℝ) x) →
    (∀ f x, HasDerivWithinAt (fun t => P t f x) (L x f) (Ici 0) 0) →
    ∀ x, (∃ n, orderAt A (L x) x n) → orderAt A (L x) x 2 := by sorry
end OMA.S_mo_321623
