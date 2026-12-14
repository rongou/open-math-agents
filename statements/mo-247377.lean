import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Monotone.Basic

/-!
# Closed forms and strict monotonicity for the Medium Growing Hierarchy up to ω·2

Source: https://mathoverflow.net/questions/247377 (question body).
Conventions: Following the question's rules `f_0(x) = x + 1`, `f_{λ+n}(x) = f_λ^[n](x)`, and
`f_λ(x) = f_{λ[x]}(x)` with standard fundamental sequences `ω[x] = x` and `(ω·2)[x] = ω + x`,
we define the initial levels `f0`, `fFin n`, `fOmega`, `fOmegaAdd n`, and `fOmegaTwo` on `ℕ`.
This formalizes their exact closed forms (`x + n`, `2 * x`, `2^n * x`, `2^x * x`) and strict
monotonicity (`StrictMono`) on `ℕ`.
Credit: @yhay81

Not stated here: higher transfinite levels above `ω·2` or literature identification of this
modified hierarchy.
-/

namespace OMA.S_mo_247377

/-- Base function `f_0(x) = x + 1`. -/
def f0 (x : ℕ) : ℕ := x + 1

/-- Finite iterate level `f_{0+n}(x) = f_0^[n](x)`. -/
def fFin (n x : ℕ) : ℕ := f0^[n] x

/-- Limit level `f_ω(x) = f_{ω[x]}(x) = f_{0+x}(x)`. -/
def fOmega (x : ℕ) : ℕ := fFin x x

/-- Successor-iterate level `f_{ω+n}(x) = f_ω^[n](x)`. -/
def fOmegaAdd (n x : ℕ) : ℕ := fOmega^[n] x

/-- Limit level `f_{ω·2}(x) = f_{(ω·2)[x]}(x) = f_{ω+x}(x)`. -/
def fOmegaTwo (x : ℕ) : ℕ := fOmegaAdd x x

/-- Closed forms and strict monotonicity for the Medium Growing Hierarchy up to `ω·2`. -/
theorem main :
    (∀ n x : ℕ, fFin n x = x + n) ∧
    (∀ x : ℕ, fOmega x = 2 * x) ∧
    (∀ n x : ℕ, fOmegaAdd n x = 2 ^ n * x) ∧
    (∀ x : ℕ, fOmegaTwo x = 2 ^ x * x) ∧
    (∀ n : ℕ, StrictMono (fFin n)) ∧
    StrictMono fOmega ∧
    (∀ n : ℕ, StrictMono (fOmegaAdd n)) ∧
    StrictMono fOmegaTwo := by
  sorry

end OMA.S_mo_247377
