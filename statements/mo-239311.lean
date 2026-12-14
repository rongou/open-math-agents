import Mathlib.Analysis.Complex.Basic

/-!
# In (ℝ⁴, ω_std) is positive symplectic area enough to guarantee a pseudoholomorphic disc representative?

Source: https://mathoverflow.net/questions/239311
Credit: @yhay81

The question asks about representing classes `α ∈ π₂(ℝ⁴, L)` of positive symplectic
area by pseudoholomorphic discs with boundary on a product torus `L = a S¹ × b S¹ ⊂ ℂ²`.
Part 2 of the accepted answer gives the explicit symplectic embedding
`f : ℂ → ℂ × ℂ`, `f(z) = (a z̄, b z)` for `b > a > 0`, which maps the unit circle
`S¹` onto `a S¹ × b S¹` (in homology class `(-1, 1)`) and pulls back the standard
symplectic form `ω_std` on `ℂ²` to `(b² - a²) ω_ℂ` (strictly positive symplectic area).

We formalize `f`, the standard symplectic forms `ω_ℂ(u, v) = Im(ū v)` on `ℂ` and
`ω_std((u₁, u₂), (v₁, v₂)) = ω_ℂ(u₁, v₁) + ω_ℂ(u₂, v₂)` on `ℂ × ℂ`, and prove that
for all `0 < a < b`:
1. `f` is injective;
2. `‖z‖ = 1 → ‖(f z).1‖ = a ∧ ‖(f z).2‖ = b` (boundary maps to `a S¹ × b S¹`);
3. `ω_std (f u) (f v) = (b² - a²) * ω_ℂ u v` for all `u, v : ℂ`, with `b² - a² > 0`.
-/

namespace OMA.S_mo_239311

/-- Standard symplectic form `ω_ℂ(u, v) = Im(ū v)` on `ℂ`. -/
def omegaC (u v : ℂ) : ℝ := (starRingEnd ℂ u * v).im

/-- Standard symplectic form on `ℂ² = ℂ × ℂ`. -/
def omegaStd (u v : ℂ × ℂ) : ℝ := omegaC u.1 v.1 + omegaC u.2 v.2

/-- Explicit symplectic disc map `f(z) = (a z̄, b z)` into `ℂ × ℂ`. -/
def discMap (a b : ℝ) (z : ℂ) : ℂ × ℂ :=
  ((a : ℂ) * starRingEnd ℂ z, (b : ℂ) * z)

theorem main :
    ∀ a b : ℝ, 0 < a → a < b →
      Function.Injective (discMap a b) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖(discMap a b z).1‖ = a ∧ ‖(discMap a b z).2‖ = b) ∧
      (∀ u v : ℂ, omegaStd (discMap a b u) (discMap a b v) = (b ^ 2 - a ^ 2) * omegaC u v) ∧
      0 < b ^ 2 - a ^ 2 := by
  sorry

end OMA.S_mo_239311
