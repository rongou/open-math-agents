import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Dirac operator zero modes on the 2-torus across the four spin structures

Source: https://mathoverflow.net/questions/333071 (comment 3: for a 2-torus, the Dirac
operator `∂_x + i ∂_y` acting on functions with periodic or antiperiodic boundary
conditions on opposite sides of the fundamental domain can only have a zero mode for
constant functions, which only happens for the doubly periodic case).

The four spin structures on the 2-torus correspond to `(α, β) ∈ {0, 1/2}²`. On the
Fourier mode `exp(2πi ((m + α) x + (n + β) y))` (`(m, n) ∈ ℤ × ℤ`), the eigenvalue of
`∂_x + i ∂_y` is `2πi ((m + α) + i (n + β))`. This eigenvalue vanishes for some
`(m, n) ∈ ℤ × ℤ` if and only if `α = 0 ∧ β = 0`, in which case `(m, n) = (0, 0)` is the
unique zero mode.

Credit: @yhay81

Not stated here: Arf invariants, KO-theory mod 2 indices, or local field representations
of spin structures.
-/

namespace OMA.S_mo_333071

noncomputable def diracEig (α β : ℝ) (m n : ℤ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) * (((m : ℝ) + α : ℂ) + Complex.I * ((n : ℝ) + β : ℂ))

theorem main :
    ∀ (α β : ℝ),
      (α = 0 ∨ α = 1 / 2) →
      (β = 0 ∨ β = 1 / 2) →
      ((∃ m n : ℤ, diracEig α β m n = 0) ↔ α = 0 ∧ β = 0) ∧
      (∀ m n : ℤ, diracEig 0 0 m n = 0 ↔ m = 0 ∧ n = 0) := by
  sorry

end OMA.S_mo_333071
