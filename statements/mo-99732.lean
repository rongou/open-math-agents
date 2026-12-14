import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Itô's Formula on a bounded Domain

Source: https://mathoverflow.net/questions/99732
Credit: @yhay81

As suggested in Sigurd Angenent's answer, a function `f` on the unit square `[0, 1]^2`
satisfying homogeneous Neumann boundary conditions (`∂_x f = 0` on `x ∈ {0, 1}` and
`∂_y f = 0` on `y ∈ {0, 1}`) and harmonicity `∂_{xx} f + ∂_{yy} f = 0` on `(0, 1)^2` can be
extended to all of `ℝ^2` by iterated even reflection across the faces of the square via the
2-periodic triangle-wave folding map `fold x = |x - 2 * ⌊(x + 1) / 2⌋|`.

We prove that `F x y = f (fold x) (fold y)`:
1. Extends `f` from `[0, 1]^2` and is 2-periodic in both variables (`F (x + 2) y = F x y`,
   `F x (y + 2) = F x y`).
2. Is differentiable in `x` and in `y` at EVERY point `(x, y) ∈ ℝ^2`, with zero partial
   derivatives along all grid lines `x ∈ ℤ` and `y ∈ ℤ`.
3. Preserves harmonicity `∂_{xx} F + ∂_{yy} F = 0` on every open unit square
   `(m, m + 1) × (n, n + 1)` (`m, n : ℤ`).
-/

namespace OMA.S_mo_99732

noncomputable def fold (x : ℝ) : ℝ :=
  |x - 2 * (⌊(x + 1) / 2⌋ : ℝ)|

noncomputable def reflectExt2D (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  f (fold x) (fold y)

theorem main :
    ∀ f : ℝ → ℝ → ℝ,
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (fun t => f t v) u ∧ DifferentiableAt ℝ (fun t => f u t) v) →
      (∀ v ∈ Set.Icc (0 : ℝ) 1,
        deriv (fun t => f t v) 0 = 0 ∧ deriv (fun t => f t v) 1 = 0) →
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        deriv (fun t => f u t) 0 = 0 ∧ deriv (fun t => f u t) 1 = 0) →
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        deriv (fun t => deriv (fun s => f s v) t) u +
        deriv (fun t => deriv (fun s => f u s) t) v = 0) →
      -- (1) Extension & 2-periodicity
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, reflectExt2D f x y = f x y) ∧
      (∀ x y : ℝ, reflectExt2D f (x + 2) y = reflectExt2D f x y ∧
        reflectExt2D f x (y + 2) = reflectExt2D f x y) ∧
      -- (2) Global C^1 differentiability in both variables, vanishing on integer grid lines
      (∀ x y : ℝ,
        DifferentiableAt ℝ (fun t => reflectExt2D f t y) x ∧
        DifferentiableAt ℝ (fun t => reflectExt2D f x t) y) ∧
      (∀ (k : ℤ) (y : ℝ), deriv (fun t => reflectExt2D f t y) k = 0) ∧
      (∀ (x : ℝ) (k : ℤ), deriv (fun t => reflectExt2D f x t) k = 0) ∧
      -- (3) Harmonicity on every reflected open unit square (m, m+1) × (n, n+1)
      (∀ (m n : ℤ) (x y : ℝ),
        (m : ℝ) < x → x < (m : ℝ) + 1 → (n : ℝ) < y → y < (n : ℝ) + 1 →
        deriv (fun t => deriv (fun s => reflectExt2D f s y) t) x +
        deriv (fun t => deriv (fun s => reflectExt2D f x s) t) y = 0) := by
  sorry

end OMA.S_mo_99732
