import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Real.Sqrt

/-!
# Level Set Advection with Extension Velocity

Source: https://mathoverflow.net/questions/214734
Credit: @yhay81

For a level-set function `F : ℝ^d × ℝ → ℝ` evolving under the level-set advection PDE
`∂_t F + V ‖∇F‖ = 0`, we want to maintain the signed-distance normalization `‖∇F‖ = 1`.
Differentiating `(1/2) ‖∇F‖²` in time at a time `t` where `‖∇F(·, t)‖ = 1` everywhere
(assuming equality of mixed space-time partials `∂_t ∂_i F = ∂_i ∂_t F`) yields
`∂_t ((1/2) ‖∇F‖²) = -⟨∇F, ∇V⟩`. Consequently, the signed-distance condition is
infinitesimally preserved (`∂_t ((1/2) ‖∇F‖²) = 0`) if and only if the extension
velocity satisfies the Adalsteinsson-Sethian normal-extension equation `⟨∇F, ∇V⟩ = 0`.
-/

namespace OMA.S_mo_214734

/-- The `i`-th spatial partial derivative `∂_i f(x)` of `f : (Fin d → ℝ) → ℝ`. -/
noncomputable def partialSpace {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  deriv (fun s : ℝ => f (Function.update x i s)) (x i)

/-- Squared Euclidean norm `‖∇F(x, t)‖² = ∑ i, (∂_i F(x, t))²` of the spatial gradient. -/
noncomputable def gradSq {d : ℕ} (F : (Fin d → ℝ) → ℝ → ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin d, (partialSpace (fun y => F y t) x i) ^ 2

/-- Time derivative of `(1/2) ‖∇F‖²` under `∂_t F + V ‖∇F‖ = 0` when `‖∇F(·, t)‖ = 1`,
and equivalence of preservation `∂_t ((1/2) ‖∇F‖²) = 0` with `⟨∇F, ∇V⟩ = 0`. -/
theorem main :
    ∀ {d : ℕ} (F V : (Fin d → ℝ) → ℝ → ℝ) (x : Fin d → ℝ) (t : ℝ),
      (∀ y : Fin d → ℝ, deriv (fun τ => F y τ) t = -V y t * Real.sqrt (gradSq F y t)) →
      (∀ y : Fin d → ℝ, gradSq F y t = 1) →
      (∀ i : Fin d,
        HasDerivAt (fun τ => partialSpace (fun y => F y τ) x i)
          (partialSpace (fun y => deriv (fun τ => F y τ) t) x i) t) →
      (∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ => V (Function.update x i s) t) (x i)) →
      HasDerivAt (fun τ => (1 / 2 : ℝ) * gradSq F x τ)
        (- ∑ i : Fin d, partialSpace (fun y => F y t) x i * partialSpace (fun y => V y t) x i) t ∧
      (deriv (fun τ => (1 / 2 : ℝ) * gradSq F x τ) t = 0 ↔
        ∑ i : Fin d, partialSpace (fun y => F y t) x i * partialSpace (fun y => V y t) x i = 0) := by
  sorry

end OMA.S_mo_214734
