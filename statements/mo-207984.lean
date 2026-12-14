import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Value of prolate spheroidal wave function at 0

Source: https://mathoverflow.net/questions/207984 (question body: the integral kernel
`sin(2c(x - y)) / (π (x - y))` defining prolate spheroidal wave functions).
Credit: @yhay81

For `c > 0`, we define the prolate spheroidal sinc kernel via its Fourier integral
`sincKernel c x y := (1 / Real.pi) * ∫ t in (-c)..c, Real.cos (2 * t * (x - y))`. We state:
1. Its closed-form evaluation: `sincKernel c x y = 2 * c / Real.pi` if `x = y`, and
   `Real.sin (2 * c * (x - y)) / (Real.pi * (x - y))` if `x ≠ y`.
2. Symmetry: `sincKernel c x y = sincKernel c y x`.
3. Uniform bound: `|sincKernel c x y| ≤ 2 * c / Real.pi`.
4. Positive semidefiniteness: for all `n : ℕ` and `x w : Fin n → ℝ`,
   `0 ≤ ∑ i : Fin n, ∑ j : Fin n, w i * w j * sincKernel c (x i) (x j)`.

Not stated here: the asymptotics of `ψ_0(0)` as `c → ∞` or the spheroidal differential equation
characterization.
-/

namespace OMA.S_mo_207984

/-- The prolate spheroidal sinc kernel `K_c(x, y) = (1 / π) ∫_{-c}^c cos(2 t (x - y)) dt`. -/
noncomputable def sincKernel (c x y : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ t in (-c)..c, Real.cos (2 * t * (x - y))

theorem main :
    ∀ (c : ℝ), 0 < c →
      (∀ x y : ℝ, sincKernel c x y =
        if x = y then 2 * c / Real.pi
        else Real.sin (2 * c * (x - y)) / (Real.pi * (x - y))) ∧
      (∀ x y : ℝ, sincKernel c x y = sincKernel c y x) ∧
      (∀ x y : ℝ, |sincKernel c x y| ≤ 2 * c / Real.pi) ∧
      (∀ (n : ℕ) (x w : Fin n → ℝ),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, w i * w j * sincKernel c (x i) (x j)) := by
  sorry

end OMA.S_mo_207984
