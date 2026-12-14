import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Two-Dimensional Helmholtz Green's Function

This file formalizes the mathematical analysis of MathOverflow question 422244
(What's going on with the two-dimensional Helmholtz equation?):

1. Exact 3D elementary outgoing Green's function `G_3(r) = exp(i * kappa * r) / (4 * pi * r)`:
   satisfies the radial 3D Helmholtz equation `G_3'' + (2/r) G_3' + kappa^2 G_3 = 0` on `r > 0`,
   the 3D Dirac flux normalization `-4 * pi * r^2 * G_3'(r) -> 1` as `r -> 0+`, and the 3D
   Sommerfeld radiation condition `r * (G_3'(r) - i * kappa * G_3(r)) -> 0` as `r -> +infty`.
2. Liouville reduction and non-elementarity in 2D: the centrifugal term `(n - 1)(n - 3) / 4`
   vanishes in 3D (`n = 3`) but equals `-1/4` in 2D (`n = 2`), so the elementary 2D ansatz
   `c * exp(i * kappa * r) / sqrt(r)` (`c != 0`) fails the 2D radial Helmholtz equation with
   exact nonzero residual `(1 / (4 * r^2)) * u(r)` for all `r > 0`.
3. 2D Laplace Green's function `G_{2,0}(r) = -log(r) / (2 * pi)` and the near-field Hankel
   profile `(i / 4) * (1 + i * (2 / pi) * (log(kappa * r / 2) + gamma))`: both satisfy the
   exact 2D Dirac flux normalization `-2 * pi * r * G'(r) = 1` on `r > 0`.
4. Exact Bessel-Neumann Frobenius series recurrences for `J_0` and `Y_0` (hence `H_0^(1) = J_0 + i Y_0`):
   `(2m + 2)^2 * a_{m+1} + a_m = 0`, `(2m + 2)^2 * b_{m+1} + b_m + 2 * (2m + 2) * a_{m+1} = 0`,
   together with geometric decay bounds `|a_m| <= 1 / 4^m` and `|b_m| <= m / 4^m`.
5. Exact 2D Sommerfeld radiation condition: the outgoing 2D profile `c * exp(i * kappa * r) / sqrt(r)`
   satisfies `sqrt(r) * (u'(r) - i * kappa * u(r)) -> 0` as `r -> +infty`, whereas the incoming
   profile `c * exp(-i * kappa * r) / sqrt(r)` (`c != 0`, `kappa > 0`) violates it with norm
   eventually bounded below by `kappa * ‖c‖ > 0`.
-/

namespace OMA.S_mo_422244

/-- The 3D outgoing Helmholtz Green's function `G_3(r) = exp(i * kappa * r) / (4 * pi * r)`. -/
noncomputable def green3D (κ r : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) / (4 * (Real.pi : ℂ) * (r : ℂ))

/-- The 2D Laplace Green's function `G_{2,0}(r) = -log(r) / (2 * pi)`. -/
noncomputable def green2DLaplace (r : ℝ) : ℝ :=
  -(Real.log r) / (2 * Real.pi)

/-- The 2D outgoing far-field profile `c * exp(i * kappa * r) / sqrt(r)`. -/
noncomputable def green2DFar (κ : ℝ) (c : ℂ) (r : ℝ) : ℂ :=
  c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) / ((Real.sqrt r : ℝ) : ℂ)

/-- Power-series coefficient `a_m = (-1)^m / (4^m * (m!)^2)` of the Bessel function `J_0`. -/
noncomputable def besselJ0Coeff : ℕ → ℝ
  | 0 => 1
  | m + 1 => -(besselJ0Coeff m) / (4 * ((m + 1 : ℕ) : ℝ) ^ 2)

/-- The `m`-th harmonic number `H_m = sum_{j=1}^m 1/j`. -/
noncomputable def harmonicNum : ℕ → ℝ
  | 0 => 0
  | m + 1 => harmonicNum m + 1 / ((m + 1 : ℕ) : ℝ)

/-- Power-series coefficient `b_m = -a_m * H_m` of the regular part of the Neumann function `Y_0`. -/
noncomputable def neumannS0Coeff (m : ℕ) : ℝ :=
  -(besselJ0Coeff m) * harmonicNum m

/-- Leading near-field profile of the 2D Helmholtz Green's function `(i/4) * H_0^(1)(kappa * r)`. -/
noncomputable def hankelLead2D (κ γ r : ℝ) : ℂ :=
  (Complex.I / 4) *
    ((1 : ℂ) + Complex.I * (((2 / Real.pi) * (Real.log (κ * r / 2) + γ) : ℝ) : ℂ))

/-- Main theorem comparing the 2D and 3D Helmholtz Green's functions, establishing the
Liouville obstruction to an elementary 2D formula, the exact Bessel-Neumann Frobenius
construction of `(i/4) * H_0^(1)(kappa * r)`, its 2D Dirac flux normalization, and the
2D Sommerfeld radiation condition. -/
theorem main :
    (∀ (κ : ℝ),
      ∃ (dG3 d2G3 : ℝ → ℂ),
        (∀ r : ℝ, 0 < r →
          HasDerivAt (green3D κ) (dG3 r) r ∧
          HasDerivAt dG3 (d2G3 r) r ∧
          d2G3 r + (2 / (r : ℂ)) * dG3 r + ((κ ^ 2 : ℝ) : ℂ) * green3D κ r = 0) ∧
        Filter.Tendsto (fun r : ℝ => -(4 * (Real.pi : ℂ) * ((r ^ 2 : ℝ) : ℂ)) * dG3 r)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
        Filter.Tendsto (fun r : ℝ => (r : ℂ) * (dG3 r - Complex.I * (κ : ℂ) * green3D κ r))
          Filter.atTop (nhds 0)) ∧
    (((3 - 1 : ℝ) * (3 - 3) / 4 = 0 ∧ (2 - 1 : ℝ) * (2 - 3) / 4 = -(1 / 4 : ℝ)) ∧
     (∀ (κ : ℝ) (c : ℂ), c ≠ 0 →
      ∃ (dF d2F : ℝ → ℂ),
        ∀ r : ℝ, 0 < r →
          HasDerivAt (green2DFar κ c) (dF r) r ∧
          HasDerivAt dF (d2F r) r ∧
          d2F r + (1 / (r : ℂ)) * dF r + ((κ ^ 2 : ℝ) : ℂ) * green2DFar κ c r =
            (1 / (4 * ((r ^ 2 : ℝ) : ℂ))) * green2DFar κ c r ∧
          d2F r + (1 / (r : ℂ)) * dF r + ((κ ^ 2 : ℝ) : ℂ) * green2DFar κ c r ≠ 0)) ∧
    ((∀ r : ℝ, 0 < r →
        HasDerivAt green2DLaplace (-(1 / (2 * Real.pi * r))) r ∧
        HasDerivAt (fun x => -(1 / (2 * Real.pi * x))) (1 / (2 * Real.pi * r ^ 2)) r ∧
        (1 / (2 * Real.pi * r ^ 2)) + (1 / r) * (-(1 / (2 * Real.pi * r))) = 0 ∧
        -(2 * Real.pi * r) * (-(1 / (2 * Real.pi * r))) = 1) ∧
     (∀ (κ γ r : ℝ), 0 < κ → 0 < r →
        ∃ dH : ℂ,
          HasDerivAt (hankelLead2D κ γ) dH r ∧
          -(2 * (Real.pi : ℂ) * (r : ℂ)) * dH = 1)) ∧
    (∀ m : ℕ,
      (((2 * m + 2 : ℕ) : ℝ) ^ 2 * besselJ0Coeff (m + 1) + besselJ0Coeff m = 0) ∧
      (((2 * m + 2 : ℕ) : ℝ) ^ 2 * neumannS0Coeff (m + 1) + neumannS0Coeff m +
        2 * ((2 * m + 2 : ℕ) : ℝ) * besselJ0Coeff (m + 1) = 0) ∧
      |besselJ0Coeff m| ≤ 1 / (4 : ℝ) ^ m ∧
      |neumannS0Coeff m| ≤ (m : ℝ) / (4 : ℝ) ^ m) ∧
    (∀ (κ : ℝ) (c : ℂ), 0 < κ →
      ∃ (dOut dIn : ℝ → ℂ),
        (∀ r : ℝ, 0 < r →
          HasDerivAt (green2DFar κ c) (dOut r) r ∧
          HasDerivAt (green2DFar (-κ) c) (dIn r) r) ∧
        Filter.Tendsto
          (fun r : ℝ => ((Real.sqrt r : ℝ) : ℂ) *
            (dOut r - Complex.I * (κ : ℂ) * green2DFar κ c r))
          Filter.atTop (nhds 0) ∧
        (c ≠ 0 → ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R ≤ r →
          κ * ‖c‖ ≤ ‖((Real.sqrt r : ℝ) : ℂ) *
            (dIn r - Complex.I * (κ : ℂ) * green2DFar (-κ) c r)‖)) := by
  sorry

end OMA.S_mo_422244
