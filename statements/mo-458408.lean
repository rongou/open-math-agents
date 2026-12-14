import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Limit of a Distribution via Complexified Lorentzian Quadratic Form (MO-458408)

Formalization of the distributional limit
  (exp(2 i theta) * xi_1^2 + xi_2^2 + ... + xi_{n+1}^2)^(-alpha) -> (Q(xi) - i 0)^(-alpha)
in D'(R^{n+1} \ {0}) as theta -> (-pi / 2)^+, where
  Q(xi) = -xi_1^2 + xi_2^2 + ... + xi_{n+1}^2.

We establish:
1. Open cover of R^{n+1} \ {0} by {xi_1 != 0} and {Q(xi) > 0}, slit-plane
   membership of zForm theta xi for theta in (-pi/2, 0) and xi != 0, and
   exact pointwise boundary limit as theta -> (-pi/2)^+ away from {Q = 0}.
2. Direct dominated-convergence limit for Re(alpha) < 0 on all of R^{n+1},
   and for all alpha in C on {Q(xi) > 0}.
3. Exact k-fold integration-by-parts regularization on {xi_1 != 0} using
   L(phi)(x, y) = -d/dx (phi(x, y) / (2 x)).
4. Full distributional convergence on {xi_1 != 0} for all non-pole complex
   exponents alpha with Re(alpha) < k.
5. Full distributional convergence on {xi_1 != 0} for all positive integer
   exponents alpha = m + 1 via logarithmic primitive regularization w log w - w.
-/

namespace OMA.S_mo_458408

/-- The Lorentzian quadratic form Q(x, y) = -x^2 + sum_j y_j^2 on R x R^n. -/
def lorentzQ {n : ℕ} (ξ : ℝ × (Fin n → ℝ)) : ℝ :=
  -(ξ.1 ^ 2) + ∑ j : Fin n, (ξ.2 j) ^ 2

/-- The complexified quadratic form z_theta(x, y) = exp(2 i theta) x^2 + sum_j y_j^2. -/
noncomputable def zForm {n : ℕ} (θ : ℝ) (ξ : ℝ × (Fin n → ℝ)) : ℂ :=
  Complex.exp (2 * Complex.I * (θ : ℂ)) * ((ξ.1 ^ 2 : ℝ) : ℂ) +
    ((∑ j : Fin n, (ξ.2 j) ^ 2 : ℝ) : ℂ)

/-- The boundary value (t - i 0)^(-alpha) of the principal complex power
approached from the lower half-plane. -/
noncomputable def boundaryPow (α : ℂ) (t : ℝ) : ℂ :=
  if 0 < t then (t : ℂ) ^ (-α)
  else if t < 0 then Complex.exp (Complex.I * Real.pi * α) * ((-t : ℝ) : ℂ) ^ (-α)
  else 0

/-- The boundary value of the logarithmic primitive w * log w - w at t - i 0. -/
noncomputable def boundaryLogPrim (t : ℝ) : ℂ :=
  if 0 < t then (t : ℂ) * Complex.log (t : ℂ) - (t : ℂ)
  else if t < 0 then
    (t : ℂ) * (Complex.log ((-t : ℝ) : ℂ) - Complex.I * Real.pi) - (t : ℂ)
  else 0

/-- The first-order differential operator L(phi)(x, y) = -d/dx (phi(x, y) / (2 x)). -/
noncomputable def regOp {n : ℕ} (φ : ℝ × (Fin n → ℝ) → ℂ) : ℝ × (Fin n → ℝ) → ℂ :=
  fun ξ => -deriv (fun x : ℝ => φ (x, ξ.2) / (2 * (x : ℂ))) ξ.1

/-- C^k compactly supported test functions supported inside {xi_1 != 0}. -/
def IsTestOnNonzeroX {n : ℕ} (k : ℕ) (φ : ℝ × (Fin n → ℝ) → ℂ) : Prop :=
  ContDiff ℝ (k : ℕ) φ ∧ HasCompactSupport φ ∧ ∀ ξ ∈ tsupport φ, ξ.1 ≠ 0

/-- Continuous compactly supported test functions supported inside {Q(xi) > 0}. -/
def IsTestOnPosQ {n : ℕ} (φ : ℝ × (Fin n → ℝ) → ℂ) : Prop :=
  Continuous φ ∧ HasCompactSupport φ ∧ ∀ ξ ∈ tsupport φ, 0 < lorentzQ ξ

theorem main :
    (∀ (n : ℕ),
      (∀ ξ : ℝ × (Fin n → ℝ), ξ ≠ 0 → ξ.1 ≠ 0 ∨ 0 < lorentzQ ξ) ∧
      (∀ θ : ℝ, -Real.pi / 2 < θ → θ < 0 →
        ∀ ξ : ℝ × (Fin n → ℝ), ξ ≠ 0 → zForm θ ξ ∈ Complex.slitPlane) ∧
      (∀ (α : ℂ) (ξ : ℝ × (Fin n → ℝ)), lorentzQ ξ ≠ 0 →
        Filter.Tendsto (fun θ : ℝ => (zForm θ ξ) ^ (-α))
          (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
          (nhds (boundaryPow α (lorentzQ ξ))))) ∧
    (∀ (n : ℕ) (α : ℂ) (φ : ℝ × (Fin n → ℝ) → ℂ),
      (α.re < 0 → Continuous φ → HasCompactSupport φ →
        Filter.Tendsto (fun θ : ℝ => ∫ ξ, (zForm θ ξ) ^ (-α) * φ ξ)
          (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
          (nhds (∫ ξ, boundaryPow α (lorentzQ ξ) * φ ξ))) ∧
      (IsTestOnPosQ φ →
        Filter.Tendsto (fun θ : ℝ => ∫ ξ, (zForm θ ξ) ^ (-α) * φ ξ)
          (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
          (nhds (∫ ξ, boundaryPow α (lorentzQ ξ) * φ ξ)))) ∧
    (∀ (n k : ℕ) (α : ℂ) (θ : ℝ) (φ : ℝ × (Fin n → ℝ) → ℂ),
      -Real.pi / 2 < θ → θ < 0 →
      (∀ j : Fin k, (((j : ℕ) + 1 : ℂ) - α) ≠ 0) →
      IsTestOnNonzeroX k φ →
      ∫ ξ, (zForm θ ξ) ^ (-α) * φ ξ =
        (Complex.exp (-(2 * Complex.I * (k : ℂ) * (θ : ℂ))) /
          ∏ j : Fin k, (((j : ℕ) + 1 : ℂ) - α)) *
        ∫ ξ, (zForm θ ξ) ^ ((k : ℂ) - α) * (regOp^[k] φ) ξ) ∧
    (∀ (n k : ℕ) (α : ℂ) (φ : ℝ × (Fin n → ℝ) → ℂ),
      α.re < (k : ℝ) →
      (∀ j : Fin k, (((j : ℕ) + 1 : ℂ) - α) ≠ 0) →
      IsTestOnNonzeroX k φ →
      Filter.Tendsto (fun θ : ℝ => ∫ ξ, (zForm θ ξ) ^ (-α) * φ ξ)
        (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
        (nhds ((((-1 : ℂ) ^ k) / ∏ j : Fin k, (((j : ℕ) + 1 : ℂ) - α)) *
          ∫ ξ, boundaryPow (α - (k : ℂ)) (lorentzQ ξ) * (regOp^[k] φ) ξ))) ∧
    (∀ (n m : ℕ) (φ : ℝ × (Fin n → ℝ) → ℂ),
      IsTestOnNonzeroX (m + 2) φ →
      Filter.Tendsto (fun θ : ℝ => ∫ ξ, (zForm θ ξ) ^ (-((m + 1 : ℕ) : ℂ)) * φ ξ)
        (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
        (nhds ((((-1 : ℂ) ^ (m + 2)) /
            ∏ j : Fin m, (((j : ℕ) + 1 : ℂ) - ((m + 1 : ℕ) : ℂ))) *
          ∫ ξ, boundaryLogPrim (lorentzQ ξ) * (regOp^[m + 2] φ) ξ))) := by
  sorry

end OMA.S_mo_458408
