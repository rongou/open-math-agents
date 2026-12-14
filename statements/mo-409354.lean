import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Unique equilibrium and linear instability of a 4D Lorenz-like differential system

Source: https://mathoverflow.net/questions/409354 (question body and final comment by the question author).
Credit: @yhay81

For positive real parameters $k, r, \sigma > 0$ (with $b = 1$), the question studies the
4-dimensional nonlinear differential system
$$\dot{x} = X, \quad \dot{X} = \sigma(Y - X - kx), \quad \dot{Y} = -Y + rX - XZ, \quad \dot{Z} = -Z + XY,$$
and the author remarks in the final comment that $(0, 0, 0, 0)$ is the unique equilibrium and
that whenever $r > 1 + k - k / (\sigma + 1)$, the linearization at $(0, 0, 0, 0)$ has an
eigenvalue $\lambda \in \mathbb{C}$ with $\operatorname{Re}(\lambda) > 0$ (asymptotic
instability). This statement formalizes all three parts:
1. `(0, 0, 0, 0)` is the unique equilibrium of the system;
2. the characteristic determinant $\det(\lambda I - J)$ of the Jacobian $J$ at $(0, 0, 0, 0)$
   equals $(\lambda + 1)(\lambda^3 + (\sigma + 1)\lambda^2 + \sigma(1 + k - r)\lambda + \sigma k)$;
3. whenever $r > 1 + k - k / (\sigma + 1)$, there exists $\lambda \in \mathbb{C}$ with
   $\det(\lambda I - J) = 0$ and $\operatorname{Re}(\lambda) > 0$.

Not stated here: Liouvillian integrability or nonlinear differential Galois theory for the system.
-/

namespace OMA.S_mo_409354

/-- The Jacobian matrix at `(0, 0, 0, 0)` of the 4D system with `b = 1`, viewed over `ℂ`. -/
def jacobianAtZero (k r σ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0;
     -(σ * k : ℂ), -(σ : ℂ), (σ : ℂ), 0;
     0, (r : ℂ), -1, 0;
     0, 0, 0, -1]

/-- For `k, r, σ > 0` (and `b = 1`), `(0, 0, 0, 0)` is the unique equilibrium, the Jacobian at
`0` has characteristic determinant `(λ + 1)(λ³ + (σ + 1)λ² + σ(1 + k - r)λ + σk)`, and
whenever `r > 1 + k - k / (σ + 1)` there is a complex eigenvalue with positive real part. -/
theorem main :
    ∀ k r σ : ℝ, 0 < k → 0 < r → 0 < σ →
      (∀ x X Y Z : ℝ,
        X = 0 ∧ σ * (Y - X - k * x) = 0 ∧ -Y + r * X - X * Z = 0 ∧ -Z + X * Y = 0 ↔
          x = 0 ∧ X = 0 ∧ Y = 0 ∧ Z = 0) ∧
      (∀ lam : ℂ,
        Matrix.det (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - jacobianAtZero k r σ) =
          (lam + 1) * (lam ^ 3 + (σ + 1 : ℂ) * lam ^ 2 +
            (σ * (1 + k - r) : ℂ) * lam + (σ * k : ℂ))) ∧
      (1 + k - k / (σ + 1) < r →
        ∃ lam : ℂ,
          Matrix.det (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - jacobianAtZero k r σ) = 0 ∧
          0 < lam.re) := by
  sorry

end OMA.S_mo_409354
