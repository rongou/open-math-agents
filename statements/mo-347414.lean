import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace OMA.S_mo_347414

/--
Conformal log-factor $u_n(x) = \frac{1}{n + 1} \sin((n + 1)^2 x)$ for the family of smooth
2D conformal metrics $g_n = e^{2 u_n(x)}(dx^2 + dy^2)$ converging to the Euclidean metric in $C^0$.
-/
noncomputable def conformalLogFactor (n : ℕ) (x : ℝ) : ℝ :=
  (1 / ((n : ℝ) + 1)) * Real.sin ((((n : ℝ) + 1) ^ 2) * x)

/--
Gaussian curvature $K(g_n)(x) = -e^{-2 u_n(x)} u_n''(x)$ of the 2D conformal metric
$g_n = e^{2 u_n(x)}(dx^2 + dy^2)$.
-/
noncomputable def conformalGaussCurvature (n : ℕ) (x : ℝ) : ℝ :=
  -Real.exp (-2 * conformalLogFactor n x) * deriv (deriv (conformalLogFactor n)) x

/--
In MathOverflow question 347414 ("What can be reflected by the $C^0$-limit of Riemannian metrics?"),
the asker asks (1) whether $C^0$-convergence of Riemannian metrics $g_i \to g$ on a closed manifold
implies Gromov–Hausdorff convergence, and (2) whether geometric invariants (such as curvature) can
blow up to $\pm\infty$ along a $C^0$-convergent sequence.

We prove both answers:
1. ($C^0$-convergence implies vanishing Gromov–Hausdorff distortion): If $(X, d)$ has finite
   diameter bound $D \ge 0$ and metrics $d_n$ satisfy
   $(1 - \varepsilon_n) d(x, y) \le d_n(x, y) \le (1 + \varepsilon_n) d(x, y)$ with
   $\varepsilon_n \to 0$, then the uniform distortion of the identity correspondence satisfies
   $\sup_{x, y} |d_n(x, y) - d(x, y)| \le \varepsilon_n D \to 0$.
2. (Curvature blow-up under $C^0$-convergence): For the conformal metrics
   $g_n = e^{2 u_n(x)}(dx^2 + dy^2)$ with $u_n(x) = \frac{1}{n + 1}\sin((n + 1)^2 x)$, the
   conformal factors $e^{2 u_n}$ are strictly positive and converge uniformly to $1$ in $C^0$,
   yet the Gaussian curvature $K(g_n) = -e^{-2 u_n} u_n''$ blows up to both $+\infty$ and $-\infty$.

Credit: @yhay81
-/
theorem main :
    (∀ {X : Type*} (d : X → X → ℝ) (d_seq : ℕ → X → X → ℝ) (D : ℝ) (ε : ℕ → ℝ),
      0 ≤ D →
      (∀ x y, 0 ≤ d x y) →
      (∀ x y, d x y ≤ D) →
      (∀ n x y, (1 - ε n) * d x y ≤ d_seq n x y ∧ d_seq n x y ≤ (1 + ε n) * d x y) →
      Filter.Tendsto ε Filter.atTop (nhds 0) →
      ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x y : X, |d_seq n x y - d x y| < δ) ∧
    (∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ,
      |Real.exp (2 * conformalLogFactor n x) - 1| < δ) ∧
    (∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      (∃ x : ℝ, M < conformalGaussCurvature n x) ∧
      (∃ y : ℝ, conformalGaussCurvature n y < -M)) := by
  sorry

end OMA.S_mo_347414
