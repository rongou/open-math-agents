import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace OMA.S_mo_282001

/--
In MathOverflow question 282001 ("Elliptic regularity for Robin boundary conditions"),
the asker asks about a priori estimates and boundary regularity for solutions of a
constant-coefficient elliptic PDE with Robin boundary conditions
$a \frac{\partial u}{\partial n} + b u = g$.

We formalize the 1D model elliptic boundary value problem $-u'' + c u = f$ on $[0, 1]$
with outward-normal Robin boundary conditions $-a u'(0) + b u(0) = g_0$ and
$a u'(1) + b u(1) = g_1$ (for $a > 0$, $b > 0$, $c \ge 0$):
1. Exact Robin energy identity:
   $$\int_0^1 (u')^2 + c \int_0^1 u^2 + \frac{b}{a}\bigl(u(0)^2 + u(1)^2\bigr)
     = \int_0^1 f u + \frac{1}{a}\bigl(g_0 u(0) + g_1 u(1)\bigr).$$
2. Uniqueness of solutions: if $f = 0$ on $[0, 1]$ and $g_0 = g_1 = 0$, then $u = 0$ on $[0, 1]$.
3. A priori boundary-data energy estimate (Young's inequality) and $C^2$ regularity bound:
   $\int_0^1 (u')^2 + c \int_0^1 u^2 + \frac{b}{2 a}(u(0)^2 + u(1)^2)
     \le \int_0^1 f u + \frac{1}{2 a b}(g_0^2 + g_1^2)$
   and $|u''(x)| \le |f(x)| + c |u(x)|$ for all $x \in [0, 1]$.

Credit: @yhay81
-/
theorem main :
    ∀ (u f : ℝ → ℝ) (a b c g₀ g₁ : ℝ),
      0 < a → 0 < b → 0 ≤ c →
      ContDiff ℝ 2 u →
      Continuous f →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, -deriv (deriv u) x + c * u x = f x) →
      -a * deriv u 0 + b * u 0 = g₀ →
      a * deriv u 1 + b * u 1 = g₁ →
      ((∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) +
        c * (∫ x in (0 : ℝ)..1, (u x) ^ 2) +
        (b / a) * ((u 0) ^ 2 + (u 1) ^ 2) =
        (∫ x in (0 : ℝ)..1, f x * u x) + (1 / a) * (g₀ * u 0 + g₁ * u 1)) ∧
      ((∀ x ∈ Set.Icc (0 : ℝ) 1, f x = 0) → g₀ = 0 → g₁ = 0 →
        ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = 0) ∧
      ((∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) +
        c * (∫ x in (0 : ℝ)..1, (u x) ^ 2) +
        (b / (2 * a)) * ((u 0) ^ 2 + (u 1) ^ 2) ≤
        (∫ x in (0 : ℝ)..1, f x * u x) + (1 / (2 * a * b)) * (g₀ ^ 2 + g₁ ^ 2)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv u) x| ≤ |f x| + c * |u x|) := by
  sorry

end OMA.S_mo_282001
