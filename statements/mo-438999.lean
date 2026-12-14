import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# MathOverflow 438999: Local integrability of $\log|f(x)|$ in several variables

If $f(z)$ is an analytic function in a complex neighborhood in $\mathbb{C}^n$ of a real point
$x^0 \in \mathbb{R}^n \subset \mathbb{C}^n$ (not identically zero), then $\log|f(x)|$ is locally
integrable over a neighborhood $U \subset \mathbb{R}^n$ of $x^0$.

As outlined in the problem, after translating $x^0$ to $0$, choosing coordinates so that
$f(0, \dots, 0, x_n) \not\equiv 0$, and applying the Weierstrass preparation theorem, $f$ factors
on a product neighborhood $V \times [-R, R] \subset \mathbb{R}^m \times \mathbb{R}$ ($n = m + 1$)
as
$$f(x', t) = u(x', t) \prod_{j=1}^{d} \bigl(t - \alpha_j(x')\bigr),$$
where $u$ is bounded above and away from $0$ ($0 < c_1 \le |u| \le c_2$) and the roots
$\alpha_j(x') \in \mathbb{C}$ are measurable and uniformly bounded ($|\alpha_j(x')| \le M$).

The main theorem `OMA.S_mo_438999.main` proves directly on Mathlib's `ℝ`, `ℂ`, `Real.log`, and
Lebesgue measure `MeasureTheory.volume` (with zero custom structures):
1. **Uniform 1D integrability and uniform $L^1$ bound**: there is a constant $C \ge 0$ independent
   of $x' \in V$ such that $t \mapsto \log|f(x', t)|$ is Lebesgue integrable on $[-R, R]$ with
   $\int_{-R}^{R} |\log|f(x', t)||\, dt \le C$ for every $x' \in V$.
2. **Multivariable local integrability**: $(x', t) \mapsto \log|f(x', t)|$ is Lebesgue integrable
   on $V \times [-R, R] \subset \mathbb{R}^m \times \mathbb{R}$.
-/

namespace OMA.S_mo_438999

open MeasureTheory Set

/-- **Main Theorem (MathOverflow 438999):**
    Let $f : \mathbb{R}^m \times \mathbb{R} \to \mathbb{C}$ admit a Weierstrass factorization
    $f(x', t) = u(x', t) \prod_{j=1}^{d} (t - \alpha_j(x'))$ on a product neighborhood
    $V \times [-R, R]$ with $V$ measurable of finite volume, $R > 0$, $0 < c_1 \le |u| \le c_2$,
    and measurable roots $|\alpha_j(x')| \le M$. Then:
    1. There exists $C \ge 0$ independent of $x' \in V$ such that $t \mapsto \log \|f(x', t)\|$
       is integrable on $[-R, R]$ with $\int_{[-R, R]} |\log \|f(x', t)\|| \le C$ for all $x' \in V$;
    2. $(x', t) \mapsto \log \|f(x', t)\|$ is integrable on $V \times [-R, R]$. -/
theorem main :
    ∀ (m d : ℕ) (V : Set (Fin m → ℝ)) (R M c₁ c₂ : ℝ)
      (f u : (Fin m → ℝ) × ℝ → ℂ) (α : Fin d → (Fin m → ℝ) → ℂ),
      MeasurableSet V →
      volume V < ⊤ →
      0 < R →
      0 ≤ M →
      0 < c₁ →
      Measurable u →
      (∀ j : Fin d, Measurable (α j)) →
      (∀ p ∈ V ×ˢ Icc (-R) R, c₁ ≤ ‖u p‖ ∧ ‖u p‖ ≤ c₂) →
      (∀ j : Fin d, ∀ x' ∈ V, ‖α j x'‖ ≤ M) →
      (∀ p ∈ V ×ˢ Icc (-R) R,
        f p = u p * ∏ j : Fin d, ((p.2 : ℂ) - α j p.1)) →
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ x' ∈ V,
          IntegrableOn (fun t : ℝ => Real.log ‖f (x', t)‖) (Icc (-R) R) volume ∧
          ∫ t in Icc (-R) R, |Real.log ‖f (x', t)‖| ≤ C) ∧
      IntegrableOn (fun p : (Fin m → ℝ) × ℝ => Real.log ‖f p‖) (V ×ˢ Icc (-R) R) volume := by
  sorry

end OMA.S_mo_438999
