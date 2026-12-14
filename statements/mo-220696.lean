import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OMA.S_mo_220696

/--
Weighted $L^p(\mathbb{R}; \mu)$ energy functional $\int_{\mathbb{R}} ((1 + x^2)^{\mu/2} |f(x)|)^p\,dx$
as an extended nonnegative real (`ENNReal`), corresponding to the polynomial weight
$(1 + |x|^2)^{\mu/2}$ in MathOverflow question 220696.
-/
noncomputable def weightedLpEnergy (p μ : ℝ) (f : ℝ → ℝ) : ENNReal :=
  ∫⁻ x : ℝ, ENNReal.ofReal (((1 + x ^ 2) ^ (μ / 2) * |f x|) ^ p)

/--
In MathOverflow question 220696 ("Embeddings between weighted Besov spaces"), the asker asks
for embedding conditions from $B_{p_1, q_1}^{s_1}(\mathbb{R}^d; \mu_1)$ into
$B_{p_2, q_2}^{s_2}(\mathbb{R}^d; \mu_2)$ when $p_1 > p_2$, and guesses—inspired by
weighted $L^p$-spaces—that the non-strict weight condition
$\mu_2 \le \mu_1 - d(1/p_2 - 1/p_1)$ suffices.

We establish the sharp threshold for the $1$-dimensional weighted $L^p(\mathbb{R}; \mu)$
model ($0 < p_2 < p_1$, $\mu_1, \mu_2 \in \mathbb{R}$):
1. (Strict inequality suffices): Whenever $\mu_2 < \mu_1 - (1/p_2 - 1/p_1)$, there exists a
   finite constant $C \in [0, \infty)$ such that for every measurable $f : \mathbb{R} \to \mathbb{R}$,
   $\|f\|_{L^{p_2}(\mathbb{R}; \mu_2)} \le C \|f\|_{L^{p_1}(\mathbb{R}; \mu_1)}$, expressed via
   `weightedLpEnergy`.
2. (Endpoint fails): At the exact non-strict endpoint $\mu_2 = \mu_1 - (1/p_2 - 1/p_1)$, the
   embedding fails: there exists a measurable function $f : \mathbb{R} \to \mathbb{R}$ with
   finite $L^{p_1}(\mathbb{R}; \mu_1)$ energy and infinite $L^{p_2}(\mathbb{R}; \mu_2)$ energy.

Credit: @yhay81
-/
theorem main :
    (∀ (p₁ p₂ μ₁ μ₂ : ℝ), 0 < p₂ → p₂ < p₁ → μ₂ < μ₁ - (1 / p₂ - 1 / p₁) →
      ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ f : ℝ → ℝ, Measurable f →
        (weightedLpEnergy p₂ μ₂ f) ^ (1 / p₂) ≤ C * (weightedLpEnergy p₁ μ₁ f) ^ (1 / p₁)) ∧
    (∀ (p₁ p₂ μ₁ : ℝ), 0 < p₂ → p₂ < p₁ →
      ∃ f : ℝ → ℝ, Measurable f ∧
        weightedLpEnergy p₁ μ₁ f ≠ ⊤ ∧
        weightedLpEnergy p₂ (μ₁ - (1 / p₂ - 1 / p₁)) f = ⊤) := by
  sorry

end OMA.S_mo_220696
