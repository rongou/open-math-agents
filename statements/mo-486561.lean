import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# General Yamada-Watanabe Theorem on Standard Borel and Separable Banach Spaces

Following Kurtz's and Cherny's measure-theoretic formulation of the Yamada-Watanabe theorem,
the implication from weak existence and pathwise uniqueness to uniqueness in law and strong
existence does not require finite-dimensional Euclidean geometry: it holds for any nonempty
`StandardBorelSpace` $S$ (and in particular for any separable Banach space $E$, including
every separable UMD Banach space).

Given a driving noise space $W$ and a nonempty standard Borel state/path space $S$, a joint
probability measure $\mu$ on $W \times S$ with noise marginal $\nu = \mu.\mathrm{fst}$
disintegrates as $\mu = \nu \otimes_m \mu.\mathrm{condKernel}$. Two solutions $\mu_1, \mu_2$
with common noise marginal $\nu$ admit the conditionally independent coupling
$\nu \otimes_m (\mathrm{Kernel.prod}\ \mu_1.\mathrm{condKernel}\ \mu_2.\mathrm{condKernel})$
on $W \times (S \times S)$. We prove:

1. **Pathwise Uniqueness $\implies$ Uniqueness in Law**: If $\mu_1.\mathrm{fst} = \mu_2.\mathrm{fst}$
   and the conditionally independent coupling assigns measure $0$ to $\{(w, x_1, x_2) \mid x_1 \neq x_2\}$,
   then $\mu_1 = \mu_2$.
2. **Weak Existence + Pathwise Uniqueness $\implies$ Strong Existence**: If a joint probability
   measure $\mu$ on $W \times S$ satisfies self-coupling pathwise uniqueness, then there exists
   a measurable solution map $F : W \to S$ such that $\mu\{(w, x) \mid x \neq F(w)\} = 0$,
   $\mu = \mu.\mathrm{fst}.\mathrm{map}(w \mapsto (w, F(w)))$, and $F$ is unique $\mu.\mathrm{fst}$-a.e.
3. **Separable Banach Space Corollary**: Both (1) and (2) hold automatically when $S = E$ is
   any separable Banach space over $\mathbb{R}$ equipped with its Borel $\sigma$-algebra.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_486561

theorem main :
    (∀ {W S : Type} [MeasurableSpace W] [MeasurableSpace S]
      [StandardBorelSpace S] [Nonempty S]
      (μ₁ μ₂ : Measure (W × S)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      μ₁.fst = μ₂.fst →
      (μ₁.fst ⊗ₘ Kernel.prod μ₁.condKernel μ₂.condKernel)
        {p : W × (S × S) | p.2.1 ≠ p.2.2} = 0 →
      μ₁ = μ₂) ∧
    (∀ {W S : Type} [MeasurableSpace W] [MeasurableSpace S]
      [StandardBorelSpace S] [Nonempty S]
      (μ : Measure (W × S)) [IsProbabilityMeasure μ],
      (μ.fst ⊗ₘ Kernel.prod μ.condKernel μ.condKernel)
        {p : W × (S × S) | p.2.1 ≠ p.2.2} = 0 →
      ∃ F : W → S, Measurable F ∧
        μ {p : W × S | p.2 ≠ F p.1} = 0 ∧
        μ = μ.fst.map (fun w => (w, F w)) ∧
        (∀ F' : W → S, Measurable F' →
          μ = μ.fst.map (fun w => (w, F' w)) → F' =ᵐ[μ.fst] F)) ∧
    (∀ {W E : Type} [MeasurableSpace W]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
      (μ : Measure (W × E)) [IsProbabilityMeasure μ],
      (μ.fst ⊗ₘ Kernel.prod μ.condKernel μ.condKernel)
        {p : W × (E × E) | p.2.1 ≠ p.2.2} = 0 →
      ∃ F : W → E, Measurable F ∧
        μ {p : W × E | p.2 ≠ F p.1} = 0 ∧
        μ = μ.fst.map (fun w => (w, F w))) := by
  sorry

end OMA.S_mo_486561
