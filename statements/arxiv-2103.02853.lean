import Mathlib

/-!
# Central moments of the Dirichlet distribution (Appendix A)

Source: https://arxiv.org/abs/2103.02853 (Frédéric Ouimet, "A multivariate normal approximation
for the Dirichlet density and some applications"), Appendix A, "Moments of the Dirichlet
distribution".

Let X = (X_1, ..., X_d) ~ Dirichlet(Nα, Nβ) with (α, β) ∈ (0, ∞)^{d+1}. Write
r_i = α_i / (‖α‖₁ + β) and ε_N = 1 / (N‖α‖₁ + Nβ). This bundle formalises:
- Appendix A, first lemma, second-order identity:
  E[(X_i − r_i)(X_j − r_j)] = ε_N r_i (1_{i=j} − r_j) / (1 + ε_N);
- Appendix A, first lemma, third-order identity:
  E[(X_i − r_i)(X_j − r_j)(X_ℓ − r_ℓ)]
    = ε_N² (4 r_i r_j r_ℓ − 2 r_i r_ℓ 1_{i=j} − 2 r_j r_ℓ 1_{i=ℓ} − 2 r_i r_j 1_{j=ℓ} + 2 r_i 1_{i=j=ℓ})
      / ((1 + ε_N)(1 + 2ε_N));
- Appendix A, second lemma, first bound: |E[(X_i − r_i) 1_{X ∈ A}]| ≤ ε_N^{1/2} P(X ∉ A)^{1/2}.
  It is stated for every measurable event E of the underlying space (E = {X ∈ A} is the paper's
  case) and holds for every N > 0, not only for N large enough.

Modelling notes. Mathlib has no Dirichlet distribution. "X ~ Dirichlet(Nα, Nβ)" is encoded by the
facts the paper's proof uses: X is a measurable random vector on a probability space with values
in [0, 1]^d, and its mixed moments of order 1, 2 and 3 are given by the Gamma-function ratios
displayed in the paper's proof (E[X_i] = r_i, E[X_i X_j] and E[X_i X_j X_ℓ] in the paper's closed
form with indicators). N is any positive real number.

Not formalised: the fourth-moment asymptotic E[(X_i − r_i)^4] = 3ε_N² r_i²(1 − r_i)² + O(N^{−3}),
the second bound of the second lemma, and the local limit theorem and its applications.
-/

namespace OMA.S_arxiv_2103_02853

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `‖α‖₁ + β` for positive parameters. -/
noncomputable def tot {d : ℕ} (α : Fin d → ℝ) (β : ℝ) : ℝ := ∑ k, α k + β

/-- The mean `r_i = α_i / (‖α‖₁ + β)`. -/
noncomputable def rr {d : ℕ} (α : Fin d → ℝ) (β : ℝ) (i : Fin d) : ℝ := α i / tot α β

/-- `ε_N = 1 / (N ‖α‖₁ + N β)`. -/
noncomputable def epsN {d : ℕ} (α : Fin d → ℝ) (β N : ℝ) : ℝ := 1 / (N * tot α β)

/-- The vector `X = (X_1, ..., X_d)` has the moments of order up to three of
`Dirichlet(N α, N β)`. -/
def DirichletMoments {d : ℕ} (μ : Measure Ω) (X : Fin d → Ω → ℝ) (α : Fin d → ℝ) (β N : ℝ) :
    Prop :=
  (∀ i, Measurable (X i)) ∧ (∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1) ∧
  (∀ i, ∫ ω, X i ω ∂μ = α i / tot α β) ∧
  (∀ i j, ∫ ω, X i ω * X j ω ∂μ =
    α i * (α j + if i = j then 1 / N else 0) / (tot α β * (tot α β + 1 / N))) ∧
  (∀ i j l, ∫ ω, X i ω * X j ω * X l ω ∂μ =
    (α i + if i = l ∧ i ≠ j then 1 / N else 0) * (α j + if i = j then 1 / N else 0) *
      (α l + (if j = l then 1 / N else 0) + (if i = j ∧ j = l then 1 / N else 0)) /
      (tot α β * (tot α β + 1 / N) * (tot α β + 2 / N)))

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ)
      (X : Fin d → Ω → ℝ) (α : Fin d → ℝ) (β N : ℝ),
      (∀ i, 0 < α i) → 0 < β → 0 < N → DirichletMoments μ X α β N →
      (∀ i j, ∫ ω, (X i ω - rr α β i) * (X j ω - rr α β j) ∂μ =
        epsN α β N * rr α β i * ((if i = j then 1 else 0) - rr α β j) / (1 + epsN α β N)) ∧
      (∀ i j l, ∫ ω, (X i ω - rr α β i) * (X j ω - rr α β j) * (X l ω - rr α β l) ∂μ =
        epsN α β N ^ 2 * (4 * rr α β i * rr α β j * rr α β l
          - 2 * rr α β i * rr α β l * (if i = j then 1 else 0)
          - 2 * rr α β j * rr α β l * (if i = l then 1 else 0)
          - 2 * rr α β i * rr α β j * (if j = l then 1 else 0)
          + 2 * rr α β i * (if i = j ∧ j = l then 1 else 0)) /
        ((1 + epsN α β N) * (1 + 2 * epsN α β N))) ∧
      (∀ i (E : Set Ω), MeasurableSet E →
        |∫ ω in E, (X i ω - rr α β i) ∂μ| ≤ Real.sqrt (epsN α β N) * Real.sqrt (μ.real Eᶜ)) := by
  sorry

end OMA.S_arxiv_2103_02853
