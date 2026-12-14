import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Interpolation inclusion L^{Q_0} ∩ L^{Q_1} ⊆ L^2 for 1 < Q_0 < 2 < Q_1

Source: https://mathoverflow.net/questions/378937 (question body on the unanswered question).
Credit: @yhay81

In the setup of the question, the author takes exponents $1 < Q_0 < 2 < Q_1$ and a function
$\omega \in L^{Q_0}(\mathbb{R}^2) \cap L^{Q_1}(\mathbb{R}^2)$ and deduces that
$\omega \in L^2(\mathbb{R}^2)$ (noting a typo in the post where the inclusion symbol was
written in reverse). This statement formalizes the general $L^p$ interpolation inclusion:
for any measure space $(\alpha, \mu)$ and any real exponents $1 < Q_0 < 2 < Q_1$, every
function $f : \alpha \to \mathbb{R}$ belonging to both $L^{Q_0}(\mu)$ and $L^{Q_1}(\mu)$
belongs to $L^2(\mu)$.

Not stated here: the Biot–Savart kernel $K_2$ on $\mathbb{R}^2$ or the weak divergence and
curl equations for $w = K_2 * \omega$.
-/

namespace OMA.S_mo_378937

open MeasureTheory

/-- If `1 < Q₀ < 2 < Q₁`, then every function in both `L^{Q₀}(μ)` and `L^{Q₁}(μ)` lies in
`L²(μ)`. -/
theorem main :
    ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) (Q₀ Q₁ : ℝ)
      (_ : 1 < Q₀) (_ : Q₀ < 2) (_ : 2 < Q₁) (f : α → ℝ),
      MemLp f (ENNReal.ofReal Q₀) μ → MemLp f (ENNReal.ofReal Q₁) μ →
        MemLp f 2 μ := by
  sorry

end OMA.S_mo_378937
