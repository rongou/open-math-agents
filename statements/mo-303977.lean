import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac

/-!
# Basic properties of the 2-Wasserstein distance

Source: https://mathoverflow.net/questions/303977 (question body on the unanswered question).
Credit: @yhay81

The question introduces the 2-Wasserstein distance between probability measures $\mu, \nu$ as
$$W_2(\mu, \nu) = \left(\inf_{\pi \in \Pi(\mu, \nu)} \int \mathrm{dist}(v, w)^2 \, d\pi(v, w)\right)^{1/2},$$
where the infimum ranges over couplings $\pi$ with marginals $\mu$ and $\nu$. This statement
formalizes three basic properties of `wasserstein2` on any second-countable Borel metric space:
1. symmetry: $W_2(\mu, \nu) = W_2(\nu, \mu)$;
2. reflexivity: $W_2(\mu, \mu) = 0$;
3. evaluation on Dirac measures: $W_2(\delta_x, \delta_y) = \mathrm{dist}(x, y)$.

Not stated here: the question's main query on formulas for the $W_2$-distance to the set of
Gaussian densities and its relation to the Boltzmann entropy dissipation rate.
-/

namespace OMA.S_mo_303977

open MeasureTheory

/-- The 2-Wasserstein distance between two measures `μ, ν` on a metric space `X`, defined as the
square root of the infimum of `∫⁻ p, ofReal (dist p.1 p.2 ^ 2) ∂π` over all couplings `π` with
marginals `μ` and `ν`. -/
noncomputable def wasserstein2 {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ENNReal :=
  (sInf {c : ENNReal | ∃ π : Measure (X × X),
    π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
    c = ∫⁻ p : X × X, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂π}) ^ ((1 : ℝ) / 2)

/-- The 2-Wasserstein distance is symmetric, vanishes on the diagonal, and agrees with the
underlying metric on Dirac measures. -/
theorem main :
    ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X],
      (∀ μ ν : Measure X, wasserstein2 μ ν = wasserstein2 ν μ) ∧
      (∀ μ : Measure X, wasserstein2 μ μ = 0) ∧
      (∀ x y : X, wasserstein2 (Measure.dirac x) (Measure.dirac y) = ENNReal.ofReal (dist x y)) := by
  sorry

end OMA.S_mo_303977
