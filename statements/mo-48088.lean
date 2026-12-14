import Mathlib.MeasureTheory.Measure.Prod

namespace OMA.S_mo_48088

/--
In MathOverflow question 48088 ("Unique equilibrium states for systems without specification"),
the first answer asks whether the invariant probability measures of a direct product
$T_1 \times T_2$ of dynamical systems (with $T_2$ uniquely ergodic) are precisely the product
measures $\mu_1 \times \mu_2$, and the subsequent comment disproves this by observing that
for a uniquely ergodic system $(X, T, \mu)$ (such as an irrational circle rotation), the
direct product $T \times T$ admits additional invariant probability measures besides
$\mu \times \mu$.

We prove this generally: for any measurable space $X$, measurable map $T : X \to X$, and
$T$-invariant probability measure $\mu$ having a measurable set $S$ with $0 < \mu(S) < 1$
(i.e. $\mu$ is not a $\{0, 1\}$-valued point mass), the diagonal pushforward
$\nu = (x \mapsto (x, x))_* \mu$ is a $(T \times T)$-invariant probability measure distinct
from the $(T \times T)$-invariant product measure $\mu \times \mu$. In particular, $T \times T$
is never uniquely ergodic.

Credit: @yhay81
-/
theorem main :
    ∀ {X : Type*} [MeasurableSpace X] (T : X → X) (μ : MeasureTheory.Measure X)
      [MeasureTheory.IsProbabilityMeasure μ],
      Measurable T →
      MeasureTheory.Measure.map T μ = μ →
      (∃ S : Set X, MeasurableSet S ∧ 0 < μ S ∧ μ S < 1) →
      ∃ ν : MeasureTheory.Measure (X × X),
        MeasureTheory.IsProbabilityMeasure ν ∧
        MeasureTheory.Measure.map (Prod.map T T) ν = ν ∧
        MeasureTheory.Measure.map (Prod.map T T) (μ.prod μ) = μ.prod μ ∧
        ν ≠ μ.prod μ := by
  sorry

end OMA.S_mo_48088
