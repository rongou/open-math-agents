import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Flow-invariant measurable functions are almost everywhere constant when the time-1 map is ergodic

Source: https://mathoverflow.net/questions/339510 (answer 1).
Credit: @yhay81

In the context of an autonomous flow $\varphi : \mathbb{R} \times X \to X$ preserving a measure
$\mu$, the answer notes that since Lyapunov exponents are flow-invariant, in the ergodic case
they are almost everywhere constant. Here we state this ergodic invariance fact for any
measurable space $(X, \mu)$, any flow $\varphi : \mathbb{R} \to X \to X$ whose time-1 map
$\varphi(1)$ is ergodic with respect to $\mu$, and any measurable flow-invariant function
$f : X \to \mathbb{R}$: there exists $c \in \mathbb{R}$ such that $f(x) = c$ for $\mu$-almost
every $x \in X$.

Not stated here: Oseledets's and Furstenberg–Kesten's theorems on the existence and regularity
of Lyapunov exponents.
-/

namespace OMA.S_mo_339510

theorem main :
    ∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X)
      (φ : ℝ → X → X) (f : X → ℝ),
      Ergodic (φ 1) μ →
      Measurable f →
      (∀ t : ℝ, ∀ x : X, f (φ t x) = f x) →
      ∃ c : ℝ, ∀ᵐ x ∂μ, f x = c := by
  sorry

end OMA.S_mo_339510
