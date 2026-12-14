import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Fréchet quadratic barycenter in a real Hilbert space equals the Bochner expectation

Source: https://mathoverflow.net/questions/252945 (question body on the unanswered question).
Credit: @yhay81

In the question, the author compares the expectation $\mathbb{E}\xi = \int x \, dP(x)$ in a
vector space with the quadratic Fréchet barycenter (minimizer of $p \mapsto \int d(p, x)^2 \, dP(x)$)
and its minimum value (analogous to variance). This statement formalizes the exact Hilbert-space
identity: for any probability measure $P$ on a real Hilbert space $H$ with finite second moment
(`MemLp id 2 P`) and Bochner mean $\mu = \int x \, dP(x)$, every $p \in H$ satisfies
$$\int \|p - x\|^2 \, dP(x) = \int \|x - \mu\|^2 \, dP(x) + \|p - \mu\|^2,$$
and consequently $\mu$ is the unique minimizer of $p \mapsto \int \|p - x\|^2 \, dP(x)$.

Not stated here: covariance operators on general Riemannian manifolds or $f$-barycenters for
non-quadratic functions $f$.
-/

namespace OMA.S_mo_252945

open MeasureTheory

/-- For a probability measure `P` on a real Hilbert space `H` with finite second moment and mean
`μ = ∫ x, x ∂P`, the bias-variance identity `∫ ‖p - x‖² ∂P = ∫ ‖x - μ‖² ∂P + ‖p - μ‖²` holds for
all `p : H`, and `μ` is the unique minimizer of the quadratic Fréchet functional. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [MeasurableSpace H] (P : Measure H) [IsProbabilityMeasure P],
      MemLp (id : H → H) 2 P →
        let μ : H := ∫ x, x ∂P
        (∀ p : H, ∫ x, ‖p - x‖ ^ 2 ∂P = (∫ x, ‖x - μ‖ ^ 2 ∂P) + ‖p - μ‖ ^ 2) ∧
        (∀ p : H, (∀ q : H, ∫ x, ‖p - x‖ ^ 2 ∂P ≤ ∫ x, ‖q - x‖ ^ 2 ∂P) ↔ p = μ) := by
  sorry

end OMA.S_mo_252945
