import Mathlib
open MeasureTheory
namespace OMA.S_mo_220498
/-- Steklov averages in PDE: what to do when we have time-dependent elliptic operator.
Source: https://mathoverflow.net/questions/220498

Modified Steklov equation in the weak-space formulation. E is the energy space,
F the space in which the evolution equation holds (e.g. its dual), and j is the
embedding. The evolution equation is assumed in integrated form; no classical
time derivative is assumed. The derivative of the averaged trajectory equals
the averaged forcing minus the frozen elliptic term minus a commutator term.
Thus one must average A(s)u(s), not commute A(t) through the average. -/
theorem main : ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (j : E →L[ℝ] F) (A : ℝ → (E →L[ℝ] F)) (u : ℝ → E) (f : ℝ → F),
    Continuous (fun s => j (u s)) →
    (∀ a b, IntervalIntegrable u volume a b) →
    (∀ a b, IntervalIntegrable (fun s => A s (u s)) volume a b) →
    (∀ a b, IntervalIntegrable f volume a b) →
    (∀ a b, j (u b) - j (u a) =
      (∫ s in a..b, f s) - (∫ s in a..b, A s (u s))) →
    ∀ t h : ℝ, 0 < h →
    HasDerivAt (fun r => h⁻¹ • (∫ s in r..r+h, j (u s)))
      (h⁻¹ • (∫ s in t..t+h, f s) -
        A t (h⁻¹ • (∫ s in t..t+h, u s)) -
        h⁻¹ • (∫ s in t..t+h, (A s - A t) (u s))) t := by
  sorry
end OMA.S_mo_220498
