import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Instances.Rat

/-! # Dense curves of Hausdorff dimension 1 and dense rational points of dimension 0 in ℝ²
Source: https://mathoverflow.net/questions/89145
Credit: @yhay81

Addressing the question of whether a curve of Hausdorff dimension $1$ in the plane
must miss some disk (Claim 1 and the subsequent comment discussion):
1. The set of rational points $\mathbb{Q}^2 \subset \mathbb{R}^2$ is dense in $\mathbb{R}^2$
   and has Hausdorff dimension $0$ (and $s$-dimensional Hausdorff measure $0$ for every $s > 0$).
2. There exists a continuous curve $\gamma : \mathbb{R} \to \mathbb{R}^2$ whose image
   $\operatorname{range}(\gamma)$ is dense in $\mathbb{R}^2$ (so no nonempty open disk is
   avoided) and has Hausdorff dimension exactly $1$.
-/
namespace OMA.S_mo_89145

open MeasureTheory

theorem main :
    (let Q2 : Set (ℝ × ℝ) := Set.range (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ)));
      Dense Q2 ∧ dimH Q2 = 0 ∧ ∀ (s : NNReal), 0 < s → Measure.hausdorffMeasure (s : ℝ) Q2 = 0) ∧
    (∃ γ : ℝ → ℝ × ℝ, Continuous γ ∧ Dense (Set.range γ) ∧ dimH (Set.range γ) = 1) := by
  sorry

end OMA.S_mo_89145
