import Mathlib

/-!
# Pure differential privacy of the Laplace mechanism

Elly K. H. Hung and Yi Yu, *Differentially private hypothesis testing in
survival analysis*, Appendix D, Lemma 11 (Laplace mechanism).
https://arxiv.org/abs/2605.16906

The mechanism releases a vector-valued statistic with independent centered
Laplace noise of scale equal to its global L1 sensitivity divided by epsilon.
The joint law is written by its product density, with a Dirac law at zero
scale. Pure differential privacy compares the two laws on every measurable set.
-/

open MeasureTheory
open scoped BigOperators ENNReal

namespace OMA.S_arxiv_2605_16906

noncomputable def l1Dist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i, |x i - y i|

def neighborDistances {D : Type*} {d : ℕ} (adj : D → D → Prop)
    (f : D → Fin d → ℝ) : Set ℝ :=
  insert 0 {r | ∃ x y, adj x y ∧ r = l1Dist (f x) (f y)}

noncomputable def laplaceDensity {d : ℕ} (b : ℝ) (m z : Fin d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * b)⁻¹ ^ d * Real.exp (-l1Dist z m / b))

noncomputable def laplaceRelease {d : ℕ} (b : ℝ) (m : Fin d → ℝ) :
    Measure (Fin d → ℝ) :=
  if b = 0 then Measure.dirac m else volume.withDensity (laplaceDensity b m)

theorem main : ∀ {D : Type*} {d : ℕ} (adj : D → D → Prop) (f : D → Fin d → ℝ)
    (ε : ℝ), 0 < ε → BddAbove (neighborDistances adj f) →
    ∀ x y, adj x y → ∀ s, MeasurableSet s →
      laplaceRelease (sSup (neighborDistances adj f) / ε) (f x) s ≤
        ENNReal.ofReal (Real.exp ε) * laplaceRelease (sSup (neighborDistances adj f) / ε) (f y) s := by
  sorry

end OMA.S_arxiv_2605_16906
