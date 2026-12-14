import Mathlib

/-! # Definable measure preserving isomorphisms of p-adic semialgebraic sets

Source: https://mathoverflow.net/questions/77072

Negative answer, in the stronger form that there need not even be a continuous
surjection. Take the full-dimensional unit polydisc in `ℚ_[p]^n` and delete its
origin. The sup-norm closed unit ball is the product of valuation rings, hence
Macintyre-definable (for odd p, integrality of t is equivalent to 1+p*t² being
a square; for p=2 use 1+8*t²). It is open in the ultrametric topology, so is an
analytic domain of dimension n, while the deleted rational point has dimension
zero. An analytic definable isomorphism with unit Jacobian would in particular
supply the continuous surjection excluded below.
-/
namespace OMA.S_mo_77072

open Set Metric

theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 1 < n →
    let E := Fin n → ℚ_[p]
    let Z := closedBall (0 : E) 1
    ¬ ∃ f : E → E, ContinuousOn f Z ∧ f '' Z = Z \ {0} := by sorry

end OMA.S_mo_77072
