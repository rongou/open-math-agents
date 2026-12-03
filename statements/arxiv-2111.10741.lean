import Mathlib

/-!
# The neighborhood basis of fractional ideals of a local field

Salman Ashraf and Qaiser Jahan, *Dilation Operators in Besov Spaces over Local
Fields*, Section 2.1, properties (i)–(iii) of the fractional ideals Pₖ.
https://arxiv.org/abs/2111.10741

The fractional ideals πᵏD are the closed balls of radii ‖π‖ᵏ around zero, where
D is the ring of integers and π is a uniformizer. They form a decreasing
neighborhood basis, consist of compact open and closed sets, exhaust the
field, and intersect in zero.
-/

namespace OMA.S_arxiv_2111_10741

open Set Filter
open scoped Topology

def fractionalBall {K : Type*} [NormedField K] (π : K) (k : ℤ) : Set K :=
  Metric.closedBall 0 (‖π‖ ^ k)

theorem main : ∀ {K : Type*} [NontriviallyNormedField K] [LocallyCompactSpace K]
    [IsUltrametricDist K] (π : K) (hπ : π ≠ 0) (hsmall : ‖π‖ < 1),
    (𝓝 (0 : K)).HasBasis (fun _ : ℤ => True) (fractionalBall π) ∧
    (∀ k : ℤ, fractionalBall π (k + 1) ⊆ fractionalBall π k) ∧
    (∀ k : ℤ, IsOpen (fractionalBall π k) ∧ IsClosed (fractionalBall π k) ∧
      IsCompact (fractionalBall π k)) ∧
    (⋃ k : ℤ, fractionalBall π k) = univ ∧
    (⋂ k : ℤ, fractionalBall π k) = {0} := by
  sorry

end OMA.S_arxiv_2111_10741
