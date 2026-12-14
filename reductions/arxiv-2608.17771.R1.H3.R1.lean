import OMAReductions.R_arxiv_2608_17771_R1
import Mathlib

/-!
# Reduction of step arxiv-2608.17771.R1.H3 (affine largest intersection, degree ≥ 2)

The parent step `H3` of `reductions/arxiv-2608.17771.R1.lean` is the conjunction of

* an attainment statement (the conjectured formula is achieved by some admissible system,
  over every finite field with `q ≥ d + 1`), and
* an upper bound that the paper restricts to two geometric regimes: the complete-intersection
  regime `r = m - k` (r hypersurfaces of degree d meeting in a k-dimensional set) and the
  hypersurface-array regime `k + 1 = m`, which is exactly the Beelen–Datta–Ghorpade
  conjecture (Beelen–Datta–Ghorpade, "Maximum number of rational points of algebraic curves
  and hypersurfaces over a finite field", the k = m - 1 case of the largest-intersection
  problem).

This reduction states the three ingredients separately, so each can be attacked on its own:

* `H1`: attainment. For every finite field K with `q ≥ d + 1` and `2 ≤ d`, `k < m`,
  `m - k ≤ r ≤ C(m + d, d)`, some admissible system of r degree-≤ d polynomials in m
  variables has Krull dimension at most k and exactly `predictedMaximum d m k r q` rational
  common zeros. This is the attainment half of the parent step (published attainment theorem).
* `H2`: the Beelen–Datta–Ghorpade upper bound, the case `k + 1 = m` of the parent's upper
  bound, restated as a stand-alone statement about r hypersurfaces whose zero locus has
  codimension m - 1.
* `H3`: the complete-intersection upper bound, the case `r = m - k` of the parent's upper
  bound: r polynomials of degree d defining a complete intersection of codimension r.

`main` only reassembles the pieces: it instantiates each hypothesis at the same K, d, m, k,
r and splits the parent's disjunction `r = m - k ∨ k + 1 = m` into the two regimes.
-/

namespace OMA.R_arxiv_2608_17771_R1_H3_R1

open OMA.S_arxiv_2608_17771

/-- Attainment (degree ≥ 2): some admissible system realises the predicted maximum of
rational points over every finite field with q ≥ d + 1. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (d m k r : ℕ),
    2 ≤ d → k < m → m - k ≤ r → r ≤ Nat.choose (m + d) d → d + 1 ≤ Fintype.card K →
    ∃ f : Fin r → MvPolynomial (Fin m) K,
      IsAdmissible d k f ∧
      rationalPointCount f = predictedMaximum d m k r (Fintype.card K)

/-- Beelen–Datta–Ghorpade upper bound: the case k + 1 = m, r hypersurfaces of degree ≤ d
whose common zero locus in affine m-space has codimension one. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (d m k r : ℕ),
    2 ≤ d → k + 1 = m → m - k ≤ r → r ≤ Nat.choose (m + d) d → d + 1 ≤ Fintype.card K →
    ∀ f : Fin r → MvPolynomial (Fin m) K,
      IsAdmissible d k f →
      rationalPointCount f ≤ predictedMaximum d m k r (Fintype.card K)

/-- Complete-intersection upper bound: the case r = m - k, r polynomials of degree ≤ d in m
variables defining a complete intersection. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (d m k r : ℕ),
    2 ≤ d → k < m → r = m - k → r ≤ Nat.choose (m + d) d → d + 1 ≤ Fintype.card K →
    ∀ f : Fin r → MvPolynomial (Fin m) K,
      IsAdmissible d k f →
      rationalPointCount f ≤ predictedMaximum d m k r (Fintype.card K)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2608_17771_R1.H3 := by
  intro hattain hbdg hcomplete
  intro K instField instFintype d m k r hd hkm hkr hr hq
  refine ⟨hattain K d m k r hd hkm hkr hr hq, ?_⟩
  intro hor f hf
  rcases hor with hci | hcodim
  · exact hcomplete K d m k r hd hkm hci hr hq f hf
  · exact hbdg K d m k r hd hcodim hkr hr hq f hf

end OMA.R_arxiv_2608_17771_R1_H3_R1