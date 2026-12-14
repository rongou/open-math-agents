import Mathlib

/-!
# Two-terms Euler-Maclaurin formula for concave functions over polytopes

Source: https://mathoverflow.net/questions/483025
Asked by Yee Yao.
Credit: @evnsnclr

For a lattice polytope and a continuous concave function on it, the lattice
sum at mesh 1/k has the ambient volume term of order kⁿ and half the
lattice-normalized boundary term of order kⁿ⁻¹, with error little-o of kⁿ⁻¹.

The sentence defining a lattice polytope by its integer vertices is encoded
using the convex hull of a finite set of integer points. The ambient Lebesgue
measure in the expansion is the product Lebesgue measure on `Fin n → ℝ`.
The convention that P has nonempty interior comes from the displayed formula
using ambient n-dimensional volume and the sentence defining the boundary
measure by facets. The resolution below introduces P as full-dimensional.
For example, a lattice segment in the plane has zero ambient area but its
grid count grows linearly, which its zero-dimensional facets cannot capture.

The sentence defining P_k gives the intersection with the grid scaled by 1/k.
The sequence uses natural k and the value at k = 0 is immaterial to little-o
at infinity. As in the sentence introducing φ, continuity and concavity are
required only on P. An ambient function represents any function on P by extension.

For the sentence defining dσ on each facet, facets are indexed once by their
outward primitive integral supporting equations. Projecting away coordinate j
with a_j ≠ 0 gives a direction lattice of index |a_j| in the integer lattice
of the remaining coordinates. The chart's Lebesgue measure is scaled by
1/|a_j|, so a fundamental domain has mass one as required by the normalization
on A_F ∩ ℤⁿ. The boundary integral is the sum of the facet integrals.
In dimension one the chart has zero coordinates and each endpoint has mass one.

Numerical controls at k = 1, 2, 10, 100, 1000, 10000:
* On the question's triangle with φ = 1, the lattice count was (k + 1)².
  The area is 1 and the normalized edge lengths are 1, 2, 1.
  Subtracting k² + 2k and dividing by k gave exactly 1/k.
* On the same triangle with φ(x,y) = x, the area integral is 1/3 and the
  normalized boundary integral is 1. Subtracting k²/3 + k/2 from the lattice
  sum and dividing by k gave exactly 1/(6k).
* On [0,1] with φ(x) = √x, as in the first comment, subtracting 2k/3 + 1/2
  from the lattice sum gave approximately −0.166667 at k = 1, −0.020372 at
  k = 100 and −0.002075 at k = 10000.

Li, Sheng and Yao prove the convex version for a constant sequence in
Theorem 60, equation (A.2). Apply it to −φ and negate the expansion.
https://arxiv.org/html/2610.05179v2#A1.E2

Not stated here: The last comment asks about avoiding approximation, which
concerns the proof method for the displayed expansion.
-/

namespace OMA.S_mo_483025

open scoped BigOperators
open Asymptotics Filter MeasureTheory

abbrev Point (n : ℕ) := Fin n → ℝ

def latticePoint {n : ℕ} (z : Fin n → ℤ) : Point n :=
  fun i => (z i : ℝ)

def IsLatticePolytope {n : ℕ} (P : Set (Point n)) : Prop :=
  ∃ vertices : Finset (Fin n → ℤ),
    P = convexHull ℝ (latticePoint '' (vertices : Set (Fin n → ℤ)))

def gridPoints {n : ℕ} (P : Set (Point n)) (k : ℕ) : Set (Point n) :=
  P ∩ Set.range (fun z : Fin n → ℤ => (k : ℝ)⁻¹ • latticePoint z)

def normalEval {n : ℕ} (a : Fin n → ℤ) (x : Point n) : ℝ :=
  ∑ i, (a i : ℝ) * x i

def supportingHyperplane {n : ℕ} (a : Fin n → ℤ) (b : ℤ) : Set (Point n) :=
  {x | normalEval a x = (b : ℝ)}

def facet {n : ℕ} (P : Set (Point n)) (a : Fin n → ℤ) (b : ℤ) : Set (Point n) :=
  P ∩ supportingHyperplane a b

def IsFacetEquation {n : ℕ} (P : Set (Point n)) (a : Fin n → ℤ) (b : ℤ) : Prop :=
  (∃ z : Fin n → ℤ, ∑ i, a i * z i = 1) ∧
  (∀ x ∈ P, normalEval a x ≤ (b : ℝ)) ∧
  (affineSpan ℝ (facet P a b) : Set (Point n)) = supportingHyperplane a b

noncomputable def hyperplaneChart {n : ℕ} (a : Fin n → ℤ) (b : ℤ) (j : Fin n)
    (y : {i : Fin n // i ≠ j} → ℝ) : Point n :=
  fun i =>
    if h : i ≠ j then y ⟨i, h⟩
    else ((b : ℝ) - ∑ l : {l : Fin n // l ≠ j}, (a l.val : ℝ) * y l) / (a j : ℝ)

noncomputable def hyperplaneLatticeMeasure {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :
    Measure (Point n) := by
  classical
  exact if h : ∃ j : Fin n, a j ≠ 0 then
    let j := h.choose
    ENNReal.ofReal (|(a j : ℝ)|⁻¹) • Measure.map (hyperplaneChart a b j) volume
  else 0

noncomputable def boundaryIntegral {n : ℕ} (P : Set (Point n)) (f : Point n → ℝ) : ℝ :=
  ∑ᶠ ab : {ab : (Fin n → ℤ) × ℤ // IsFacetEquation P ab.1 ab.2},
    ∫ x in facet P ab.val.1 ab.val.2, f x ∂(hyperplaneLatticeMeasure ab.val.1 ab.val.2)

theorem main :
    ∀ (n : ℕ) (P : Set (Point n)), IsLatticePolytope P → (interior P).Nonempty →
      ∀ (φ : Point n → ℝ), ConcaveOn ℝ P φ → ContinuousOn φ P →
        (fun k : ℕ =>
          (∑ᶠ x : gridPoints P k, φ x) -
            (∫ x in P, φ x) * (k : ℝ) ^ n -
            (1 / 2 : ℝ) * boundaryIntegral P φ * (k : ℝ) ^ ((n : ℤ) - 1))
          =o[atTop] (fun k : ℕ => (k : ℝ) ^ ((n : ℤ) - 1)) := by
  sorry

end OMA.S_mo_483025
