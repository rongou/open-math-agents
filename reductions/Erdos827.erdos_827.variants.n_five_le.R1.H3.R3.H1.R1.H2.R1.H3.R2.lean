import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3
-- Credit: @dennisjtaylor

/-! # Erdős 827, the dense-radii step: a rich rectangular conic or none

A rectangular conic (a rectangular hyperbola or a pair of perpendicular lines) is the zero set of
`A (x² - y²) + 2 B x y + D x + E y + F` with `(A, B) ≠ 0`. Its centre is
`c = (-(A D + B E), A E - B D) / (2 (A² + B²))`, and two points `p`, `q` are symmetric about `c`
exactly when `(A² + B²)(p₀ + q₀) + (A D + B E) = 0` and `(A² + B²)(p₁ + q₁) - (A E - B D) = 0`.

* The first hypothesis (rich case): a set in general position containing 13 points on one
  rectangular conic, no two of them symmetric about its centre, has five points with distinct
  circumradii. No bound on the size of the set is assumed.
* The second hypothesis (poor case): the step itself, for the configurations in which every
  such centre-free subset of a rectangular conic has at most 12 points.

The theorem splits on whether a subset of 13 or more such points exists. -/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Rich case: 13 points of a set in general position on one rectangular conic, no two of them
symmetric about its centre, give five points with distinct circumradii. -/
def H1 : Prop := ∀ (X : Finset ℝ²), InGeneralPosition (X : Set ℝ²) →
  ∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) →
  ∀ Z ⊆ X, 13 ≤ Z.card →
  (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
  (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
    (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
    (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- Poor case: the step of `n_five_le.R1.H3.R3.H1.R1.H2.R1` (count, hull, weighted link and fan
inequalities, a vertex with two distinct dense radii) for the 37-point sets in which every subset
of a rectangular conic with no two points symmetric about its centre has at most 12 points. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
    (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
    Z.card ≤ 12) →
  23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
  ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
  (((X.powersetCard 3).filter (fun U => a ∈ U ∧
  ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
  222 + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) →
  778554 ≤ 46 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card +
  ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
  (((X.powersetCard 3).filter (fun U => a ∈ U ∧
  ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1) →
  (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
  (((X.powersetCard 3).filter (fun U => a ∈ U ∧
  ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) +
  18 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 803862 →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
  13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
  13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1.H3 := by
  intro rich poor X size gp count hull energy fan two
  by_cases found : ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y
  · exact found
  · refine poor X size gp ?_ count hull energy fan two
    intro A B D E F hAB Z hZ hcon hsym
    by_contra hbig
    exact found (rich X gp A B D E F hAB Z hZ (by omega) hcon hsym)

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2
