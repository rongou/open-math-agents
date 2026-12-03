import Mathlib

/-!
Source: https://mathoverflow.net/questions/302852

With positive prescribed atom masses and an absolutely continuous source of
bounded support, when is each site the barycentre of the mass transported to
it? A coupling with a finite atomic marginal is a tuple of measures: its i-th
slice records the source mass sent to site i. The slices sum to the source
and their masses are prescribed. The transport cost is the sum of their
squared Euclidean distance integrals. The indices enumerate the distinct
atoms of the discrete measure.

The criterion involves only the sites, masses and source. Look for one real
weight per site and intersect the half-spaces obtained by comparing weighted
squared distances. These explicitly defined power cells must have the given
masses and first moments. Their shared faces have zero source measure.
A MathOverflow answer suggested a Lloyd iteration. The criterion here also
accounts for the prescribed, possibly unequal, masses.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_302852

open MeasureTheory Set

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def feasible {d n : ℕ} (ν : Measure (Space d)) (p : Fin (n+1) → ℝ)
    (P : Fin (n+1) → Measure (Space d)) : Prop :=
  (∑ i, P i) = ν ∧ ∀ i, P i univ = ENNReal.ofReal (p i)

noncomputable def cost {d n : ℕ} (X : Fin (n+1) → Space d)
    (P : Fin (n+1) → Measure (Space d)) : ℝ := ∑ i, ∫ y, ‖y-X i‖^2 ∂P i

def cell {d n : ℕ} (X : Fin (n+1) → Space d) (w : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    Set (Space d) := {y | ∀ j, ‖y-X i‖^2-w i ≤ ‖y-X j‖^2-w j}

theorem main : ∀ (d n : ℕ) (ν : Measure (Space d)) [IsProbabilityMeasure ν],
    ν ≪ volume → (∃ R : ℝ, ∀ᵐ y ∂ν, ‖y‖ ≤ R) →
    ∀ (p : Fin (n+1) → ℝ), (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    ∀ (X : Fin (n+1) → Space d), Function.Injective X →
    ∀ (P : Fin (n+1) → Measure (Space d)), feasible ν p P →
    (∀ Q, feasible ν p Q → cost X P ≤ cost X Q) →
    ((∀ i, (∫ y, y ∂P i) = p i • X i) ↔
      ∃ w : Fin (n+1) → ℝ, ∀ i, ν (cell X w i) = ENNReal.ofReal (p i) ∧
        (∫ y in cell X w i, y ∂ν) = p i • X i) := by
  sorry

end OMA.S_mo_302852
