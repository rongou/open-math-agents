import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Reversing Euclidean distances of a finite configuration by one linear transformation

Source: https://mathoverflow.net/questions/279670
Credit: @davidNbreslauer

Strict decrease is imposed on nonnegative distances. A constant profile and the zero
linear map solve the weakly decreasing version. For a generic configuration we use both
an open dense set and Lebesgue-almost every ordered configuration. Obstructions are
open sets of distinct points, available inside every positive-radius ball about zero.
Only distances between different labels in the input set are prescribed.
-/

namespace OMA.S_mo_279670

open MeasureTheory Set

abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

def realizes {N K : ℕ} (M : ℕ) (p : Fin K → Space N) (f : ℝ → ℝ) : Prop :=
  ∃ T : Space N →ₗ[ℝ] Space M,
    ∀ i j, i ≠ j → dist (T (p i)) (T (p j)) = f (dist (p i) (p j))

/-- One distance profile independent of the configuration and of both ambient dimensions. -/
noncomputable def profile (K : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (1 + 1 / ((K : ℝ) * (1 + t^2)))

theorem main : ∀ N M K : ℕ, 0 < N → N < M →
    (K ≤ 1 → ∀ (p : Fin K → Space N) (f : ℝ → ℝ), realizes M p f) ∧
    (2 ≤ K → K ≤ N + 1 →
      StrictAntiOn (profile K) (Ici 0) ∧
      (∀ p : Fin K → Space N, AffineIndependent ℝ p → realizes M p (profile K)) ∧
      IsOpen {p : Fin K → Space N | AffineIndependent ℝ p} ∧
      Dense {p : Fin K → Space N | AffineIndependent ℝ p} ∧
      (∀ᵐ p : Fin K → Fin N → ℝ, AffineIndependent ℝ (fun i => (WithLp.toLp 2 (p i) : Space N)))) ∧
    (N + 2 ≤ K → ∀ R : ℝ, 0 < R → ∃ U : Set (Fin K → Space N),
      IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U, Function.Injective p ∧
        (∀ i, ‖p i‖ < R) ∧ ∀ f : ℝ → ℝ, StrictAntiOn f (Ici 0) → ¬ realizes M p f) := by
  sorry

end OMA.S_mo_279670
