import Mathlib

/-! # How to judge whether a point lies in a convex set of selections.
https://mathoverflow.net/questions/389620 -/
namespace OMA.S_mo_389620
open MeasureTheory Set
abbrev V (n : ℕ) := Fin n → ℝ
def cube (n : ℕ) : Set (V n) := Icc 0 1
abbrev Z {n r : ℕ} (H : V n →ₗ[ℝ] V r) := ↥(H '' cube n)

theorem main : ∀ (n r : ℕ) (_ : 0 < r) (H : V n →ₗ[ℝ] V r) (_ : Function.Surjective H)
    (P : Measure (Z H)) [IsProbabilityMeasure P] (a : V n) (_ : a ∈ cube n),
    (∃ f : Z H → V n, (∀ i, AEStronglyMeasurable (fun s => f s i) P) ∧
      (∀ s, f s ∈ cube n ∧ H (f s) = s.val) ∧ ∀ i, ∫ s, f s i ∂P = a i) ↔
    ∃ μ : Fin n → Measure (Z H), (∀ i, μ i ≤ P) ∧
      (∀ i, (μ i Set.univ).toReal = a i) ∧
      ∀ B : Set (Z H), MeasurableSet B → ∀ j,
        ∑ i, H (Pi.single i 1) j * (μ i B).toReal = ∫ s in B, s.val j ∂P := by sorry
end OMA.S_mo_389620
