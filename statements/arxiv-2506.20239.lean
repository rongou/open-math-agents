import Mathlib

/-!
# Bandwidth dependence of the model approximation constant

Guillaume Maillard, *A model-based approach to density estimation in
sup-norm*, Section 3.1, Lemma 1 and equation (14).
https://arxiv.org/abs/2506.20239

The ratio of the bandwidth seminorm to the essential sup norm is minimized
over pairs of model functions of positive essential distance. An empty infimum
in the unit interval is one, and an empty supremum of nonnegative terms is
zero. Infinite-measure test sets contribute zero.
-/

namespace OMA.S_arxiv_2506_20239

open MeasureTheory Set
open scoped ENNReal

def ModelFunction {α : Type*} [MeasurableSpace α] (μ : Measure α) :=
  {f : α → ℝ // Integrable f μ ∧ MemLp f ∞ μ}

noncomputable def scores {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (f : α → ℝ) (h : ℝ) : Set ℝ :=
  insert 0 {r | ∃ C ∈ tests, μ C < ∞ ∧
    r = ‖∫ x in C, f x ∂μ‖ / (μ.real C + h)}

noncomputable def ratios {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (h : ℝ) : Set ℝ :=
  insert 1 {r | ∃ p ∈ m, ∃ q ∈ m, 0 < lpNorm (p.val - q.val) ∞ μ ∧
    r = sSup (scores μ tests (p.val - q.val) h) / lpNorm (p.val - q.val) ∞ μ}

noncomputable def kappa {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (h : ℝ) : ℝ :=
  sInf (ratios μ tests m h)

theorem main : ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] (tests : Set (Set α)) (m : Set (ModelFunction μ)),
    (∀ C ∈ tests, MeasurableSet C) →
    let κ := kappa μ tests m
    AntitoneOn κ (Ioi 0) ∧
    (∀ h₀ > 0, 0 < κ h₀ → ∀ h > 0, 0 < κ h) ∧
    ContinuousOn κ (Ioi 0) ∧
    ∀ h₁ > 0, ∀ h₂ > 0,
      |κ h₁ - κ h₂| ≤ |1 - min h₁ h₂ / max h₁ h₂| * κ (min h₁ h₂) := by
  sorry

end OMA.S_arxiv_2506_20239
