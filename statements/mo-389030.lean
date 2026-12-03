import Mathlib

/-!
# Sheaf-like reconstruction of a continuous function

Source: https://mathoverflow.net/questions/389030
Credit: @marcusbuffett
-/

namespace OMA.S_mo_389030

/-- Local maps in coordinates can be reconstructed precisely when there is a
choice of target chart centers with valid coordinate ranges, the correct
center values, and agreement of the decoded maps on overlaps. Even with
smooth identity charts, smooth local coordinate maps need not glue. -/
theorem main :
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (n m : ℕ)
      (φ : X → OpenPartialHomeomorph X (Fin n → ℝ))
      (ψ : Y → OpenPartialHomeomorph Y (Fin m → ℝ))
      (_ : ∀ x, x ∈ (φ x).source) (_ : ∀ y, y ∈ (ψ y).source)
      (f : X → (Fin n → ℝ) → (Fin m → ℝ))
      (_ : ∀ x, ContinuousOn (f x) (φ x).target),
      (∃ F : X → Y, Continuous F ∧
        ∀ x t, t ∈ (φ x).source →
          F t ∈ (ψ (F x)).source ∧ ψ (F x) (F t) = f x (φ x t)) ↔
      (∃ c : X → Y,
        (∀ x t, t ∈ (φ x).source → f x (φ x t) ∈ (ψ (c x)).target) ∧
        (∀ x, ψ (c x) (c x) = f x (φ x x)) ∧
        (∀ x y t, t ∈ (φ x).source → t ∈ (φ y).source →
          (ψ (c x)).symm (f x (φ x t)) = (ψ (c y)).symm (f y (φ y t))))) ∧
    (∃ f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ),
      (∀ x, ContDiff ℝ ⊤ (f x)) ∧ ¬ ∃ F : (Fin 1 → ℝ) → (Fin 1 → ℝ),
        ∀ x t, F t = f x t) := by
  sorry

end OMA.S_mo_389030
