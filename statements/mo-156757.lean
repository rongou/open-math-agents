import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# MathOverflow 156757
Source: https://mathoverflow.net/questions/156757
Credit: @agi2029
-/

namespace OMA.S_mo_156757

/-- Uniform strict perturbations, including on noncompact domains. -/
def Realizes {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    (f : X → E) (r : ℝ) (Z : Set X) : Prop :=
  ∃ g : X → E, Continuous g ∧ (∀ x, g x = 0 ↔ x ∈ Z) ∧
    ∃ b : ℝ, 0 ≤ b ∧ b < r ∧ ∀ x, ‖g x - f x‖ ≤ b

/-- All attainable zero sets are determined by extension from the outer
level sets. No compactness or restriction on the dimension is required. -/
theorem main : ∀ {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : X → E), Continuous f → ∀ r : ℝ, 0 < r →
    ∀ Z : Set X, Realizes f r Z ↔
      ∃ c : ℝ, 0 < c ∧ c < r ∧ ∃ h : X → E, Continuous h ∧
        (∀ x, h x = 0 ↔ x ∈ Z) ∧ ∀ x, c ≤ ‖f x‖ → h x = f x := by
  sorry

end OMA.S_mo_156757
