import Mathlib

/-!
# Is a strong deformation retract of `ℝⁿ` simply connected at infinity?

Source: https://mathoverflow.net/questions/469886
Credit: MathOverflow question 469886 (“If `X` is a strong deformation retract of `ℝⁿ`, then is `X`
simply connected at infinity?”).

The question: “Let `X ⊆ ℝⁿ`, and assume there is a strong deformation retract from `ℝⁿ` to `X`.
Is `X` necessarily simply connected at infinity?” (The asker's edit adds a follow-up about
*proper* strong deformation retracts; this file formalizes the main question.)

Formalization:
* `IsStrongDeformationRetract X`: there is a homotopy `H : I × ℝⁿ → ℝⁿ` from the identity
  (`H (0, x) = x`) to a map into `X` (`H (1, x) ∈ X`) that fixes every point of `X` at all times.
* `IsSimplyConnectedAtInfinity X` (the standard definition): for every compact `C ⊆ X` there is a
  compact `D` with `C ⊆ D ⊆ X` such that every loop in `X \ D` is null-homotopic (relative to its
  base point) inside `X \ C`; i.e. `π₁(X \ D) → π₁(X \ C)` is trivial at every base point.
  Loops and homotopies are taken in `ℝⁿ` with all their values in the indicated subsets of `X`.
* `main` is the asker's claim, for every `n`.
-/

open unitInterval

namespace OMA.S_mo_469886

/-- `X ⊆ ℝⁿ` is a strong deformation retract of `ℝⁿ`. -/
def IsStrongDeformationRetract {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ H : C(I × EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)),
    (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) ∈ X) ∧ ∀ t, ∀ a ∈ X, H (t, a) = a

/-- `X` is simply connected at infinity: for every compact `C ⊆ X` there is a compact `D` with
`C ⊆ D ⊆ X` such that every loop in `X \ D` is null-homotopic rel endpoints within `X \ C`. -/
def IsSimplyConnectedAtInfinity {E : Type*} [TopologicalSpace E] (X : Set E) : Prop :=
  ∀ C : Set E, IsCompact C → C ⊆ X → ∃ D : Set E, IsCompact D ∧ C ⊆ D ∧ D ⊆ X ∧
    ∀ (x : E) (γ : Path x x), (∀ t, γ t ∈ X \ D) →
      ∃ F : Path.Homotopy γ (Path.refl x), ∀ p, F p ∈ X \ C

/-- MathOverflow 469886 (the asker's claim): every strong deformation retract `X` of `ℝⁿ` is
simply connected at infinity. -/
theorem main : ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))),
    IsStrongDeformationRetract X → IsSimplyConnectedAtInfinity X := by
  sorry

end OMA.S_mo_469886
