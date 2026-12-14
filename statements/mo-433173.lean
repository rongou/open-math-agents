import Mathlib

/-!
# Banach spaces $X$ with $L_2(X)$ isomorphic to $\ell_2(X)$

Source: https://mathoverflow.net/questions/433173
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_433173

open MeasureTheory

/-- A real normed space `Y` is finitely representable in `X` if every finite-dimensional subspace
`F ⊆ Y` embeds `(1 + ε)`-isomorphically into `X` for every `ε > 0`. -/
def IsFinitelyRepresentable (Y X : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (F : Submodule ℝ Y), FiniteDimensional ℝ F → ∀ ε : ℝ, 0 < ε →
    ∃ T : F →ₗ[ℝ] X, ∀ y : F, ‖y‖ ≤ ‖T y‖ ∧ ‖T y‖ ≤ (1 + ε) * ‖y‖

/-- A real normed space `Y` is reflexive if the canonical evaluation map `Y → Y**` is surjective. -/
def IsReflexiveSpace (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)

/-- A real Banach space `X` is superreflexive if every real Banach space finitely representable
in `X` is reflexive. -/
def IsSuperreflexive (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    IsFinitelyRepresentable Y X → IsReflexiveSpace Y

/-- Does every superreflexive real Banach space `X` satisfy `L₂([0, 1], X) ≃ ℓ₂(X)` as
Banach spaces? -/
theorem main :
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      IsSuperreflexive X →
      Nonempty (Lp X 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ≃L[ℝ] lp (fun _ : ℕ => X) 2) := by
  sorry

end OMA.S_mo_433173
