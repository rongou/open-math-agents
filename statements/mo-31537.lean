import Mathlib

/-!
# Banach lattice with AP but without BAP?

Source: https://mathoverflow.net/questions/31537
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_31537

/-- A real Banach space `X` equipped with a lattice order is a Banach lattice if the order is
translation-invariant, positive scalar multiplication preserves nonnegativity, and the norm is
a lattice norm: `|x| ≤ |y| → ‖x‖ ≤ ‖y‖` where `|x| = x ⊔ (-x)`. -/
def IsBanachLattice (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Lattice X] : Prop :=
  (∀ x y z : X, x ≤ y → x + z ≤ y + z) ∧
  (∀ (c : ℝ) (x : X), 0 ≤ c → 0 ≤ x → 0 ≤ c • x) ∧
  (∀ x y : X, x ⊔ (-x) ≤ y ⊔ (-y) → ‖x‖ ≤ ‖y‖)

/-- Grothendieck's approximation property (AP): for every compact `K ⊆ X` and every `ε > 0`,
there exists a bounded finite-rank operator `T : X →L[ℝ] X` with `‖T x - x‖ < ε` on `K`. -/
def HasApproxProperty (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (K : Set X), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ T : X →L[ℝ] X, FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧
      ∀ x ∈ K, ‖T x - x‖ < ε

/-- The metric approximation property (MAP): as in AP, with the additional bound `‖T‖ ≤ 1`. -/
def HasMetricApproxProperty (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (K : Set X), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ T : X →L[ℝ] X, FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧
      ‖T‖ ≤ 1 ∧ ∀ x ∈ K, ‖T x - x‖ < ε

/-- Is there a real Banach lattice with the approximation property of Grothendieck (AP)
but without the metric approximation property (MAP)? -/
theorem main :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (_ : Lattice X),
      IsBanachLattice X ∧ HasApproxProperty X ∧ ¬ HasMetricApproxProperty X := by
  sorry

end OMA.S_mo_31537
