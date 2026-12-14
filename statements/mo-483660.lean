import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic

/-!
# Adjoint action of unit quaternions on pure imaginary quaternions

Source: https://mathoverflow.net/questions/483660 (question body, update on `SU(2) → SO(3)`).
The question notes that the double cover `SU(2) → SO(3)` is the adjoint (conjugation) action
of the unit quaternions on the pure imaginary quaternions.

Conventions:
* Unit quaternions are `q : Quaternion ℝ` with `q.normSq = 1`.
* Pure imaginary quaternions are `v : Quaternion ℝ` with `v.re = 0`.
* The adjoint action is `v ↦ q * v * star q`.
* We prove that this action:
  (1) preserves purity (`(q * v * star q).re = 0`) and Euclidean squared norm
      (`(q * v * star q).normSq = v.normSq`);
  (2) is an `ℝ`-linear group action of unit quaternions;
  (3) has kernel exactly `{1, -1}`: `(∀ v, v.re = 0 → q * v * star q = v) ↔ (q = 1 ∨ q = -1)`.

Credit: @yhay81

Not stated here: principal `SO(3)`-bundles on 4-manifolds, Stiefel-Whitney and Pontryagin
classes, or the question's request for a topological reference.
-/

namespace OMA.S_mo_483660

theorem main :
    (∀ (q v : Quaternion ℝ), q.normSq = 1 → v.re = 0 →
      (q * v * star q).re = 0 ∧ (q * v * star q).normSq = v.normSq) ∧
    (∀ (q₁ q₂ v : Quaternion ℝ),
      (q₁ * q₂) * v * star (q₁ * q₂) = q₁ * (q₂ * v * star q₂) * star q₁) ∧
    (∀ (q v₁ v₂ : Quaternion ℝ) (c : ℝ),
      q * (v₁ + v₂) * star q = q * v₁ * star q + q * v₂ * star q ∧
      q * (c • v₁) * star q = c • (q * v₁ * star q)) ∧
    (∀ (q : Quaternion ℝ), q.normSq = 1 →
      ((∀ v : Quaternion ℝ, v.re = 0 → q * v * star q = v) ↔ (q = 1 ∨ q = -1))) := by
  sorry

end OMA.S_mo_483660
