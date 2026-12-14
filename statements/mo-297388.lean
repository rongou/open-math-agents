import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.Real.Basic

/-!
# Cartan dual Lie subalgebra associated to an involutive automorphism

Source: https://mathoverflow.net/questions/297388 (question body).
The question considers a real Lie algebra `u_0`, an involutive automorphism `θ` of `u_0`, the
eigenspace decomposition `u_0 = u_0^θ ⊕ u_0^{-θ}`, and the Cartan dual
`g_0 = u_0^θ + √(-1) u_0^{-θ}` inside the complexified Lie algebra `g = u_0 ⊗_ℝ ℂ`.

Conventions:
* `L` is a real Lie algebra (`LieRing L`, `LieAlgebra ℝ L`) and `θ : L ≃ₗ⁅ℝ⁆ L` is an involutive
  Lie algebra automorphism (`∀ x, θ (θ x) = x`).
* The complexification `L ⊗_ℝ ℂ` is represented concretely as `L × L` with the complexified
  real Lie bracket `complexBracket (x₁, y₁) (x₂, y₂) = (⁅x₁, x₂⁆ - ⁅y₁, y₂⁆, ⁅x₁, y₂⁆ + ⁅y₁, x₂⁆)`.
* The Cartan dual is the subset `{(x, y) : L × L | θ x = x ∧ θ y = -y}`.
* We prove: (1) every `x : L` decomposes uniquely as `a + b` with `θ a = a` and `θ b = -b`;
  (2) the Cartan dual contains `0` and is closed under addition, `ℝ`-scalar multiplication, and
  `complexBracket`.

Credit: @yhay81

Not stated here: the Lie group correspondence for `Spin(2n)` and `Spin*(2n)`, or the question's
specific query identifying `G` for `g_0 = so*(2n)`.
-/

namespace OMA.S_mo_297388

/-- The real Lie bracket on the complexification `L × L ≅ L ⊕ i L` of a real Lie algebra `L`. -/
def complexBracket {L : Type} [LieRing L] (u v : L × L) : L × L :=
  (⁅u.1, v.1⁆ - ⁅u.2, v.2⁆, ⁅u.1, v.2⁆ + ⁅u.2, v.1⁆)

/-- Predicate for membership in the Cartan dual `L^+ + i L^- ⊆ L × L`. -/
def inCartanDual {L : Type} [LieRing L] [LieAlgebra ℝ L] (θ : L ≃ₗ⁅ℝ⁆ L) (u : L × L) : Prop :=
  θ u.1 = u.1 ∧ θ u.2 = -u.2

theorem main :
    ∀ (L : Type) [LieRing L] [LieAlgebra ℝ L] (θ : L ≃ₗ⁅ℝ⁆ L),
      (∀ x : L, θ (θ x) = x) →
      (∀ x : L, ∃! p : {a : L // θ a = a} × {b : L // θ b = -b}, x = p.1.1 + p.2.1) ∧
      inCartanDual θ (0 : L × L) ∧
      (∀ u v : L × L, inCartanDual θ u → inCartanDual θ v → inCartanDual θ (u + v)) ∧
      (∀ (c : ℝ) (u : L × L), inCartanDual θ u → inCartanDual θ (c • u)) ∧
      (∀ u v : L × L, inCartanDual θ u → inCartanDual θ v →
        inCartanDual θ (complexBracket u v)) := by
  sorry

end OMA.S_mo_297388
