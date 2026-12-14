import Mathlib

/-!
# Hyperfunctions and analytic duals

Source: https://mathoverflow.net/questions/160391

Take the open sector `‖z‖ < (5/4) * z.re`. Endow its rapidly decreasing holomorphic
test functions with the seminorms `sup_z exp(ε * ‖z‖) * ‖f(z)‖`, for `ε > 0`.
Convergence to zero in these seminorms also implies convergence in the topology
using the same weights on proper subsectors.

The Dirac hyperfunction at `-1` is compactly supported and acts on a global
analytic test by evaluation at `-1`. A map into the sector dual induced by the
proposed identification of the tests must send this hyperfunction to a continuous
functional agreeing with evaluation on restrictions of entire test functions.
The statement rules out even a sequentially continuous extension of this one
functional. Thus there is no pairing-compatible surjection. The argument only
uses the action of a point-supported hyperfunction and does not require a dual
representation for arbitrary global hyperfunctions.
-/

namespace OMA.S_mo_160391

open Filter Topology

/-- An open sector about the positive real axis, with vertex at the origin. -/
def sector : Set ℂ := {z | ‖z‖ < (5 / 4 : ℝ) * z.re}

/-- Holomorphic functions on the sector bounded in every exponential weight. -/
structure SectorTest where
  value : sector → ℂ
  holomorphic : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F sector ∧ ∀ z : sector, value z = F z
  rapid : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : sector,
    Real.exp (ε * ‖(z : ℂ)‖) * ‖value z‖ ≤ C

/-- The sequential convergence at zero required by the weighted seminorms. -/
def VanishesInDecay (f : ℕ → SectorTest) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (δ : ℝ), 0 < δ → ∀ᶠ n in atTop,
    ∀ z : sector, Real.exp (ε * ‖(z : ℂ)‖) * ‖(f n).value z‖ < δ

theorem main : ¬ ∃ L : SectorTest → ℂ,
    (∀ f : ℕ → SectorTest, VanishesInDecay f → Tendsto (fun n => L (f n)) atTop (𝓝 0)) ∧
    (∀ (F : ℂ → ℂ) (f : SectorTest), Differentiable ℂ F →
      (∀ z : sector, f.value z = F z) → L f = F (-1)) := by sorry

end OMA.S_mo_160391
