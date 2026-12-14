import Mathlib

/-!
# Control of the metric in isothermal coordinates

Source: https://mathoverflow.net/questions/200790

A smooth positive conformal factor on the open unit disk gives a surface
for which both global power bounds fail in every disk parametrization.
The universal quantifier ranges over all homeomorphisms of the disk,
which includes all changes of global isothermal coordinates.
-/

open Set MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

namespace OMA.S_mo_200790

def disk : Set ℂ := Metric.ball 0 1

abbrev Disk := ↥disk

/-- A continuously differentiable curve in the disk, with specified endpoints. -/
structure SmoothPath (x y : Disk) where
  curve : ℝ → ℂ
  smooth : ContDiffOn ℝ 1 curve (Icc 0 1)
  inside : MapsTo curve (Icc 0 1) disk
  start : curve 0 = ↑x
  finish : curve 1 = ↑y

/-- The Riemannian tensor associated to a conformal speed factor. -/
def tensor (w : ℂ → ℝ) (z v u : ℂ) : ℝ :=
  w z ^ 2 * ⟪v, u⟫_ℝ

/-- Riemannian curve length, obtained by integrating the norm of the velocity. -/
def pathLength (w : ℂ → ℝ) {x y : Disk} (c : SmoothPath x y) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    Real.sqrt (tensor w (c.curve t)
      (derivWithin c.curve (Icc 0 1) t) (derivWithin c.curve (Icc 0 1) t))

/-- Intrinsic Riemannian distance as the infimum of lengths of C¹ curves. -/
def gdist (w : ℂ → ℝ) (x y : Disk) : ℝ≥0∞ :=
  ⨅ c : SmoothPath x y, ENNReal.ofReal (pathLength w c)

theorem main :
    SimplyConnectedSpace Disk ∧ ∃ w : ℂ → ℝ,
      ContDiffOn ℝ ∞ w disk ∧
      (∀ z ∈ disk, 0 < w z) ∧
      (∃ u : ℂ → ℝ, ContDiffOn ℝ ∞ u disk ∧
        ∀ z ∈ disk, ∀ v₁ v₂ : ℂ,
          tensor w z v₁ v₂ = Real.exp (2 * u z) * ⟪v₁, v₂⟫_ℝ) ∧
      (∀ x y : Disk, ∀ c : SmoothPath x y,
        pathLength w c = ∫ t in (0 : ℝ)..1, w (c.curve t) *
          ‖derivWithin c.curve (Icc 0 1) t‖) ∧
      (∀ x y : Disk, gdist w x y < ⊤) ∧
      (∀ e : Disk ≃ₜ Disk, ∀ C p : ℝ, 0 < C → 0 < p →
        (∃ x y : Disk,
          (gdist w x y).toReal < C * (dist (e x) (e y)) ^ p) ∧
        (∃ x y : Disk,
          C * (dist (e x) (e y)) ^ p < (gdist w x y).toReal)) := by
  sorry

end OMA.S_mo_200790
