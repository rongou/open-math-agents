import Mathlib

/-!
Source: https://math.stackexchange.com/questions/5113277/what-is-the-physical-sense-of-no-blowups-in-navier-stokes

The author's follow-up asks whether global smoothness and bounded external force imply
the uniform kinetic energy bound (7) in Fefferman's Clay problem description:
https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf

We state that implication in the case of zero external force and zero initial velocity.
These data satisfy the decay conditions (4) and (5). The claim is that every smooth
incompressible Navier–Stokes solution with these data on the whole space, for positive
viscosity and all nonnegative times, has a single finite upper bound on its kinetic
energy. The energy is the spatial integral of the squared Euclidean speed, as in (7).
-/

namespace OMA.S_mse_5113277

open MeasureTheory
open scoped ENNReal NNReal

abbrev Space := Fin 3 → ℝ

/-- Spatial partial derivative in coordinate `j`. -/
noncomputable def spatialDeriv (j : Fin 3) (g : Space → ℝ) (x : Space) : ℝ :=
  deriv (fun y : ℝ => g (Function.update x j y)) (x j)

/-- Smoothness up to initial time, the unforced equations, and zero initial velocity. -/
def SmoothUnforced (ν : ℝ) (u : ℝ → Space → Space) (p : ℝ → Space → ℝ) : Prop :=
  (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞)
    (fun z : ℝ × Space => u z.1 z.2 i) {z | 0 ≤ z.1}) ∧
  ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × Space => p z.1 z.2) {z | 0 ≤ z.1} ∧
  (∀ x, u 0 x = 0) ∧
  (∀ t ≥ 0, ∀ x,
    (∑ j : Fin 3, spatialDeriv j (fun y => u t y j) x) = 0) ∧
  (∀ t ≥ 0, ∀ x i,
    deriv (fun s => u s x i) t +
      (∑ j : Fin 3, u t x j * spatialDeriv j (fun y => u t y i) x) =
      ν * (∑ j : Fin 3, spatialDeriv j (spatialDeriv j (fun y => u t y i)) x) -
        spatialDeriv i (p t) x)

/-- The kinetic energy integral can take the value infinity. -/
noncomputable def energy (u : ℝ → Space → Space) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (∑ i : Fin 3, u t x i ^ 2) ∂(volume : Measure Space)

theorem main :
    ∀ (ν : ℝ), 0 < ν → ∀ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ),
      SmoothUnforced ν u p → ∃ C : ℝ≥0, ∀ t ≥ 0, energy u t < (C : ℝ≥0∞) := by
  sorry

end OMA.S_mse_5113277
