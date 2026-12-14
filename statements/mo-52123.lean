import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The second Dirichlet eigenvalue and two nodal domains

Source: https://mathoverflow.net/questions/52123
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

This answers the main question, where the solution has two nodal domains
and no boundary condition. The hypotheses give no lower bound for the
second eigenvalue, already on smooth bounded planar domains with
nonnegative potential. We use the variational criterion for an upper bound
on the second eigenvalue of `−Δ − V`, with multiplicity. Compactly supported
C¹ tests suffice for the Dirichlet form.
-/

namespace OMA.S_mo_52123

open MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Smooth local defining functions with nonvanishing boundary differential. -/
def HasSmoothBoundary (Ω : Set Plane) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (U : Set Plane) (ρ : Plane → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ⊤ ρ U ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
    ∀ y ∈ U, y ∈ Ω ↔ ρ y < 0

noncomputable def partialDeriv (i : Fin 2) (u : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

noncomputable def laplacian (u : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ i : Fin 2, partialDeriv i (partialDeriv i u) x

/-- The quadratic form of the Dirichlet operator `−Δ − V`. -/
noncomputable def dirichletForm (Ω : Set Plane) (V f : Plane → ℝ) : ℝ :=
  ∫ x in Ω, (∑ i : Fin 2, (partialDeriv i f x) ^ 2) - V x * (f x) ^ 2

/-- A two-dimensional subspace of Dirichlet tests with Rayleigh quotient at most b. -/
def HasTwoDimensionalTestSpace (Ω : Set Plane) (V : Plane → ℝ) (b : ℝ) : Prop :=
  ∃ f g : Plane → ℝ,
    ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ HasCompactSupport f ∧ HasCompactSupport g ∧
    tsupport f ⊆ Ω ∧ tsupport g ⊆ Ω ∧
    (∀ a c : ℝ, (∀ x, a * f x + c * g x = 0) → a = 0 ∧ c = 0) ∧
    ∀ a c : ℝ, let h := fun x => a * f x + c * g x
               dirichletForm Ω V h ≤ b * (∫ x in Ω, (h x) ^ 2)

theorem main :
    ∀ b : ℝ, ∃ (Ω : Set Plane) (V u : Plane → ℝ),
      IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ HasSmoothBoundary Ω ∧
      ContDiff ℝ ⊤ V ∧ (∀ x ∈ Ω, 0 ≤ V x) ∧ ContDiffOn ℝ ⊤ u Ω ∧
      (∀ x ∈ Ω, laplacian u x + V x * u x = 0) ∧
      IsConnected {x ∈ Ω | 0 < u x} ∧ IsConnected {x ∈ Ω | u x < 0} ∧
      HasTwoDimensionalTestSpace Ω V b := by
  sorry

end OMA.S_mo_52123
