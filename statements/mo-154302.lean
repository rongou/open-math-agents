import Mathlib

/-!
# Local holomorphic equations for symplectic divisors
Source: https://mathoverflow.net/questions/154302

Work in an arbitrary smooth submanifold chart centered at the chosen point.
The two last real coordinates cut out the divisor. The symplectic form is
irrelevant once the smooth divisor and its invariant tangent spaces are given.
All hypotheses on the almost complex structure are local.

A scalar test involves one unknown real function u. Integrate the form
-du ∘ J along straight radii. Check that this quadrature has differential
-du ∘ J and that it separates the off-divisor zeros of u from the divisor.
No regular-value assumption is imposed on the strong equation. For the
weaker question we obtain even a nonvanishing normal derivative.
-/

open scoped ContDiff
open Complex Metric
noncomputable section
namespace OMA.S_mo_154302

abbrev Space (E : Type) := E × ℝ × ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def divisor (z : Space E) : Prop := z.2 = 0

def CR (J : Space E → Space E →L[ℝ] Space E) (F : Space E → ℂ) (z : Space E) : Prop :=
  ∀ v, fderiv ℝ F z v + I * fderiv ℝ F z (J z v) = 0

def form (J : Space E → Space E →L[ℝ] Space E) (u : Space E → ℝ) (z : Space E) :=
  -((fderiv ℝ u z).comp (J z))

def radial (J : Space E → Space E →L[ℝ] Space E) (u : Space E → ℝ) (z : Space E) : ℝ :=
  ∫ t : ℝ in 0..1, form J u (t • z) z

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (J : Space E → Space E →L[ℝ] Space E) (R : ℝ), 0 < R →
      (∀ z ∈ ball (0 : Space E) R, ContDiffAt ℝ ∞ J z ∧
        (∀ v, J z (J z v) = -v) ∧ (divisor z → ∀ v, divisor v → divisor (J z v))) →
    ((∃ r > (0 : ℝ), r ≤ R ∧ ∃ F : Space E → ℂ, ∀ z ∈ ball (0 : Space E) r,
      ContDiffAt ℝ ∞ F z ∧ (F z = 0 ↔ divisor z) ∧ CR J F z) ↔
     (∃ r > (0 : ℝ), r ≤ R ∧ ∃ u : Space E → ℝ, ∀ z ∈ ball (0 : Space E) r,
      ContDiffAt ℝ ∞ u z ∧ ContDiffAt ℝ ∞ (radial J u) z ∧
      HasFDerivAt (radial J u) (form J u z) z ∧
      (u z = 0 ∧ radial J u z = 0 ↔ divisor z))) ∧
    (∃ r > (0 : ℝ), r ≤ R ∧ ∃ F : Space E → ℂ, ∀ z ∈ ball (0 : Space E) r,
      ContDiffAt ℝ ∞ F z ∧ (F z = 0 ↔ divisor z) ∧
      (divisor z → CR J F z ∧ fderiv ℝ F z (0, 1, 0) ≠ 0)) := by
  sorry

end OMA.S_mo_154302
