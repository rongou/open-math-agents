import Mathlib

/-!
MathOverflow 428763, https://mathoverflow.net/questions/428763

Weak Dirichlet theory for F(x,z) = z - b(z), including smooth real-nonlinear
complex maps b vanishing at zero with Lipschitz constant strictly below one.
Use the Sobolev completion definition: embed smooth functions by their value
and two real derivatives into three copies of complex L² on the open disk.
Boundary data are elements of the Sobolev trace space H¹/H¹₀, given by
arbitrary lifts. The stability bound holds for every representative of
the difference, hence also for its quotient norm by taking the infimum.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace NNReal ContDiff
namespace OMA.S_mo_428763

def disk : Set ℂ := Metric.ball 0 1
abbrev μ := volume.restrict disk
abbrev L := Lp ℂ 2 μ
abbrev E := PiLp 2 (fun _ : Fin 3 => L)

def jet (f : ℂ → ℂ) (u : E) : Prop :=
  (∀ᵐ x ∂μ, u 0 x = f x) ∧
  (∀ᵐ x ∂μ, u 1 x = fderiv ℝ f x 1) ∧
  (∀ᵐ x ∂μ, u 2 x = fderiv ℝ f x Complex.I)

def H : Submodule ℂ E :=
  (Submodule.span ℂ {u | ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ jet f u}).topologicalClosure

def Z : Submodule ℂ E :=
  (Submodule.span ℂ {u | ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ jet f u ∧
    tsupport f ⊆ disk}).topologicalClosure

/-- The third term pairs the test function with the pointwise reaction. -/
def weak (b : ℂ → ℂ) (g u : E) : Prop :=
  u ∈ H ∧ u - g ∈ Z ∧ ∃ r : L, (∀ᵐ x ∂μ, r x = u 0 x - b (u 0 x)) ∧
    ∀ v ∈ Z, ⟪v 1, u 1⟫_ℂ + ⟪v 2, u 2⟫_ℂ + ⟪v 0, r⟫_ℂ = 0

theorem main :
    ∀ (b : ℂ → ℂ) (q : ℝ≥0), b 0 = 0 → q < 1 → LipschitzWith q b →
    (∀ g ∈ H, ∃! u, weak b g u) ∧
    ∀ g ∈ H, ∀ h ∈ H, ∀ u v, weak b g u → weak b h v →
      ∀ w ∈ Z, (1 - (q : ℝ)) * ‖u - v‖ ≤ ‖g - h - w‖ := by sorry

end OMA.S_mo_428763
