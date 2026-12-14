import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Breit–Wigner series on the line

Aidan Backus, *The Breit-Wigner series for noncompactly supported potentials
on the line*, Definitions 1.2–1.3 and Conjecture 1.4.
Source: https://arxiv.org/pdf/2005.13765v1
Credit: @samuelmichelich

Potentials are multiplication operators, so decay and support are essential.
We use the Fredholm determinant for resonances cited by Backus
(Froese, §3, https://personal.math.ubc.ca/~rfroese/papers/1dpoles/1dpoles.pdf).
In its Fredholm series the two potential factors on each integration
variable multiply to V at that variable. Away from frequency zero the
multiplicity is the corresponding analytic zero order.
-/

namespace OMA.S_arxiv_2005_13765

open MeasureTheory
open scoped BigOperators Topology

def SuperExponential (V : ℝ → ℂ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ᵐ x ∂(volume : Measure ℝ), ‖V x‖ ≤ C * Real.exp (-((N : ℝ) * |x|))

def CompactlySupported (V : ℝ → ℂ) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂(volume : Measure ℝ), R < |x| → V x = 0

/-- Kernel of the outgoing free resolvent at spectral parameter k². -/
noncomputable def freeKernel (k : ℂ) (x y : ℝ) : ℂ :=
  (Complex.I / (2 * k)) * Complex.exp (Complex.I * k * (|x - y| : ℝ))

/-- The Fredholm expansion of the determinant of the identity plus the weighted free resolvent. -/
noncomputable def scatteringDet (V : ℝ → ℂ) (k : ℂ) : ℂ :=
  ∑' n : ℕ, (1 / (n.factorial : ℂ)) *
    ∫ x : Fin n → ℝ,
      (∏ i, V (x i)) *
        (Matrix.of fun i j : Fin n => freeKernel k (x i) (x j)).det
        ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))

/-- The order is zero at regular frequencies. The excluded zero frequency has weight zero. -/
noncomputable def breitWignerTerm (V : ℝ → ℂ) (k : ℂ) : ℝ :=
  if k = 0 then 0
  else -(analyticOrderNatAt (scatteringDet V) k : ℝ) * k.im / ‖k‖ ^ 2

/-- The Breit–Wigner series converges exactly for compactly supported potentials. -/
theorem main : ∀ V : ℝ → ℂ, AEStronglyMeasurable V volume → SuperExponential V →
    (Summable (breitWignerTerm V) ↔ CompactlySupported V) := by
  sorry

end OMA.S_arxiv_2005_13765
