import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping

/-!
# Transmission and local time for a skew diffusion

Source: https://mathoverflow.net/questions/509412/on-a-skew-diffusion-process
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The continuous local martingale formulation of the SDE uses the drift
`(2*p-1)*L`, the quadratic variation `∫ |Z|^(2*a) dt`, and the symmetric
Tanaka characterization of `L`. The set of zeroes of the process has zero
Lebesgue measure. Transmission at the origin is measured by the sign of
its first exit from a symmetric interval after a stopping time at zero.
-/

namespace OMA.S_mo_509412

open Filter MeasureTheory Set
open scoped NNReal ENNReal

variable {Ω : Type*} [m : MeasurableSpace Ω]

abbrev Process (Ω : Type*) := ℝ≥0 → Ω → ℝ

/-- A martingale after localization by stopping times tending to infinity. -/
def IsLocalMartingale (P : Measure Ω) (F : Filtration ℝ≥0 m) (M : Process Ω) : Prop :=
  ∃ τ : ℕ → Ω → WithTop ℝ≥0,
    (∀ n, IsStoppingTime F (τ n)) ∧
    (∀ᵐ ω ∂P, Monotone (fun n => τ n ω) ∧
      ∀ t : ℝ≥0, ∀ᶠ n in atTop, (t : WithTop ℝ≥0) ≤ τ n ω) ∧
    ∀ n, Martingale (stoppedProcess M (τ n)) F P ∧
      ∀ t, Integrable (stoppedProcess M (τ n) t) P

/-- Weak SDE solution with vanishing occupation at zero and symmetric local time. -/
def SkewDiffusion (P : Measure Ω) (F : Filtration ℝ≥0 m) (p a : ℝ)
    (Z L : Process Ω) : Prop :=
  StronglyAdapted F Z ∧ StronglyAdapted F L ∧
  (∀ᵐ ω ∂P, Continuous (fun t => Z t ω) ∧ Continuous (fun t => L t ω) ∧
    L 0 ω = 0 ∧ Monotone (fun t => L t ω) ∧
    (∀ s t, s < t → (∀ v ∈ Ioo s t, Z v ω ≠ 0) → L s ω = L t ω) ∧
    (volume : Measure ℝ) {s | 0 ≤ s ∧ Z s.toNNReal ω = 0} = 0) ∧
  let M := fun t ω => Z t ω - Z 0 ω - (2 * p - 1) * L t ω
  IsLocalMartingale P F M ∧
  IsLocalMartingale P F (fun t ω => (M t ω)^2 -
    ∫ s in (0 : ℝ)..(t : ℝ), |Z s.toNNReal ω| ^ (2 * a)) ∧
  IsLocalMartingale P F (fun t ω => |Z t ω| - |Z 0 ω| - L t ω)

/-- At time `t` the path first exits the symmetric interval after `s`. -/
def FirstExit (z : ℝ≥0 → ℝ) (s t : ℝ≥0) (r : ℝ) : Prop :=
  s ≤ t ∧ |z t| = r ∧ ∀ v ∈ Ico s t, |z v| < r

theorem main :
    ∀ (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) (p a : ℝ),
      0 ≤ p → p ≤ 1 → 0 < a → a < 1 / 2 → ∀ Z L, SkewDiffusion P F p a Z L →
      ∀ (σ : Ω → ℝ≥0) (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))),
        (∀ᵐ ω ∂P, Z (σ ω) ω = 0) →
        (∀ r : ℝ, 0 < r →
          (∀ᵐ ω ∂P, ∃ t, FirstExit (fun v => Z v ω) (σ ω) t r) ∧
          ∀ E : Set Ω, MeasurableSet[hσ.measurableSpace] E →
            P (E ∩ {ω | ∃ t, FirstExit (fun v => Z v ω) (σ ω) t r ∧ Z t ω = r}) =
              ENNReal.ofReal p * P E) ∧
        ∀ t : ℝ≥0, 0 < t → 0 < P {ω | L (σ ω) ω < L (σ ω + t) ω} := by
  sorry

end OMA.S_mo_509412
