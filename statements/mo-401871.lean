import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Off-diagonal decay in the Weber analogue with second-kind Bessel functions

Source: https://mathoverflow.net/questions/401871
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

For the source's kernel, the example weight gives decay faster than
any prescribed power of square-root frequency separation when both
parameters are at least one. Within the class of positive weights
with a square-root exponential moment and a squared logarithmic
moment at the origin, a uniform bound over separated positive
parameters fails.
-/

namespace OMA.S_mo_401871

open MeasureTheory Set
open scoped ContDiff

noncomputable section

/-- The order-zero series for `(4/π) K₀(4√x) - 2 Y₀(4√x)` on `x > 0`.
The terms are obtained by combining DLMF 10.8.2 and 10.31.2. -/
def besselInput (x : ℝ) : ℝ :=
  (4 / Real.pi) * ∑' k : ℕ,
    (1 + (-1 : ℝ) ^ k) *
      ((harmonic k : ℝ) - (Real.log (2 * Real.sqrt x) + Real.eulerMascheroniConstant)) *
      (4 * x) ^ k / ((k.factorial : ℝ) ^ 2)

def weightedKernel (h : ℝ → ℝ) (α β : ℝ) : ℝ :=
  ∫ x in Ioi 0, h x * besselInput (α * x) * besselInput (β * x)

def smoothWeight (x : ℝ) : ℝ := Real.exp (-x - 1 / x)

/-- The moment condition controlling large arguments and the logarithmic
singularities at zero. -/
def weightedIntegrable (h : ℝ → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ IntegrableOn
    (fun x => h x * (1 + |Real.log x|) ^ 2 * Real.exp (η * Real.sqrt x)) (Ioi 0)

theorem main :
    (ContDiffOn ℝ ∞ smoothWeight (Ioi 0) ∧
      (∀ x : ℝ, 0 < x → 0 < smoothWeight x) ∧ weightedIntegrable smoothWeight ∧
      ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ α β : ℝ, 1 ≤ α → 1 ≤ β →
        |weightedKernel smoothWeight α β| ≤ C / (1 + |Real.sqrt α - Real.sqrt β|) ^ N) ∧
    ∀ h : ℝ → ℝ, ContinuousOn h (Ioi 0) → (∀ x : ℝ, 0 < x → 0 < h x) →
      weightedIntegrable h →
      (∀ α β : ℝ, 0 < α → 0 < β →
        IntegrableOn (fun x => h x * besselInput (α * x) * besselInput (β * x)) (Ioi 0)) ∧
      ∀ R M : ℝ, 0 < R → 0 < M →
        ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ R < |Real.sqrt α - Real.sqrt β| ∧
          M < |weightedKernel h α β| := by
  sorry

end

end OMA.S_mo_401871
