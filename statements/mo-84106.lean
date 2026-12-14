import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Interpolation inequalities with BMO and Sobolev derivatives

Source: https://mathoverflow.net/questions/84106
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The four inequalities use homogeneous seminorms on Euclidean space and
finite Lebesgue exponents at least one. Interpret `Lip_α` as the
Lipschitz–Zygmund seminorm of order `α`, defined by finite differences of
order `k+1`. This specifies the convention also at integer orders.
The BMO interpolation uses `0 < α ≤ k`, and the Sobolev interpolation
uses the source's `0 < α ≤ k - n/r`.
-/

namespace OMA.S_mo_84106

open MeasureTheory
open scoped BigOperators ContDiff ENNReal MeasureTheory

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev DerivativeData (n : ℕ) := List (Fin n) → E n → ℝ

/-- Apply a list of coordinate derivatives to a smooth test function. -/
def coordDeriv {n : ℕ} : List (Fin n) → (E n → ℝ) → E n → ℝ
  | [], f => f
  | i :: indices, f =>
      fun x => fderiv ℝ (coordDeriv indices f) x (EuclideanSpace.single i 1)

/-- Weak derivatives of order `k`, given by integration against test functions. -/
def HasWeakDerivatives {n : ℕ} (k : ℕ) (f : E n → ℝ) (D : DerivativeData n) : Prop :=
  ∀ indices : List (Fin n), indices.length = k → LocallyIntegrable (D indices) volume ∧
    ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, D indices x * φ x) = (-1 : ℝ)^k * (∫ x, f x * coordDeriv indices φ x)

/-- The homogeneous BMO seminorm, with averages over Euclidean balls. -/
def bmo {n : ℕ} (g : E n → ℝ) : ℝ≥0∞ :=
  ⨆ (c : E n) (r : {r : ℝ // 0 < r}),
    ENNReal.ofReal (⨍ x in Metric.ball c r.1,
      |g x - (⨍ y in Metric.ball c r.1, g y)|)

/-- The source's sum over all multi-indices of order `k`. -/
def derivBMO {n : ℕ} (k : ℕ) (D : DerivativeData n) : ℝ≥0∞ :=
  ∑ μ ∈ Finset.univ.filter (fun μ : Fin n → Fin (k + 1) => (∑ i, (μ i : ℕ)) = k),
    bmo (D ((List.ofFn fun i : Fin n => i).flatMap fun i => List.replicate (μ i).val i))

/-- Euclidean length of the tensor of weak derivatives of order `k`. -/
def derivTensorNorm {n : ℕ} (k : ℕ) (D : DerivativeData n) (x : E n) : ℝ :=
  Real.sqrt (∑ indices : Fin k → Fin n, (D (List.ofFn indices) x)^2)

/-- The bound on the homogeneous `Lip_α` seminorm. -/
def LipBound {n : ℕ} (k : ℕ) (α : ℝ) (f : E n → ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ h : E n, h ≠ 0 →
    let Δ := fun (g : E n → ℝ) x => g (x + h) - g x
    eLpNorm (Δ^[k+1] f) ∞ volume ≤ C * ENNReal.ofReal (‖h‖ ^ α)

/-- The two alternatives for the norm of the highest derivatives share
    the same interpolation formulas after changing the regularity scale. -/
def InterpolationBounds {n : ℕ} (k : ℕ) (q scale θ : ℝ)
    (derivativeNorm : DerivativeData n → ℝ≥0∞) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ (f : E n → ℝ) (D : DerivativeData n),
    MemLp f (ENNReal.ofReal q) volume → HasWeakDerivatives k f D →
    derivativeNorm D < ⊤ →
    eLpNorm f ∞ volume ≤ ENNReal.ofReal C *
      (eLpNorm f (ENNReal.ofReal q) volume) ^ θ * (derivativeNorm D) ^ (1 - θ)) ∧
  ∀ α : ℝ, 0 < α → α ≤ scale →
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E n → ℝ) (D : DerivativeData n),
      MemLp f (ENNReal.ofReal q) volume → HasWeakDerivatives k f D →
      derivativeNorm D < ⊤ →
      LipBound k α f (ENNReal.ofReal C *
        (eLpNorm f (ENNReal.ofReal q) volume) ^ (θ * (1 - α / scale)) *
        (derivativeNorm D) ^ ((1 - θ) * (1 - α / scale) + α / scale))

theorem main :
    ∀ n k : ℕ, 0 < n → 0 < k → ∀ q : ℝ, 1 ≤ q →
      InterpolationBounds (n := n) k q k (q * k / (n + q * k)) (derivBMO k) ∧
      ∀ r : ℝ, 1 ≤ r → (n : ℝ) < r * k →
        InterpolationBounds (n := n) k q (k - n / r)
          ((q / r) / (n / (r * k - n) + q / r))
          (fun D => eLpNorm (derivTensorNorm k D) (ENNReal.ofReal r) volume) := by
  sorry

end

end OMA.S_mo_84106
