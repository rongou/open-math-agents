import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exponential generator bound for reflected birth-death fluctuations

Source: https://mathoverflow.net/questions/186203

We suppress the downward jump at zero and the upward jump at one. The
unsuppressed rates are N(c-x/2) and N(c+x/2). For a = 1/[32(c+1)],
the exponential Lyapunov function exp(a N x^2) has generator bounded by
(3 c a - a N x^2) times the function. This is the local certificate
for an exponential occupation-time estimate on the (N+1)-point grid.
The finite tilted generator exponential is bounded by the same certificate.
Under the finite-state Feynman--Kac representation and Jensen's inequality,
this gives an occupation tail bounded by
exp(a N x0^2 + (3 c a - a C^2) t) at threshold C / sqrt(N).
-/

namespace OMA.S_mo_186203

noncomputable def exponentWeight (c : ℝ) : ℝ := 1 / (32 * (c + 1))

noncomputable def lyapunov (N c x : ℝ) : ℝ :=
  Real.exp (exponentWeight c * N * x ^ 2)

noncomputable def generator (N c : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (if x < 1 then N * (c - x / 2) * (f (x + 1 / N) - f x) else 0) +
    (if 0 < x then N * (c + x / 2) * (f (x - 1 / N) - f x) else 0)

end OMA.S_mo_186203

namespace FluctuationGrid

open OMA.S_mo_186203
open Matrix


noncomputable def grid {N : ℕ} (i : Fin (N + 1)) : ℝ := (i.val : ℝ) / (N : ℝ)

def basisEntry {N : ℕ} (j k : Fin (N + 1)) : ℝ :=
  if k = j then 1 else 0

def stepUp {N : ℕ} (i : Fin (N + 1)) (hi : i.val < N) : Fin (N + 1) :=
  ⟨i.val + 1, by omega⟩

def stepDown {N : ℕ} (i : Fin (N + 1)) : Fin (N + 1) :=
  ⟨i.val - 1, by have := i.isLt; omega⟩

noncomputable def jumpMatrix (N : ℕ) (c : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j =>
    (if h : i.val < N then
      (N : ℝ) * (c - grid i / 2) * (basisEntry (stepUp i h) j - basisEntry i j)
    else 0) +
    (if 0 < i.val then (N : ℝ) * (c + grid i / 2) * (basisEntry (stepDown i) j - basisEntry i j)
    else 0)

end FluctuationGrid

open scoped Matrix Matrix.Norms.Operator ENNReal

namespace OMA.S_mo_186203

open FluctuationGrid Matrix MeasureTheory

theorem main :
    (∀ (N c x : ℝ), 1 ≤ N → (1 : ℝ) / 2 ≤ c → 0 ≤ x → x ≤ 1 →
      generator N c (lyapunov N c) x ≤
        (3 * c * exponentWeight c - exponentWeight c * N * x ^ 2) * lyapunov N c x) ∧
    (∀ (N : ℕ) (c t : ℝ), 0 < N → (1 : ℝ) / 2 ≤ c → 0 ≤ t → ∀ i : Fin (N + 1),
      let V : Fin (N + 1) → ℝ := fun j => exponentWeight c * (N : ℝ) * (grid j) ^ 2
      (NormedSpace.exp (t • (jumpMatrix N c + Matrix.diagonal V)) *ᵥ (fun _ => 1)) i ≤
        Real.exp ((3 * c * exponentWeight c) * t) * lyapunov (N : ℝ) c (grid i)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (average energy : Ω → ℝ),
      Measurable energy →
      ∀ (N : ℕ) (c t C : ℝ), 0 < N → (1 : ℝ) / 2 ≤ c → 0 < t → 0 ≤ C →
      ∀ i : Fin (N + 1),
      (∀ ω, t * (N : ℝ) * (average ω) ^ 2 ≤ energy ω) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (exponentWeight c * energy ω)) ∂μ =
        ENNReal.ofReal ((NormedSpace.exp
          (t • (jumpMatrix N c + Matrix.diagonal (fun j => exponentWeight c * (N : ℝ) * (grid j) ^ 2)))
          *ᵥ (fun _ => 1)) i)) →
      μ {ω | C / Real.sqrt (N : ℝ) < average ω} ≤
        ENNReal.ofReal (Real.exp ((3 * c * exponentWeight c) * t +
          exponentWeight c * (N : ℝ) * (grid i) ^ 2 - exponentWeight c * (C ^ 2 * t)))) ∧
    (∀ (N : ℕ) (c : ℝ), 0 < N → (1 : ℝ) / 2 ≤ c → ∀ pi : Fin (N + 1) → ℝ,
      (∀ i, 0 ≤ pi i) → (∑ i, pi i) = 1 →
      (∑ i, pi i * (jumpMatrix N c *ᵥ (fun j => lyapunov (N : ℝ) c (grid j))) i) = 0 →
      (∑ i, pi i * lyapunov (N : ℝ) c (grid i)) ≤ 2 * Real.exp (6 * c * exponentWeight c)) := by
  sorry

end OMA.S_mo_186203
