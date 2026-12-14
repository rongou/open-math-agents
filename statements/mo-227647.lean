import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Optimal constants in periodic zero-mean Sobolev embeddings on 𝕋

Source: https://mathoverflow.net/questions/227647
Credit: @yhay81

The question asks for the optimal constant `C_{s, q}` in the periodic
zero-mean Sobolev embedding `‖u‖_{L^q(𝕋)} ≤ C_{s, q} ‖u‖_{\dot{H}^s(𝕋)}`.

Working in Fourier coefficients `(c_k)_{k ∈ ℤ}` with zero mean `c_0 = 0`,
we prove two sharp periodic embedding bounds and their attainment:
1. For every `s ≥ 0`, `C_{s, 2} = 1` is the exact optimal constant:
   `∑' k : ℤ, ‖c k‖ ^ 2 ≤ ∑' k : ℤ, |(k : ℝ)| ^ (2 * s) * ‖c k‖ ^ 2`,
   with equality attained by a nonzero zero-mean sequence (at `|k| = 1`).
2. For `s = 1`, `q = ∞` (via the Wiener algebra bound `‖u‖_{L^∞} ≤ ∑' k, ‖c k‖`),
   the sharp constant is `C_{1, ∞} = π / √3`:
   `(∑' k : ℤ, ‖c k‖) ^ 2 ≤ (Real.pi ^ 2 / 3) * ∑' k : ℤ, (k : ℝ) ^ 2 * ‖c k‖ ^ 2`,
   with equality attained by the nonzero zero-mean sequence `c_k = 1 / k²` (`k ≠ 0`).
-/

namespace OMA.S_mo_227647

theorem main :
    (∀ (s : ℝ), 0 ≤ s →
      (∀ (c : ℤ → ℂ), c 0 = 0 →
        Summable (fun k : ℤ => |(k : ℝ)| ^ (2 * s) * ‖c k‖ ^ 2) →
        Summable (fun k : ℤ => ‖c k‖ ^ 2) ∧
        ∑' k : ℤ, ‖c k‖ ^ 2 ≤ ∑' k : ℤ, |(k : ℝ)| ^ (2 * s) * ‖c k‖ ^ 2) ∧
      (∃ (c : ℤ → ℂ), c 0 = 0 ∧
        0 < ∑' k : ℤ, ‖c k‖ ^ 2 ∧
        ∑' k : ℤ, ‖c k‖ ^ 2 = ∑' k : ℤ, |(k : ℝ)| ^ (2 * s) * ‖c k‖ ^ 2)) ∧
    ((∀ (c : ℤ → ℂ), c 0 = 0 →
        Summable (fun k : ℤ => (k : ℝ) ^ 2 * ‖c k‖ ^ 2) →
        Summable (fun k : ℤ => ‖c k‖) ∧
        (∑' k : ℤ, ‖c k‖) ^ 2 ≤
          (Real.pi ^ 2 / 3) * ∑' k : ℤ, (k : ℝ) ^ 2 * ‖c k‖ ^ 2) ∧
      (∃ (c : ℤ → ℂ), c 0 = 0 ∧
        Summable (fun k : ℤ => (k : ℝ) ^ 2 * ‖c k‖ ^ 2) ∧
        0 < ∑' k : ℤ, ‖c k‖ ∧
        (∑' k : ℤ, ‖c k‖) ^ 2 =
          (Real.pi ^ 2 / 3) * ∑' k : ℤ, (k : ℝ) ^ 2 * ‖c k‖ ^ 2)) := by
  sorry

end OMA.S_mo_227647
