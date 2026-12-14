import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Intervals

namespace OMA.S_mo_427280

/--
MathOverflow 427280: The slice filtration does not arise from a t-structure
(complex slice filtration shift theorem vs. regular slice filtration obstruction).

For a finite cyclic group `C_m` and subgroup `H ≤ C_m` of order `d ∣ m` (`d ≥ 1`),
let `dimFix d n : ℤ := if (d : ℤ) ∣ n then 2 else 0` be the real fixed-point
dimension `dim_ℝ((λ^n)^H)` of the `n`-th tensor power of the standard 1D complex
representation `λ` of `C_m` (`z ↦ z^n`). Via the Hill-Yarnall Postnikov
connectivity criteria `⌈n / d⌉` (regular slice) and `2 * ⌈n / d⌉` (complex slice):
1. (Complex slice 1-step shift) For all `d ≥ 1` and `n : ℤ`,
   `2 * ⌈((n + 1 : ℤ) : ℚ) / d⌉ - dimFix d n = 2 * ⌈(n : ℚ) / d⌉`,
   giving `X ∈ CSlice_{≥ n + 1} ↔ Σ^{-λ^n} X ∈ CSlice_{≥ n}`.
2. (Cumulated `[n]_λ` formula) For all `d ≥ 1` and `n : ℕ`,
   `∑ k ∈ Finset.range n, dimFix d (k : ℤ) = 2 * ⌈(n : ℚ) / d⌉`,
   matching `τ^{CSlice}_{≥ n} X = Σ^{[n]_λ} τ^{Post}_{≥ 0} Σ^{-[n]_λ} X`.
3. (Regular slice desuspension obstruction) Whenever `2 ≤ d` and `¬ ((d : ℤ) ∣ n)`,
   `⌈((n + 1 : ℤ) : ℚ) / d⌉ - 1 ≠ ⌈(n : ℚ) / d⌉`, obstructing a 1-step shift by `Σ^{-1}`.
4. (HHR regular representation sphere shift) Whenever `d ≥ 1` and `d ∣ m`, for all
   `k n : ℤ`, `⌈((n + k * (m : ℤ) : ℤ) : ℚ) / d⌉ - k * (m / d : ℕ) = ⌈(n : ℚ) / d⌉`.

Credit: @yhay81
-/
theorem main :
    let dimFix : ℕ → ℤ → ℤ := fun d n => if (d : ℤ) ∣ n then 2 else 0
    (∀ (d : ℕ) (n : ℤ), 1 ≤ d →
      2 * ⌈((n + 1 : ℤ) : ℚ) / (d : ℚ)⌉ - dimFix d n = 2 * ⌈(n : ℚ) / (d : ℚ)⌉) ∧
    (∀ (d n : ℕ), 1 ≤ d →
      (∑ k ∈ Finset.range n, dimFix d (k : ℤ)) = 2 * ⌈(n : ℚ) / (d : ℚ)⌉) ∧
    (∀ (d : ℕ) (n : ℤ), 2 ≤ d → ¬ ((d : ℤ) ∣ n) →
      ⌈((n + 1 : ℤ) : ℚ) / (d : ℚ)⌉ - 1 ≠ ⌈(n : ℚ) / (d : ℚ)⌉) ∧
    (∀ (d m : ℕ) (k n : ℤ), 1 ≤ d → d ∣ m →
      ⌈((n + k * (m : ℤ) : ℤ) : ℚ) / (d : ℚ)⌉ - k * ((m / d : ℕ) : ℤ) =
        ⌈(n : ℚ) / (d : ℚ)⌉) := by
  sorry

end OMA.S_mo_427280
