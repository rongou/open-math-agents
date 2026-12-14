import Mathlib

namespace OMA.S_mo_76890

/-- Bounded-distortion pressure estimate (MO 76890):
If `Λ : ℕ → ℝ` is positive on `n ≥ 1` and satisfies the bounded-distortion
quasi-multiplicativity `exp (-V) * Λ m * Λ n ≤ Λ (m + n) ≤ exp V * Λ m * Λ n`
for some `V ≥ 0`, then the pressure `P = lim_{n → ∞} (1 / n) * log (Λ n)` exists
and satisfies `|P - (1 / n) * log (Λ n)| ≤ V / n` for every `n ≥ 1`. -/
theorem main :
    ∀ (V : ℝ), 0 ≤ V → ∀ (Λ : ℕ → ℝ),
    (∀ n, 1 ≤ n → 0 < Λ n) →
    (∀ m n, 1 ≤ m → 1 ≤ n → Real.exp (-V) * Λ m * Λ n ≤ Λ (m + n)) →
    (∀ m n, 1 ≤ m → 1 ≤ n → Λ (m + n) ≤ Real.exp V * Λ m * Λ n) →
    ∃ P : ℝ,
      Filter.Tendsto (fun n : ℕ => (1 / (n : ℝ)) * Real.log (Λ n)) Filter.atTop (nhds P) ∧
      ∀ n : ℕ, 1 ≤ n → |P - (1 / (n : ℝ)) * Real.log (Λ n)| ≤ V / (n : ℝ) := by
  sorry

end OMA.S_mo_76890
