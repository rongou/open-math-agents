import Mathlib

namespace OMA.S_mo_67684

/-- On the incomplete flat punctured cylinder `((ℝ / 2πℤ) × ℝ) \ {(-π/2, 0)}`, lifted to its
universal cover `ℝ² \ {(-π/2 + 2πk, 0) | k ∈ ℤ}`, the unit-speed geodesic `c(t) = (t, 0)`
(1) stays in the punctured manifold for `t ∈ [0, 3π/2)`,
(2) is minimizing on `[0, π]` (every deck translate `(t + 2πk, 0)` has Euclidean distance `≥ t`),
(3) stops being minimizing for every `t ∈ (π, 3π/2)` (there is a 2-segment path in the punctured
    cover from `(0, 0)` to `(t - 2π, 0)` of length `< t`), yet
(4) at `t₀ = π`, there is no other unit-speed geodesic `s ↦ (s cos θ, s sin θ)` in the punctured
    cover of length `π` joining `(0, 0)` to any deck translate `(π + 2πk, 0)` (and the metric is
    flat, so there are no conjugate points). -/
theorem main :
    let P : Set (ℝ × ℝ) := {p | ∃ k : ℤ, p = (-Real.pi / 2 + 2 * Real.pi * k, 0)}
    (∀ t : ℝ, 0 ≤ t → t < 3 * Real.pi / 2 → (t, (0 : ℝ)) ∉ P) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ Real.pi → ∀ k : ℤ, t ≤ |t + 2 * Real.pi * k|) ∧
    (∀ t : ℝ, Real.pi < t → t < 3 * Real.pi / 2 →
      ∃ δ : ℝ, 0 < δ ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          (s * ((t - 2 * Real.pi) / 2), s * δ) ∉ P ∧
          ((1 - s) * ((t - 2 * Real.pi) / 2) + s * (t - 2 * Real.pi), (1 - s) * δ) ∉ P) ∧
        2 * Real.sqrt (((t - 2 * Real.pi) / 2) ^ 2 + δ ^ 2) < t) ∧
    (∀ θ : ℝ, ∀ k : ℤ,
      (∀ s : ℝ, 0 ≤ s → s ≤ Real.pi → (s * Real.cos θ, s * Real.sin θ) ∉ P) →
      (Real.pi * Real.cos θ, Real.pi * Real.sin θ) = (Real.pi + 2 * Real.pi * k, 0) →
      Real.cos θ = 1 ∧ Real.sin θ = 0) := by
  sorry

end OMA.S_mo_67684
