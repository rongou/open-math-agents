import Mathlib
/-! # Approximation of a given function by rational functions
https://mathoverflow.net/questions/144033 -/
namespace OMA.S_mo_144033
noncomputable def profile (k : ℂ) (t : ℝ) : ℂ := Real.sqrt t / Complex.sqrt (1 - (t : ℂ) - t*k^2)
noncomputable def approx (k : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  let t := (1+x^2)⁻¹
  ∑ j : Fin (n+1), ((n.choose j : ℝ) * t^(j:ℕ) * (1-t)^(n-(j:ℕ))) • profile k ((j:ℝ)/n)
theorem main : ∀ k : ℂ, k.im ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ,
  ‖approx k n x - 1 / Complex.sqrt ((x:ℂ)^2-k^2)‖ ≤ ε := by sorry
end OMA.S_mo_144033
