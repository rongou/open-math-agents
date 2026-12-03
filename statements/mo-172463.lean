import Mathlib

open scoped Matrix

namespace OMA.S_mo_172463

/-- For the two-atom measure δ₀+δ₁, the kernel matrix has two equal squared
    singular values `a²/(1+a²)²`, which tend to zero as `a→0`. This proves
    the finite two-atom matrix calculation, not the general classification.
    Source: https://mathoverflow.net/questions/172463
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    (∀ a : ℝ,
      let p : Fin 2 → ℝ := ![0, 1]
      let K : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
        a * (p i - p j) / ((p i - p j)^2 + a^2)
      ∀ i j : Fin 2, (∑ k : Fin 2, K k i * K k j) = if i = j then (a / (1 + a^2))^2 else 0) ∧
    Filter.Tendsto (fun a : ℝ => (a / (1 + a^2))^2) (nhds 0) (nhds 0) := by
  sorry

end OMA.S_mo_172463