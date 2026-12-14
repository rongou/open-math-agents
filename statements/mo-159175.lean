import Mathlib

namespace OMA.S_mo_159175

/-- For any `n : ℕ` and radius `ε > 0`, the Brieskorn link
`V(2, n) = { z ∈ ℂ^(n+1) : ∑ k, z_k^2 = 0 ∧ ∑ k, ‖z_k‖^2 = ε^2 }`
is homeomorphic to the unit tangent sphere bundle of `S^n`,
`UT(S^n) = { (u, v) ∈ ℝ^(n+1) × ℝ^(n+1) : ∑ k, u_k^2 = 1 ∧ ∑ k, v_k^2 = 1 ∧ ∑ k, u_k * v_k = 0 }`. -/
theorem main :
    ∀ (n : ℕ) (ε : ℝ), 0 < ε →
    Nonempty
      ({ z : Fin (n + 1) → ℂ //
          (∑ k : Fin (n + 1), (z k) ^ 2 = 0) ∧
          (∑ k : Fin (n + 1), ‖z k‖ ^ 2 = ε ^ 2) } ≃ₜ
       { p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) //
          (∑ k : Fin (n + 1), (p.1 k) ^ 2 = 1) ∧
          (∑ k : Fin (n + 1), (p.2 k) ^ 2 = 1) ∧
          (∑ k : Fin (n + 1), p.1 k * p.2 k = 0) }) := by
  sorry

end OMA.S_mo_159175
