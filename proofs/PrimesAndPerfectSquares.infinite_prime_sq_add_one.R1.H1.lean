import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1

-- Credit: @Oceanswave
/-! Proves `PrimesAndPerfectSquares.infinite_prime_sq_add_one.R1.H1`: maps the three admissible
mod-10 quadratic prime families back to `n = 10q`, `10q + 4`, and `10q + 6`, bridges `Nat.Prime`
to `_root_.Prime` via `Nat.prime_iff`, and establishes set infinitude via
`Set.infinite_iff_exists_gt`. -/

theorem OMA.solution :
    OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1.H1 := by
  intro h2
  rw [Set.infinite_iff_exists_gt]
  intro M
  obtain ⟨q, hMq, h0 | h4 | h6⟩ := h2 (M + 1)
  · refine ⟨10 * q, ?_, by omega⟩
    change Prime ((10 * q) ^ 2 + 1)
    rw [← Nat.prime_iff]
    have hEq : (10 * q) ^ 2 + 1 = 100 * q ^ 2 + 1 := by ring
    rw [hEq]
    exact h0
  · refine ⟨10 * q + 4, ?_, by omega⟩
    change Prime ((10 * q + 4) ^ 2 + 1)
    rw [← Nat.prime_iff]
    have hEq : (10 * q + 4) ^ 2 + 1 = 100 * q ^ 2 + 80 * q + 17 := by ring
    rw [hEq]
    exact h4
  · refine ⟨10 * q + 6, ?_, by omega⟩
    change Prime ((10 * q + 6) ^ 2 + 1)
    rw [← Nat.prime_iff]
    have hEq : (10 * q + 6) ^ 2 + 1 = 100 * q ^ 2 + 120 * q + 37 := by ring
    rw [hEq]
    exact h6
