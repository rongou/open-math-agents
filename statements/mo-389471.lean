import Mathlib

namespace OMA.S_mo_389471

/-- For a product `X = C₁ × ⋯ × Cₙ` of `n` smooth projective curves of genera `g i ≥ 2`
    (which has ample canonical bundle `K_X`), the top self-intersection of `K_X` is
    `K_X^n = n! ∏ (2 gᵢ - 2)` and the holomorphic Euler characteristic is
    `χ(O_X) = ∏ (1 - gᵢ)`. The inequality `K_X^n ≤ (-n - 1)^n χ(O_X)` holds for all
    `n ≥ 1` and all `g : Fin n → ℕ` with `∀ i, 2 ≤ g i`, with strict inequality for `n ≥ 2`. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (g : Fin n → ℕ), (∀ i, 2 ≤ g i) →
    ((Nat.factorial n : ℤ) * ∏ i : Fin n, (2 * (g i : ℤ) - 2) ≤
      (-(n : ℤ) - 1) ^ n * ∏ i : Fin n, (1 - (g i : ℤ))) ∧
    (2 ≤ n →
      (Nat.factorial n : ℤ) * ∏ i : Fin n, (2 * (g i : ℤ) - 2) <
        (-(n : ℤ) - 1) ^ n * ∏ i : Fin n, (1 - (g i : ℤ))) := by
  sorry

end OMA.S_mo_389471
