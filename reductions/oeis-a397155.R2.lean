import OMAStatements.S_oeis_a397155

-- Reduction oeis-a397155.R2 of A397155: Least prime p such that n^3 - p is semiprime.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a397155: split by the parity of `n`

* Every even `n > 1` for which `n^3/2 - 1` is prime is settled here:
  `n^3 = 2 * (n^3/2 - 1) + 2` (this covers `n = 2`, `4`, `6`, `10`, ...).
* `H1` (odd `n`): Lemoine's conjecture restricted to cubes, `n^3 = 2q + r` with `q`, `r` prime
  (the semiprime is `2q`).
* `H2` (even `n`): the remaining even cubes, those with `n^3/2 - 1` composite.
-/

namespace OMA.R_oeis_a397155_R2

/-- Lemoine's conjecture on odd cubes: every odd cube `n^3 > 1` is `2q + r` with `q`, `r` prime. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r

/-- Even cubes for which the trivial representation `2 * (n^3/2 - 1) + 2` is unavailable. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 1 < n → ¬ (n ^ 3 / 2 - 1).Prime →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n ^ 3 = p * q + r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397155.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · by_cases hp : (n ^ 3 / 2 - 1).Prime
    · refine ⟨2, n ^ 3 / 2 - 1, 2, Nat.prime_two, hp, Nat.prime_two, ?_⟩
      obtain ⟨k, rfl⟩ := he
      have h8 : (k + k) ^ 3 = 8 * k ^ 3 := by ring
      have hk : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ (by omega)
      rw [h8]
      omega
    · exact h2 n he hn hp
  · obtain ⟨q, r, hq, hr, h⟩ := h1 n ho hn
    exact ⟨2, q, r, Nat.prime_two, hq, hr, h⟩

end OMA.R_oeis_a397155_R2
