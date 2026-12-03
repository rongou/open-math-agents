import OMAReductions.R_CramerConjecture_cramer_conjecture_R2

-- Credit: @Oceanswave

/-!
# Cramér's Conjecture: Dyadic-Block Short-Interval Prime Criterion

`CramerConjecture.cramer_conjecture.R2.H2` asks for `C, N : ℕ` such that
`primeGap n ≤ C * (Nat.log 2 (Nat.nth Nat.Prime n)) ^ 2` for all `n ≥ N`.

This reduction completely eliminates `Nat.nth Nat.Prime`, `primeGap`, and `Nat.log 2` from
the open core, reducing it to a purely elementary dyadic short-interval prime existence
statement: there exist `C, k₀ : ℕ` such that for every `k ≥ k₀` and every `x ∈ [2^k, 2^(k+1))`,
there exists a prime `p` with `x < p ≤ x + C * k ^ 2`.

* `H1`: Bridge proving that for any `C, k₀ : ℕ`, the dyadic short-interval prime bound implies
  `primeGap n ≤ C * (Nat.log 2 (Nat.nth Nat.Prime n)) ^ 2` for all `n ≥ 2 ^ k₀`.
* `H2`: Purely elementary dyadic-block short-interval prime existence (`∀ k ≥ k₀,
  ∀ x ∈ [2^k, 2^(k+1)), ∃ p.Prime, x < p ∧ p ≤ x + C * k ^ 2`).
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_R2_H2_R1

/-- Bridge: any dyadic short-interval prime bound `(C, k₀)` yields Cramér's integer prime-gap
bound with explicit threshold `N = 2 ^ k₀`. -/
def H1 : Prop :=
  ∀ C k₀ : ℕ,
    (∀ k : ℕ, k₀ ≤ k → ∀ x : ℕ, 2 ^ k ≤ x → x < 2 ^ (k + 1) →
      ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + C * k ^ 2) →
    ∀ n : ℕ, 2 ^ k₀ ≤ n → primeGap n ≤ C * Nat.log 2 (Nat.nth Nat.Prime n) ^ 2

/-- Elementary dyadic short-interval prime existence: for all sufficiently large dyadic scales `k`
and every `x ∈ [2^k, 2^(k+1))`, there is a prime in `(x, x + C * k ^ 2]`. -/
def H2 : Prop :=
  ∃ C k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ x : ℕ, 2 ^ k ≤ x → x < 2 ^ (k + 1) →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + C * k ^ 2

theorem main : H1 → H2 → OMA.R_CramerConjecture_cramer_conjecture_R2.H2 := by
  intro h1 h2
  obtain ⟨C, k₀, hblk⟩ := h2
  exact ⟨C, 2 ^ k₀, h1 C k₀ hblk⟩

end OMA.R_CramerConjecture_cramer_conjecture_R2_H2_R1
