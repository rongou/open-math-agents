import OMAStatements.S_oeis_a234308

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a234308.R1: a(n) = |0 < k <= n/2: phi(k²)phi(n-k) - 1 is a Sophie Germain prime|, where phi(.) is Euler's totient function.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a234308_R1

open OMA.S_oeis_a234308

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 4 < n → ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 3 < n → (∃ k : ℕ, 0 < k ∧ k < n ∧ (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (n - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.totient j ^ 2 * Nat.totient (n - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (n - j) + 1).Prime))

/-- Step H3: conjunct 3 of the statement's `main`, copied verbatim -/
def H3 : Prop :=
  (∀ n : ℕ, 9 < n → n ≠ 14 → (∃ k q : ℕ, 0 < k ∧ k < n ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (n - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.dist (Nat.totient j) (Nat.totient (n - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (n - j)) + 1).Prime))

/-- Step H4: conjunct 4 of the statement's `main`, copied verbatim -/
def H4 : Prop :=
  (∀ n : ℕ, 5 < n → ∃ k x : ℕ, 0 < k ∧ k < n ∧ ArithmeticFunction.sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a234308.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a234308_R1
