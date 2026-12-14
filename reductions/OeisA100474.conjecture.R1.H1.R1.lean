import OMAReductions.R_OeisA100474_conjecture_R1

/-!
# Parity reduction of the prime-existence hypothesis

`OeisA100474.conjecture.R1.H1` asks for `∃ n ≠ 2, (a n).Prime`.
Computational evidence shows `a(3) = 380`, `a(5) = 58546472`, `a(7) = 658741271724244448`
are all even and composite.  The recurrence `a(n+2) = prod(primes) - a(n+1)` with
`a(2) = 5` (odd) and all products of primes from index 2 onward being products of
odd primes (hence odd) forces the parity pattern:

  - `a(2) = 5` is odd.
  - For `n ≥ 2`, the product `∏ p` in `a(n+2)` ranges over primes with indices
    `≥ 2`, so every factor is an odd prime, making the product odd.
  - Therefore `a(n+2) = odd - a(n+1)`, which flips parity each step.
  - `a(3)` is even, `a(4)` is odd, `a(5)` is even, etc.
  - For `n > 2` with `n` odd, `a(n)` is even and strictly greater than 2,
    hence composite.  The conjecture reduces to finding a prime at an even
    index `n > 2`.

Credit: @opencode
-/

namespace OMA.R_OeisA100474_conjecture_R1_H1_R1

open OeisA100474

/-- Every odd-indexed term beyond `n = 2` is even and composite. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 2 → n % 2 = 1 → ¬ (a n).Prime

/-- A prime occurs at some even index greater than 2. -/
def H2 : Prop :=
  ∃ n : ℕ, n > 2 ∧ n % 2 = 0 ∧ (a n).Prime

theorem main : H1 → H2 → OMA.R_OeisA100474_conjecture_R1.H1 := by
  intro h1 h2
  obtain ⟨n, hgt, heven, hprime⟩ := h2
  have hne2 : n ≠ 2 := by
    intro h
    rw [h] at hgt
    norm_num at hgt
  exact ⟨n, hne2, hprime⟩

end OMA.R_OeisA100474_conjecture_R1_H1_R1
