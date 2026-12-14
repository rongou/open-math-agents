import OMAReductions.R_OeisA7468_conjecture_R1_H2_R1

-- Reduction OeisA7468.conjecture.R1.H2.R1.H2.R1 of step OeisA7468.conjecture.R1.H2.R1.H2
-- Credit: @dreadloop

namespace OMA.R_OeisA7468_conjecture_R1_H2_R1_H2_R1

/-- Finite block: the target claim for rows with `100 < n ≤ 200`. The primes
needed for these block sums run through index `20100` (the largest is below
`479 ^ 2`), so the packed-prime and factorial-gcd certificate pattern used
for the sibling finite range through `n = 100` extends to this block. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 200 → n % 2 = 1 → OeisA7468.a n % 8 = 1 →
    (∃ r : Fin 3465, OeisA7468.a n % 3465 = (r.val * r.val) % 3465) →
    ∀ t : ℕ, t * (t + 1) ≠ 2 * (OeisA7468.a n / 8)

/-- Tail: the target claim for rows with `200 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → n % 2 = 1 → OeisA7468.a n % 8 = 1 →
    (∃ r : Fin 3465, OeisA7468.a n % 3465 = (r.val * r.val) % 3465) →
    ∀ t : ℕ, t * (t + 1) ≠ 2 * (OeisA7468.a n / 8)

theorem main : H1 → H2 → OMA.R_OeisA7468_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hn hodd h8 hqr t
  by_cases hle : n ≤ 200
  · exact h1 n hn hle hodd h8 hqr t
  · exact h2 n (by omega) hodd h8 hqr t

end OMA.R_OeisA7468_conjecture_R1_H2_R1_H2_R1
