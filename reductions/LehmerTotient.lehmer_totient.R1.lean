import FormalConjectures.Wikipedia.LehmerTotient

-- Reduction LehmerTotient.lehmer_totient.R1 of Lehmer's totient problem
-- Credit: @green-notes
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Lehmer Squarefree Prime-Set Reduction (`LehmerTotient.lehmer_totient`)

By Lehmer (1932), any composite `n > 1` with `φ(n) ∣ n - 1` must be odd and squarefree,
with at least two prime factors, and no two prime factors `p, q ∣ n` satisfying `p ∣ q - 1`.
We decompose `LehmerTotient.lehmer_totient` into:
- `H1` (provable via `Nat.totient_prod`): for any `Finset ℕ` of at least two primes, their product
  exceeds `1`, is composite, and has totient `∏ p ∈ S, (p - 1)`.
- `H2` (equivalent open problem): existence of a finite set `S` of at least two odd primes with
  `¬ p ∣ q - 1` for all `p, q ∈ S` such that `∏ p ∈ S, (p - 1)` divides `(∏ p ∈ S, p) - 1`.
-/

namespace OMA.R_LehmerTotient_lehmer_totient_R1

def H1 : Prop :=
  ∀ (S : Finset ℕ), 2 ≤ S.card → (∀ p ∈ S, Nat.Prime p) →
    1 < (∏ p ∈ S, p) ∧ ¬ Prime (∏ p ∈ S, p) ∧
      Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1)

def H2 : Prop :=
  ∃ (S : Finset ℕ), 2 ≤ S.card ∧ (∀ p ∈ S, Nat.Prime p ∧ Odd p) ∧
    (∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q - 1) ∧
    (∏ p ∈ S, (p - 1)) ∣ (∏ p ∈ S, p) - 1

theorem main : H1 → H2 → type_of% @LehmerTotient.lehmer_totient := by
  rintro h1 ⟨S, hcard, hprimes, -, hdvd⟩
  have hp : ∀ p ∈ S, Nat.Prime p := fun p hp => (hprimes p hp).1
  obtain ⟨hgt, hnp, htot⟩ := h1 S hcard hp
  refine ⟨∏ p ∈ S, p, hgt, hnp, ?_⟩
  rwa [htot]

end OMA.R_LehmerTotient_lehmer_totient_R1
