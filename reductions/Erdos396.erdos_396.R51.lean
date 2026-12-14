import FormalConjectures.ErdosProblems.«396»
import Mathlib

/-!
# A prime split on one explicit progression

Write `w = k + 1` and `M` for the product of `p ^ (v_p(w!) + 1)` over the
prime divisors of `w!`. The progression is `n ≡ -1 (mod M)`.

The congruence fixes the small-prime valuations of the window and forces enough
low carries to cover them. Above `w`, the remaining inequalities compare the
window valuations with Kummer's carry count for doubling `n`.
-/

namespace OMA.R_Erdos396_erdos_396_R51

open Finset

/-- At every endpoint in the progression, the small-prime valuation is that of
`(k + 1)!` and is covered by the valuation of the central binomial coefficient. -/
def H1 : Prop :=
  ∀ k n : ℕ, k < n →
    (∏ p ∈ (k + 1).factorial.primeFactors, p ^ ((k + 1).factorial.factorization p + 1)) ∣ n + 1 →
    ∀ p : ℕ, p.Prime → p ≤ k + 1 →
      (n.descFactorial (k + 1)).factorization p = (k + 1).factorial.factorization p ∧
      (k + 1).factorial.factorization p ≤ n.centralBinom.factorization p

/-- For each width, find an endpoint in the progression whose large-prime
valuation demands are met by the carry counts. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∏ p ∈ (k + 1).factorial.primeFactors, p ^ ((k + 1).factorial.factorization p + 1)) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k + 1 < p →
      (n.descFactorial (k + 1)).factorization p ≤
        ((Ico 1 (Nat.log p (n + n) + 1)).filter (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)).card

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  intro hsmall hlarge k
  obtain ⟨n, hkn, halign, hlarge⟩ := hlarge k
  have hne := (Nat.descFactorial_pos.mpr (Nat.succ_le_of_lt hkn)).ne'
  refine ⟨n, (Nat.factorization_le_iff_dvd hne (Nat.centralBinom_ne_zero n)).mp ?_⟩
  intro p
  by_cases hp : p.Prime
  · by_cases hpk : p ≤ k + 1
    · obtain ⟨heq, hle⟩ := hsmall k n hkn halign p hp hpk
      exact heq.le.trans hle
    · rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
        Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
      exact hlarge p hp (Nat.lt_of_not_ge hpk)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OMA.R_Erdos396_erdos_396_R51
