import OMAStatements.S_oeis_a393131
import Mathlib

-- Reduction of A393131, the Euler liar index for odd moduli.
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a393131_R1

open OMA.S_oeis_a393131 (a)

-- A special Carmichael modulus has Euler liar index two.
-- See Proposition 3.4 of https://arxiv.org/abs/1109.3596.
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Squarefree (2 * n + 1) →
  ¬ (2 * n + 1).Prime → (∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n) →
  a n = 2

-- Infinitely many special Carmichael moduli, expressed by their prime factors.
-- See Remark 3.3 of https://arxiv.org/abs/1109.3596.
def H2 : Prop := ∀ B : ℕ, ∃ n : ℕ, B < n ∧ Squarefree (2 * n + 1) ∧
  ¬ (2 * n + 1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n

-- The exact index for a product of two distinct odd primes.
def H3 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 2 < p → p < q →
  a ((p * q - 1) / 2) = 2 * (p - 1) * (q - 1) / (Nat.gcd (p - 1) (q - 1)) ^ 2

-- A two-linear-form case of Dickson's conjecture. The forms are admissible
-- since taking d divisible by any given prime makes both forms 1 modulo it.
def H4 : Prop := ∀ t B : ℕ, 2 ≤ t → ∃ d : ℕ, B < d ∧ d % 2 = 0 ∧
  (d + 1).Prime ∧ (t * d + 1).Prime

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a393131.main := by
  intro hIndexTwo hCarmichael hSemiprime hPrimePair k hk hkEven
  apply Set.infinite_of_forall_exists_gt
  intro B
  by_cases hkTwo : k = 2
  · obtain ⟨n, hn, hSquarefree, hComposite, hDiv⟩ := hCarmichael B
    have hnPos : 1 ≤ n := by omega
    exact ⟨n, ⟨hnPos, (hIndexTwo n hnPos hSquarefree hComposite hDiv).trans hkTwo.symm⟩, hn⟩
  · let t := k / 2
    have hkt : 2 * t = k := by omega
    have ht : 2 ≤ t := by omega
    obtain ⟨d, hd, hdEven, hp, hq⟩ := hPrimePair t B ht
    have hdPos : 0 < d := by omega
    have htMul : 2 * d ≤ t * d := Nat.mul_le_mul_right d ht
    have hindex := hSemiprime (d + 1) (t * d + 1) hp hq (by omega) (by omega)
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.gcd_eq_left (dvd_mul_left d t)] at hindex
    have hnum : 2 * d * (t * d) = (2 * t) * d ^ 2 := by ring
    rw [hnum, Nat.mul_div_cancel _ (by positivity : 0 < d ^ 2), hkt] at hindex
    have hprod := Nat.mul_le_mul_left (d + 1) (show 2 ≤ t * d + 1 by omega)
    let n := ((d + 1) * (t * d + 1) - 1) / 2
    have hn : d ≤ n := by omega
    exact ⟨n, ⟨by omega, hindex⟩, by omega⟩

end OMA.R_oeis_a393131_R1
