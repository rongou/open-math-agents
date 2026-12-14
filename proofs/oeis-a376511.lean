import OMAStatements.S_oeis_a376511
open OMA.S_oeis_a376511
-- Invariant 2 <= a n and a n /= 3 by Nat.rec. First rule: split the prime factor list of a n into
-- empty, one prime, or two or more primes. Second rule: case on small values of a (n+1).
-- Since sopfr 3 = 3 (decide +kernel), 3 is never reached.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376511.main) := by
  rintro ⟨a, ⟨h0, hs⟩, hall⟩
  have S : sopfr 3 = 3 := by decide +kernel
  have I : ∀ n, 2 ≤ a n ∧ a n ≠ 3 := Nat.rec (by simp [h0]) fun n ih => by
    have := Nat.prod_primeFactorsList (by omega : a n ≠ 0)
    have H := fun p h => (@Nat.prime_of_mem_primeFactorsList (a n) p h).two_le
    rcases hs n with ⟨-, e⟩ | ⟨hk, hl, -⟩ <;> [rcases hl : (a n).primeFactorsList with _ | ⟨p, _ | ⟨q, l⟩⟩; (have := Nat.mul_le_mul hk ih.1; rcases h : a (n+1) with _ | _ | _ | _ | m)] <;> simp_all [sopfr] <;> omega
  exact (hall 3 (by decide) 3 (by decide) S).elim fun n => (I n).2
