import OMAStatements.S_oeis_a159578
import Mathlib

/-!
# Reduction oeis-a159578.R1 of A159578

A159578 lists the primorials `p_1 * ... * p_k` that are divisible by the partial sum
`p_1 + ... + p_k` of the same primes. Alladi and Erdos (1977, p. 290) conjectured that
the sequence is infinite; this is still open.

`H1` is the conjecture in the "smooth partial sums" form that any proof has to attack:
infinitely many `k` for which `p_1 + ... + p_k` is squarefree and has all its prime
factors below the `k`-th prime `p_k`. `H2` is the elementary arithmetic lemma that turns
that factorization statement back into divisibility by `p_1 * ... * p_k` (the product of
the first `k` primes is exactly the product of the primes below `p_k`, and a squarefree
number with these prime factors divides it). `H2` is a standard fact about `Nat.nth`
and squarefree numbers that Mathlib does not record for this primorial product.
Together they give the target. Concrete qualifying indices (1, 3, 8, 13, 23, ...)
can be checked directly from the definitions; `H1` says that they do not stop.

Sources: https://oeis.org/A159578, https://oeis.org/A051838.
-/

namespace OMA.R_oeis_a159578_R1

open OMA.S_oeis_a159578

/-- The open form of the conjecture: infinitely many `k` for which the sum of the first
`k` primes is squarefree and has all its prime factors below the `k`-th prime. -/
def H1 : Prop :=
  Set.Infinite {k : ℕ | 0 < k ∧ Squarefree (primeSum k) ∧
    ∀ p : ℕ, p.Prime → p ∣ primeSum k → p < Nat.nth Nat.Prime k}

/-- The arithmetic step: a squarefree `primeSum k` whose prime factors are all below the
`k`-th prime divides the product of the first `k` primes. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → Squarefree (primeSum k) →
    (∀ p : ℕ, p.Prime → p ∣ primeSum k → p < Nat.nth Nat.Prime k) →
    primeSum k ∣ primeProduct k

lemma primeProduct_pos (k : ℕ) : 0 < primeProduct k := by
  unfold primeProduct
  exact Finset.prod_pos fun i _ =>
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos

lemma primeProduct_lt_succ (k : ℕ) : primeProduct k < primeProduct (k + 1) := by
  have hpos : 0 < primeProduct k := primeProduct_pos k
  have hp : 1 < Nat.nth Nat.Prime k :=
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).one_lt
  calc primeProduct k < Nat.nth Nat.Prime k * primeProduct k :=
        lt_mul_of_one_lt_left hpos hp
    _ = primeProduct k * Nat.nth Nat.Prime k := Nat.mul_comm _ _
    _ = primeProduct (k + 1) := by
        unfold primeProduct
        rw [Finset.prod_range_succ]

lemma primeProduct_strictMono : StrictMono primeProduct :=
  strictMono_nat_of_lt_succ primeProduct_lt_succ

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159578.main := by
  intro h1 h2
  have hsub : (fun k => primeProduct k) ''
      {k : ℕ | 0 < k ∧ Squarefree (primeSum k) ∧
        ∀ p : ℕ, p.Prime → p ∣ primeSum k → p < Nat.nth Nat.Prime k} ⊆
      {n : ℕ | ∃ k : ℕ, 0 < k ∧ n = primeProduct k ∧ primeSum k ∣ n} := by
    rintro n ⟨k, ⟨hk, hsq, hlt⟩, rfl⟩
    exact ⟨k, hk, rfl, h2 k hk hsq hlt⟩
  exact Set.Infinite.mono hsub (h1.image primeProduct_strictMono.injective.injOn)

end OMA.R_oeis_a159578_R1
