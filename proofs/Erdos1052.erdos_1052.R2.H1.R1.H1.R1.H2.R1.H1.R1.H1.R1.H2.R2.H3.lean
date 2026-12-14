import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2
import Mathlib

-- Source step: Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R2.H3
-- Source proof: proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R2.H3.lean (Git blob 2f884f94e2953e8337fddc9a59f9279a8eb30a29)
-- Target step: Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R2.H3
-- Normalized body SHA-256: 64bc75bf6a1d83c8cd3104553651345b04055031773f67cc631deb2b9f791217
-- Corpus commit: 0b255468236cc12885629528c3dc5ada1aa75e68
-- Elaborate against the pinned OMA environment to confirm definitional equality.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R2.H3.lean (via LTS Wiki)
namespace _oma_reuse_0d9eeb633386c530a5b79943

-- adapted from proofs/Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1.H3.R2.H3.lean by @7fff-zip

/-!
Step `H3` of reduction `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1.H3.R2`.

For a unitary perfect `n`, write `n = 2^a * c * s`, where `c` collects the full powers of the odd
primes with exponent at least two and `s` is the product of the odd primes `S` with exponent one.
Then `c` is odd, `σ*(n) = 2n` reads `(1 + 2^a) σ*(c) ∏_{p ∈ S} (1 + p) = 2 * 2^a * c * s`, and
every `p ∈ S` lies in `[3, (1 + 2^a) σ*(c)]`.

The proof uses the product formula `sum_udiv_eq_prod` and the lemmas `small_two_exponent`
(which shows that `n` is even) and `support_bound` from the ancestor reduction
`Erdos1052.erdos_1052.R2`.
-/

open Finset

/-- Split a product over a finset containing `2` into the factor at `2`, the factors at the odd
elements with `g ≠ 1`, and the factors at the odd elements with `g = 1`. -/
theorem prod_split_two (s : Finset ℕ) (f g : ℕ → ℕ) (h2 : 2 ∈ s) :
    ∏ p ∈ s, f p = f 2 * (∏ p ∈ s.filter (fun p => p ≠ 2 ∧ g p ≠ 1), f p) *
      ∏ p ∈ s.filter (fun p => p ≠ 2 ∧ g p = 1), f p := by
  rw [← Finset.mul_prod_erase s f h2, mul_assoc,
    ← Finset.prod_filter_mul_prod_filter_not (s.erase 2) (fun p => g p ≠ 1)]
  congr 2
  · congr 1
    ext p
    simp [Finset.mem_filter, Finset.mem_erase, and_comm, and_left_comm]
  · congr 1
    ext p
    simp [Finset.mem_filter, Finset.mem_erase, and_comm, and_left_comm]

/-- A unitary perfect number is even. -/
theorem two_mem_primeFactors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  by_contra h
  have h0 : n.factorization 2 = 0 :=
    Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  have h6 := OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega)
  apply h
  rw [Nat.mem_primeFactors]
  refine ⟨Nat.prime_two, ?_, hn.2.ne'⟩
  rcases h6 with rfl | rfl | rfl <;> norm_num

private theorem _oma_reuse_source : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2.H3 := by
  intro n hn
  have h2 := two_mem_primeFactors hn
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨-, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0] at hsum
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  rw [prod_split_two _ _ n.factorization h2] at hsum hself
  have hS1 : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      n.factorization p = 1 := fun p hp => (Finset.mem_filter.mp hp).2.2
  have hA : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) :=
    Finset.prod_congr rfl (fun p hp => by rw [hS1 p hp, pow_one])
  have hB : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      p ^ n.factorization p =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p :=
    Finset.prod_congr rfl (fun p hp => by rw [hS1 p hp, pow_one])
  rw [hA] at hsum
  rw [hB] at hself
  have hbal : ((1 + 2 ^ n.factorization 2) *
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + q ^ n.factorization q))) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) =
      (2 * (2 ^ n.factorization 2 *
        ∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          q ^ n.factorization q)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
    rw [hsum]
    conv_lhs => rw [← hself]
    ring
  refine ⟨?_, hbal, ?_⟩
  · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hd
    obtain ⟨q, hq, hdq⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hd
    have hqm := Finset.mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hqm.1
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp (Nat.prime_two.dvd_of_dvd_pow hdq)
    exact hqm.2.1 this.symm
  · apply OMA.R_Erdos1052_erdos_1052_R2.support_bound _ _ hbal
    · exact Nat.mul_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)
    · intro p hp
      have hpm := Finset.mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors hpm.1, hpm.2.1⟩

end _oma_reuse_0d9eeb633386c530a5b79943

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2.H3 := by
  exact _oma_reuse_0d9eeb633386c530a5b79943._oma_reuse_source
