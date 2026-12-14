import OMAStatements.S_mo_465877
import Mathlib

open OMA.S_mo_465877 Finset

theorem OMA.solution : type_of% @OMA.S_mo_465877.main := by
  intro n a ha c
  let S := univ.biUnion fun i => (a i).primeFactors
  have hK : ∀ i j, (K (a i) (a j) : ℝ) =
      ∑ p ∈ S, ((a i).factorization p : ℝ) * ((a j).factorization p : ℝ) := by
    intro i j; unfold K; push_cast
    refine sum_subset (fun p hp => mem_biUnion.2 ⟨i, mem_univ _, Nat.mem_primeFactors.2
      ⟨(Nat.mem_primeFactors.1 hp).1, (Nat.mem_primeFactors.1 hp).2.1.trans (Nat.gcd_dvd_left _ _),
        by have := ha i; omega⟩⟩) fun p _ hp => ?_
    by_cases h : p.Prime ∧ p ∣ a i
    · have h2 : ¬ p ∣ a j := fun h2 => hp (Nat.mem_primeFactors.2
        ⟨h.1, Nat.dvd_gcd h.2 h2, Nat.gcd_ne_zero_left (by have := ha i; omega)⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd h2]
    · rcases not_and_or.1 h with h1 | h1
      · simp [Nat.factorization_eq_zero_of_not_prime _ h1]
      · simp [Nat.factorization_eq_zero_of_not_dvd h1]
  simp_rw [hK, mul_sum]
  rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
  refine sum_nonneg fun p _ => ?_
  convert mul_self_nonneg (∑ i, c i * ((a i).factorization p : ℝ))
  rw [sum_mul_sum]; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
