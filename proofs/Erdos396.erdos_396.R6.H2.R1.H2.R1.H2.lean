import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H2_R1

/-! A logarithmic bound for distinct prime divisors, summed over offsets. -/

open Finset Nat
open scoped BigOperators Classical

private lemma divisor_weight (Q : Finset ℕ) (x : ℕ) (hx : x ≠ 0)
    (hQ : Q ⊆ x.primeFactors) : (∑ p ∈ Q, log 2 p) ≤ log 2 x := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [← prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ p ∈ Q, p := prod_le_prod' fun p hp =>
      pow_log_le_self 2 (Nat.mem_primeFactors.mp (hQ hp)).1.ne_zero
    _ ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero hx)
      ((prod_dvd_prod_of_subset Q x.primeFactors id hQ).trans (prod_primeFactors_dvd x))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H2_R1.H2 := by
  classical
  intro k s r _ _
  let M := (k + 1).factorial * primorial (k + 2)
  refine ⟨2 ^ M, ?_⟩
  intro T hT
  let n := fun t : ℕ => M * (t + 1) - 1
  let S := (range T).filter fun t =>
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n t - i → p ≤ nthRoot s T
  let P := (Ioc (nthRoot r T) (nthRoot s T)).filter Nat.Prime
  change ∀ i ≤ k, (∑ p ∈ P, log 2 p * (S.filter fun t => p ∣ n t - i).card) ≤ (2 * log 2 T) * S.card
  intro i hi
  have hM : M ≤ 2 ^ log 2 T :=
    (Nat.le_log_of_pow_le (by decide) hT).trans Nat.lt_two_pow_self.le
  have each (t : ℕ) (ht : t ∈ S) :
      (∑ p ∈ P.filter (fun p => p ∣ n t - i), log 2 p) ≤ 2 * log 2 T := by
    have ht' := mem_filter.mp ht
    have hx : n t - i ≠ 0 := by
      intro hz
      obtain ⟨p, hlarge, hp⟩ := exists_infinite_primes (nthRoot s T + 1)
      have := ht'.2 i hi p hp (by simp [hz])
      omega
    apply (divisor_weight _ _ hx ?_).trans
    · apply Nat.le_of_lt_succ
      apply Nat.log_lt_of_lt_pow hx
      calc
        n t - i ≤ M * (t + 1) := by dsimp [n]; omega
        _ ≤ M * T := Nat.mul_le_mul_left _ (mem_range.mp ht'.1)
        _ < 2 ^ log 2 T * 2 ^ (log 2 T + 1) :=
          Nat.mul_lt_mul_of_le_of_lt hM (Nat.lt_pow_succ_log_self (by decide) T) (by positivity)
        _ = _ := by rw [← pow_add]; congr 1; omega
    · intro p hp
      obtain ⟨hpP, hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hpP).2, hd, hx⟩
  calc
    _ = ∑ p ∈ P, ∑ t ∈ S, if p ∣ n t - i then log 2 p else 0 := by
      apply sum_congr rfl
      intro p _
      rw [← sum_filter]
      simp [Nat.mul_comm]
    _ = ∑ t ∈ S, ∑ p ∈ P.filter (fun p => p ∣ n t - i), log 2 p := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ _t ∈ S, 2 * log 2 T := sum_le_sum each
    _ = _ := by simp [S, n, M, Nat.mul_comm]
