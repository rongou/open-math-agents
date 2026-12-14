import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

theorem L (n : ℕ) (a : ZMod (n+2)) (h : a ^ (n+1) = 1)
    (H : ∀ q ∈ (n+1).primeFactorsList, a ^ ((n+1)/q) ≠ 1) : (n+2).Prime :=
  lucas_primality _ a h fun q hq hd => H q ((Nat.mem_primeFactorsList (by omega)).2 ⟨hq, hd⟩)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff _ _ _ _ hcls _ _ _ => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.2 ⟨Nat.prime_three,
    (dvd_pow_self 3 two_ne_zero).trans ((hiff 3).2 rfl).2.2, hn0⟩) (by norm_num) fun r hr h2 h3 =>
    have ⟨hp, hd, _⟩ := Nat.mem_primeFactors.1 hr
    le_antisymm (not_lt.1 fun h => h3 ((hiff r).1 ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hn0).2 h⟩))
      (hp.factorization_pos_of_dvd hn0 hd)
  obtain ⟨S1, S2, S3, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g := S2 25342605037666235678081 (L _ 3 (by reduce_mod_char) (by simp; and_intros <;> reduce_mod_char <;> decide))
    (by norm_num) (by simp) ((by norm_num : 25342605037666235678081 ∣ (2 ^ 200) ^ 2 * 2 ^ 72 + 1).trans
      (by rw [← pow_mul, ← pow_add]; exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul (by simpa [Nat.factorization_def n Nat.prime_two] using hcls)))
  refine absurd (S3 5 ?_ ?_ ?_ 29 (S1 29 ?_ ?_ ?_ _ g ?_) 19 (S1 19 ?_ ?_ ?_ 37 (S1 37 ?_ ?_ ?_
    73 (S1 73 ?_ ?_ ?_ _ g ?_) ?_) ?_) ?_ ?_) ?_
  all_goals norm_num
