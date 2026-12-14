import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R2

-- Proof text reused from proofs/Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R2.H2.lean on main (identical statement); filed by @eltociear

-- Shorter proof. Credit: @mhismail3, porting the merged proof of the identical statement
-- Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H2.

open Finset


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R2.H3 := by
  intro P e
  classical
  have hd (p : ℕ) (h : p%3=2 ∧ Odd (e p)) : 3 ∣ 1+p^e p := by
    obtain ⟨hp,k,hk⟩ := h
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod p,hp,hk,pow_succ,Nat.mul_mod,pow_mul,Nat.pow_mod (a:=2^2)]
    norm_num
  rw [Nat.factorization_prod (fun p hp => by positivity), Finsupp.finsetSum_apply]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p hp
  split_ifs with h
  · exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp (hd p h)
  · exact Nat.zero_le _
