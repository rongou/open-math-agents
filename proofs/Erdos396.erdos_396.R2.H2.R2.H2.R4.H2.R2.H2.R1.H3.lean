import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R4.H2.R2.H2.R1.H3: hypothesis H3 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R4.H2.R2.H2.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H3 has the same text as hypothesis H3 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H2.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H2.R2.H3.lean

/-! # Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H2.R2.H3` -/

open Finset

private lemma no_carry_of_small_digits {p q : ℕ}
    (hsmall : ∀ d : ℕ, 2 * ((q / p ^ d) % p) < p) :
    ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => rw [pow_zero, Nat.mod_one]; decide
  | succ j ih =>
    have hd : 2 * ((q / p ^ j) % p) + 1 ≤ p := hsmall j
    rw [pow_succ, Nat.mod_mul]
    have hmul : p ^ j * (2 * ((q / p ^ j) % p)) + p ^ j ≤ p ^ j * p := by
      calc p ^ j * (2 * ((q / p ^ j) % p)) + p ^ j
          = p ^ j * (2 * ((q / p ^ j) % p) + 1) := by ring
        _ ≤ p ^ j * p := Nat.mul_le_mul_left _ hd
    have hlin : 2 * (q % p ^ j + p ^ j * ((q / p ^ j) % p)) =
        2 * (q % p ^ j) + p ^ j * (2 * ((q / p ^ j) % p)) := by ring
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2_H2_R1.H3 := by
  intro p q hp hp2 hdvd
  have hex : ∃ d : ℕ, p ≤ 2 * ((q / p ^ d) % p) := by
    by_contra! hsmall
    have hnc := no_carry_of_small_digits hsmall
    have hpos : 1 ≤ q.centralBinom.factorization p :=
      (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero q)).mp hdvd
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (q + q)))] at hpos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
    have hc := (mem_filter.mp hj).2
    have hlt := hnc j
    omega
  obtain ⟨d, hd⟩ := hex
  refine ⟨d, ?_⟩
  rcases hp.eq_two_or_odd with rfl | hodd
  · omega
  · omega
