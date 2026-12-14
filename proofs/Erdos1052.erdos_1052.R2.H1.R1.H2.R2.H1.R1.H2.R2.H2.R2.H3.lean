import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2_H2_R2
import Mathlib

/-! Splitting off the factor at `2` in the unitary divisor product. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2_H2_R2.H3 := by
  intro n hn hEven hprod
  have hmem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hEven, hn.ne'⟩
  let twoPart := 2 ^ n.factorization 2
  let oddPart := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p
  let oddSum := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
  have hn_split : n = twoPart * oddPart :=
    (Nat.prod_primeFactors_pow_factorization hn.ne').trans
      (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) hmem).symm
  have hbalance : (1 + twoPart) * oddSum = 2 * (twoPart * oddPart) := by
    calc
      _ = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
        Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hmem
      _ = 2 * n := hprod
      _ = _ := congrArg (2 * ·) hn_split
  have htwo_pos : 0 < twoPart := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hquot : n / twoPart = oddPart := by
    rw [hn_split, Nat.mul_div_cancel_left oddPart htwo_pos]
  change twoPart + 1 ∣ n / twoPart ∧ oddSum < 2 * oddPart
  constructor
  · rw [hquot, add_comm twoPart 1]
    have hcop : (1 + twoPart).Coprime twoPart := by simp
    have htwo_dvd : 2 ∣ twoPart := Nat.dvd_ordProj_of_dvd hn.ne' Nat.prime_two hEven
    have hdvd : 1 + twoPart ∣ 2 * (twoPart * oddPart) := ⟨oddSum, hbalance.symm⟩
    exact hcop.dvd_of_dvd_mul_left
      ((hcop.coprime_dvd_right htwo_dvd).dvd_of_dvd_mul_left hdvd)
  · have hsum_pos : 0 < oddSum :=
      Finset.prod_pos fun p _ => Nat.add_pos_left (by decide) (p ^ n.factorization p)
    apply Nat.lt_of_mul_lt_mul_left
    calc
      twoPart * oddSum < (1 + twoPart) * oddSum :=
        Nat.mul_lt_mul_of_pos_right (by rw [add_comm]; exact Nat.lt_succ_self _) hsum_pos
      _ = 2 * (twoPart * oddPart) := hbalance
      _ = twoPart * (2 * oddPart) := by ac_rfl
