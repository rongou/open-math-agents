import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R1
import Mathlib

/-!
In the odd branch, the binary successor supplies exactly
(1 + v_3(v_2(n))) factors of 3. If 3 occurs only once, it supplies the
whole budget. Then (3) does not divide (v_2(n)) and every odd
prime congruent to (2) modulo (3) has even exponent. If 3 is repeated,
the other successors have the exact residual budget recorded in H3.

H1 removes binary exponents 7, 9, 11, 13, 15 and 17. The remaining
finiteness questions use this lower floor and the two 3-adic cases.
-/

-- Credit: @parton69, CurioSAI Lab. The parent product identity is due to @TheBarLab.

namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R2

open scoped BigOperators
open Finset


private theorem three_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpositive : 1 ≤ padicValNat 2 n) (hodd : Odd (padicValNat 2 n)) :
    n.factorization 3 = 1 + padicValNat 3 (padicValNat 2 n) +
      ∑ q ∈ n.primeFactors.erase 2, padicValNat 3 (1 + q ^ n.factorization q) := by
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat hpositive, hn.2.ne'⟩
  have hseed : (1 + 2 ^ n.factorization 2).factorization 3 =
      1 + padicValNat 3 (padicValNat 2 n) := by
    rw [Nat.factorization_def _ Nat.prime_three, Nat.factorization_def n Nat.prime_two]
    simpa [add_comm, padicValNat.self (by decide : 1 < 3)] using
      (padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1) (by decide : Odd 3)
        (by decide) (by decide) hodd)
  have hb := congrArg (fun t : ℕ => t.factorization 3) (OMA.R_Erdos1052_erdos_1052_R8_H2_R1.prod_eq_two_mul hn)
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 3 =
    (2 * n).factorization 3 at hb
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne',
    Finsupp.add_apply, Nat.factorization_prod_apply (fun _ _ => by positivity),
    show Nat.factorization 2 3 = 0 by decide +kernel, zero_add,
    ← Finset.sum_erase_add _ _ h2, hseed, add_comm] at hb
  simpa only [Nat.factorization_def _ Nat.prime_three] using hb.symm

private theorem even_of_simple_three {n q : ℕ}
    (hq : q ∈ n.primeFactors.erase 2) (hclass : q % 3 = 2)
    (hsum : ∑ p ∈ n.primeFactors.erase 2, padicValNat 3 (1 + p ^ n.factorization p) = 0) :
    Even (n.factorization q) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_contra hnot
  have ho := Nat.not_even_iff_odd.mp hnot
  have hq3 : 3 ∣ q + 1 := by omega
  have hdiv : 3 ∣ 1 + q ^ n.factorization q := by
    simpa [add_comm] using hq3.trans (ho.nat_add_dvd_pow_add_pow q 1)
  have hpos := one_le_padicValNat_of_dvd (by positivity : 1 + q ^ n.factorization q ≠ 0) hdiv
  have hle : padicValNat 3 (1 + q ^ n.factorization q) ≤
      ∑ p ∈ n.primeFactors.erase 2, padicValNat 3 (1 + p ^ n.factorization p) :=
    Finset.single_le_sum (f := fun p => padicValNat 3 (1 + p ^ n.factorization p))
      (fun _ _ => Nat.zero_le _) hq
  omega

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    7 ≤ padicValNat 2 n → Odd (padicValNat 2 n) → 19 ≤ padicValNat 2 n

def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    19 ≤ padicValNat 2 n ∧ Odd (padicValNat 2 n) ∧
    3 ∣ n / 2 ^ padicValNat 2 n ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 ∧
    n.factorization 3 = 1 ∧ ¬ 3 ∣ padicValNat 2 n ∧
    ∀ q ∈ n.primeFactors.erase 2, q % 3 = 2 → Even (n.factorization q)}.Finite

def H3 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    19 ≤ padicValNat 2 n ∧ Odd (padicValNat 2 n) ∧
    3 ∣ n / 2 ^ padicValNat 2 n ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 ∧
    9 ∣ n ∧
    n.factorization 3 = 1 + padicValNat 3 (padicValNat 2 n) +
      ∑ q ∈ n.primeFactors.erase 2, padicValNat 3 (1 + q ^ n.factorization q)}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R8_H2_R1.H2 := by
  intro floor simple repeated
  apply (simple.union repeated).subset
  rintro n ⟨hn, hlow, hodd, h3, hseed, hcard, hsum⟩
  have hlo := floor n hn hlow hodd
  have hbalance := three_budget hn (by omega) hodd
  by_cases he : n.factorization 3 = 1
  · apply Or.inl
    have hv : padicValNat 3 (padicValNat 2 n) = 0 := by omega
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hnot : ¬ 3 ∣ padicValNat 2 n := by
      intro hd
      exact (dvd_iff_padicValNat_ne_zero (by omega)).mp hd hv
    have hzero : ∑ q ∈ n.primeFactors.erase 2,
        padicValNat 3 (1 + q ^ n.factorization q) = 0 := by omega
    exact ⟨hn, hlo, hodd, h3, hseed, hcard, hsum, he, hnot,
      fun _ hq hclass => even_of_simple_three hq hclass hzero⟩
  · apply Or.inr
    have h9 : 9 ∣ n :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega : 2 ≤ n.factorization 3)
    exact ⟨hn, hlo, hodd, h3, hseed, hcard, hsum, h9, hbalance⟩

end OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R2
