import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Bound the nonbinary simple primes by splitting their odd suppliers. -/
-- Source: reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean
-- Every nonbinary simple divisor has an odd supplier. A simple supplier has
-- exponent one, so its successor is an even multiple of the supplied prime.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open scoped BigOperators

private abbrev Pval : ℕ := 59649589127497217
private abbrev Qval : ℕ := 5704689200685129054721

private def BranchHyp (n : ℕ) (S : Finset ℕ) : Prop :=
  let a := padicValNat 2 n
  let e := n.factorization Pval
  let f := n.factorization Qval
  let T := ((n.primeFactors.erase 2).erase Pval).erase Qval
  Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
  (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
  ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 ∧
  3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧
  (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
    ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
    (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
    ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
  31 ∣ n ∧
  (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
  223 ∣ n ∧ 607 ∣ n ∧
  5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) ∧
  5 ≤ S.card ∧ S.card ≤ 44 ∧ (∀ z ∈ S, 4201 ≤ z) ∧
  (∃ z₀ ∈ S, z₀.Prime ∧ 4201 ≤ z₀ ∧ z₀ ≤ 1100219 ∧
    z₀ ∉ ({59932673, 169093633, 84546817, 6450963654976918500832014827521, Pval, Qval} : Finset ℕ)) ∧
  128 ≤ a ∧ a % 256 = 128 ∧
  Pval ^ 16 ∣ n ∧ e % 128 ≠ 64 ∧ e % 256 ≠ 128 ∧
  Qval ^ 8 ∣ n ∧ 29824794563748608 ≤ f ∧ f % 512 = 256 ∧
  e % (Qval - 1) ≠ (Qval - 1) / 2 ∧
  f % (Pval - 1) = (Pval - 1) / 2 ∧
  59932673 ∈ S ∧
  4 ≤ n.factorization 59932673 ∧ n.factorization 59932673 % 8 = 4 ∧
  6450963654976918500832014827521 ∈ S ∧
  e = (1 + a.factorization Pval) + (1 + f.factorization Pval) +
      (∑ z ∈ T, (z ^ n.factorization z + 1).factorization Pval) ∧
  f = (1 + a.factorization Qval) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization Qval) ∧
  (1 ≤ a.factorization Qval ∨
    29824794563748607 ≤ ∑ z ∈ T, (z ^ n.factorization z + 1).factorization Qval)

private def simpleOddPrimes (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  n.primeFactors.erase 2 \ S

private def binaryDivisor (n p : ℕ) : Prop :=
  p ∣ 2 ^ padicValNat 2 n + 1

private instance (n p : ℕ) : Decidable (binaryDivisor n p) :=
  inferInstanceAs (Decidable (p ∣ 2 ^ padicValNat 2 n + 1))

private def nonbinaryPrimes (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (simpleOddPrimes n S).filter (fun p => ¬ binaryDivisor n p)

private def repeatSupplier (n : ℕ) (S : Finset ℕ) (p : ℕ) : Prop :=
  ∃ q ∈ S, p ∣ 1 + q ^ n.factorization q

private def simpleSupplier (n : ℕ) (S : Finset ℕ) (p : ℕ) : Prop :=
  ∃ q ∈ simpleOddPrimes n S, p ∣ q + 1 ∧ 2 * p ≤ q + 1

private instance (n : ℕ) (S : Finset ℕ) (p : ℕ) : Decidable (repeatSupplier n S p) := by
  unfold repeatSupplier
  infer_instance

private instance (n : ℕ) (S : Finset ℕ) (p : ℕ) : Decidable (simpleSupplier n S p) := by
  unfold simpleSupplier
  infer_instance

set_option maxHeartbeats 1800000 in
private lemma suppliers {n : ℕ} {S : Finset ℕ} (h : BranchHyp n S)
    {p : ℕ} (hp : p ∈ nonbinaryPrimes n S) :
    repeatSupplier n S p ∨ simpleSupplier n S p := by
  obtain ⟨hn, hS, _⟩ := h
  have hnp := hn.2.ne'
  obtain ⟨hm, hnon⟩ := Finset.mem_filter.mp hp
  have hpm := Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1
  have hpp := Nat.prime_of_mem_primeFactors hpm.2
  have hpodd := hpp.odd_of_ne_two hpm.1
  have hprod : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpm.2) 2
  obtain ⟨q, hq, hqd⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hprod
  have hq2 : q ≠ 2 := by
    intro heq
    subst q
    apply hnon
    change p ∣ 2 ^ padicValNat 2 n + 1
    rw [Nat.factorization_def n Nat.prime_two, add_comm] at hqd
    exact hqd
  by_cases hqS : q ∈ S
  · exact Or.inl ⟨q, hqS, hqd⟩
  right
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqdn := Nat.dvd_of_mem_primeFactors hq
  have hqpos := hqp.factorization_pos_of_dvd hnp hqdn
  have hqisOne : n.factorization q = 1 := by
    by_contra hne
    have htwo : 2 ≤ n.factorization q := by omega
    exact hqS ((hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hnp).mpr htwo⟩)
  have hd : p ∣ q + 1 := by simpa only [hqisOne, pow_one, add_comm] using hqd
  refine ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hq2, hq⟩, hqS⟩, hd, ?_⟩
  obtain ⟨m, hm⟩ := hd
  have hpNot2 : ¬ 2 ∣ p := by
    simpa only [even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hpodd
  have hEven : 2 ∣ q + 1 := even_iff_two_dvd.mp (hqp.odd_of_ne_two hq2).add_one
  have hprodEven : 2 ∣ p * m := by rw [← hm]; exact hEven
  have hmEven : 2 ∣ m := (Nat.prime_two.dvd_mul.mp hprodEven).resolve_left hpNot2
  have hmPos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at hm
  have hmTwo := Nat.le_of_dvd hmPos hmEven
  calc
    2 * p = p * 2 := Nat.mul_comm _ _
    _ ≤ p * m := Nat.mul_le_mul_left p hmTwo
    _ = q + 1 := hm.symm

def H1 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (S : Finset ℕ), BranchHyp n S → 169093633 ∈ S →
    1 ≤ (padicValNat 2 n).factorization Qval →
    ((nonbinaryPrimes n S).filter (repeatSupplier n S)).card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (S : Finset ℕ), BranchHyp n S → 169093633 ∈ S →
    1 ≤ (padicValNat 2 n).factorization Qval →
    ((nonbinaryPrimes n S).filter (simpleSupplier n S)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
  refine ⟨K₁ + K₂, ?_⟩
  intro n S hbranch h169 hguard
  change (nonbinaryPrimes n S).card ≤ K₁ + K₂
  have hsub : (nonbinaryPrimes n S).filter (fun p => ¬ repeatSupplier n S p) ⊆
      (nonbinaryPrimes n S).filter (simpleSupplier n S) := by
    intro p hp
    obtain ⟨hpn, hnot⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpn, (suppliers hbranch hpn).resolve_left hnot⟩
  rw [← Finset.card_filter_add_card_filter_not (s := nonbinaryPrimes n S) (repeatSupplier n S)]
  exact Nat.add_le_add (h₁ n S hbranch h169 hguard)
    ((Finset.card_le_card hsub).trans (h₂ n S hbranch h169 hguard))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
