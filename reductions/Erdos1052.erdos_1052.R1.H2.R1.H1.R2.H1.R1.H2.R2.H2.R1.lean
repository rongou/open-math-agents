import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R2
import Mathlib

/-! Separate prime-square divisors according to the supplying prime power. -/
-- Source: reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R2.lean

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R2_H2_R1

open Finset

private def UniformBound (A : ℕ → Finset ℕ) : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (A n).card ≤ K

private def squarePrimes (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => p ^ 2 ∣ m)

private def binaryPart (n : ℕ) := squarePrimes (1 + 2 ^ n.factorization 2)

private def repeatedPart (n : ℕ) :=
  ((n.primeFactors.erase 2).filter (fun q => 2 ≤ n.factorization q)).biUnion
    (fun q => squarePrimes (1 + q ^ n.factorization q))

private def simplePart (n : ℕ) :=
  ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)).biUnion
    (fun q => (squarePrimes (q + 1)).filter (fun p => p ≠ 2 ∧ 2 * p ^ 2 ≤ q + 1))

/-- Square divisors of the shift at 2. -/
def H1 : Prop := UniformBound binaryPart

/-- Square divisors supplied by repeated odd primes. -/
def H2 : Prop := UniformBound repeatedPart

/-- Odd prime squares supplied by simple odd primes q, with 2p² ≤ q+1. -/
def H3 : Prop := UniformBound simplePart

private theorem cover (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.biUnion (fun q => squarePrimes (1 + q ^ n.factorization q)) ⊆
      insert 2 (binaryPart n ∪ repeatedPart n ∪ simplePart n) := by
  intro p hp
  obtain ⟨q, hq, h⟩ := mem_biUnion.mp hp
  by_cases hp2 : p = 2
  · exact mem_insert.mpr (Or.inl hp2)
  apply mem_insert_of_mem
  by_cases hq2 : q = 2
  · subst q
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl h)))
  have hq' := mem_erase.mpr ⟨hq2, hq⟩
  have prime := Nat.prime_of_mem_primeFactors hq
  by_cases he : n.factorization q = 1
  · apply mem_union.mpr
    right
    refine mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hq', he⟩, ?_⟩
    rw [he, pow_one, add_comm 1] at h
    obtain ⟨hpm, hd⟩ := mem_filter.mp h
    have hodd := (Nat.prime_of_mem_primeFactors hpm).odd_of_ne_two hp2
    have hc : Nat.Coprime 2 (p ^ 2) := Nat.coprime_two_left.mpr hodd.pow
    have ht : 2 ∣ q + 1 := even_iff_two_dvd.mp (prime.odd_of_ne_two hq2).add_one
    exact mem_filter.mpr ⟨h, hp2, Nat.le_of_dvd (Nat.succ_pos q)
      (hc.mul_dvd_of_dvd_of_dvd ht hd)⟩
  · have hpos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    have he2 : 2 ≤ n.factorization q := by omega
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
      (mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hq', he2⟩, h⟩))))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R2.H2 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
  refine ⟨a + b + c + 1, ?_⟩
  intro n hn hpos hdiv hns S hS hbad
  have hA := ha n hn hpos hdiv hns S hS hbad
  have hB := hb n hn hpos hdiv hns S hS hbad
  have hC := hc n hn hpos hdiv hns S hS hbad
  have hab := (card_union_le _ _).trans (Nat.add_le_add hA hB)
  have habc := (card_union_le _ _).trans (Nat.add_le_add hab hC)
  exact (card_le_card (cover n hn)).trans
    ((card_insert_le 2 _).trans (Nat.succ_le_succ habc))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R2_H2_R1
