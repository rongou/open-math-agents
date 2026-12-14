import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Split binary divisors into the two possible residue classes modulo 1024. -/
-- Source: reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean
-- Every simple odd binary divisor has order with exact 2-part 256.
-- Quadratic reciprocity then puts that order inside half of the group size.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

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

private def binaryPrimes (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (simpleOddPrimes n S).filter (binaryDivisor n)

private lemma progression {a p : ℕ} (ha : a % 256 = 128)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2 ^ a + 1) : p % 512 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    change ((2 : ℕ) : ZMod p) = 0 at h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    exact hp2 (le_antisymm hle hp.two_le)
  have hz : (2 : ZMod p) ^ a + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_two, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
  have hminus : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  let o := orderOf (2 : ZMod p)
  have hd2 : o ∣ 2 * a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm 2 a, pow_mul, hminus]
    norm_num
  have hda : ¬ o ∣ a := by
    intro h
    have hpow : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    letI : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le hp2.symm⟩
    exact ZMod.neg_one_ne_one (hminus.symm.trans hpow)
  obtain ⟨j, hj⟩ := hd2
  have hjOdd : Odd j := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k, hk⟩
    have hdouble : 2 * a = 2 * (o * k) := by
      rw [hj, hk]
      ring
    exact hda ⟨k, by omega⟩
  have hcop : (256 : ℕ).Coprime j := hjOdd.coprime_two_left.pow_left 8
  have hdo : 256 ∣ o * j := by
    rw [← hj]
    omega
  have hd256 : 256 ∣ o := hcop.dvd_of_dvd_mul_right hdo
  have hsmall : o ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one htwo
  have h256 := hd256.trans hsmall
  have hp8 : p % 8 = 1 := by have := hp.two_le; omega
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hp8)
  have hy0 : y ≠ 0 := by
    intro h
    exact htwo (by simpa [h] using hy)
  have hpow : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    calc
      (2 : ZMod p) ^ ((p - 1) / 2) = y ^ (2 * ((p - 1) / 2)) := by
        rw [pow_mul, pow_two, ← hy]
      _ = y ^ (p - 1) := by congr 1; omega
      _ = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hhalf : 256 ∣ (p - 1) / 2 :=
    hd256.trans (orderOf_dvd_of_pow_eq_one hpow)
  omega

private lemma splitResidue (p : ℕ) (h : p % 512 = 1) :
    p % 1024 = 1 ∨ p % 1024 = 513 := by
  omega

set_option maxHeartbeats 1800000 in
private lemma residues {n : ℕ} {S : Finset ℕ} (h : BranchHyp n S)
    {p : ℕ} (hp : p ∈ binaryPrimes n S) : p % 1024 = 1 ∨ p % 1024 = 513 := by
  obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hp
  have hp' := Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha, _⟩
  have h512 := progression ha (Nat.prime_of_mem_primeFactors hp'.2) hp'.1 hd
  exact splitResidue p h512

def H1 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (S : Finset ℕ), BranchHyp n S → 169093633 ∈ S →
    1 ≤ (padicValNat 2 n).factorization Qval →
    ((binaryPrimes n S).filter (fun p => p % 1024 = 1)).card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (S : Finset ℕ), BranchHyp n S → 169093633 ∈ S →
    1 ≤ (padicValNat 2 n).factorization Qval →
    ((binaryPrimes n S).filter (fun p => p % 1024 = 513)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
  refine ⟨K₁ + K₂, ?_⟩
  intro n S hbranch h169 hguard
  change (binaryPrimes n S).card ≤ K₁ + K₂
  have hfilter :
      (binaryPrimes n S).filter (fun p => ¬ p % 1024 = 1) =
        (binaryPrimes n S).filter (fun p => p % 1024 = 513) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hne⟩
      exact ⟨hp, (residues hbranch hp).resolve_left hne⟩
    · rintro ⟨hp, hr⟩
      exact ⟨hp, by omega⟩
  rw [← Finset.card_filter_add_card_filter_not (s := binaryPrimes n S)
    (fun p => p % 1024 = 1), hfilter]
  exact Nat.add_le_add (h₁ n S hbranch h169 hguard) (h₂ n S hbranch h169 hguard)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
