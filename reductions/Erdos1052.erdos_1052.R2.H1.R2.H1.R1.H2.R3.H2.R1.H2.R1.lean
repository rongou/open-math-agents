import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1
import Mathlib

/-! Bound common odd prime divisors separately for equal and unequal orders. -/
-- Source: reductions/Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R3.H2.R1.lean

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1_H2_R1

private theorem orders {p q e : ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (h : p ∣ 1 + q ^ e) :
    orderOf (q : ZMod p) ∣ 2 * e ∧ ¬ orderOf (q : ZMod p) ∣ e := by
  have z := (ZMod.natCast_eq_zero_iff _ p).mpr h
  push_cast at z
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    have minus : (q : ZMod p) ^ e = -1 := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact z
    rw [mul_comm, pow_mul, minus]
    ring
  · intro hd
    rw [orderOf_dvd_iff_pow_eq_one.mp hd] at z
    have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat, one_add_one_eq_two] using z)
    exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
      q ≠ r → p ∣ 1 + q ^ n.factorization q → p ∣ 1 + r ^ n.factorization r →
      2 ^ (max (padicValNat 2 (n.factorization q)) (padicValNat 2 (n.factorization r)) + 1) ∣ p - 1 →
      p ∣ 1 + q ^ (n.factorization q % (p - 1)) →
      p ∣ 1 + r ^ (n.factorization r % (p - 1)) →
      0 < n.factorization q % (p - 1) → Nat.Coprime q p →
      0 < n.factorization r % (p - 1) → Nat.Coprime r p →
      orderOf (q : ZMod p) ∣ 2 * n.factorization q →
      ¬ orderOf (q : ZMod p) ∣ n.factorization q →
      orderOf (r : ZMod p) ∣ 2 * n.factorization r →
      ¬ orderOf (r : ZMod p) ∣ n.factorization r →
      orderOf (q : ZMod p) = orderOf (r : ZMod p) → p ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
      q ≠ r → p ∣ 1 + q ^ n.factorization q → p ∣ 1 + r ^ n.factorization r →
      2 ^ (max (padicValNat 2 (n.factorization q)) (padicValNat 2 (n.factorization r)) + 1) ∣ p - 1 →
      p ∣ 1 + q ^ (n.factorization q % (p - 1)) →
      p ∣ 1 + r ^ (n.factorization r % (p - 1)) →
      0 < n.factorization q % (p - 1) → Nat.Coprime q p →
      0 < n.factorization r % (p - 1) → Nat.Coprime r p →
      orderOf (q : ZMod p) ∣ 2 * n.factorization q →
      ¬ orderOf (q : ZMod p) ∣ n.factorization q →
      orderOf (r : ZMod p) ∣ 2 * n.factorization r →
      ¬ orderOf (r : ZMod p) ∣ n.factorization r →
      orderOf (q : ZMod p) ≠ orderOf (r : ZMod p) → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1.H2 := by
  intro same different
  obtain ⟨A, ha⟩ := same
  obtain ⟨B, hb⟩ := different
  refine ⟨max A B, ?_⟩
  intro n hn hcard p hp hodd q hq r hr hqr hqd hrd h2a hqf hrf hqp hcq hrp hcr
  obtain ⟨a1, a2⟩ := orders hp hodd hqd
  obtain ⟨b1, b2⟩ := orders hp hodd hrd
  by_cases eq : orderOf (q : ZMod p) = orderOf (r : ZMod p)
  · exact (ha n hn hcard p hp hodd q hq r hr hqr hqd hrd h2a hqf hrf hqp hcq hrp hcr
      a1 a2 b1 b2 eq).trans (Nat.le_max_left _ _)
  · exact (hb n hn hcard p hp hodd q hq r hr hqr hqd hrd h2a hqf hrf hqp hcq hrp hcr
      a1 a2 b1 b2 eq).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1_H2_R1
