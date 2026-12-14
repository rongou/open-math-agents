import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H2_R3
import Mathlib

/-!
# Covering proper odd quotients by prime quotients

For each proper exponent witness d choose one prime divisor q
of the odd quotient a/d. The exponent a/q is still an odd
multiple of d. A union bound now needs only prime quotients.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R1

/-- Uniform bound on the number of odd primes dividing `v₂(n)`. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let a := n.factorization 2
    4 ≤ S.card → 15 ≤ a →
    (a.primeFactors.filter (fun q => q ≠ 2)).card ≤ L

/-- Uniform per-`q` bound on primes in `R` dividing `2^(a/q)+1`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → 15 ≤ a → ∀ q ∈ a.primeFactors, q ≠ 2 →
    (R.filter (fun p => Even (n.factorization p) ∧ p ∣ 2 ^ a + 1 ∧
      orderOf (2 : ZMod p) < 2 * a ∧ 2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧
      p ∣ 2 ^ (a / q) + 1)).card ≤ K

section Helpers

private theorem cover (a d : ℕ) (ha : 15 ≤ a) (hd1 : 1 ≤ d) (hd3 : d ≤ a / 3)
    (hda : d ∣ a) (hodd : Odd (a / d)) :
    ∃ q, q ∈ a.primeFactors ∧ q ≠ 2 ∧ 2 ^ d + 1 ∣ 2 ^ (a / q) + 1 := by
  have hdm : d * (a / d) = a := Nat.mul_div_cancel' hda
  have ne : a / d ≠ 1 := by
    intro h
    rw [h, mul_one] at hdm
    omega
  obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd ne
  obtain ⟨k, hk⟩ := hdiv
  rw [hk] at hodd hdm
  obtain ⟨oddq, oddk⟩ := Nat.odd_mul.mp hodd
  have eq : a = q * (d * k) := by rw [← hdm]; ring
  have mem : q ∈ a.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, ⟨d * k, eq⟩, by omega⟩
  have ne2 : q ≠ 2 := by obtain ⟨t, ht⟩ := oddq; omega
  refine ⟨q, mem, ne2, ?_⟩
  have e : a / q = d * k := by rw [eq, Nat.mul_div_cancel_left _ hq.pos]
  rw [e, pow_mul]
  simpa only [one_pow] using oddk.nat_add_dvd_pow_add_pow (2 ^ d) 1

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H2_R3.H2 := by
  rintro ⟨L, hL⟩ ⟨K, hK⟩
  refine ⟨L * K, ?_⟩
  intro n hn S R a hS ha
  let Q := a.primeFactors.filter (fun q => q ≠ 2)
  let F : ℕ → Finset ℕ := fun q => R.filter (fun p => Even (n.factorization p) ∧
    p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) < 2 * a ∧
    2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧ p ∣ 2 ^ (a / q) + 1)
  have hsum : ∑ q ∈ Q, (F q).card ≤ Q.card * K := by
    calc
      _ ≤ ∑ _q ∈ Q, K := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hqa, ne⟩ := Finset.mem_filter.mp hq
        exact hK n hn hS ha q hqa ne
      _ = _ := by simp
  have hu : (Q.biUnion F).card ≤ ∑ q ∈ Q, (F q).card := Finset.card_biUnion_le
  refine le_trans (Finset.card_le_card ?_)
    (hu.trans (hsum.trans (Nat.mul_le_mul_right K (hL n hn hS ha))))
  intro p hp
  obtain ⟨hpR, hev, hdvd, hord, h2, d, hdI, hda, hodd, _, hpd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hd1, hd3⟩ := Finset.mem_Icc.mp hdI
  obtain ⟨q, hqa, hq2, hqd⟩ := cover a d ha hd1 hd3 hda hodd
  exact Finset.mem_biUnion.mpr
    ⟨q, Finset.mem_filter.mpr ⟨hqa, hq2⟩,
      Finset.mem_filter.mpr ⟨hpR, hev, hdvd, hord, h2, dvd_trans hpd hqd⟩⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R1
