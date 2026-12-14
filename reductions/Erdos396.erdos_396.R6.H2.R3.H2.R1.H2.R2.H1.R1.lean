import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R2

/-! Digit sieving via collisions in residue classes. -/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R2_H1_R1

open Finset Nat
open scoped Classical

/-- A digit sieve for an arbitrary finite sample. Each digit after the units
digit has at most (p+1)/2 choices. Cauchy-Schwarz bounds the surviving mass
using the number of pairs agreeing on the block of d digits. -/
def H1 : Prop := ∀ (D : Finset ℕ) (n : ℕ → ℕ) (p d : ℕ), 11 ≤ p →
  let digitBlock := fun t => (n t / p) % p^d
  let pairs := ∑ t ∈ D, (D.filter fun s => digitBlock s = digitBlock t).card
  let good := D.filter fun t => ∀ r ≤ d+1, 2*(n t % p^r) < p^r
  16^d * good.card^2 ≤ 9^d * (p^d * pairs)

/-- Dispersion of smooth shifted multiples among the residue classes above
the prescribed units digit, expressed as a bound for ordered collisions. -/
def H2 : Prop := ∀ k u : ℕ, 0 < u →
  let M := (k+1).factorial * primorial (k+2)
  ∃ C L : ℕ, ∀ T ≥ L, ∀ i ≤ k, ∀ p : ℕ, p.Prime → C < p → p^u ≤ T →
    let n := fun t : ℕ => M*(t+1)-1
    let S := (range T).filter fun t =>
      ∀ j ≤ k, ∀ q : ℕ, q.Prime → q ∣ n t-j → q^u ≤ T
    let D := S.filter fun t => p ∣ n t-i
    let d := Nat.log p T / 4
    let digitBlock := fun t => (n t / p) % p^d
    p^d * (∑ t ∈ D, (D.filter fun s => digitBlock s = digitBlock t).card) ≤
      4 * D.card^2

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R2.H1 := by
  classical
  intro sieve dispersion k u hu
  let M := (k+1).factorial * primorial (k+2)
  obtain ⟨C,L,h⟩ := dispersion k u hu
  refine ⟨max C 10,L,?_⟩
  intro T hT i hi
  let n := fun t : ℕ => M*(t+1)-1
  let S := (range T).filter fun t =>
    ∀ j ≤ k, ∀ q : ℕ, q.Prime → q ∣ n t-j → q^u ≤ T
  intro _ p hp hC hpow
  let D := S.filter fun t => p ∣ n t-i
  let d := Nat.log p T / 4
  let P := fun t => ∀ r ≤ d+1, 2*(n t % p^r) < p^r
  have hs := sieve D n p d (by omega)
  have he := h T hT i hi p hp (lt_of_le_of_lt (le_max_left _ _) hC) hpow
  have hb : 16^d * (D.filter P).card^2 ≤ 9^d * (4 * D.card^2) :=
    hs.trans (Nat.mul_le_mul_left _ he)
  have hsq : (4^d * (D.filter P).card)^2 ≤ (2*3^d * D.card)^2 := by
    have h4 : (4^d : ℕ)^2 = 16^d := by rw [← pow_mul, Nat.mul_comm d 2, pow_mul] <;> norm_num
    have h3 : (3^d : ℕ)^2 = 9^d := by rw [← pow_mul, Nat.mul_comm d 2, pow_mul] <;> norm_num
    rw [mul_pow, mul_pow, mul_pow, h4, h3]
    nlinarith only [hb]
  change 4^d * (S.filter fun t => p ∣ n t-i ∧ P t).card ≤ 2*3^d * D.card
  have eqs : (S.filter fun t => p ∣ n t-i ∧ P t) = D.filter P := by
    ext t
    simp [D, and_assoc]
  rw [eqs]
  exact le_of_not_gt fun hgt => (not_lt_of_ge hsq) (Nat.pow_lt_pow_left hgt (by decide))

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R2_H1_R1
