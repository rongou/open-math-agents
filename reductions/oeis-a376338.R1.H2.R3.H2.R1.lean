import OMAReductions.R_oeis_a376338_R1_H2_R3
import Mathlib

/-! Separate the two nonzero residues modulo three in the even exponent branch. -/

-- Source: reductions/oeis-a376338.R1.H2.R3.lean
namespace OMA.R_oeis_a376338_R1_H2_R3_H2_R1

open OMA.S_oeis_a376338 Finset

private lemma big_prime {p k : ℕ} (hk : 137 ≤ k) (d : 2 ^ (k + 1) ∣ p + 1) :
    2 ^ 138 ≤ p + 1 :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (show 138 ≤ k + 1 by omega)).trans
    (Nat.le_of_dvd (by omega) d)

private lemma restrict {N : ℕ} (h : ¬ (3 ∣ N.totient)) :
    ∀ q ∈ N.primeFactors, q % 3 ≠ 1 := by
  intro q hq
  have hd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
  rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hq)] at hd
  intro hr
  exact h ((show 3 ∣ q - 1 by omega).trans hd)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private lemma more {half : ℕ} (term : IsTerm (2 * half))
    (h8 : ∀ q ∈ (2 * half + 1).primeFactors, q % 8 = 1 ∨ q % 8 = 3)
    (h3 : ∀ q ∈ (2 * half + 1).primeFactors, q % 3 ≠ 1) :
    156 ≤ (2 * half + 1).primeFactors.card := by
  have bound := OMA.R_oeis_a376338_R1_H2_R3.many_factors (slack := 143)
    (fun q => (q % 8 = 1 ∨ q % 8 = 3) ∧ q % 3 ≠ 1)
    term (fun q hq => ⟨h8 q hq, h3 q hq⟩) (by decide)
  have count : ((range 200).filter fun q => q.Prime ∧ q ≠ 2 ∧
      (q % 8 = 1 ∨ q % 8 = 3) ∧ q % 3 ≠ 1).card = 12 := by decide
  rw [count] at bound
  omega

/-- No prime factor of the successor is one modulo three in this case. -/
def H1 : Prop := ∀ p g : ℕ, p.Prime → p % 3 = 1 → 2 ^ 138 ≤ p + 1 →
  let N := 2 * p ^ (2 * (g + 1)) + 1
  156 ≤ N.primeFactors.card → 2 ^ (N.primeFactors.card + 1) ∣ p + 1 →
  (∀ q ∈ N.primeFactors, q % 8 = 1 ∨ q % 8 = 3) →
  (∀ q ∈ N.primeFactors, q % 3 ≠ 1) →
  2 ^ N.primeFactors.card ∣ N.totient → N.totient % 3 = 2 →
  p ^ (2 * g + 1) * (p - 1) ≠ 2 * (N.totient + 1)

/-- Here the successor totient must be divisible by three. -/
def H2 : Prop := ∀ p g : ℕ, p.Prime → p % 3 = 2 → 2 ^ 138 ≤ p + 1 →
  let N := 2 * p ^ (2 * (g + 1)) + 1
  137 ≤ N.primeFactors.card → 2 ^ (N.primeFactors.card + 1) ∣ p + 1 →
  (∀ q ∈ N.primeFactors, q % 8 = 1 ∨ q % 8 = 3) →
  2 ^ N.primeFactors.card ∣ N.totient → 3 ∣ N.totient →
  p ^ (2 * g + 1) * (p - 1) ≠ 2 * (N.totient + 1)

private lemma three_dvd (x : ℕ) (h : (2 * 1) % 3 = (2 * (x + 1)) % 3) : 3 ∣ x := by
  omega

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R3.H2 := by
  intro one two p height hp pos card dvd res term
  obtain ⟨g, rfl⟩ : ∃ g, height = g + 1 := ⟨height - 1, by omega⟩
  let N := 2 * p ^ (2 * (g + 1)) + 1
  have big := big_prime card dvd
  have large : 3 < p := by
    have : (5 : ℕ) ≤ 2 ^ 138 := by decide
    omega
  have he : 2 * g + 1 + 1 = 2 * (g + 1) := by omega
  have eqn : p ^ (2 * g + 1) * (p - 1) = 2 * (N.totient + 1) := by
    have eqn := OMA.R_oeis_a376338_R1_H2_R3.even_power_equation hp (by omega)
      (exponent := 2 * g + 1) (by rwa [he])
    rw [he] at eqn
    exact eqn
  have pow2 := OMA.R_oeis_a376338_R1_H2_R3.two_power_divides_totient
    (show Odd N from ⟨p ^ (2 * (g + 1)), rfl⟩)
  have notThree : ¬ (3 ∣ p) := fun h =>
    large.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h)
  by_cases h1 : p % 3 = 1
  · have hd : 3 ∣ 2 * (N.totient + 1) := by
      rw [← eqn]
      exact dvd_mul_of_dvd_right (by omega : 3 ∣ p - 1) _
    have hv : N.totient % 3 = 2 := by omega
    have h3 := restrict (N := N) (by omega)
    exact one p g hp h1 big (more term res h3) dvd res h3 pow2 hv eqn
  · have h2 : p % 3 = 2 := by omega
    have sq : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h2] <;> decide
    have hpow : p ^ (2 * g) % 3 = 1 := by rw [pow_mul, Nat.pow_mod, sq, one_pow] <;> decide
    have hodd : p ^ (2 * g + 1) % 3 = 2 := by rw [pow_succ, Nat.mul_mod, hpow, h2] <;> decide
    have hr := congrArg (fun z : ℕ => z % 3) eqn
    change (p ^ (2 * g + 1) * (p - 1)) % 3 = (2 * (N.totient + 1)) % 3 at hr
    rw [Nat.mul_mod, hodd, show (p - 1) % 3 = 1 by omega] at hr
    exact two p g hp h2 big card dvd res pow2 (three_dvd N.totient hr) eqn

end OMA.R_oeis_a376338_R1_H2_R3_H2_R1
