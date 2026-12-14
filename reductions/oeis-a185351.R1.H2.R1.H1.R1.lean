import OMAReductions.R_oeis_a185351_R1_H2_R1
import Mathlib

/-! Separate the power of 13 and locate the unique factor of 2 in the divisor sum. -/

-- Source: reductions/oeis-a185351.R1.H2.R1.lean
namespace OMA.R_oeis_a185351_R1_H2_R1_H1_R1

open ArithmeticFunction

private lemma valuations {P N : ℕ} (h : 13 * P = 18 * N) (ho : Odd N)
    (hc : Nat.Coprime 3 N) : 2 ∣ P ∧ ¬ 4 ∣ P ∧ 9 ∣ P ∧ ¬ 27 ∣ P := by
  have hp : P % 4 = 2 := by
    obtain ⟨t, ht⟩ := ho
    omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · apply (by decide : Nat.Coprime 9 13).dvd_of_dvd_mul_left
    rw [h]
    exact dvd_mul_of_dvd_left (by decide : 9 ∣ (18 : ℕ)) _
  · intro h27
    have hd : 9 * 3 ∣ 9 * (2 * N) := by
      rw [← mul_assoc]
      change 27 ∣ 18 * N
      rw [← h]
      exact dvd_mul_of_dvd_right h27 _
    have h3 : 3 ∣ 2 * N := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (9 : ℕ)) hd
    exact Nat.prime_three.coprime_iff_not_dvd.mp hc
      ((Nat.prime_three.dvd_mul.mp h3).resolve_left (by decide))

private lemma sum_identity (b : ℕ) :
    sigma 1 (13 ^ b) * 12 + 1 = 13 ^ (b + 1) := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
  exact geom_sum_mul_add (12 : ℕ) (b + 1)

private lemma even_sum {b : ℕ} (hb : Even b) : Odd (sigma 1 (13 ^ b)) := by
  obtain ⟨j, hj⟩ := hb
  have hmod : 13 ^ (b + 1) % 24 = 13 := by
    rw [show b + 1 = 2 * j + 1 by omega, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hs := sum_identity b
  exact Nat.odd_iff.mpr (by omega)

private lemma odd_sum {b : ℕ} (hb : Odd b) (h4 : ¬ 4 ∣ sigma 1 (13 ^ b)) :
    b % 4 = 1 ∧ 14 ∣ sigma 1 (13 ^ b) := by
  obtain ⟨j, hj⟩ := hb
  have hs := sum_identity b
  constructor
  · by_contra h
    have hmod : 13 ^ (b + 1) % 48 = 1 := by
      rw [show b + 1 = 4 * ((b + 1) / 4) by omega, pow_mul, Nat.pow_mod]
      norm_num
    omega
  · have hmod : 13 ^ (b + 1) % 168 = 1 := by
      rw [show b + 1 = 2 * (j + 1) by omega, pow_mul, Nat.pow_mod]
      norm_num
    omega

private lemma seven {b k : ℕ} (h14 : 14 ∣ sigma 1 (13 ^ b))
    (h : 13 * (sigma 1 (13 ^ b) * sigma 1 k) = 18 * (13 ^ b * k)) : 7 ∣ k := by
  have hp : Nat.Prime 7 := by norm_num
  have hd : 7 ∣ 18 * (13 ^ b * k) := by
    rw [← h]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      ((by decide : (7 : ℕ) ∣ 14).trans h14) _) _
  have hm := (hp.dvd_mul.mp hd).resolve_left (by decide)
  exact (hp.dvd_mul.mp hm).resolve_left fun hpow =>
    (by decide : ¬ (7 : ℕ) ∣ 13) (hp.dvd_of_dvd_pow hpow)

/-- For even exponent the cofactor supplies exactly one factor of 2. -/
def H1 : Prop :=
  ∀ b k : ℕ, Even b → 2 ≤ b → Odd k → Nat.Coprime 3 k → Nat.Coprime 13 k →
    2 ∣ sigma 1 k → ¬ 4 ∣ sigma 1 k →
    9 ∣ sigma 1 (13 ^ b) * sigma 1 k → ¬ 27 ∣ sigma 1 (13 ^ b) * sigma 1 k →
    13 * (sigma 1 (13 ^ b) * sigma 1 k) ≠ 18 * (13 ^ b * k)

/-- For odd exponent the cofactor is a multiple of 7 with odd divisor sum. -/
def H2 : Prop :=
  ∀ b k : ℕ, b % 4 = 1 → Odd k → Nat.Coprime 3 k → Nat.Coprime 13 k →
    7 ∣ k → Odd (sigma 1 k) →
    9 ∣ sigma 1 (13 ^ b) * sigma 1 k → ¬ 27 ∣ sigma 1 (13 ^ b) * sigma 1 k →
    13 * (sigma 1 (13 ^ b) * sigma 1 k) ≠ 18 * (13 ^ b * k)

theorem main : H1 → H2 → OMA.R_oeis_a185351_R1_H2_R1.H1 := by
  intro h1 h2 m hm hc3 heq
  have hp : Nat.Prime 13 := by norm_num
  have hm0 : m ≠ 0 := by
    have := Nat.odd_iff.mp hm
    omega
  obtain ⟨b, k, hn, hc⟩ : ∃ b k : ℕ, 13 ^ b * k = m ∧ Nat.Coprime 13 k :=
    ⟨m.factorization 13, ordCompl[13] m, Nat.ordProj_mul_ordCompl_eq_self m 13,
      Nat.coprime_ordCompl hp hm0⟩
  subst m
  have hk := (Nat.odd_mul.mp hm).2
  have hc3k : Nat.Coprime 3 k := hc3.of_dvd_right (dvd_mul_left k (13 ^ b))
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left b)] at heq
  obtain ⟨h2p, h4p, h9, h27⟩ := valuations heq hm hc3
  have hb0 : b ≠ 0 := by
    have hd : 13 ∣ 18 * (13 ^ b * k) := ⟨_, heq.symm⟩
    have hd' := (hp.dvd_mul.mp hd).resolve_left (by decide)
    intro hb
    rw [hb, pow_zero, one_mul] at hd'
    exact hp.coprime_iff_not_dvd.mp hc hd'
  rcases Nat.even_or_odd b with hbe | hbo
  · have hb2 : 2 ≤ b := by
      obtain ⟨j, hj⟩ := hbe
      omega
    have h2k : 2 ∣ sigma 1 k := by
      apply (Nat.prime_two.dvd_mul.mp h2p).resolve_left
      have := Nat.odd_iff.mp (even_sum hbe)
      omega
    exact h1 b k hbe hb2 hk hc3k hc h2k
      (fun hd => h4p (dvd_mul_of_dvd_right hd _)) h9 h27 heq
  · obtain ⟨hb4, h14⟩ := odd_sum hbo (fun hd => h4p (dvd_mul_of_dvd_left hd _))
    have hy : Odd (sigma 1 k) := by
      have hn : ¬ 2 ∣ sigma 1 k := fun hd =>
        h4p (Nat.mul_dvd_mul ((by decide : (2 : ℕ) ∣ 14).trans h14) hd)
      exact Nat.odd_iff.mpr (by omega)
    exact h2 b k hb4 hk hc3k hc (seven h14 heq) hy h9 h27 heq

end OMA.R_oeis_a185351_R1_H2_R1_H1_R1
