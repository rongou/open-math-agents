import OMAReductions.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1
import Mathlib

-- Source: reductions/WieferichPrime.isWieferichPrime_iff.R1.H2.R1.lean (order minimality and coprime cancellation)
/-!
# Removing a proper Mersenne factor

Split the odd order d = e q with q prime. Minimality makes
2^e - 1 coprime to p, so the whole square must divide the shorter
geometric sum. Its size imposes a lower bound on e (q - 1).
-/

namespace OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H1_R1

/-- A prime length geometric factor of an odd Mersenne number, with size bound. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → Odd d →
    ∃ e q : ℕ, 0 < e ∧ e < d ∧ q.Prime ∧ d = e * q ∧
      2 ^ d - 1 = (2 ^ e - 1) * (∑ i ∈ Finset.range q, (2 : ℕ) ^ (e * i)) ∧
      (∑ i ∈ Finset.range q, (2 : ℕ) ^ (e * i)) < 2 ^ (e * (q - 1) + 1)

/-- Exclude a large repeated prime factor in the geometric sum
away from the smaller Mersenne factor. -/
def H2 : Prop :=
  ∀ p e q : ℕ, 2 ^ 64 ≤ p → p.Prime → 0 < e → q.Prime → Odd (e * q) →
    e * q ∣ (p - 1) / 2 → (p % 8 = 1 ∨ p % 8 = 7) → 128 ≤ e * (q - 1) →
    ¬ p ∣ 2 ^ e - 1 → ¬ p ^ 2 ∣ (∑ i ∈ Finset.range q, (2 : ℕ) ^ (e * i))

theorem main : H1 → H2 → OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1.H1 := by
  intro splitGeom exclude p big hp d hd odd half res sq
  obtain ⟨e, q, he, hed, hq, eq, fac, bound⟩ := splitGeom d (by omega) odd
  have avoid : ¬ p ∣ 2 ^ e - 1 := by
    intro div
    have h1le : 1 ≤ 2 ^ e := one_le_pow₀ (by decide)
    have hz : ((2 ^ e - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr div
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
    have hdvd : d ∣ e := orderOf_dvd_of_pow_eq_one hz
    exact (Nat.not_le_of_gt hed) (Nat.le_of_dvd he hdvd)
  have cop : Nat.Coprime (p ^ 2) (2 ^ e - 1) :=
    (hp.coprime_iff_not_dvd.mpr avoid).pow_left 2
  rw [fac] at sq
  have div := cop.dvd_of_dvd_mul_left sq
  have pos : 0 < (∑ i ∈ Finset.range q, (2 : ℕ) ^ (e * i)) := by
    have two : (2 : ℕ) ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, mul_zero] at fac
    omega
  have size : 128 ≤ e * (q - 1) := by
    have lower : 2 ^ 128 ≤ p ^ 2 := by
      calc
        (2 : ℕ) ^ 128 = (2 ^ 64) ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left big 2
    have lt := lt_of_le_of_lt (lower.trans (Nat.le_of_dvd pos div)) bound
    by_contra! h
    exact (not_le_of_gt lt) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [eq] at odd half
  exact exclude p e q big hp he hq odd half res size avoid div

end OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H1_R1
