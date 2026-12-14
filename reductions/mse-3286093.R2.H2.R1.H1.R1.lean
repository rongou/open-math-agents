import OMAReductions.R_mse_3286093_R2_H2_R1
import Mathlib

/-! An even common exponent divisor forces the binary collision into a finite box. -/

-- Source: reductions/mse-3286093.R2.H2.R1.lean
namespace OMA.R_mse_3286093_R2_H2_R1_H1_R1

open OMA.S_mse_3286093

private lemma exponential {m : ℕ} (hm : 24 ≤ m) :
    25 * m ^ 4 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hs : (6 * (m + 1)) ^ 4 ≤ (7 * m) ^ 4 :=
      Nat.pow_le_pow_left (by omega) 4
    rw [pow_succ (2 : ℕ) m]
    nlinarith only [hs, ih, Nat.zero_le (m ^ 4)]

private lemma short {m n b : ℕ} (hm : 2 < m) (hmn : m ≤ n) (h5 : n < 5 * m)
    (hb : b ≤ m * n) (hnb : n < b) (hd : 2 ^ m ∣ b ^ 2) : m < 24 := by
  have lower := Nat.le_of_dvd (pow_pos (by omega : 0 < b) 2) hd
  have upper : b ≤ m * (5 * m) := hb.trans (Nat.mul_le_mul_left m h5.le)
  have upper2 := Nat.pow_le_pow_left upper 2
  by_contra! large
  have h := exponential large
  nlinarith only [upper2, lower, h]

/-- Even divisor. The remaining exponents and bases are bounded. -/
def H1 : Prop :=
  ∀ m n b : ℕ, 2 < m → m < 24 → m ≤ n → n < 5 * m → n < b → b ≤ m * n →
    2 ∣ m → 2 ∣ n → 2 ∣ b → 2 ^ m ∣ b ^ 2 → L 2 b ≠ L m n

/-- Odd divisor. A collision requires the root difference to divide the residual. -/
def H2 : Prop :=
  ∀ m n : ℕ, 2 < m → m ≤ n →
    let b := Nat.log 2 (m ^ n) + 1
    let divisor := b.gcd n
    let outer := (2 : ℕ) ^ (b / divisor)
    let inner := m ^ (n / divisor)
    n < b → 2 ≤ divisor → inner < outer →
    (outer - inner) * outer ^ (divisor - 1) + b ^ 2 ≤ n ^ m →
    (m ^ n) ^ (divisor - 1) < (n ^ m) ^ divisor →
    n < 5 * m → (4 ≤ m → n < 4 * m) → (9 ≤ m → n < 3 * m) →
    ((2 : ℝ) * (((b : ℝ) - n) * Real.log 2 - Real.log 2) < n * ((m : ℝ) - 2)) →
    ((2 : ℕ) ^ b).gcd ((m ^ n).gcd (n ^ m)) = (b ^ 2).gcd ((m ^ n).gcd (n ^ m)) →
    (m ^ n).gcd (((2 : ℕ) ^ b).gcd (b ^ 2)) = (n ^ m).gcd (((2 : ℕ) ^ b).gcd (b ^ 2)) →
    3 ≤ divisor → Odd divisor → b ≤ m * n →
    outer - inner ∣ n ^ m - b ^ 2 → L 2 b ≠ L m n

theorem main : H1 → H2 → OMA.R_mse_3286093_R2_H2_R1.H1 := by
  intro finiteCase oddCase m n hm hmn
  intro b divisor outer inner hnb hd hio hfac hpow h5 h4 h3 hreal hg1 hg2 eqn
  have hdb : divisor ∣ b := Nat.gcd_dvd_left b n
  have hdn : divisor ∣ n := Nat.gcd_dvd_right b n
  have hb : b ≤ m * n := by
    have smaller : m ^ n < 2 ^ (m * n) := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_two_pow_self (n := m)) (by omega)
    exact Nat.log_lt_of_lt_pow (pow_ne_zero _ (by omega : m ≠ 0)) smaller
  have he : 2 ^ b + b ^ 2 = m ^ n + n ^ m := eqn
  by_cases h2 : 2 ∣ divisor
  · have h2b := h2.trans hdb
    have h2n := h2.trans hdn
    have h2m : 2 ∣ m := by
      apply Nat.prime_two.dvd_of_dvd_pow (n := n)
      have hleft : 2 ∣ 2 ^ b := dvd_pow_self _ (by omega)
      have hsq : 2 ∣ b ^ 2 := h2b.trans (dvd_pow_self _ (by decide))
      have hright : 2 ∣ n ^ m := h2n.trans (dvd_pow_self _ (by omega))
      omega
    have hbig : 2 ^ m ∣ b ^ 2 := by
      have hsum : 2 ^ m ∣ 2 ^ b + b ^ 2 := by
        rw [he]
        exact dvd_add ((Nat.pow_dvd_pow 2 hmn).trans (pow_dvd_pow_of_dvd h2m n))
          (pow_dvd_pow_of_dvd h2n m)
      have hfirst : 2 ^ m ∣ 2 ^ b := Nat.pow_dvd_pow 2 (hmn.trans hnb.le)
      simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hsum hfirst
    exact finiteCase m n b hm (short hm hmn h5 hb hnb hbig) hmn h5 hnb hb h2m h2n h2b hbig eqn
  · have ho : Odd divisor := Nat.odd_iff.mpr (by omega)
    have hout : outer ^ divisor = 2 ^ b := by
      unfold outer
      rw [← pow_mul, Nat.div_mul_cancel hdb]
    have hin : inner ^ divisor = m ^ n := by
      unfold inner
      rw [← pow_mul, Nat.div_mul_cancel hdn]
    have gap := Nat.sub_dvd_pow_sub_pow outer inner divisor
    rw [hout, hin, show 2 ^ b - m ^ n = n ^ m - b ^ 2 by omega] at gap
    have hthree : 3 ≤ divisor := by omega
    exact oddCase m n hm hmn hnb hd hio hfac hpow h5 h4 h3 hreal hg1 hg2
      hthree ho hb gap eqn

end OMA.R_mse_3286093_R2_H2_R1_H1_R1
