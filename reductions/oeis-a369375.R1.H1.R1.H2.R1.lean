import OMAReductions.R_oeis_a369375_R1_H1_R1

/-!
# Six sieves for the even row of A369375

For each of the three possible residues of n modulo 12, compute 2^n modulo
a period of 2 at a candidate prime. The resulting congruence in k forces a
proper divisor on six progressions. The remaining hypotheses describe the
unsieved multipliers in each of the three height classes.

Credit: @drobison00
-/

namespace OMA.R_oeis_a369375_R1_H1_R1_H2_R1

open OMA.S_oeis_a369375
open OMA.R_oeis_a369375_R1_H1_R1 (dvd_of_exponents)

private theorem pow_residue (m r t n : ℕ) (hn : n % 12 = r)
    (hbase : 2 ^ r % m = t) (hperiod : t * (2 ^ 12 % m) % m = t) :
    2 ^ n % m = t := by
  have aux (j : ℕ) : 2 ^ (r + 12 * j) % m = t := by
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
      rw [show r + 12 * (j + 1) = (r + 12 * j) + 12 by omega, pow_add, Nat.mul_mod, ih]
      exact hperiod
  simpa only [← hn, Nat.mod_add_div] using aux (n / 12)

private theorem proper_size (n k : ℕ) (hn : 5 < n) (hk : 2 ≤ k) :
    157 < D n (2 ^ n * k - 1) := by
  have ht : 64 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hmul := Nat.mul_le_mul_left (2 ^ n) hk
  have ha : (2 : ℤ) ^ 8 ≤ 2 ^ (2 ^ n - 1) := pow_le_pow_right₀ (by decide) (by omega)
  have hb : (2 : ℤ) ^ (2 ^ n - 1 + 1) ≤ 2 ^ (2 ^ n * k - 1) :=
    pow_le_pow_right₀ (by decide) (by omega)
  rw [pow_succ] at hb
  norm_num at ha
  have hneg := neg_le_abs ((2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ (2 ^ n * k - 1))
  have h : (157 : ℤ) < |(2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ (2 ^ n * k - 1)| := by linarith
  rw [← Int.natCast_natAbs] at h
  unfold D
  exact_mod_cast h

private theorem sieve (n k p P t u : ℕ) [NeZero p] (hp : 1 < p) (hsmall : p ≤ 157)
    (hn : 5 < n) (hk : 2 ≤ k) (hpow : 2 ^ n % P = t)
    (hleft : 0 < t) (hright : 0 < u) (hprod : t * (k % P) % P = u)
    (horder : (2 : ZMod p) ^ P = 1)
    (hz : (2 : ZMod p) ^ (t - 1) - 1 - 2 ^ (u - 1) = 0) :
    ¬ (D n (2 ^ n * k - 1)).Prime := by
  have hmul : 2 ^ n * k % P = u := by rw [Nat.mul_mod, hpow, hprod]
  have pred (x a : ℕ) (h : x % P = a) (ha : 0 < a) : (x - 1) % P = a - 1 := by
    by_cases hP : P = 0
    · simpa [hP] using congrArg (fun z : ℕ => z - 1) h
    have hx := Nat.mod_add_div x P
    have hlt := Nat.mod_lt x (Nat.pos_of_ne_zero hP)
    rw [show x - 1 = a - 1 + P * (x / P) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  apply Nat.not_prime_of_dvd_of_lt _ hp (lt_of_le_of_lt hsmall (proper_size n k hn hk))
  exact dvd_of_exponents p P (t - 1) (u - 1) n _ horder
    (pred _ _ hpow hleft) (pred _ _ hmul hright) hz

def H1 : Prop := ∀ n k : ℕ, 5 < n → n % 12 = 2 → 2 ≤ k →
    k % 3 ≠ 0 → k % 5 ≠ 2 → k % 13 ≠ 3 → ¬ (D n (2 ^ n * k - 1)).Prime

def H2 : Prop := ∀ n k : ℕ, 5 < n → n % 12 = 6 → 2 ≤ k →
    k % 3 ≠ 0 → k % 5 ≠ 2 → k % 7 ≠ 5 → k % 13 ≠ 2 → ¬ (D n (2 ^ n * k - 1)).Prime

def H3 : Prop := ∀ n k : ℕ, 5 < n → n % 12 = 10 → 2 ≤ k →
    k % 3 ≠ 0 → k % 5 ≠ 2 → k % 7 ≠ 3 → k % 7 ≠ 4 → k % 9 ≠ 2 →
    ¬ (D n (2 ^ n * k - 1)).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a369375_R1_H1_R1.H2 := by
  intro one two three n k hn h4 hk h3 h5
  have cases : n % 12 = 2 ∨ n % 12 = 6 ∨ n % 12 = 10 := by omega
  rcases cases with h | h | h
  · by_cases h13_3 : k % 13 = 3
    · apply sieve n k 157 52 4 12 (by decide) (by decide) hn hk
        (pow_residue 52 2 4 n h (by decide) (by decide)) (by decide) (by decide) _ (by decide) (by decide)
      omega
    exact one n k hn h hk h3 h5 h13_3
  · by_cases h7_5 : k % 7 = 5
    · apply sieve n k 113 28 8 12 (by decide) (by decide) hn hk
        (pow_residue 28 6 8 n h (by decide) (by decide)) (by decide) (by decide) _ (by decide) (by decide)
      omega
    by_cases h13_2 : k % 13 = 2
    · apply sieve n k 53 52 12 24 (by decide) (by decide) hn hk
        (pow_residue 52 6 12 n h (by decide) (by decide)) (by decide) (by decide) _ (by decide) (by decide)
      omega
    exact two n k hn h hk h3 h5 h7_5 h13_2
  · by_cases h7_3 : k % 7 = 3
    · apply sieve n k 29 28 16 20 (by decide) (by decide) hn hk
        (pow_residue 28 10 16 n h (by decide) (by decide)) (by decide) (by decide) _ (by decide) (by decide)
      omega
    by_cases h7_4 : k % 7 = 4
    · apply sieve n k 127 7 2 1 (by decide) (by decide) hn hk
        (pow_residue 7 10 2 n h (by decide) (by decide)) (by decide) (by decide) _ (by decide) (by decide)
      omega
    by_cases h9_2 : k % 9 = 2
    · apply sieve n k 37 36 16 32 (by decide) (by decide) hn hk
        (pow_residue 36 10 16 n h (by decide) (by decide)) (by decide) (by decide) _ (by decide) (by decide)
      omega
    exact three n k hn h hk h3 h5 h7_3 h7_4 h9_2

end OMA.R_oeis_a369375_R1_H1_R1_H2_R1
