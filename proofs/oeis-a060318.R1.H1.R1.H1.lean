import OMAReductions.R_oeis_a060318_R1_H1_R1
import Mathlib
/-! `2^162 ≡ 1 (mod 3^5)`, `2^486 ≡ 1 (mod 3^6)`; a `2` in the explicit tail is a ternary digit. -/
lemma OMA.P89A060318.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 3 ^ i → x / 3 ^ i % 3 ∈ Nat.digits 3 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 3 ^ (i + 1) = x / 3 / 3 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 3) hx)

lemma OMA.P89A060318.period (P M q r : ℕ) (h : 2 ^ P % M = 1) : 2 ^ (P * q + r) % M = 2 ^ r % M := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show P * (q + 1) + r = (P * q + r) + P by ring, pow_add, Nat.mul_mod, h, mul_one, Nat.mod_mod, ih]

lemma OMA.P89A060318.c162_3 (n : ℕ)  (h : n % 162 = 3) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · have : n = 3 := by omega
    subst this; norm_num
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 8 := by
    rw [show n = 162 * (n / 162) + 3 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_7 (n : ℕ)  (h : n % 162 = 7) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · have : n = 7 := by omega
    subst this; norm_num
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 128 := by
    rw [show n = 162 * (n / 162) + 7 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_9 (n : ℕ)  (h : n % 162 = 9) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · have : n = 9 := by omega
    subst this; norm_num
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 26 := by
    rw [show n = 162 * (n / 162) + 9 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_11 (n : ℕ)  (h : n % 162 = 11) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · have : n = 11 := by omega
    subst this; norm_num
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 104 := by
    rw [show n = 162 * (n / 162) + 11 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_13 (n : ℕ)  (h : n % 162 = 13) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 173 := by
    rw [show n = 162 * (n / 162) + 13 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 81 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 4 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 4 = 81 by norm_num, hd] at this

lemma OMA.P89A060318.c162_15 (n : ℕ)  (h : n % 162 = 15) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 206 := by
    rw [show n = 162 * (n / 162) + 15 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_19 (n : ℕ)  (h : n % 162 = 19) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 137 := by
    rw [show n = 162 * (n / 162) + 19 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 27 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 3 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A060318.c162_21 (n : ℕ)  (h : n % 162 = 21) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 62 := by
    rw [show n = 162 * (n / 162) + 21 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_25 (n : ℕ)  (h : n % 162 = 25) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 20 := by
    rw [show n = 162 * (n / 162) + 25 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_27 (n : ℕ)  (h : n % 162 = 27) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 80 := by
    rw [show n = 162 * (n / 162) + 27 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_29 (n : ℕ)  (h : n % 162 = 29) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 77 := by
    rw [show n = 162 * (n / 162) + 29 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_31 (n : ℕ)  (h : n % 162 = 31) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 65 := by
    rw [show n = 162 * (n / 162) + 31 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 27 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 3 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A060318.c162_33 (n : ℕ)  (h : n % 162 = 33) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 17 := by
    rw [show n = 162 * (n / 162) + 33 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_35 (n : ℕ)  (h : n % 162 = 35) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 68 := by
    rw [show n = 162 * (n / 162) + 35 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 27 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 3 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A060318.c162_39 (n : ℕ)  (h : n % 162 = 39) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 116 := by
    rw [show n = 162 * (n / 162) + 39 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_41 (n : ℕ)  (h : n % 162 = 41) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 221 := by
    rw [show n = 162 * (n / 162) + 41 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 27 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 3 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A060318.c162_43 (n : ℕ)  (h : n % 162 = 43) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 155 := by
    rw [show n = 162 * (n / 162) + 43 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_45 (n : ℕ)  (h : n % 162 = 45) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 134 := by
    rw [show n = 162 * (n / 162) + 45 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_47 (n : ℕ)  (h : n % 162 = 47) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 50 := by
    rw [show n = 162 * (n / 162) + 47 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_49 (n : ℕ)  (h : n % 162 = 49) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 200 := by
    rw [show n = 162 * (n / 162) + 49 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 81 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 4 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 4 = 81 by norm_num, hd] at this

lemma OMA.P89A060318.c162_51 (n : ℕ)  (h : n % 162 = 51) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 71 := by
    rw [show n = 162 * (n / 162) + 51 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_55 (n : ℕ)  (h : n % 162 = 55) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 164 := by
    rw [show n = 162 * (n / 162) + 55 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 81 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 4 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 4 = 81 by norm_num, hd] at this

lemma OMA.P89A060318.c162_57 (n : ℕ)  (h : n % 162 = 57) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 170 := by
    rw [show n = 162 * (n / 162) + 57 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_59 (n : ℕ)  (h : n % 162 = 59) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 194 := by
    rw [show n = 162 * (n / 162) + 59 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 81 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 4 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 4 = 81 by norm_num, hd] at this

lemma OMA.P89A060318.c162_61 (n : ℕ)  (h : n % 162 = 61) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 47 := by
    rw [show n = 162 * (n / 162) + 61 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_63 (n : ℕ)  (h : n % 162 = 63) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 188 := by
    rw [show n = 162 * (n / 162) + 63 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_65 (n : ℕ)  (h : n % 162 = 65) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 23 := by
    rw [show n = 162 * (n / 162) + 65 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_69 (n : ℕ)  (h : n % 162 = 69) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 125 := by
    rw [show n = 162 * (n / 162) + 69 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_73 (n : ℕ)  (h : n % 162 = 73) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 56 := by
    rw [show n = 162 * (n / 162) + 73 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 27 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 3 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A060318.c162_75 (n : ℕ)  (h : n % 162 = 75) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 224 := by
    rw [show n = 162 * (n / 162) + 75 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_77 (n : ℕ)  (h : n % 162 = 77) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 167 := by
    rw [show n = 162 * (n / 162) + 77 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 81 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 4 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 4 = 81 by norm_num, hd] at this

lemma OMA.P89A060318.c162_79 (n : ℕ)  (h : n % 162 = 79) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 182 := by
    rw [show n = 162 * (n / 162) + 79 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_81 (n : ℕ)  (h : n % 162 = 81) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 242 := by
    rw [show n = 162 * (n / 162) + 81 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_83 (n : ℕ)  (h : n % 162 = 83) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 239 := by
    rw [show n = 162 * (n / 162) + 83 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_85 (n : ℕ)  (h : n % 162 = 85) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 227 := by
    rw [show n = 162 * (n / 162) + 85 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 27 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 3 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A060318.c162_87 (n : ℕ)  (h : n % 162 = 87) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 179 := by
    rw [show n = 162 * (n / 162) + 87 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_89 (n : ℕ)  (h : n % 162 = 89) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 230 := by
    rw [show n = 162 * (n / 162) + 89 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 27 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 3 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A060318.c162_91 (n : ℕ)  (h : n % 162 = 91) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 191 := by
    rw [show n = 162 * (n / 162) + 91 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 81 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 4 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 4 = 81 by norm_num, hd] at this

lemma OMA.P89A060318.c162_93 (n : ℕ)  (h : n % 162 = 93) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 35 := by
    rw [show n = 162 * (n / 162) + 93 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_95 (n : ℕ)  (h : n % 162 = 95) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 140 := by
    rw [show n = 162 * (n / 162) + 95 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 27 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 3 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A060318.c162_97 (n : ℕ)  (h : n % 162 = 97) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 74 := by
    rw [show n = 162 * (n / 162) + 97 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_99 (n : ℕ)  (h : n % 162 = 99) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 53 := by
    rw [show n = 162 * (n / 162) + 99 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_101 (n : ℕ)  (h : n % 162 = 101) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 212 := by
    rw [show n = 162 * (n / 162) + 101 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_105 (n : ℕ)  (h : n % 162 = 105) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 233 := by
    rw [show n = 162 * (n / 162) + 105 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_107 (n : ℕ)  (h : n % 162 = 107) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 203 := by
    rw [show n = 162 * (n / 162) + 107 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 81 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 4 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 4 = 81 by norm_num, hd] at this

lemma OMA.P89A060318.c162_111 (n : ℕ)  (h : n % 162 = 111) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 89 := by
    rw [show n = 162 * (n / 162) + 111 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_115 (n : ℕ)  (h : n % 162 = 115) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 209 := by
    rw [show n = 162 * (n / 162) + 115 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_117 (n : ℕ)  (h : n % 162 = 117) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 107 := by
    rw [show n = 162 * (n / 162) + 117 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_119 (n : ℕ)  (h : n % 162 = 119) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 185 := by
    rw [show n = 162 * (n / 162) + 119 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_123 (n : ℕ)  (h : n % 162 = 123) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 44 := by
    rw [show n = 162 * (n / 162) + 123 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_125 (n : ℕ)  (h : n % 162 = 125) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 176 := by
    rw [show n = 162 * (n / 162) + 125 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 81 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 4 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 4 = 81 by norm_num, hd] at this

lemma OMA.P89A060318.c162_127 (n : ℕ)  (h : n % 162 = 127) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 218 := by
    rw [show n = 162 * (n / 162) + 127 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 27 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 3 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A060318.c162_129 (n : ℕ)  (h : n % 162 = 129) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 143 := by
    rw [show n = 162 * (n / 162) + 129 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_133 (n : ℕ)  (h : n % 162 = 133) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 101 := by
    rw [show n = 162 * (n / 162) + 133 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_135 (n : ℕ)  (h : n % 162 = 135) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 161 := by
    rw [show n = 162 * (n / 162) + 135 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_137 (n : ℕ)  (h : n % 162 = 137) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 158 := by
    rw [show n = 162 * (n / 162) + 137 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_139 (n : ℕ)  (h : n % 162 = 139) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 146 := by
    rw [show n = 162 * (n / 162) + 139 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 27 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 3 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A060318.c162_141 (n : ℕ)  (h : n % 162 = 141) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 98 := by
    rw [show n = 162 * (n / 162) + 141 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_143 (n : ℕ)  (h : n % 162 = 143) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 149 := by
    rw [show n = 162 * (n / 162) + 143 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 27 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 3 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A060318.c162_147 (n : ℕ)  (h : n % 162 = 147) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 197 := by
    rw [show n = 162 * (n / 162) + 147 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_149 (n : ℕ)  (h : n % 162 = 149) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 59 := by
    rw [show n = 162 * (n / 162) + 149 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 27 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 3 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A060318.c162_151 (n : ℕ)  (h : n % 162 = 151) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 236 := by
    rw [show n = 162 * (n / 162) + 151 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_153 (n : ℕ)  (h : n % 162 = 153) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 215 := by
    rw [show n = 162 * (n / 162) + 153 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A060318.c162_155 (n : ℕ)  (h : n % 162 = 155) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 131 := by
    rw [show n = 162 * (n / 162) + 155 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 9 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 2 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A060318.c162_159 (n : ℕ)  (h : n % 162 = 159) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 243 < 2 ^ n := lt_of_lt_of_le (by norm_num : 243 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 243 = 152 := by
    rw [show n = 162 * (n / 162) + 159 by omega, OMA.P89A060318.period 162 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 3 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 1 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a060318_R1_H1_R1.H1 := by
  intro n _ _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.P89A060318.c162_3 n  h
  · exact OMA.P89A060318.c162_7 n  h
  · exact OMA.P89A060318.c162_9 n  h
  · exact OMA.P89A060318.c162_11 n  h
  · exact OMA.P89A060318.c162_13 n  h
  · exact OMA.P89A060318.c162_15 n  h
  · exact OMA.P89A060318.c162_19 n  h
  · exact OMA.P89A060318.c162_21 n  h
  · exact OMA.P89A060318.c162_25 n  h
  · exact OMA.P89A060318.c162_27 n  h
  · exact OMA.P89A060318.c162_29 n  h
  · exact OMA.P89A060318.c162_31 n  h
  · exact OMA.P89A060318.c162_33 n  h
  · exact OMA.P89A060318.c162_35 n  h
  · exact OMA.P89A060318.c162_39 n  h
  · exact OMA.P89A060318.c162_41 n  h
  · exact OMA.P89A060318.c162_43 n  h
  · exact OMA.P89A060318.c162_45 n  h
  · exact OMA.P89A060318.c162_47 n  h
  · exact OMA.P89A060318.c162_49 n  h
  · exact OMA.P89A060318.c162_51 n  h
  · exact OMA.P89A060318.c162_55 n  h
  · exact OMA.P89A060318.c162_57 n  h
  · exact OMA.P89A060318.c162_59 n  h
  · exact OMA.P89A060318.c162_61 n  h
  · exact OMA.P89A060318.c162_63 n  h
  · exact OMA.P89A060318.c162_65 n  h
  · exact OMA.P89A060318.c162_69 n  h
  · exact OMA.P89A060318.c162_73 n  h
  · exact OMA.P89A060318.c162_75 n  h
  · exact OMA.P89A060318.c162_77 n  h
  · exact OMA.P89A060318.c162_79 n  h
  · exact OMA.P89A060318.c162_81 n  h
  · exact OMA.P89A060318.c162_83 n  h
  · exact OMA.P89A060318.c162_85 n  h
  · exact OMA.P89A060318.c162_87 n  h
  · exact OMA.P89A060318.c162_89 n  h
  · exact OMA.P89A060318.c162_91 n  h
  · exact OMA.P89A060318.c162_93 n  h
  · exact OMA.P89A060318.c162_95 n  h
  · exact OMA.P89A060318.c162_97 n  h
  · exact OMA.P89A060318.c162_99 n  h
  · exact OMA.P89A060318.c162_101 n  h
  · exact OMA.P89A060318.c162_105 n  h
  · exact OMA.P89A060318.c162_107 n  h
  · exact OMA.P89A060318.c162_111 n  h
  · exact OMA.P89A060318.c162_115 n  h
  · exact OMA.P89A060318.c162_117 n  h
  · exact OMA.P89A060318.c162_119 n  h
  · exact OMA.P89A060318.c162_123 n  h
  · exact OMA.P89A060318.c162_125 n  h
  · exact OMA.P89A060318.c162_127 n  h
  · exact OMA.P89A060318.c162_129 n  h
  · exact OMA.P89A060318.c162_133 n  h
  · exact OMA.P89A060318.c162_135 n  h
  · exact OMA.P89A060318.c162_137 n  h
  · exact OMA.P89A060318.c162_139 n  h
  · exact OMA.P89A060318.c162_141 n  h
  · exact OMA.P89A060318.c162_143 n  h
  · exact OMA.P89A060318.c162_147 n  h
  · exact OMA.P89A060318.c162_149 n  h
  · exact OMA.P89A060318.c162_151 n  h
  · exact OMA.P89A060318.c162_153 n  h
  · exact OMA.P89A060318.c162_155 n  h
  · exact OMA.P89A060318.c162_159 n  h
