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

lemma OMA.P89A060318.c486_17 (n : ℕ)  (h : n % 486 = 17) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 729 < 2 ^ n := lt_of_lt_of_le (by norm_num : 729 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 729 = 581 := by
    rw [show n = 486 * (n / 486) + 17 by omega, OMA.P89A060318.period 486 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 243 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 5 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A060318.c486_67 (n : ℕ)  (h : n % 486 = 67) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 729 < 2 ^ n := lt_of_lt_of_le (by norm_num : 729 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 729 = 578 := by
    rw [show n = 486 * (n / 486) + 67 by omega, OMA.P89A060318.period 486 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 243 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 5 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A060318.c486_71 (n : ℕ)  (h : n % 486 = 71) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 729 < 2 ^ n := lt_of_lt_of_le (by norm_num : 729 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 729 = 500 := by
    rw [show n = 486 * (n / 486) + 71 by omega, OMA.P89A060318.period 486 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 243 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 5 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A060318.c486_103 (n : ℕ)  (h : n % 486 = 103) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 729 < 2 ^ n := lt_of_lt_of_le (by norm_num : 729 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 729 = 605 := by
    rw [show n = 486 * (n / 486) + 103 by omega, OMA.P89A060318.period 486 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 243 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 5 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A060318.c486_113 (n : ℕ)  (h : n % 486 = 113) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 729 < 2 ^ n := lt_of_lt_of_le (by norm_num : 729 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 729 = 599 := by
    rw [show n = 486 * (n / 486) + 113 by omega, OMA.P89A060318.period 486 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 243 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 5 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A060318.c486_131 (n : ℕ)  (h : n % 486 = 131) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 729 < 2 ^ n := lt_of_lt_of_le (by norm_num : 729 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 729 = 572 := by
    rw [show n = 486 * (n / 486) + 131 by omega, OMA.P89A060318.period 486 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 243 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 5 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A060318.c486_163 (n : ℕ)  (h : n % 486 = 163) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 729 < 2 ^ n := lt_of_lt_of_le (by norm_num : 729 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 729 = 488 := by
    rw [show n = 486 * (n / 486) + 163 by omega, OMA.P89A060318.period 486 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 243 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 5 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A060318.c486_167 (n : ℕ)  (h : n % 486 = 167) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 729 < 2 ^ n := lt_of_lt_of_le (by norm_num : 729 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 729 = 518 := by
    rw [show n = 486 * (n / 486) + 167 by omega, OMA.P89A060318.period 486 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 243 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 5 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A060318.c486_185 (n : ℕ)  (h : n % 486 = 185) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 729 < 2 ^ n := lt_of_lt_of_le (by norm_num : 729 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 729 = 491 := by
    rw [show n = 486 * (n / 486) + 185 by omega, OMA.P89A060318.period 486 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 243 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 5 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A060318.c486_271 (n : ℕ)  (h : n % 486 = 271) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 729 < 2 ^ n := lt_of_lt_of_le (by norm_num : 729 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 729 = 569 := by
    rw [show n = 486 * (n / 486) + 271 by omega, OMA.P89A060318.period 486 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 243 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 5 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A060318.c486_323 (n : ℕ)  (h : n % 486 = 323) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 729 < 2 ^ n := lt_of_lt_of_le (by norm_num : 729 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 729 = 608 := by
    rw [show n = 486 * (n / 486) + 323 by omega, OMA.P89A060318.period 486 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 243 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 5 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A060318.c486_361 (n : ℕ)  (h : n % 486 = 361) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 729 < 2 ^ n := lt_of_lt_of_le (by norm_num : 729 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 729 = 515 := by
    rw [show n = 486 * (n / 486) + 361 by omega, OMA.P89A060318.period 486 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 243 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 5 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A060318.c486_377 (n : ℕ)  (h : n % 486 = 377) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 729 < 2 ^ n := lt_of_lt_of_le (by norm_num : 729 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 729 = 527 := by
    rw [show n = 486 * (n / 486) + 377 by omega, OMA.P89A060318.period 486 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 243 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 5 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A060318.c486_445 (n : ℕ)  (h : n % 486 = 445) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 729 < 2 ^ n := lt_of_lt_of_le (by norm_num : 729 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 729 = 497 := by
    rw [show n = 486 * (n / 486) + 445 by omega, OMA.P89A060318.period 486 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 243 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 5 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A060318.c486_469 (n : ℕ)  (h : n % 486 = 469) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 729 < 2 ^ n := lt_of_lt_of_le (by norm_num : 729 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 729 = 596 := by
    rw [show n = 486 * (n / 486) + 469 by omega, OMA.P89A060318.period 486 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 243 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 5 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A060318.c486_481 (n : ℕ)  (h : n % 486 = 481) : 2 ∈ Nat.digits 3 (2 ^ n - 1) := by
  rcases Nat.lt_or_ge n 12 with hs | hs
  · exfalso; omega
  have hbig : 729 < 2 ^ n := lt_of_lt_of_le (by norm_num : 729 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hs)
  have ht : 2 ^ n % 729 = 524 := by
    rw [show n = 486 * (n / 486) + 481 by omega, OMA.P89A060318.period 486 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 2 ^ n = x at ht hbig
  have hd : (x - 1) / 243 % 3 = 2 := by omega
  have hpos : 0 < (x - 1) / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A060318.digit 5 (x - 1) hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a060318_R1_H1_R1.H2 := by
  intro n _ _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.P89A060318.c486_17 n  h
  · exact OMA.P89A060318.c486_67 n  h
  · exact OMA.P89A060318.c486_71 n  h
  · exact OMA.P89A060318.c486_103 n  h
  · exact OMA.P89A060318.c486_113 n  h
  · exact OMA.P89A060318.c486_131 n  h
  · exact OMA.P89A060318.c486_163 n  h
  · exact OMA.P89A060318.c486_167 n  h
  · exact OMA.P89A060318.c486_185 n  h
  · exact OMA.P89A060318.c486_271 n  h
  · exact OMA.P89A060318.c486_323 n  h
  · exact OMA.P89A060318.c486_361 n  h
  · exact OMA.P89A060318.c486_377 n  h
  · exact OMA.P89A060318.c486_445 n  h
  · exact OMA.P89A060318.c486_469 n  h
  · exact OMA.P89A060318.c486_481 n  h
