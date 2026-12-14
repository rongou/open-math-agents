import OMAReductions.R_oeis_a007377_R1_H1_R1
import Mathlib
/-! `2^500 ≡ 1 (mod 5^4)`, so for `k ≥ 4` the last four digits of `2^k` depend only on `k mod 500`;
for each listed residue the thousands digit of `2^k` is `0` (one kernel computation). -/
lemma OMA.P89A007377.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 10 ^ i → x / 10 ^ i % 10 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 10 ^ (i + 1) = x / 10 / 10 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 10) hx)

lemma OMA.P89A007377.period (d P : ℕ) (hP : 2 ^ P % 5 ^ d = 1) (r : ℕ) (hr : d ≤ r) :
    ∀ q : ℕ, 2 ^ (P * q + r) % 10 ^ d = 2 ^ r % 10 ^ d := by
  have h10 : (10 : ℕ) ^ d = 2 ^ d * 5 ^ d := by rw [← mul_pow]; norm_num
  have key : ∀ B : ℕ, (2 ^ d * (B * 2 ^ P)) % 10 ^ d = (2 ^ d * B) % 10 ^ d := by
    intro B
    rw [h10, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mul_mod, hP, mul_one, Nat.mod_mod]
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ]
    calc 2 ^ (P * q + P + r) % 10 ^ d = (2 ^ d * (2 ^ (P * q + r - d) * 2 ^ P)) % 10 ^ d := by
          rw [← pow_add, ← pow_add]; congr 2; omega
      _ = (2 ^ d * 2 ^ (P * q + r - d)) % 10 ^ d := key _
      _ = 2 ^ (P * q + r) % 10 ^ d := by rw [← pow_add]; congr 2; omega
      _ = 2 ^ r % 10 ^ d := ih

lemma OMA.P89A007377.c500 (q s : ℕ) (hs : 16 ≤ s) (h : 2 ^ s % 10000 / 1000 % 10 = 0) :
    0 ∈ Nat.digits 10 (2 ^ (500 * q + s)) := by
  have ht := OMA.P89A007377.period 4 500 (by decide +kernel) s (by omega) q
  have hbig : 10 ^ 4 ≤ 2 ^ (500 * q + s) :=
    le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := OMA.P89A007377.digit 3 _ (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  generalize 2 ^ (500 * q + s) = x at ht this ⊢
  generalize 2 ^ s = y at ht h
  rw [show (10 : ℕ) ^ 4 = 10000 by norm_num] at ht
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, show x / 1000 % 10 = 0 by omega] at this

theorem OMA.solution : OMA.R_oeis_a007377_R1_H1_R1.H2 := by
  intro k hk _ hr
  rw [show k = 500 * (k / 500 - 1) + (k % 500 + 500) by omega]
  exact OMA.P89A007377.c500 _ _ (by omega) ((by decide +kernel : ∀ r ∈ ([7, 8, 9, 29, 48, 52, 53, 87, 96, 97, 101, 113, 114, 115, 138, 144, 145, 166, 167, 177, 178, 199, 218, 219, 220, 250, 284, 325, 326, 333, 371, 435, 436, 460, 474, 480, 481, 489, 490, 491, 492] : List ℕ),
    2 ^ (r + 500) % 10000 / 1000 % 10 = 0) _ hr)
