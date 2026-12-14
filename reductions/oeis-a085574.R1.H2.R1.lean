import OMAReductions.R_oeis_a085574_R1
import Mathlib

-- A085574. A possible exceptional shift is zero or one. Filter both searches
-- by the final decimal digit and by divisibility of even-length palindromes.
namespace OMA.R_oeis_a085574_R1_H2_R1

open OMA.S_oeis_a085574

private lemma palindrome_last_nonzero {m : ℕ} (hm : 0 < m) (hp : IsPalindrome m) :
    m % 10 ≠ 0 := by
  have hl := Nat.getLast_digit_ne_zero 10 hm.ne'
  rw [List.getLast_eq_head_reverse] at hl
  simp only [show (Nat.digits 10 m).reverse = _ from hp] at hl
  simpa [Nat.digits_def' (by decide : 1 < 10) hm] using hl

private lemma palindrome_shift_exists (m : ℕ) : ∃ k, IsPalindrome (m + k) := by
  let p := 1 + 10 ^ (1 + m)
  have hd := Nat.digits_append_zeroes_append_digits (b := 10) (k := m)
    (n := 1) (m := 1) (by decide) (by decide)
  have h1 : Nat.digits 10 1 = [1] := by decide
  simp only [h1, List.length_singleton, Nat.mul_one] at hd
  have hp : IsPalindrome p := by
    change (Nat.digits 10 (1 + 10 ^ (1 + m))).reverse = _
    rw [← hd]
    simp
  have hm : m ≤ p := by
    have := Nat.lt_pow_self (n := 1 + m) (a := 10) (by decide)
    dsimp [p]; omega
  exact ⟨p - m, by rwa [Nat.add_sub_of_le hm]⟩

private lemma base_residue {n : ℕ} (h : (n * (n + 1) * (n + 2)) % 10 ≠ 0) :
    n % 5 = 1 ∨ n % 5 = 2 := by
  have hmod : (n * (n + 1) * (n + 2)) % 10 =
      (n % 10 * (n % 10 + 1) * (n % 10 + 2)) % 10 := by simp [Nat.add_mod, Nat.mul_mod]
  rw [hmod] at h
  have hr := Nat.mod_lt n (by decide : 0 < 10)
  interval_cases r : n % 10 <;> simp_all <;> omega

private lemma mod11 (n : ℕ) (k : ℕ) : (n * (n + 1) * (n + 2) + k) % 11 =
    (n % 11 * (n % 11 + 1) * (n % 11 + 2) + k) % 11 := by
  simp [Nat.add_mod, Nat.mul_mod]

/-- Products with a possible nonzero final digit. For even decimal length,
only the three roots of the product modulo eleven can contribute. -/
def H1 : Prop := ∀ n : ℕ, 5000 < n → (n % 5 = 1 ∨ n % 5 = 2) →
  (Even (Nat.digits 10 (n * (n + 1) * (n + 2))).length →
    n % 11 = 0 ∨ n % 11 = 9 ∨ n % 11 = 10) →
  ¬ IsPalindrome (n * (n + 1) * (n + 2))

/-- For the successor, four is the only admissible residue modulo eleven
when the decimal length is even. -/
def H2 : Prop := ∀ n : ℕ, 5000 < n →
  (Even (Nat.digits 10 (n * (n + 1) * (n + 2) + 1)).length → n % 11 = 4) →
  ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a085574_R1.H2 := by
  intro h₁ h₂ n hn
  let m := n * (n + 1) * (n + 2)
  have hpos : 0 < m := by dsimp [m]; positivity
  have hmem : IsPalindrome (m + a n) := Nat.sInf_mem (palindrome_shift_exists m)
  by_contra! hsmall
  have hc : a n = 0 ∨ a n = 1 := by omega
  rcases hc with h | h <;> rw [h] at hmem
  · simp only [Nat.add_zero] at hmem
    apply h₁ n hn (base_residue (palindrome_last_nonzero hpos hmem)) _ hmem
    intro he
    have hd := Nat.dvd_iff_mod_eq_zero.mp (Nat.eleven_dvd_of_palindrome
      (List.Palindrome.of_reverse_eq hmem) he)
    change (n * (n + 1) * (n + 2) + 0) % 11 = 0 at hd
    rw [mod11] at hd
    have hr := Nat.mod_lt n (by decide : 0 < 11)
    interval_cases r : n % 11 <;> simp_all
  · apply h₂ n hn _ hmem
    intro he
    have hd := Nat.dvd_iff_mod_eq_zero.mp (Nat.eleven_dvd_of_palindrome
      (List.Palindrome.of_reverse_eq hmem) he)
    change (n * (n + 1) * (n + 2) + 1) % 11 = 0 at hd
    rw [mod11] at hd
    have hr := Nat.mod_lt n (by decide : 0 < 11)
    interval_cases r : n % 11 <;> simp_all

end OMA.R_oeis_a085574_R1_H2_R1
