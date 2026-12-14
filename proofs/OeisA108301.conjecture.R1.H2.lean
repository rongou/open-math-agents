-- Credit: @MBimrose
import OMAReductions.R_OeisA108301_conjecture_R1

/-!
# `a n ≥ 2` for every `n > 11`

`a n` is the decimal digit sum of the Fermat number `2^(2^n) + 1`.  A number has digit sum
`0` or `1` only if it is `0` or a power of ten, so in particular its residue modulo `9` is
`0` or `1`.  On the other hand `2^(2^n) ≡ 4` (odd `n`) or `7` (even `n`) modulo `9`, hence
the Fermat number is `≡ 5` or `8 (mod 9)`.  Since the digit sum is congruent to the number
modulo `9` (`Nat.modEq_digits_sum`), it is at least `5`.

Credit: numbers modulo 9, digit-sum congruence.
-/

namespace OMA.R_OeisA108301_conjecture_R1

open OeisA108301

/-- Powers of two are `2` or `4` modulo `6`. -/
private theorem two_pow_mod_six (n : ℕ) (hn : 1 ≤ n) : 2 ^ n % 6 = 2 ∨ 2 ^ n % 6 = 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 by rw [pow_succ]]
    rw [Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- `2 ^ (2 ^ n)` is `4` or `7` modulo `9`. -/
private theorem pow_pow_mod_nine (n : ℕ) (hn : 1 ≤ n) :
    2 ^ (2 ^ n) % 9 = 4 ∨ 2 ^ (2 ^ n) % 9 = 7 := by
  obtain ⟨r, hr, hlt⟩ : ∃ r, 2 ^ n % 6 = r ∧ r < 6 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  have hsplit : 2 ^ n = r + 6 * (2 ^ n / 6) := by
    rw [← hr]; exact (Nat.mod_add_div (2 ^ n) 6).symm
  have hdec : 2 ^ (2 ^ n) = 2 ^ r * (2 ^ 6) ^ (2 ^ n / 6) := by
    conv_lhs => rw [hsplit]
    rw [pow_add, pow_mul]
  have h6 : (2 ^ 6 : ℕ) ≡ 1 [MOD 9] := by decide
  have hpow : (2 ^ 6 : ℕ) ^ (2 ^ n / 6) ≡ 1 [MOD 9] := by
    simpa using h6.pow (2 ^ n / 6)
  have hmul : 2 ^ r * (2 ^ 6) ^ (2 ^ n / 6) ≡ 2 ^ r [MOD 9] := by
    have h := (Nat.ModEq.refl (n := 9) (2 ^ r)).mul hpow
    simpa using h
  have hkey : 2 ^ (2 ^ n) ≡ 2 ^ r [MOD 9] := hdec ▸ hmul
  have hcase := two_pow_mod_six n hn
  rcases hcase with h2 | h4
  · have : r = 2 := by rw [← hr]; exact h2
    subst this
    exact Or.inl (by
      have : (2 ^ (2 ^ n)) % 9 = (2 ^ 2) % 9 := hkey
      simpa using this)
  · have : r = 4 := by rw [← hr]; exact h4
    subst this
    exact Or.inr (by
      have : (2 ^ (2 ^ n)) % 9 = (2 ^ 4) % 9 := hkey
      simpa using this)

/-- The decimal digit sum of `2 ^ (2 ^ n) + 1` is at least two, for `n ≥ 1`. -/
private theorem digit_sum_ge (n : ℕ) (hn : 1 ≤ n) :
    2 ≤ (Nat.digits 10 (2 ^ (2 ^ n) + 1)).sum := by
  have hn9 := pow_pow_mod_nine n hn
  -- residue of the Fermat number modulo 9
  have hres : (2 ^ (2 ^ n) + 1) % 9 = 5 ∨ (2 ^ (2 ^ n) + 1) % 9 = 8 := by
    rcases hn9 with h | h <;> rw [Nat.add_mod, h] <;> norm_num
  rcases hres with h | h
  · have hcong : ((Nat.digits 10 (2 ^ (2 ^ n) + 1)).sum) % 9 = 5 := by
      have hd := Nat.modEq_digits_sum 9 10 (by norm_num) (2 ^ (2 ^ n) + 1)
      rw [Nat.ModEq] at hd
      rw [← hd, h]
    omega
  · have hcong : ((Nat.digits 10 (2 ^ (2 ^ n) + 1)).sum) % 9 = 8 := by
      have hd := Nat.modEq_digits_sum 9 10 (by norm_num) (2 ^ (2 ^ n) + 1)
      rw [Nat.ModEq] at hd
      rw [← hd, h]
    omega

end OMA.R_OeisA108301_conjecture_R1

theorem OMA.solution : OMA.R_OeisA108301_conjecture_R1.H2 := by
  intro n hn
  exact OMA.R_OeisA108301_conjecture_R1.digit_sum_ge n (by omega)
