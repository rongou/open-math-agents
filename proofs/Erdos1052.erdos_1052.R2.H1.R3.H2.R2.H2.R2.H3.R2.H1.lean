import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R2_H3_R2
import Mathlib

/-!
# Step `H1` of the reduction `Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R2.H3.R2.H1`

For an odd prime `p` and `Even e ∨ p % 4 = 1`, `p ^ e % 4 = 1` (in the even case
`p ^ e = (p ^ 2) ^ k` and `p ^ 2 % 4 = 1`), so `1 + p ^ e % 4 = 2`: divisible by `2`
but not by `4`, hence `(1 + p ^ e).factorization 2 = 1` by
`Nat.Prime.pow_dvd_iff_le_factorization`.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R2_H3_R2.H1 := by
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hpe : p ^ e % 4 = 1 := by
    rcases he with ⟨k, rfl⟩ | h4
    · have hsq : p ^ 2 % 4 = 1 := by
        rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h <;> rw [Nat.pow_mod, h] <;> norm_num
      have hk : (p ^ 2) ^ k % 4 = 1 := by
        rw [Nat.pow_mod, hsq]
        norm_num
      rw [show k + k = 2 * k by ring, pow_mul]
      exact hk
    · rw [Nat.pow_mod, h4]
      norm_num
  have hn : 1 + p ^ e ≠ 0 := by positivity
  have h1 : 2 ^ 1 ∣ 1 + p ^ e := by
    rw [pow_one]
    omega
  have h2 : ¬ 2 ^ 2 ∣ 1 + p ^ e := by
    rw [show (2:ℕ) ^ 2 = 4 by norm_num]
    omega
  have a := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp h1
  have b := mt (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr h2
  omega
