import OMAReductions.R_oeis_a082467_R1_H2_R1_H1_R1
import Mathlib

/-
Every n with 1153 < n <= 1173 is a sum of two primes after doubling.
The leftover keeps the same side conditions for every n > 1173.
-/

namespace OMA.R_oeis_a082467_R1_H2_R1_H1_R1_H2_R1

private theorem at_1154 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1154 := by
  exact ⟨11, 2297, by norm_num, by norm_num, by norm_num⟩

private theorem at_1155 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1155 := by
  exact ⟨13, 2297, by norm_num, by norm_num, by norm_num⟩

private theorem at_1156 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1156 := by
  exact ⟨3, 2309, by norm_num, by norm_num, by norm_num⟩

private theorem at_1157 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1157 := by
  exact ⟨3, 2311, by norm_num, by norm_num, by norm_num⟩

private theorem at_1158 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1158 := by
  exact ⟨5, 2311, by norm_num, by norm_num, by norm_num⟩

private theorem at_1159 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1159 := by
  exact ⟨7, 2311, by norm_num, by norm_num, by norm_num⟩

private theorem at_1160 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1160 := by
  exact ⟨11, 2309, by norm_num, by norm_num, by norm_num⟩

private theorem at_1161 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1161 := by
  exact ⟨11, 2311, by norm_num, by norm_num, by norm_num⟩

private theorem at_1162 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1162 := by
  exact ⟨13, 2311, by norm_num, by norm_num, by norm_num⟩

private theorem at_1163 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1163 := by
  exact ⟨17, 2309, by norm_num, by norm_num, by norm_num⟩

private theorem at_1164 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1164 := by
  exact ⟨17, 2311, by norm_num, by norm_num, by norm_num⟩

private theorem at_1165 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1165 := by
  exact ⟨19, 2311, by norm_num, by norm_num, by norm_num⟩

private theorem at_1166 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1166 := by
  exact ⟨23, 2309, by norm_num, by norm_num, by norm_num⟩

private theorem at_1167 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1167 := by
  exact ⟨23, 2311, by norm_num, by norm_num, by norm_num⟩

private theorem at_1168 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1168 := by
  exact ⟨3, 2333, by norm_num, by norm_num, by norm_num⟩

private theorem at_1169 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1169 := by
  exact ⟨5, 2333, by norm_num, by norm_num, by norm_num⟩

private theorem at_1170 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1170 := by
  exact ⟨7, 2333, by norm_num, by norm_num, by norm_num⟩

private theorem at_1171 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1171 := by
  exact ⟨3, 2339, by norm_num, by norm_num, by norm_num⟩

private theorem at_1172 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1172 := by
  exact ⟨3, 2341, by norm_num, by norm_num, by norm_num⟩

private theorem at_1173 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1173 := by
  exact ⟨5, 2341, by norm_num, by norm_num, by norm_num⟩

private theorem block (n : ℕ) (hlo : 1154 ≤ n) (hhi : n ≤ 1173) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact at_1154
  · exact at_1155
  · exact at_1156
  · exact at_1157
  · exact at_1158
  · exact at_1159
  · exact at_1160
  · exact at_1161
  · exact at_1162
  · exact at_1163
  · exact at_1164
  · exact at_1165
  · exact at_1166
  · exact at_1167
  · exact at_1168
  · exact at_1169
  · exact at_1170
  · exact at_1171
  · exact at_1172
  · exact at_1173

def H1 : Prop :=
  ∀ n : ℕ, 1153 < n → n ≤ 1173 → ¬ Nat.Prime n → ¬ Nat.Prime (2 * n - 3) →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 1173 < n → ¬ Nat.Prime n → ¬ Nat.Prime (2 * n - 3) →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n

theorem H1_holds : H1 := by
  intro n hgt hle _ _
  exact block n (Nat.succ_le_of_lt hgt) hle

theorem main : H1 → H2 → OMA.R_oeis_a082467_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hgt hcomp hnot
  by_cases hle : n ≤ 1173
  · exact h1 n hgt hle hcomp hnot
  · exact h2 n (Nat.lt_of_not_ge hle) hcomp hnot

end OMA.R_oeis_a082467_R1_H2_R1_H1_R1_H2_R1
