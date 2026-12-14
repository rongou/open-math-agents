import OMAReductions.R_oeis_a245203_R1_H2_R1
import Mathlib

/-
Every n with 1150 < n <= 1170 has k <= n with 4*(n - k) + 3 and 4*(n + k) + 3 prime.
The leftover is every n > 1170.
-/

namespace OMA.R_oeis_a245203_R1_H2_R1_H2_R1

private theorem exists_1151 :
    ∃ k : ℕ, k ≤ 1151 ∧ (4 * (1151 - k) + 3).Prime ∧ (4 * (1151 + k) + 3).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 :
    ∃ k : ℕ, k ≤ 1152 ∧ (4 * (1152 - k) + 3).Prime ∧ (4 * (1152 + k) + 3).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 :
    ∃ k : ℕ, k ≤ 1153 ∧ (4 * (1153 - k) + 3).Prime ∧ (4 * (1153 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 :
    ∃ k : ℕ, k ≤ 1154 ∧ (4 * (1154 - k) + 3).Prime ∧ (4 * (1154 + k) + 3).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 :
    ∃ k : ℕ, k ≤ 1155 ∧ (4 * (1155 - k) + 3).Prime ∧ (4 * (1155 + k) + 3).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 :
    ∃ k : ℕ, k ≤ 1156 ∧ (4 * (1156 - k) + 3).Prime ∧ (4 * (1156 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 :
    ∃ k : ℕ, k ≤ 1157 ∧ (4 * (1157 - k) + 3).Prime ∧ (4 * (1157 + k) + 3).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 :
    ∃ k : ℕ, k ≤ 1158 ∧ (4 * (1158 - k) + 3).Prime ∧ (4 * (1158 + k) + 3).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 :
    ∃ k : ℕ, k ≤ 1159 ∧ (4 * (1159 - k) + 3).Prime ∧ (4 * (1159 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 :
    ∃ k : ℕ, k ≤ 1160 ∧ (4 * (1160 - k) + 3).Prime ∧ (4 * (1160 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 :
    ∃ k : ℕ, k ≤ 1161 ∧ (4 * (1161 - k) + 3).Prime ∧ (4 * (1161 + k) + 3).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 :
    ∃ k : ℕ, k ≤ 1162 ∧ (4 * (1162 - k) + 3).Prime ∧ (4 * (1162 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 :
    ∃ k : ℕ, k ≤ 1163 ∧ (4 * (1163 - k) + 3).Prime ∧ (4 * (1163 + k) + 3).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 :
    ∃ k : ℕ, k ≤ 1164 ∧ (4 * (1164 - k) + 3).Prime ∧ (4 * (1164 + k) + 3).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 :
    ∃ k : ℕ, k ≤ 1165 ∧ (4 * (1165 - k) + 3).Prime ∧ (4 * (1165 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 :
    ∃ k : ℕ, k ≤ 1166 ∧ (4 * (1166 - k) + 3).Prime ∧ (4 * (1166 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 :
    ∃ k : ℕ, k ≤ 1167 ∧ (4 * (1167 - k) + 3).Prime ∧ (4 * (1167 + k) + 3).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 :
    ∃ k : ℕ, k ≤ 1168 ∧ (4 * (1168 - k) + 3).Prime ∧ (4 * (1168 + k) + 3).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 :
    ∃ k : ℕ, k ≤ 1169 ∧ (4 * (1169 - k) + 3).Prime ∧ (4 * (1169 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 :
    ∃ k : ℕ, k ≤ 1170 ∧ (4 * (1170 - k) + 3).Prime ∧ (4 * (1170 + k) + 3).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 1150 < n) (hN : n ≤ 1170) :
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
  have h0 : 1151 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170

def H1 : Prop :=
  ∀ n : ℕ, 1150 < n → n ≤ 1170 →
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1170 < n →
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a245203_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 1170
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a245203_R1_H2_R1_H2_R1
