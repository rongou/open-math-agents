import OMAReductions.R_oeis_a185145_R1_H2_R1_H2_R1
import Mathlib

/-
Every n with 1150 < n <= 1170 has s with s - 1, s + 1, n*s - 1 and n*s + 1 all prime.
The leftover is every n > 1170.
-/

namespace OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1151 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1151 * s - 1).Prime ∧ (1151 * s + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1152 * s - 1).Prime ∧ (1152 * s + 1).Prime :=
  ⟨2730, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1153 * s - 1).Prime ∧ (1153 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1154 * s - 1).Prime ∧ (1154 * s + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1155 * s - 1).Prime ∧ (1155 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1156 * s - 1).Prime ∧ (1156 * s + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1157 * s - 1).Prime ∧ (1157 * s + 1).Prime :=
  ⟨660, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1158 * s - 1).Prime ∧ (1158 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1159 * s - 1).Prime ∧ (1159 * s + 1).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1160 * s - 1).Prime ∧ (1160 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1161 * s - 1).Prime ∧ (1161 * s + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1162 * s - 1).Prime ∧ (1162 * s + 1).Prime :=
  ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1163 * s - 1).Prime ∧ (1163 * s + 1).Prime :=
  ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1164 * s - 1).Prime ∧ (1164 * s + 1).Prime :=
  ⟨348, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1165 * s - 1).Prime ∧ (1165 * s + 1).Prime :=
  ⟨192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1166 * s - 1).Prime ∧ (1166 * s + 1).Prime :=
  ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1167 * s - 1).Prime ∧ (1167 * s + 1).Prime :=
  ⟨600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1168 * s - 1).Prime ∧ (1168 * s + 1).Prime :=
  ⟨810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1169 * s - 1).Prime ∧ (1169 * s + 1).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1170 * s - 1).Prime ∧ (1170 * s + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 1150 < n) (hN : n ≤ 1170) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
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
  ∀ n : ℕ, 1150 < n → n ≤ 1170 → 1 ≤ n →
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1170 < n → 1 ≤ n →
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN _hpos
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a185145_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hpos
  by_cases hle : n ≤ 1170
  · exact h1 n hgt hle hpos
  · exact h2 n (Nat.lt_of_not_ge hle) hpos

end OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1
