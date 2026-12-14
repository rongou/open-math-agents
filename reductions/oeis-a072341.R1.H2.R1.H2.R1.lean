import OMAReductions.R_oeis_a072341_R1_H2_R1
import Mathlib

/-
Every n with 210 < n <= 230 has some k <= n such that k * sigma n + 1 is prime.
The leftover is the same claim for every n > 230.
-/

namespace OMA.R_oeis_a072341_R1_H2_R1_H2_R1

open OMA.S_oeis_a072341

private theorem exists_211 :
    ∃ k : ℕ, k ≤ 211 ∧ Nat.Prime (k * sigma 211 + 1) := by
  refine ⟨5, by decide, ?_⟩
  have hs : sigma 211 = 212 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_212 :
    ∃ k : ℕ, k ≤ 212 ∧ Nat.Prime (k * sigma 212 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 212 = 378 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_213 :
    ∃ k : ℕ, k ≤ 213 ∧ Nat.Prime (k * sigma 213 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 213 = 288 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_214 :
    ∃ k : ℕ, k ≤ 214 ∧ Nat.Prime (k * sigma 214 + 1) := by
  refine ⟨4, by decide, ?_⟩
  have hs : sigma 214 = 324 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_215 :
    ∃ k : ℕ, k ≤ 215 ∧ Nat.Prime (k * sigma 215 + 1) := by
  refine ⟨5, by decide, ?_⟩
  have hs : sigma 215 = 264 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_216 :
    ∃ k : ℕ, k ≤ 216 ∧ Nat.Prime (k * sigma 216 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 216 = 600 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_217 :
    ∃ k : ℕ, k ≤ 217 ∧ Nat.Prime (k * sigma 217 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 217 = 256 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_218 :
    ∃ k : ℕ, k ≤ 218 ∧ Nat.Prime (k * sigma 218 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 218 = 330 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_219 :
    ∃ k : ℕ, k ≤ 219 ∧ Nat.Prime (k * sigma 219 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 219 = 296 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_220 :
    ∃ k : ℕ, k ≤ 220 ∧ Nat.Prime (k * sigma 220 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 220 = 504 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_221 :
    ∃ k : ℕ, k ≤ 221 ∧ Nat.Prime (k * sigma 221 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 221 = 252 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_222 :
    ∃ k : ℕ, k ≤ 222 ∧ Nat.Prime (k * sigma 222 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 222 = 456 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_223 :
    ∃ k : ℕ, k ≤ 223 ∧ Nat.Prime (k * sigma 223 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 223 = 224 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_224 :
    ∃ k : ℕ, k ≤ 224 ∧ Nat.Prime (k * sigma 224 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 224 = 504 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_225 :
    ∃ k : ℕ, k ≤ 225 ∧ Nat.Prime (k * sigma 225 + 1) := by
  refine ⟨4, by decide, ?_⟩
  have hs : sigma 225 = 403 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_226 :
    ∃ k : ℕ, k ≤ 226 ∧ Nat.Prime (k * sigma 226 + 1) := by
  refine ⟨6, by decide, ?_⟩
  have hs : sigma 226 = 342 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_227 :
    ∃ k : ℕ, k ≤ 227 ∧ Nat.Prime (k * sigma 227 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 227 = 228 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_228 :
    ∃ k : ℕ, k ≤ 228 ∧ Nat.Prime (k * sigma 228 + 1) := by
  refine ⟨5, by decide, ?_⟩
  have hs : sigma 228 = 560 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_229 :
    ∃ k : ℕ, k ≤ 229 ∧ Nat.Prime (k * sigma 229 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 229 = 230 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_230 :
    ∃ k : ℕ, k ≤ 230 ∧ Nat.Prime (k * sigma 230 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 230 = 432 := by
    unfold sigma
    decide
  rw [hs]
  norm_num

private theorem exists_of_range (n : ℕ) (hn : 210 < n) (hN : n ≤ 230) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  have h0 : 211 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_211
  · exact exists_212
  · exact exists_213
  · exact exists_214
  · exact exists_215
  · exact exists_216
  · exact exists_217
  · exact exists_218
  · exact exists_219
  · exact exists_220
  · exact exists_221
  · exact exists_222
  · exact exists_223
  · exact exists_224
  · exact exists_225
  · exact exists_226
  · exact exists_227
  · exact exists_228
  · exact exists_229
  · exact exists_230

def H1 : Prop :=
  ∀ n : ℕ, 210 < n → n ≤ 230 → 1 ≤ n →
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 230 < n → 1 ≤ n →
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

theorem H1_holds : H1 := by
  intro n hn hN _hpos
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a072341_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hpos
  by_cases hle : n ≤ 230
  · exact h1 n hgt hle hpos
  · exact h2 n (Nat.lt_of_not_ge hle) hpos

end OMA.R_oeis_a072341_R1_H2_R1_H2_R1
