import OMAReductions.R_oeis_a249113_R1_H2_R1
import Mathlib

/-
Every n with 450 < n <= 470 has three increasing positive triangular offsets
that make n plus the offset prime. The leftover is every n > 470.
-/

namespace OMA.R_oeis_a249113_R1_H2_R1_H2_R1

private theorem exists_451 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (451 + k₁ * (k₁ + 1) / 2).Prime ∧ (451 + k₂ * (k₂ + 1) / 2).Prime ∧
      (451 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 4, 7, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (452 + k₁ * (k₁ + 1) / 2).Prime ∧ (452 + k₂ * (k₂ + 1) / 2).Prime ∧
      (452 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨5, 14, 21, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (453 + k₁ * (k₁ + 1) / 2).Prime ∧ (453 + k₂ * (k₂ + 1) / 2).Prime ∧
      (453 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 19, 28, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (454 + k₁ * (k₁ + 1) / 2).Prime ∧ (454 + k₂ * (k₂ + 1) / 2).Prime ∧
      (454 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 9, 10, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (455 + k₁ * (k₁ + 1) / 2).Prime ∧ (455 + k₂ * (k₂ + 1) / 2).Prime ∧
      (455 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 8, 11, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (456 + k₁ * (k₁ + 1) / 2).Prime ∧ (456 + k₂ * (k₂ + 1) / 2).Prime ∧
      (456 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 13, 22, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (457 + k₁ * (k₁ + 1) / 2).Prime ∧ (457 + k₂ * (k₂ + 1) / 2).Prime ∧
      (457 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 4, 11, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (458 + k₁ * (k₁ + 1) / 2).Prime ∧ (458 + k₂ * (k₂ + 1) / 2).Prime ∧
      (458 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 6, 9, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (459 + k₁ * (k₁ + 1) / 2).Prime ∧ (459 + k₂ * (k₂ + 1) / 2).Prime ∧
      (459 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨7, 40, 55, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (460 + k₁ * (k₁ + 1) / 2).Prime ∧ (460 + k₂ * (k₂ + 1) / 2).Prime ∧
      (460 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 2, 17, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (461 + k₁ * (k₁ + 1) / 2).Prime ∧ (461 + k₂ * (k₂ + 1) / 2).Prime ∧
      (461 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 24, 27, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (462 + k₁ * (k₁ + 1) / 2).Prime ∧ (462 + k₂ * (k₂ + 1) / 2).Prime ∧
      (462 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 25, 46, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (463 + k₁ * (k₁ + 1) / 2).Prime ∧ (463 + k₂ * (k₂ + 1) / 2).Prime ∧
      (463 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨7, 8, 12, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (464 + k₁ * (k₁ + 1) / 2).Prime ∧ (464 + k₂ * (k₂ + 1) / 2).Prime ∧
      (464 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 5, 9, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (465 + k₁ * (k₁ + 1) / 2).Prime ∧ (465 + k₂ * (k₂ + 1) / 2).Prime ∧
      (465 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨16, 76, 91, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (466 + k₁ * (k₁ + 1) / 2).Prime ∧ (466 + k₂ * (k₂ + 1) / 2).Prime ∧
      (466 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 6, 10, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (467 + k₁ * (k₁ + 1) / 2).Prime ∧ (467 + k₂ * (k₂ + 1) / 2).Prime ∧
      (467 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨8, 15, 20, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (468 + k₁ * (k₁ + 1) / 2).Prime ∧ (468 + k₂ * (k₂ + 1) / 2).Prime ∧
      (468 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨10, 34, 37, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (469 + k₁ * (k₁ + 1) / 2).Prime ∧ (469 + k₂ * (k₂ + 1) / 2).Prime ∧
      (469 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 12, 19, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (470 + k₁ * (k₁ + 1) / 2).Prime ∧ (470 + k₂ * (k₂ + 1) / 2).Prime ∧
      (470 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨6, 18, 21, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 470) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧
      (n + k₃ * (k₃ + 1) / 2).Prime := by
  have h0 : 451 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 470 → 1 ≤ n →
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧
      (n + k₃ * (k₃ + 1) / 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 470 < n → 1 ≤ n →
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧
      (n + k₃ * (k₃ + 1) / 2).Prime

theorem H1_holds : H1 := by
  intro n hn hN _hpos
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a249113_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hpos
  by_cases hle : n ≤ 470
  · exact h1 n hgt hle hpos
  · exact h2 n (Nat.lt_of_not_ge hle) hpos

end OMA.R_oeis_a249113_R1_H2_R1_H2_R1
