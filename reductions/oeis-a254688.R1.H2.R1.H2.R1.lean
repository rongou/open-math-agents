import OMAReductions.R_oeis_a254688_R1_H2_R1
import Mathlib

/-
Every n with 350 < n <= 370 is the average of a prime pair whose gap plus one
is also prime. The leftover is the same claim for every n > 370.
-/

namespace OMA.R_oeis_a254688_R1_H2_R1_H2_R1

private theorem at_351 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 351 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨349, 353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_352 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 352 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨337, 367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_353 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 353 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨347, 359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_354 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 354 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨349, 359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_355 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 355 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨337, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_356 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 356 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨353, 359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_357 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 357 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨331, 383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_358 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 358 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨349, 367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_359 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 359 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨269, 449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_360 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 360 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨337, 383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_361 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 361 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨313, 409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_362 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 362 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨293, 431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_363 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 363 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨337, 389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_364 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 364 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨349, 379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_365 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 365 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨347, 383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_366 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 366 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨331, 401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_367 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 367 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨337, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_368 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 368 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨353, 383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_369 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 369 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨349, 389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_370 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 370 ∧ (p₂ - p₁ + 1).Prime :=
  ⟨367, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem band (n : ℕ) (hgt : 350 < n) (hle : n ≤ 370) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime := by
  have h0 : 351 ≤ n := Nat.succ_le_of_lt hgt
  interval_cases n
  · exact at_351
  · exact at_352
  · exact at_353
  · exact at_354
  · exact at_355
  · exact at_356
  · exact at_357
  · exact at_358
  · exact at_359
  · exact at_360
  · exact at_361
  · exact at_362
  · exact at_363
  · exact at_364
  · exact at_365
  · exact at_366
  · exact at_367
  · exact at_368
  · exact at_369
  · exact at_370

def H1 : Prop :=
  ∀ n : ℕ, 350 < n → n ≤ 370 → 1 ≤ n → n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ) →
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 370 < n → 1 ≤ n → n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ) →
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime

theorem H1_holds : H1 := by
  intro n hgt hle _hpos _hnin
  exact band n hgt hle

theorem main : H1 → H2 → OMA.R_oeis_a254688_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hpos hnin
  by_cases hle : n ≤ 370
  · exact h1 n hgt hle hpos hnin
  · exact h2 n (Nat.lt_of_not_ge hle) hpos hnin

end OMA.R_oeis_a254688_R1_H2_R1_H2_R1
