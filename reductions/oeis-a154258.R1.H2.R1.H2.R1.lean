import OMAReductions.R_oeis_a154258_R1_H2_R1
import Mathlib

/-
Every n with 450 < n <= 470 is an odd prime plus a Fibonacci number plus a
squared Fibonacci number, one of the two being odd.
The leftover is every n > 470.
-/

namespace OMA.R_oeis_a154258_R1_H2_R1_H2_R1

private theorem exists_451 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 451 := by
  refine ⟨449, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_452 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 452 := by
  refine ⟨449, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_453 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 453 := by
  refine ⟨443, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_454 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 454 := by
  refine ⟨449, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_455 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 455 := by
  refine ⟨13, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_456 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 456 := by
  refine ⟨13, 3, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_457 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 457 := by
  refine ⟨431, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_458 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 458 := by
  refine ⟨431, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_459 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 459 := by
  refine ⟨457, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_460 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 460 := by
  refine ⟨457, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_461 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 461 := by
  refine ⟨19, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_462 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 462 := by
  refine ⟨457, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_463 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 463 := by
  refine ⟨461, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_464 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 464 := by
  refine ⟨461, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_465 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 465 := by
  refine ⟨463, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_466 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 466 := by
  refine ⟨461, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_467 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 467 := by
  refine ⟨457, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_468 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 468 := by
  refine ⟨463, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_469 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 469 := by
  refine ⟨467, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_470 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 470 := by
  refine ⟨467, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 470) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n := by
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
  ∀ n : ℕ, 450 < n → n ≤ 470 →
    (5 ≤ n → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n)

def H2 : Prop :=
  ∀ n : ℕ, 470 < n →
    (5 ≤ n → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n)

theorem H1_holds : H1 := by
  intro n hn hN _h5
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a154258_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 470
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a154258_R1_H2_R1_H2_R1
