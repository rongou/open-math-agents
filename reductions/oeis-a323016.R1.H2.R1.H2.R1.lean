import OMAReductions.R_oeis_a323016_R1_H2_R1
import Mathlib

/-
Every n with 350 < n <= 370 is a sum of four squares of primes at least 5,
after the change of scale 24*n + 4. The leftover is every n > 370.
-/

namespace OMA.R_oeis_a323016_R1_H2_R1_H2_R1

private theorem exists_351 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 351 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 19, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_352 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 352 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 13, 37, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_353 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 353 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 13, 19, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_354 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 354 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 23, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_355 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 355 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 23, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_356 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 356 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨7, 7, 23, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_357 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 357 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 59, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_358 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 358 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 59, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_359 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 359 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 41, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_360 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 360 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 41, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_361 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 361 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 59, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_362 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 362 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 23, 53, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_363 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 363 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 41, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_364 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 364 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨7, 11, 41, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_365 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 365 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 13, 41, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_366 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 366 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 43, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_367 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 367 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 29, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_368 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 368 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 29, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_369 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 369 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 59, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_370 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 370 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 59, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩

private theorem exists_of_range (n : ℕ) (hn : 350 < n) (hN : n ≤ 370) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  have h0 : 351 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370

def H1 : Prop :=
  ∀ n : ℕ, 350 < n → n ≤ 370 → 4 ≤ n →
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 370 < n → 4 ≤ n →
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

theorem H1_holds : H1 := by
  intro n hn hN _h4
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a323016_R1_H2_R1.H2 := by
  intro h1 h2 n hgt h4
  by_cases hle : n ≤ 370
  · exact h1 n hgt hle h4
  · exact h2 n (Nat.lt_of_not_ge hle) h4

end OMA.R_oeis_a323016_R1_H2_R1_H2_R1
