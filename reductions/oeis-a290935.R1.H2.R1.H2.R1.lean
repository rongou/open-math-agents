import OMAReductions.R_oeis_a290935_R1_H2_R1
import Mathlib

/-
Every n with 400 < n <= 420 has four squares summing to 2*n+1 whose companion
form Q = x^2 + 3*y^2 + 5*z^2 + 7*w^2 is prime, as is Q - 2.
The leftover is every n > 420.
-/

namespace OMA.R_oeis_a290935_R1_H2_R1_H2_R1

private theorem exists_401 :
    ∃ x y z w : ℕ, 2 * 401 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨27, 7, 3, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 :
    ∃ x y z w : ℕ, 2 * 402 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨28, 4, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 :
    ∃ x y z w : ℕ, 2 * 403 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨23, 6, 11, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 :
    ∃ x y z w : ℕ, 2 * 404 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨28, 5, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 :
    ∃ x y z w : ℕ, 2 * 405 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨24, 15, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 :
    ∃ x y z w : ℕ, 2 * 406 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨26, 6, 10, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 :
    ∃ x y z w : ℕ, 2 * 407 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨27, 7, 6, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 :
    ∃ x y z w : ℕ, 2 * 408 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨26, 10, 4, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 :
    ∃ x y z w : ℕ, 2 * 409 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨25, 3, 13, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 :
    ∃ x y z w : ℕ, 2 * 410 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨24, 8, 9, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 :
    ∃ x y z w : ℕ, 2 * 411 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨27, 3, 6, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 :
    ∃ x y z w : ℕ, 2 * 412 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨28, 0, 5, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 :
    ∃ x y z w : ℕ, 2 * 413 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨21, 19, 0, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 :
    ∃ x y z w : ℕ, 2 * 414 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨28, 2, 5, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 :
    ∃ x y z w : ℕ, 2 * 415 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨26, 3, 11, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 :
    ∃ x y z w : ℕ, 2 * 416 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨28, 2, 3, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 :
    ∃ x y z w : ℕ, 2 * 417 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨23, 17, 4, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 :
    ∃ x y z w : ℕ, 2 * 418 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨22, 18, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 :
    ∃ x y z w : ℕ, 2 * 419 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨27, 7, 6, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 :
    ∃ x y z w : ℕ, 2 * 420 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨28, 5, 4, 4, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 400 < n) (hN : n ≤ 420) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  have h0 : 401 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 420 →
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 420 < n →
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a290935_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 420
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a290935_R1_H2_R1_H2_R1
