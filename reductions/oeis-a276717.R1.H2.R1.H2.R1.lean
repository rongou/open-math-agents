import OMAReductions.R_oeis_a276717_R1_H2_R1
import Mathlib

/-
Every n with 400 < n <= 420 has a prime p and exponents x, k > 1
such that p + x^k = n^2. The leftover is every n > 420 with n != 1331.
-/

namespace OMA.R_oeis_a276717_R1_H2_R1_H2_R1

private theorem exists_401 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 401 ^ 2 :=
  ⟨35801, 50, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 402 ^ 2 :=
  ⟨57781, 47, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 403 ^ 2 :=
  ⟨31337, 2, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 404 ^ 2 :=
  ⟨59393, 47, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 405 ^ 2 :=
  ⟨809, 404, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 406 ^ 2 :=
  ⟨811, 405, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 407 ^ 2 :=
  ⟨55057, 48, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 408 ^ 2 :=
  ⟨89, 55, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 409 ^ 2 :=
  ⟨9817, 54, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 410 ^ 2 :=
  ⟨35449, 51, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 411 ^ 2 :=
  ⟨821, 410, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 412 ^ 2 :=
  ⟨823, 411, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 413 ^ 2 :=
  ⟨45569, 50, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 414 ^ 2 :=
  ⟨827, 413, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 415 ^ 2 :=
  ⟨829, 414, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 416 ^ 2 :=
  ⟨24179, 53, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 417 ^ 2 :=
  ⟨48889, 50, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 418 ^ 2 :=
  ⟨25847, 53, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 419 ^ 2 :=
  ⟨18097, 54, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 420 ^ 2 :=
  ⟨839, 419, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 400 < n) (hN : n ≤ 420) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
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
  ∀ n : ℕ, 400 < n → n ≤ 420 → 2 < n → n ≠ 1331 →
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 420 < n → 2 < n → n ≠ 1331 →
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2

theorem H1_holds : H1 := by
  intro n hn hN _h2 _hne
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a276717_R1_H2_R1.H2 := by
  intro h1 h2 n hgt h2n hne
  by_cases hle : n ≤ 420
  · exact h1 n hgt hle h2n hne
  · exact h2 n (Nat.lt_of_not_ge hle) h2n hne

end OMA.R_oeis_a276717_R1_H2_R1_H2_R1
