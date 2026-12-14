import OMAReductions.R_oeis_a062251_R1_H2_R1_H2_R1
import Mathlib

/-
Every n with 400 < n <= 420 has primes p, q with p + 1 = n*(q + 1).
The leftover is every n > 420.
-/

namespace OMA.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1

private theorem exists_401 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 401 * (q + 1) :=
  ⟨9623, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 402 * (q + 1) :=
  ⟨1607, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 403 * (q + 1) :=
  ⟨2417, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 404 * (q + 1) :=
  ⟨2423, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 405 * (q + 1) :=
  ⟨1619, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 406 * (q + 1) :=
  ⟨1217, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 407 * (q + 1) :=
  ⟨1627, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 408 * (q + 1) :=
  ⟨1223, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 409 * (q + 1) :=
  ⟨3271, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 410 * (q + 1) :=
  ⟨1229, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 411 * (q + 1) :=
  ⟨4931, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 412 * (q + 1) :=
  ⟨4943, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 413 * (q + 1) :=
  ⟨2477, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 414 * (q + 1) :=
  ⟨4967, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 415 * (q + 1) :=
  ⟨3319, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 416 * (q + 1) :=
  ⟨1663, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 417 * (q + 1) :=
  ⟨1667, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 418 * (q + 1) :=
  ⟨3343, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 419 * (q + 1) :=
  ⟨7541, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 420 * (q + 1) :=
  ⟨1259, 2, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 400 < n) (hN : n ≤ 420) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
  ∀ n : ℕ, 400 < n → n ≤ 420 → 1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1)

def H2 : Prop :=
  ∀ n : ℕ, 420 < n → 1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1)

theorem H1_holds : H1 := by
  intro n hn hN _hpos
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a062251_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hpos
  by_cases hle : n ≤ 420
  · exact h1 n hn hle hpos
  · exact h2 n (Nat.lt_of_not_ge hle) hpos

end OMA.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1
