import OMAReductions.R_oeis_a258139_R1_H2_R1
import Mathlib

/-
Every n with 400 < n <= 420, off the exceptional list, has primes p and q
with p^2 + q = 6*n + 2. The leftover is every n > 420.
-/

namespace OMA.R_oeis_a258139_R1_H2_R1_H2_R1

private theorem exists_401 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 401 + 2 :=
  ⟨3, 2399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 402 + 2 :=
  ⟨5, 2389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 403 + 2 :=
  ⟨3, 2411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 404 + 2 :=
  ⟨3, 2417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 405 + 2 :=
  ⟨3, 2423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 406 + 2 :=
  ⟨7, 2389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 407 + 2 :=
  ⟨19, 2083, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 408 + 2 :=
  ⟨3, 2441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 409 + 2 :=
  ⟨3, 2447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 410 + 2 :=
  ⟨5, 2437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 411 + 2 :=
  ⟨3, 2459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 412 + 2 :=
  ⟨19, 2113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 413 + 2 :=
  ⟨13, 2311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 414 + 2 :=
  ⟨3, 2477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 415 + 2 :=
  ⟨5, 2467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 416 + 2 :=
  ⟨5, 2473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 417 + 2 :=
  ⟨11, 2383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 418 + 2 :=
  ⟨11, 2389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 419 + 2 :=
  ⟨7, 2467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 420 + 2 :=
  ⟨7, 2473, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 400 < n) (hN : n ≤ 420) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2 := by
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
  ∀ n : ℕ, n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) → 400 < n → n ≤ 420 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2

def H2 : Prop :=
  ∀ n : ℕ, n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) → 420 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2

theorem H1_holds : H1 := by
  intro n _hnex hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a258139_R1_H2_R1.H2 := by
  intro h1 h2 n hnex hgt
  by_cases hle : n ≤ 420
  · exact h1 n hnex hgt hle
  · exact h2 n hnex (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a258139_R1_H2_R1_H2_R1
