import OMAStatements.S_oeis_a210393

/-!
# Reduction of OEIS A210393: Sun's conjecture from the existence of an admissible modulus ≤ S_n

The target says that the least admissible modulus `a(n)` (the least `m > 1` making
`(S_1)!, …, (S_n)!` pairwise distinct modulo `m`) is prime and at most `S_n`.

`H1` (the core): some admissible `m` is at most `S_n`. Then the least one is at most `S_n` too.

`H2` (elementary): a least admissible `m ≤ S_n` is prime. Sketch: for `n ≥ 2`, every `m ≤ S_{n-1}`
divides both `(S_{n-1})!` and `(S_n)!`, so `a(n) > S_{n-1}`. A composite `m = ab` with
`1 < a < b` in `(S_{n-1}, S_n]` has `b ≤ m/2 ≤ S_n/2 ≤ S_{n-1}` (as `prime(n) ≤ S_{n-1}` for
`n ≥ 3`), so `m ∣ (S_{n-1})!` and `m ∣ (S_n)!`, so `m` is not admissible. A prime square `p^2` in that
range with `2p > S_{n-1}` has `p^2 ≤ S_n ≤ 2 S_{n-1} < 4p`, so `p ≤ 3`, and those cases (`m = 4` at `n = 2`, `m = 9` at `n = 3`)
are beaten by the smaller admissible moduli `3` and `7`. The case `n = 1` gives `a(1) = 2`.
-/

namespace OMA.R_oeis_a210393_R1

open OMA.S_oeis_a210393

/-- The core: for every `n ≥ 1` some admissible modulus is at most `S_n`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ m : ℕ, IsAdmissible n m ∧ m ≤ S n

/-- The least admissible modulus, when it is at most `S_n`, is prime. -/
def H2 : Prop := ∀ n m : ℕ, 0 < n → IsLeast {k : ℕ | IsAdmissible n k} m → m ≤ S n → Nat.Prime m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210393.main := by
  intro h1 h2 n m hn hm
  obtain ⟨m', hadm, hle⟩ := h1 n hn
  have hS : m ≤ S n := le_trans (hm.2 hadm) hle
  exact ⟨h2 n m hn hm hS, hS⟩

end OMA.R_oeis_a210393_R1
