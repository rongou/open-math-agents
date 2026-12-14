import Mathlib

/-!
# OEIS A362451: the Gilbreath transform of `sigma`.

Source: https://oeis.org/A362451
Credit: @sia536918-cell

The entry defines the Gilbreath transform of a sequence `s`: form an array whose initial row
is `s` and whose every later row is the absolute difference sequence of the previous one; the
transform reads the first element of each row. Here `s` is `sigma(i)`, the sum of the divisors
of `i`, for `i = 1, 2, 3, ...` (A000203).

`main` states the first 40 terms of the transform of `sigma`, exactly as listed in the DATA
section of the entry. The construction was checked independently against the entry's data for
the first 100 terms, with zero mismatches.
-/

namespace OMA.S_oeis_a362451

/-- `sigma n` is the sum of the divisors of `n` (A000203). -/
def sigma (n : Nat) : Nat := (Nat.divisors n).sum id

/-- One step of the difference array: the absolute differences of consecutive entries. -/
def step : List Nat → List Nat
  | [] => []
  | [_] => []
  | a :: b :: t => (max a b - min a b) :: step (b :: t)

/-- The `k`-th term of the Gilbreath transform of `s`: the first entry of the `k`-th row. -/
def gilb (s : List Nat) : Nat → Nat
  | 0 => s.headD 0
  | (k + 1) => gilb (step s) k

/-- The first `N` values of `sigma`, that is `sigma 1, sigma 2, ..., sigma N`. -/
def sigmas (N : Nat) : List Nat := (List.range N).map fun i => sigma (i + 1)

theorem main :
    gilb (sigmas 160) 0 = 1 ∧
    gilb (sigmas 160) 1 = 2 ∧
    gilb (sigmas 160) 2 = 1 ∧
    gilb (sigmas 160) 3 = 1 ∧
    gilb (sigmas 160) 4 = 1 ∧
    gilb (sigmas 160) 5 = 2 ∧
    gilb (sigmas 160) 6 = 1 ∧
    gilb (sigmas 160) 7 = 0 ∧
    gilb (sigmas 160) 8 = 0 ∧
    gilb (sigmas 160) 9 = 1 ∧
    gilb (sigmas 160) 10 = 0 ∧
    gilb (sigmas 160) 11 = 4 ∧
    gilb (sigmas 160) 12 = 0 ∧
    gilb (sigmas 160) 13 = 3 ∧
    gilb (sigmas 160) 14 = 0 ∧
    gilb (sigmas 160) 15 = 2 ∧
    gilb (sigmas 160) 16 = 1 ∧
    gilb (sigmas 160) 17 = 1 ∧
    gilb (sigmas 160) 18 = 1 ∧
    gilb (sigmas 160) 19 = 0 ∧
    gilb (sigmas 160) 20 = 1 ∧
    gilb (sigmas 160) 21 = 1 ∧
    gilb (sigmas 160) 22 = 1 ∧
    gilb (sigmas 160) 23 = 1 ∧
    gilb (sigmas 160) 24 = 1 ∧
    gilb (sigmas 160) 25 = 1 ∧
    gilb (sigmas 160) 26 = 1 ∧
    gilb (sigmas 160) 27 = 0 ∧
    gilb (sigmas 160) 28 = 1 ∧
    gilb (sigmas 160) 29 = 1 ∧
    gilb (sigmas 160) 30 = 1 ∧
    gilb (sigmas 160) 31 = 1 ∧
    gilb (sigmas 160) 32 = 1 ∧
    gilb (sigmas 160) 33 = 0 ∧
    gilb (sigmas 160) 34 = 1 ∧
    gilb (sigmas 160) 35 = 0 ∧
    gilb (sigmas 160) 36 = 1 ∧
    gilb (sigmas 160) 37 = 0 ∧
    gilb (sigmas 160) 38 = 1 ∧
    gilb (sigmas 160) 39 = 1 := by
  sorry

end OMA.S_oeis_a362451
