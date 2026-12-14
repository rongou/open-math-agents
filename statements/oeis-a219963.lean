import Mathlib

/-!
# A219963: Numbers which do not reach zero under either of the iterations: x -> floor(sqrt(x)) * (x - floor(sqrt(x))^2) or y -> ceiling(sqrt(y)) * (ceiling(sqrt(y))^2 - y).

Source: https://oeis.org/A219963

Formalizes the infinite-pairs conjecture recorded in OEIS A219963 (Carl R. White, Dec 02 2012):
Like the parent sequences (A219303 and A219960), A219963 has pairs of consecutive integers
(the first pair being 89971 and 89972). The comment asks whether there are infinitely many such
pairs of consecutive integers in A219963.

Conventions:
* A219963 is the intersection of A219303 and A219960, with offset 1
  (data 2897, 3159, 3183, 4004, 6335, 7025, 8163, ...).
* The floor iteration is `gFloor x = floor(sqrt(x)) * (x - floor(sqrt(x))^2)` with
  `floor(sqrt(x)) = Nat.sqrt x` (the subtraction is exact since `Nat.sqrt x ^ 2 <= x`).
* The ceiling iteration is `gCeil y = c * (c^2 - y)` with `c = ceiling(sqrt(y))`, computed as
  `Nat.sqrt y` when `y` is a perfect square and `Nat.sqrt y + 1` otherwise (the subtraction is
  exact since `c^2 >= y`).
* A natural number `n` belongs to A219963 iff neither orbit `gFloor^[k] n` nor `gCeil^[k] n`
  reaches `0` for any `k : ℕ`.
* The theorem states that there are infinitely many `n : ℕ` such that both `n` and `n + 1`
  belong to A219963.
-/

namespace OMA.S_oeis_a219963

/-- ceiling(sqrt(y)) for a natural number y. -/
def csqrt (y : ℕ) : ℕ :=
  if Nat.sqrt y * Nat.sqrt y = y then Nat.sqrt y else Nat.sqrt y + 1

/-- Floor iteration: x -> floor(sqrt(x)) * (x - floor(sqrt(x))^2). -/
def gFloor (x : ℕ) : ℕ :=
  Nat.sqrt x * (x - Nat.sqrt x ^ 2)

/-- Ceiling iteration: y -> ceiling(sqrt(y)) * (ceiling(sqrt(y))^2 - y). -/
def gCeil (y : ℕ) : ℕ :=
  csqrt y * (csqrt y ^ 2 - y)

/-- Membership in OEIS A219963: neither the floor iteration nor the ceiling iteration reaches 0. -/
def inA219963 (n : ℕ) : Prop :=
  (∀ k : ℕ, gFloor^[k] n ≠ 0) ∧ (∀ k : ℕ, gCeil^[k] n ≠ 0)

/-- There are infinitely many pairs of consecutive integers in A219963. -/
theorem main : Set.Infinite {n : ℕ | inA219963 n ∧ inA219963 (n + 1)} := by
  sorry

end OMA.S_oeis_a219963
