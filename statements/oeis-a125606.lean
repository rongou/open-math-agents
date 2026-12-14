import Mathlib

/-!
# A125606: row sums of A125605

Source: https://oeis.org/A125606 and https://oeis.org/A125605
Credit: @Bondyboy2001

A125605 is the Pascal-like triangle whose boundary entries are `1` and whose interior
entries are `(T(n-1,k-1) + T(n-1,k)) / gcd(T(n-1,k-1), T(n-1,k))`. A125606 is the
sequence of its row sums.

The source lists three conjectured asymptotic forms, in increasing order of strength,
with `u = 2 * ζ(3) / ζ(2)`. They are retained here as three separate conjuncts.
Entries outside the triangle are defined to be `0`; this does not affect the row sums.
-/

namespace OMA.S_oeis_a125606

/-- The Pascal-like triangle A125605. -/
def triangle : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k =>
    if k = 0 ∨ k = n + 1 then 1
    else if k ≤ n then
      (triangle n (k - 1) + triangle n k) / Nat.gcd (triangle n (k - 1)) (triangle n k)
    else 0

/-- A125606: the sum of row `n` of `triangle`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), triangle n k

/-- The constant `2 * ζ(3) / ζ(2)` as a real number. -/
noncomputable def u : ℝ :=
  2 * (riemannZeta 3).re / (riemannZeta 2).re

open Filter Asymptotics in
theorem main :
    Tendsto (fun n : ℕ => ((a n : ℝ) ^ ((n : ℝ)⁻¹))) atTop (nhds u) ∧
    Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) atTop (nhds u) ∧
    ∃ c : ℝ, (fun n : ℕ => (a n : ℝ) - c * u ^ n) =o[atTop] fun n : ℕ => u ^ n := by
  sorry

end OMA.S_oeis_a125606
