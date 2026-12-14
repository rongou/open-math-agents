import OMAStatements.S_mo_278309

/-!
# Reduction of MathOverflow 278309 (Gaussian primes in small boxes)

Credit: @bigdegenenergy

We decompose the arbitrary-power-saving conjecture for Gaussian primes in boxes
`[n, n + n^ε]²` (`ε > 0`) at the critical threshold `ε = 1`:

* `H1` (**super-linear box regime**, `1 < ε`): for every `ε > 1` and all sufficiently large `n`,
  the box `[n, n + n^ε]²` contains `(a, b)` with `a² + b²` prime. At this scale the box area
  `n^{2ε}` dominates the `O(n^{1+ε})` pairs `(a, b) ∈ [0, ⌊n^ε⌋]²` having `min(a, b) < n` by a
  polynomial factor `n^{ε - 1} ≫ log n`, so Fermat's two-squares theorem combined with an
  elementary Chebyshev–Mertens lower bound for primes `p ≡ 1 (mod 4)` suffices unconditionally.
* `H2` (**linear and sub-linear box regime**, `0 < ε ≤ 1`): the complementary open regime where
  the box side `n^ε` is at most linear in `n`, requiring analytic prime-distribution estimates in
  narrow Gaussian sectors and short intervals beyond elementary pigeonhole counting.
-/

namespace OMA.R_mo_278309_R1

/-- Super-linear regime (`1 < ε`): for every `ε > 1`, every sufficiently large box
`[n, n + n^ε]²` contains a point `(a, b)` with `a² + b²` prime. -/
def H1 : Prop :=
  ∀ ε : ℝ, 1 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ a b : ℕ, n ≤ a ∧ (a : ℝ) ≤ n + (n : ℝ) ^ ε ∧ n ≤ b ∧ (b : ℝ) ≤ n + (n : ℝ) ^ ε ∧
      (a ^ 2 + b ^ 2).Prime

/-- Linear and sub-linear regime (`0 < ε ≤ 1`): for every `ε ∈ (0, 1]`, every sufficiently large
box `[n, n + n^ε]²` contains a point `(a, b)` with `a² + b²` prime. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε ∧ ε ≤ 1 → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ a b : ℕ, n ≤ a ∧ (a : ℝ) ≤ n + (n : ℝ) ^ ε ∧ n ≤ b ∧ (b : ℝ) ≤ n + (n : ℝ) ^ ε ∧
      (a ^ 2 + b ^ 2).Prime

/-- Combining the super-linear regime `H1` (`1 < ε`) with the complementary regime `H2`
(`0 < ε ≤ 1`) yields the full statement for all `ε > 0`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_278309.main := by
  intro h1 h2 ε hε
  rcases lt_or_ge 1 ε with hgt | hle
  · exact h1 ε hgt
  · exact h2 ε ⟨hε, hle⟩

end OMA.R_mo_278309_R1
