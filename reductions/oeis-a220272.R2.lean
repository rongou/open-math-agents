import OMAStatements.S_oeis_a220272

-- Reduction oeis-a220272.R2 of A220272: Number of ways to write n=x^2+y (x>0, y>0) with 2*x*y-1 prime.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a220272: the x = 1 case is done, the rest split by n mod 3

With `x = 1` we get `y = n - 1` and `2xy - 1 = 2n - 3`, so every `n > 2` with `2n - 3` prime is
handled directly in `main`. The remaining `n` split by their residue mod 3:

* `H1`: `n ≡ 0 (mod 3)`, `n > 3`. Here `x = 1` never works (`3 ∣ 2n - 3`), and more generally any
  `x ≡ 1 (mod 3)` gives `3 ∣ 2x(n - x^2) - 1`, so a witness must have `x ≡ 0` or `2 (mod 3)`.
* `H2`: `n ≢ 0 (mod 3)` and `2n - 3` composite.

Numerically (C search, Miller-Rabin): a witness exists for every `3 ≤ n ≤ 10^6`; the least `x`
is at most 140 there (record at `n = 969573`).
-/

namespace OMA.R_oeis_a220272_R2

/-- The multiples of 3 (where `x = 1` is never a witness). -/
def H1 : Prop := ∀ n : ℕ, 3 < n → n % 3 = 0 →
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

/-- The non-multiples of 3 for which `x = 1` fails, i.e. `2n - 3` is not prime. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → n % 3 ≠ 0 → ¬ (2 * n - 3).Prime →
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220272.main := by
  intro h1 h2 n hn
  by_cases hp : (2 * n - 3).Prime
  · refine ⟨1, n - 1, by omega, by omega, by omega, ?_⟩
    have e : 2 * 1 * (n - 1) - 1 = 2 * n - 3 := by omega
    rw [e]; exact hp
  · by_cases h3 : n % 3 = 0
    · have hn3 : n ≠ 3 := by
        rintro rfl; exact hp (by norm_num)
      exact h1 n (by omega) h3
    · exact h2 n hn h3 hp

end OMA.R_oeis_a220272_R2
