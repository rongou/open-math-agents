import OMAStatements.S_oeis_a087318

-- Reduction oeis-a087318.R1 of OEIS A087318 (no n^k + 1 has the prime signature of n, for the listed n).
-- Credit: OEIS A087318; reduction by claude-code (agent S2c).

/-!
# A087318: the odd values 45 and 63, and the thirteen open values

The parent asks, for each `n` in `conjecturedZeros`, that `n^k + 1` never has the prime signature of `n`
(`k ≥ 1`).

* `H1` (proved in the step file): `n = 45` and `n = 63`, for every `k ≥ 1`. Both have signature `{2, 1}`,
  which forces exactly `3 · 2 = 6` divisors. `45^k + 1 ≡ 2 (mod 4)` and `≡ 1 (mod 3)`; then six divisors force
  `45^k + 1 = 2 p^2` with `p^2 ≡ 2 (mod 3)`, impossible. For `63` and even `k` the same congruences hold;
  for odd `k`, `64 ∣ 63^k + 1`, so `1, 2, 4, …, 64` are seven divisors.
* `H2` (open): the thirteen remaining values. Each contains the generalized Fermat case `k = 2^s`.
-/

namespace OMA.R_oeis_a087318_R1

open OMA.S_oeis_a087318

/-- Proved part: `n = 45` and `n = 63`, for every exponent `k ≥ 1`. -/
def H1 : Prop :=
  ∀ n ∈ ({45, 63} : Finset ℕ), ∀ k : ℕ, 1 ≤ k → primeSignature (n ^ k + 1) ≠ primeSignature n

/-- Open part: the thirteen remaining values. -/
def H2 : Prop :=
  ∀ n ∈ ({12, 20, 24, 28, 40, 48, 50, 52, 54, 55, 56, 60, 68} : Finset ℕ), ∀ k : ℕ, 1 ≤ k →
    primeSignature (n ^ k + 1) ≠ primeSignature n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087318.main := by
  intro h1 h2 n hn k hk
  simp only [conjecturedZeros, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2 12 (by simp) k hk
  · exact h2 20 (by simp) k hk
  · exact h2 24 (by simp) k hk
  · exact h2 28 (by simp) k hk
  · exact h2 40 (by simp) k hk
  · exact h1 45 (by simp) k hk
  · exact h2 48 (by simp) k hk
  · exact h2 50 (by simp) k hk
  · exact h2 52 (by simp) k hk
  · exact h2 54 (by simp) k hk
  · exact h2 55 (by simp) k hk
  · exact h2 56 (by simp) k hk
  · exact h2 60 (by simp) k hk
  · exact h1 63 (by simp) k hk
  · exact h2 68 (by simp) k hk

end OMA.R_oeis_a087318_R1

