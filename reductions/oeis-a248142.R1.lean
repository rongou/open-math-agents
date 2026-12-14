import OMAStatements.S_oeis_a248142

-- Reduction oeis-a248142.R1 of A248142: Least positive integer m such that m + n divides A(m) + A(n), where A(.) is given by A005259.
-- Credit: @HyperRamzey
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A248142 to a prime-divisor criterion and a reflection congruence

The target asks, for every `n > 0`, for a positive `m` with `m + n ∣ A m + A n`.

The route formalized here is the one recorded in the problem notes: if a prime `p > n`
divides `A (n - 1) + A n`, then `m = p - n` works. Indeed `m + n = p`, and the
reflection congruence `A (p - 1 - j) ≡ A j (mod p)` for `0 ≤ j ≤ p - 1`, applied to
`j = n - 1`, gives `A (p - n) ≡ A (n - 1) (mod p)`, hence
`A (p - n) + A n ≡ A (n - 1) + A n ≡ 0 (mod p)`.

`H1` is the arithmetic input (a prime exceeding `n` divides `A (n - 1) + A n`); it is
verified numerically for `n ≤ 400` but is not known in general. `H2` is the reflection
congruence; it is not yet in Mathlib, but it follows from the product formula for
`T n k = C(n,k) * C(n+k,k) = ∏_{i=1}^{k} (n(n+1) - i(i-1)) / i^2`.
-/

namespace OMA.R_oeis_a248142_R1

open OMA.S_oeis_a248142

/-- There is always a prime larger than `n` dividing `A (n - 1) + A n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ A (n - 1) + A n

/-- The reflection congruence: for a prime `p`, `A (p - 1 - j) ≡ A j (mod p)`
for `0 ≤ j ≤ p - 1`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ j : ℕ, j ≤ p - 1 → (A (p - 1 - j) : ZMod p) = (A j : ZMod p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248142.main := by
  intro h1 h2 n hn
  obtain ⟨p, hp, hnp, hdvd⟩ := h1 n hn
  refine ⟨p - n, by omega, ?_⟩
  have hmn : p - n + n = p := by omega
  rw [hmn]
  have hdvdZ : (p : ℤ) ∣ (A (n - 1) : ℤ) + (A n : ℤ) := by
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(k : ℤ), ?_⟩
    rw [← Nat.cast_add, hk, Nat.cast_mul]
  have hsym : (p : ℤ) ∣ (A (n - 1) : ℤ) - (A (p - n) : ℤ) := by
    have h := h2 p hp (n - 1) (by omega)
    rw [show p - 1 - (n - 1) = p - n by omega] at h
    have h' : ((A (p - n) : ℤ) : ZMod p) = ((A (n - 1) : ℤ) : ZMod p) := by
      rwa [Int.cast_natCast, Int.cast_natCast]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (A (p - n) : ℤ) (A (n - 1) : ℤ) p).mp h'
  have hsum : (p : ℤ) ∣ (A (p - n) : ℤ) + (A n : ℤ) := by
    have heq : (A (p - n) : ℤ) + (A n : ℤ)
        = ((A (n - 1) : ℤ) + (A n : ℤ)) - ((A (n - 1) : ℤ) - (A (p - n) : ℤ)) := by
      ring
    rw [heq]
    exact dvd_sub hdvdZ hsym
  have hsumNat : (p : ℤ) ∣ ((A (p - n) + A n : ℕ) : ℤ) := by
    push_cast
    exact hsum
  exact (Int.natCast_dvd_natCast).mp hsumNat

end OMA.R_oeis_a248142_R1
