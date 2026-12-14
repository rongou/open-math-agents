import Mathlib

namespace OMA.S_mo_504391

/-- The quadratic Dirichlet character χ₋₄ modulo 4. -/
def chi4 (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0
  else if n % 4 = 1 then 1
  else -1

/-- The n-th Fourier coefficient of the weight-2 CM newform of level 32 with trivial nebentypus
    associated with the elliptic curve y² = x³ - x (CM by ℤ[i]):
    a_n = ∑_{a² + b² = n, a odd, b even, a + b ≡ 1 (mod 4)} a. -/
def cmNewform32Coeff (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (2 * n + 1),
    ∑ j ∈ Finset.range (2 * n + 1),
      let a : ℤ := (i : ℤ) - (n : ℤ)
      let b : ℤ := (j : ℤ) - (n : ℤ)
      if a ^ 2 + b ^ 2 = (n : ℤ) ∧ a % 2 ≠ 0 ∧ b % 2 = 0 ∧ (a + b) % 4 = 1 then a else 0

/-- There exists a normalized (a₁ = 1) weight-2 CM newform with trivial nebentypus (level 32,
    associated to y² = x³ - x) whose Fourier coefficients are invariant under twisting by the
    non-trivial quadratic character χ₋₄: for all odd n, χ₋₄(n) * a_n = a_n, and in particular
    a_n = 0 for all n ≡ 3 (mod 4), while a₁ = 1 and a₅ = -2. -/
theorem main :
    cmNewform32Coeff 1 = 1 ∧
    cmNewform32Coeff 5 = -2 ∧
    (∀ n : ℕ, n % 2 = 1 → chi4 n * cmNewform32Coeff n = cmNewform32Coeff n) ∧
    (∀ p : ℕ, p % 4 = 3 → cmNewform32Coeff p = 0) := by
  sorry

end OMA.S_mo_504391
