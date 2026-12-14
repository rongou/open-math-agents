import Mathlib

/-!
# Characterizing polynomials which behave like a logarithm modulo $1$

Source: https://mathoverflow.net/questions/408153
Credit: @bry789123-star

For a prime `p` the post puts `Δ_N = gcd_{a ∈ ℤ \ pℤ} (a^N - 1)` and states the explicit value
`Δ_{(p-1)p^r} = p^{r+1}` unless `p = 2` and `r > 0`, in which case it equals `p^{r+2}`.
This is stated here for all primes `p` and all `r ≥ 0`: with `e` the exponent given by the post,
`p^e` divides `a^((p-1)p^r) - 1` for every integer `a` not divisible by `p`, and every common
divisor of all these numbers divides `p^e` (so `p^e` is their greatest common divisor).
The post's wider question (whether `Ψ = Ψ_0`) is not what is stated.
-/

namespace OMA.S_mo_408153

theorem main : ∀ p r : ℕ, p.Prime → ∀ e : ℕ, e = (if p = 2 ∧ 0 < r then r + 2 else r + 1) →
    (∀ a : ℤ, ¬ (p : ℤ) ∣ a → (p : ℤ) ^ e ∣ a ^ ((p - 1) * p ^ r) - 1) ∧
    (∀ d : ℤ, (∀ a : ℤ, ¬ (p : ℤ) ∣ a → d ∣ a ^ ((p - 1) * p ^ r) - 1) → d ∣ (p : ℤ) ^ e) := by
  sorry

end OMA.S_mo_408153
