import Mathlib

/-!
# The Bernoulli number B₂ and the numerator test in Herbrand's theorem

The question looks for a direct proof that the `V_{p-2}` part of the class group of `ℚ(ζ_p)` vanishes,
using Herbrand's theorem, which says `V_r ≠ 0` forces `p` to divide the numerator of the Bernoulli
number `B_{p-r}`, together with `B₂ = 1/6`. Formalized here: the arithmetic of that example: `B₂ = 1/6`,
so no odd prime `p` divides the numerator of `B₂`, and `B_k = 0` for odd `k > 1`.

Source: https://mathoverflow.net/questions/315393
-/

namespace OMA.S_mo_315393

theorem main : bernoulli 2 = 1 / 6 ∧ (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (bernoulli 2).num) ∧
    ∀ k : ℕ, Odd k → 1 < k → bernoulli k = 0 := by
  sorry

end OMA.S_mo_315393
