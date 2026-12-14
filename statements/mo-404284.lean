import Mathlib

/-!
# Barr's element for `n = 3`: eigenvalues `0, 2, 6`, all simple roots

Source: https://mathoverflow.net/questions/404284 (Barr's element and the type-A
Iwahori–Hecke algebra), the question body: Barr's element
`𝒮(n) = ∑_{i=1}^{n-1} ∑_{ω ∈ 𝔖ₙ, des(ω) ⊆ {i}} ω` of the group algebra `ℝ[𝔖ₙ]`, with
`des(ω) = {i : ωᵢ > ωᵢ₊₁}` in one-line notation, is stated to act semisimply on `ℝ[𝔖ₙ]` with
eigenvalues `σₖ = 2^(k+1) - 2`, `0 ≤ k ≤ n - 1` (the idempotents `𝔢ₖ` of the question are built
from exactly this).

This file states it for `n = 3`, in the integral group ring (the coefficients of
`𝒮(n)` are integers, and the claims below are the same over `ℝ`): the product
`∏ₖ (𝒮(n) - σₖ)` is zero, and for every `k` the product with the factor `k` left out is not
zero. So the minimal polynomial of (left multiplication by) `𝒮(n)` is `∏ₖ (x - σₖ)`: it acts
semisimply, and its eigenvalues are exactly the `σₖ`.

Conventions: an element of `ℤ[𝔖ₙ]` is a function `Equiv.Perm (Fin n) → ℤ` (its coefficients),
the product is the convolution `(f * g)(x) = ∑_y f(y) g(y⁻¹ x)` (`conv`), and the scalar `c` is
`c` times the identity (`delta c`). Positions are `0, …, n-1` and `ωᵢ` is `ω (i-1)`; the
coefficient of `ω` in `𝒮(n)` is the number of `i ∈ [1, n-1]` with `des(ω) ⊆ {i}` (`barr`).
Since the group ring is associative, the bracketing of the products does not matter.

Credit: @yhay81

Not stated: `n ≥ 4` and general `n`, the idempotents `𝔢ₖ` and the Eulerian representations, and the
question's Iwahori–Hecke analogue.
-/

namespace OMA.S_mo_404284

/-- Coefficient of `ω` in Barr's element `𝒮(n)`: the number of `i ∈ [1, n-1]` such that every
descent of `ω` (a position `p + 1` with `ω (p + 1) < ω p`, 1-indexed) equals `i`. -/
def barr (n : ℕ) (w : Equiv.Perm (Fin n)) : ℤ :=
  ((Finset.Icc 1 (n - 1)).filter (fun i => ∀ p q : Fin n, q.val = p.val + 1 → w q < w p →
    p.val + 1 = i)).card

/-- The product of the group ring `ℤ[𝔖ₙ]`. -/
def conv {n : ℕ} (f g : Equiv.Perm (Fin n) → ℤ) (x : Equiv.Perm (Fin n)) : ℤ :=
  ∑ y, f y * g (y⁻¹ * x)

/-- The scalar `c`, i.e. `c` times the identity permutation. -/
def delta {n : ℕ} (c : ℤ) (x : Equiv.Perm (Fin n)) : ℤ := if x = 1 then c else 0

theorem main :
    -- n = 3: σ = 0, 2, 6
    conv (barr 3) (conv (barr 3 - delta 2) (barr 3 - delta 6)) = 0 ∧
    conv (barr 3 - delta 2) (barr 3 - delta 6) ≠ 0 ∧
    conv (barr 3) (barr 3 - delta 6) ≠ 0 ∧
    conv (barr 3) (barr 3 - delta 2) ≠ 0 := by
  sorry

end OMA.S_mo_404284
