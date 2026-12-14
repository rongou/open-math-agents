import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Data.ZMod.Defs

/-!
# Projective reduction of image of power series is algebraic?

Source: https://mathoverflow.net/questions/466018 (question body, opening paragraph: the
archetypal non-archimedean triple `(K, R, k) = (ℚ_p, ℤ_p, 𝔽_p)` where `k = R / m` is the residue
field of `ℤ_p`).
Credit: @yhay81

For any prime `p` (`[Fact p.Prime]`), we state that the residue ring
`ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]` of the `p`-adic integers is isomorphic as a ring to
`ZMod p` (`Nonempty ((ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) ≃+* ZMod p)`), and that the maximal
ideal `IsLocalRing.maximalIdeal ℤ_[p]` equals the principal ideal `Ideal.span {(p : ℤ_[p])}`.

Not stated here: the Tate algebra `O⟨T_1, ..., T_d⟩` and the main question on rigid analytic
images of power series maps `O^d → O^n`.
-/

namespace OMA.S_mo_466018

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      IsLocalRing.maximalIdeal ℤ_[p] = Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p]) ∧
      Nonempty ((ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) ≃+* ZMod p) := by
  sorry

end OMA.S_mo_466018
