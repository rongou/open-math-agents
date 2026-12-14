import Mathlib.Data.ZMod.Defs

/-!
# Every finite abelian group is isomorphic to a finite product of finite cyclic groups

Source: https://mathoverflow.net/questions/456677 (comment on the question).
Credit: @yhay81

The comment on the question observes that any finite abelian group is a finite direct sum of
cyclic groups (used to reduce motivic cohomology with coefficients in a finite quotient ring
`ℤ[x]/(m, I)` to cyclic coefficients `ℤ/d`).

We formalize this for any finite additive abelian group `G` (`AddCommGroup G`, `Finite G`):
there exist `n : ℕ` and positive integers `d : Fin n → ℕ` (`∀ i, 0 < d i`) such that `G` is
additively isomorphic (`≃+`) to `∀ i : Fin n, ZMod (d i)`.

Not stated here: the Beilinson–Lichtenbaum conjecture or étale interpretations of motivic
cohomology with finite ring coefficients.
-/

namespace OMA.S_mo_456677

/-- Every finite additive abelian group `G` is isomorphic to a finite product of finite
cyclic groups `∀ i : Fin n, ZMod (d i)` with `0 < d i` for all `i`. -/
theorem main :
    ∀ (G : Type) [AddCommGroup G] [Finite G],
      ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, 0 < d i) ∧ Nonempty (G ≃+ ∀ i : Fin n, ZMod (d i)) := by
  sorry

end OMA.S_mo_456677
