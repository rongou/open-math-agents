import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Weyl group action on characters of an abelian normal subgroup

Source: https://mathoverflow.net/questions/424624 (comment on the question).

In describing the action of the Weyl group `W = N_G(T) / T` on characters `ξ` of the torus `T`,
the comment gives the formula `(w · ξ)(t) = ξ(x⁻¹ t x)` where `x` is a representative of `w`
in `N_G(T) / T`. We state the general group-theoretic fact underlying this well-defined action:
for any group `N`, any normal abelian subgroup `T : Subgroup N`, and any commutative group `A`,
there exists a `MulAction (N ⧸ T) (T →* A)` such that for every `x : N`, `ξ : T →* A`, and
`t : T`, `((QuotientGroup.mk x : N ⧸ T) • ξ) t = ξ ⟨x⁻¹ * t.1 * x, ...⟩`.

Credit: @yhay81

Not stated here: unramified principal series representations of reductive algebraic groups over
`ℚ_p` or Casselman's irreducibility criterion for non-regular characters.
-/

namespace OMA.S_mo_424624

theorem main :
    ∀ (N A : Type) [Group N] [CommGroup A] (T : Subgroup N) [hN : T.Normal],
      (∀ a b : T, a * b = b * a) →
      ∃ (_ : MulAction (N ⧸ T) (T →* A)),
        ∀ (x : N) (ξ : T →* A) (t : T),
          ((QuotientGroup.mk x : N ⧸ T) • ξ) t =
            ξ ⟨x⁻¹ * t.1 * x, by simpa only [inv_inv] using hN.conj_mem t.1 t.2 x⁻¹⟩ := by
  sorry

end OMA.S_mo_424624
