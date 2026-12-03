import Mathlib

/-! Source: https://mathoverflow.net/questions/351377 -/

namespace OMA.S_mo_351377

/-- A crossed homomorphism for the action induced by a quotient homomorphism. -/
def IsCocycle {G H M : Type*} [Group G] [Group H] [AddCommGroup M]
    [DistribMulAction H M] (π : G →* H) (z : G → M) : Prop :=
  ∀ g h, z (g * h) = z g + π g • z h

/-- Inflation on first cohomology is surjective precisely when each
one-cocycle vanishes on the kernel of the action quotient. The existential
over the coefficient element expresses equality modulo coboundaries.
This applies in particular to the quotient onto the image in Aut(M). -/
theorem main : ∀ {G H M : Type*} [Group G] [Group H] [AddCommGroup M]
    [DistribMulAction H M] (π : G →* H) (hπ : Function.Surjective π),
    (∀ z : G → M, IsCocycle π z →
      ∃ w : H → M, IsCocycle (MonoidHom.id H) w ∧
        ∃ a : M, ∀ g, z g = w (π g) + (π g • a - a)) ↔
    (∀ z : G → M, IsCocycle π z → ∀ k, π k = 1 → z k = 0) := by sorry

end OMA.S_mo_351377
