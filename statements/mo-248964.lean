import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The finite residual of a group is characteristic and its quotient is residually finite

Source: https://mathoverflow.net/questions/248964, first comment on the question ("when
the finite residual has order 2").

For any group `G`, its finite residual is the intersection of all normal subgroups of finite
index: `finiteResidual G := ⨅ (N : Subgroup G) (_ : N.Normal) (_ : Finite (G ⧸ N)), N`.
We formalize that:
1. `finiteResidual G` is invariant under every automorphism `φ : MulAut G` (characteristic)
   and in particular normal (`(finiteResidual G).Normal`), and
2. the quotient `G ⧸ finiteResidual G` is residually finite: every non-identity element
   avoids some normal subgroup of finite index.

Credit: @yhay81

Not stated here: candidates for non-sofic groups (Higman, Thompson, Burger–Mozes groups,
or non-residually finite lattices with finite residual of order 2).
-/

namespace OMA.S_mo_248964

def finiteResidual (G : Type) [Group G] : Subgroup G :=
  ⨅ (N : Subgroup G) (_ : N.Normal) (_ : Finite (G ⧸ N)), N

theorem main :
    ∀ (G : Type) [Group G],
      (∀ φ : MulAut G, (finiteResidual G).comap φ.toMonoidHom = finiteResidual G) ∧
      ∃ hN : (finiteResidual G).Normal,
        letI := hN
        ∀ x : G ⧸ finiteResidual G, x ≠ 1 →
          ∃ K : Subgroup (G ⧸ finiteResidual G),
            K.Normal ∧ Finite ((G ⧸ finiteResidual G) ⧸ K) ∧ x ∉ K := by
  sorry

end OMA.S_mo_248964
