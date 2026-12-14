import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index

/-!
# Independence and order-two property of the lien of an index-2 group extension

Source: https://mathoverflow.net/questions/404215 (comments on the question by
Mikhail Borovoi)

In the comments on the question, Mikhail Borovoi describes the nonabelian 2-cocycle
`(a, f)` of a short exact sequence `1 → N → G → {±1} → 1` (with `N` normal of index 2 in
`G`): for any `g ∈ G \ N`, `a = g² ∈ N` and `f = inn(g)|_N ∈ Aut(N)`, and its image
`lien(G) ∈ Out(N) = Aut(N) / Inn(N)` is independent of the choice of `g ∈ G \ N` (and
satisfies `lien(G)² = 1`).

We formalize this for any group `G` and normal subgroup `N : Subgroup G` with `N.index = 2`:
1. The subgroup `innSubgroup N` of inner automorphisms is normal in `MulAut N`.
2. For all `g₁, g₂ ∉ N`, `g₁² ∈ N`, `g₁⁻¹ * g₂ ∈ N`, the images of `conjOn N g₁` and
   `conjOn N g₂` in `MulAut N ⧸ innSubgroup N` are equal, and the square of that image
   is `1`.

Conventions: `Subgroup.index`, `MulAut`, `MulAut.conj`, and `QuotientGroup` from Mathlib.

Credit: @yhay81

Not stated: `Spin(n)` and `Pin^±(n)` Lie groups, based root data, Dynkin diagram
automorphisms, and computation of `Aut(Pin^±(n))` and `Out(Pin^±(n))`.
-/

namespace OMA.S_mo_404215

/-- The subgroup of inner automorphisms `Inn(N) ≤ Aut(N)`. -/
def innSubgroup (N : Type) [Group N] : Subgroup (MulAut N) :=
  (MulAut.conj : N →* MulAut N).range

/-- Conjugation by `g : G` restricted to a normal subgroup `N`. -/
def conjOn {G : Type} [Group G] (N : Subgroup G) [hN : N.Normal] (g : G) : MulAut N where
  toFun n := ⟨g * n.1 * g⁻¹, hN.conj_mem n.1 n.2 g⟩
  invFun n := ⟨g⁻¹ * n.1 * g, by simpa using hN.conj_mem n.1 n.2 g⁻¹⟩
  left_inv n := by ext; simp [mul_assoc]
  right_inv n := by ext; simp [mul_assoc]
  map_mul' a b := by ext; simp [mul_assoc]

theorem main :
    ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal],
      N.index = 2 →
      ∃ (_ : (innSubgroup N).Normal),
        ∀ g₁ g₂ : G, g₁ ∉ N → g₂ ∉ N →
          g₁ ^ 2 ∈ N ∧
          g₁⁻¹ * g₂ ∈ N ∧
          (QuotientGroup.mk (conjOn N g₁) : MulAut N ⧸ innSubgroup N) =
            QuotientGroup.mk (conjOn N g₂) ∧
          (QuotientGroup.mk (conjOn N g₁) : MulAut N ⧸ innSubgroup N) ^ 2 = 1 := by
  sorry

end OMA.S_mo_404215
