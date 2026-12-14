import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Finite.Defs

/-!
# Families of subgroups closed under subgroups and conjugation

Source: https://mathoverflow.net/questions/349659 (question body).

In formulating the Eilenberg–Ganea conjecture for families of subgroups, the question recalls
that a family of subgroups of a group `G` is a nonempty collection `ℱ` of subgroups closed
under taking subgroups and conjugation, and highlights the trivial family `{⊥}` and the family
`FIN` of finite subgroups as primary examples. We formalize `IsSubgroupFamily`, prove that the
trivial family `{⊥}` and the family `{H : Subgroup G | Finite H}` of finite subgroups are
subgroup families, and prove that the intersection of any collection of subgroup families is
again a subgroup family.

Credit: @yhay81

Not stated: positive instances of the Eilenberg–Ganea conjecture (`cd_ℱ(G) = 2 → gd_ℱ(G) = 2`)
for families of subgroups.
-/

namespace OMA.S_mo_349659

/-- Inner automorphism `x ↦ g * x * g⁻¹` of a group `G`. -/
def conjHom {G : Type} [Group G] (g : G) : G →* G where
  toFun x := g * x * g⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]

/-- A family of subgroups of `G` is a nonempty set of subgroups closed under taking subgroups
and under conjugation by elements of `G`. -/
def IsSubgroupFamily {G : Type} [Group G] (ℱ : Set (Subgroup G)) : Prop :=
  ℱ.Nonempty ∧
  (∀ H K : Subgroup G, K ≤ H → H ∈ ℱ → K ∈ ℱ) ∧
  (∀ (g : G) (H : Subgroup G), H ∈ ℱ → H.map (conjHom g) ∈ ℱ)

/-- The trivial family `{⊥}` and the family of finite subgroups are subgroup families, and
any intersection of subgroup families is a subgroup family. -/
theorem main :
    ∀ (G : Type) [Group G],
      IsSubgroupFamily ({⊥} : Set (Subgroup G)) ∧
      IsSubgroupFamily ({H : Subgroup G | Finite H}) ∧
      (∀ (𝒞 : Set (Set (Subgroup G))),
        (∀ ℱ ∈ 𝒞, IsSubgroupFamily ℱ) → IsSubgroupFamily (⋂₀ 𝒞)) := by
  sorry

end OMA.S_mo_349659
