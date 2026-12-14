import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Conjugation action of G on Hom(π, G) and its stabilizer

Source: https://mathoverflow.net/questions/488278 (question body and comment).

The question considers the space `Hom(π, G) / G` of `G`-conjugacy classes of group homomorphisms
`π →* G` (appearing as the naive moduli space of flat principal `G`-bundles). Here we formalize
the algebraic properties of the conjugation action `(g · ρ)(x) = g * ρ(x) * g⁻¹` of an arbitrary
group `G` on `π →* G`:
1. `conjAct g ρ` is a group homomorphism `π →* G`, satisfying the left group action laws
   `conjAct 1 ρ = ρ` and `conjAct (g₁ * g₂) ρ = conjAct g₁ (conjAct g₂ ρ)`.
2. For any `ρ : π →* G`, an element `g : G` stabilizes `ρ` (`conjAct g ρ = ρ`) if and only if
   `g ∈ Subgroup.centralizer (ρ.range : Set G)`.
3. Every central element `z ∈ Subgroup.center G` acts trivially (`conjAct z ρ = ρ`), and
   conjugate homomorphisms have the same kernel (`(conjAct g ρ).ker = ρ.ker`).

Credit: @yhay81

Not stated here: Lie group / surface fundamental group structure, flat principal `G`-bundles,
gauge group quotients, and ergodic theory on character varieties.
-/

namespace OMA.S_mo_488278

/-- Conjugation of a group homomorphism `ρ : π →* G` by `g : G`: `(conjAct g ρ) x = g * ρ x * g⁻¹`. -/
def conjAct {π G : Type*} [Group π] [Group G] (g : G) (ρ : π →* G) : π →* G where
  toFun x := g * ρ x * g⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]

/-- The conjugation action of `G` on `π →* G` satisfies the group action laws, has stabilizer
`Subgroup.centralizer (ρ.range : Set G)`, fixes every homomorphism under `Subgroup.center G`, and
preserves kernels. -/
theorem main :
    ∀ {π G : Type*} [Group π] [Group G] (g g₁ g₂ : G) (ρ : π →* G),
      conjAct 1 ρ = ρ ∧
      conjAct (g₁ * g₂) ρ = conjAct g₁ (conjAct g₂ ρ) ∧
      (conjAct g ρ = ρ ↔ g ∈ Subgroup.centralizer (ρ.range : Set G)) ∧
      (g ∈ Subgroup.center G → conjAct g ρ = ρ) ∧
      (conjAct g ρ).ker = ρ.ker := by
  sorry

end OMA.S_mo_488278
