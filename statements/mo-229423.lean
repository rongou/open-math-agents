import Mathlib.Topology.Algebra.Group.Basic

/-!
# Factorization of the commutator map of a topological group through the smash product

Source: https://mathoverflow.net/questions/229423 (question body, opening paragraph).
Credit: @yhay81

The question begins by recalling that for any topological group `G`, the commutator map
`c : G × G → G`, `(x, y) ↦ x * y * x⁻¹ * y⁻¹`, is continuous and factors through the
smash product `G ∧ G = (G × G) / (G ∨ G)`.

Here we define the smash quotient `Smash G` of `G × G` collapsing the wedge
`{(x, y) | x = 1 ∨ y = 1}` to a single basepoint, equipped with the quotient topology,
and state that for every topological group `G`:
1. The commutator map `commutator G : G × G → G` is continuous, satisfies
   `(commutator G (x, y))⁻¹ = commutator G (y, x)`, and satisfies
   `commutator G (x, y) = 1 ↔ Commute x y`.
2. There exists a unique continuous map `c̄ : Smash G → G` such that
   `c̄ (Quotient.mk (wedgeSetoid G) p) = commutator G p` for all `p : G × G`.

Not stated here: the main question's inquiry about Samelson products in the special
orthogonal groups `SO(n)`.
-/

namespace OMA.S_mo_229423

/-- The commutator map `(x, y) ↦ x * y * x⁻¹ * y⁻¹` on `G × G`. -/
def commutator (G : Type) [Group G] (p : G × G) : G :=
  p.1 * p.2 * p.1⁻¹ * p.2⁻¹

/-- Equivalence relation on `G × G` collapsing the wedge `({1} × G) ∪ (G × {1})` to a point. -/
def wedgeSetoid (G : Type) [Group G] : Setoid (G × G) where
  r p q := p = q ∨ ((p.1 = 1 ∨ p.2 = 1) ∧ (q.1 = 1 ∨ q.2 = 1))
  iseqv :=
    ⟨fun _ => Or.inl rfl,
     fun h => h.elim (fun heq => Or.inl heq.symm) (fun ⟨hp, hq⟩ => Or.inr ⟨hq, hp⟩),
     fun h1 h2 => by
       rcases h1 with rfl | ⟨hp, hq⟩
       · exact h2
       · rcases h2 with rfl | ⟨_, hr⟩
         · exact Or.inr ⟨hp, hq⟩
         · exact Or.inr ⟨hp, hr⟩⟩

/-- The smash product `G ∧ G = (G × G) / (G ∨ G)` with the quotient topology. -/
abbrev Smash (G : Type) [Group G] : Type :=
  Quotient (wedgeSetoid G)

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    Continuous (commutator G) ∧
    (∀ x y : G, (commutator G (x, y))⁻¹ = commutator G (y, x)) ∧
    (∀ x y : G, commutator G (x, y) = 1 ↔ Commute x y) ∧
    (∃! f : Smash G → G, Continuous f ∧
      ∀ p : G × G, f (Quotient.mk (wedgeSetoid G) p) = commutator G p) := by
  sorry

end OMA.S_mo_229423
