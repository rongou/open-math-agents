import Mathlib
/-! # Has the Roelcke completion of a topological group any reasonable algebraic structure?
https://mathoverflow.net/questions/269442

Unconditionally the Roelcke completion is an involutive G-biset: both group actions
extend by homeomorphisms, commute, and are interchanged by inversion. This gives mixed
products (one factor in the group) satisfying all their associativity identities.
-/
namespace OMA.S_mo_269442
open Set Filter Topology UniformSpace
variable {G : Type*} [Group G] [UniformSpace G]
def ent (V : Set G) : Set (G × G) := {z | ∃ u ∈ V, ∃ v ∈ V, z.2 = u * z.1 * v}
theorem main : ∀ (G : Type*) [Group G] [UniformSpace G] [T2Space G] [IsTopologicalGroup G],
    (uniformity G).HasBasis (fun V : Set G => V ∈ 𝓝 (1 : G)) ent →
    ∃ (l r : G → Completion G ≃ₜ Completion G) (i : Completion G ≃ₜ Completion G),
      (∀ g h : G, l g h = (↑(g*h) : Completion G) ∧ r h g = (↑(g*h) : Completion G)) ∧
      (∀ g : G, i g = (↑g⁻¹ : Completion G)) ∧ (∀ x, i (i x) = x) ∧
      (∀ x, l 1 x = x ∧ r 1 x = x) ∧
      (∀ g h x, l (g*h) x = l g (l h x) ∧ r (g*h) x = r h (r g x) ∧ l g (r h x) = r h (l g x)) ∧
      ∀ g x, i (l g x) = r g⁻¹ (i x) := by sorry
end OMA.S_mo_269442
