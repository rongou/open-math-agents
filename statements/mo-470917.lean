import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.GroupTheory.GroupAction.Defs

namespace OMA.S_mo_470917

/--
MathOverflow 470917: Holomorphic fibre bundles over noncompact Riemann surfaces
(topological triviality of principal and associated `G`-bundles over graphs when
`G` is path-connected).

Formalizes the three topological steps explained in the comments:
1. (`H¹(T, G) = 1` on any tree `T`, finite or infinite) For any tree
   `T : SimpleGraph V` (`T.IsTree`) and any group `G`, every edge 1-cocycle
   `g : V → V → G` satisfying `T.Adj u v → g v u = (g u v)⁻¹` is a coboundary:
   there exists a vertex gauge `h : V → G` with `g u v = h u * (h v)⁻¹` for all
   adjacent `u, v`.
2. (Triviality over a wedge of circles when `G` is path-connected) For any
   path-connected topological group `G` and any family of loop clutching maps
   `g : I → G`, there exists a simultaneous continuous gauge `γ : ∀ i, Path (1 : G) (g i)`
   trivializing every circle transition.
3. (Functoriality of associated fiber bundles) For any base `B`, group `G` acting
   on a fiber `F`, and principal `G`-bundle `P` over `B` admitting a `G`-equivariant
   fiber-preserving trivialization `φ : P ≃ B × G`, the associated fiber bundle
   `(P × F) / ~` (identifying `(g • p, g • f) ~ (p, f)`) admits a fiber-preserving
   bijection to the trivial fiber bundle `B × F`.

Credit: @yhay81
-/
theorem main :
    (∀ (V : Type*) (T : SimpleGraph V), T.IsTree →
      ∀ (G : Type*) [Group G] (g : V → V → G),
        (∀ u v, T.Adj u v → g v u = (g u v)⁻¹) →
        ∃ h : V → G, ∀ u v, T.Adj u v → g u v = h u * (h v)⁻¹) ∧
    (∀ (G : Type*) [Group G] [TopologicalSpace G] [PathConnectedSpace G]
      (I : Type*) (g : I → G),
      Nonempty (∀ i : I, Path (1 : G) (g i))) ∧
    (∀ (B G P F : Type*) [Group G] [MulAction G P] [MulAction G F]
      (π : P → B) (_hπ_inv : ∀ (g : G) (p : P), π (g • p) = π p)
      (φ : P ≃ B × G)
      (_hφ_base : ∀ p : P, (φ p).1 = π p)
      (_hφ_equiv : ∀ (g : G) (p : P), φ (g • p) = ((φ p).1, g * (φ p).2)),
      let s : Setoid (P × F) :=
        { r := fun a b => ∃ g : G, g • a.1 = b.1 ∧ g • a.2 = b.2
          iseqv :=
            { refl := fun a => ⟨1, one_smul G a.1, one_smul G a.2⟩
              symm := fun ⟨g, h1, h2⟩ => ⟨g⁻¹, by rw [← h1, inv_smul_smul], by rw [← h2, inv_smul_smul]⟩
              trans := fun ⟨g₁, h1, h2⟩ ⟨g₂, k1, k2⟩ =>
                ⟨g₂ * g₁, by rw [mul_smul, h1, k1], by rw [mul_smul, h2, k2]⟩ } }
      ∃ ψ : Quotient s ≃ B × F,
        ∀ p : P, ∀ f : F, (ψ (Quotient.mk s (p, f))).1 = π p) := by
  sorry

end OMA.S_mo_470917
