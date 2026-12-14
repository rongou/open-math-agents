import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Analysis.Complex.Circle

/-!
# Contravariant Pontryagin dual action and preservation of conjugacy for automorphisms

Source: https://mathoverflow.net/questions/64615 (question body).
In passing from Bhattacharya's theorem on conjugacy of continuous group automorphisms of a
compact abelian group `K` to the Pontryagin dual, the question uses the functoriality of
Pontryagin duality on continuous group automorphisms. We formalize this step for any
topological abelian group `K`: every continuous group automorphism `α : K ≃* K` (with
`Continuous α` and `Continuous α.symm`) induces a group automorphism
`α* : MulAut (ContinuousMonoidHom K Circle)` given by `(α* χ) k = χ (α k)`, and if two
continuous automorphisms `α, β` are conjugated by a continuous automorphism `F`
(`∀ k, α k = F (β (F.symm k))`), then their dual automorphisms are conjugated by `F*`
(`∀ χ, α* χ = F*.symm (β* (F* χ))`).
Credit: @yhay81

Not stated here: Bhattacharya's theorem equating topological and algebraic conjugacy, and
the open non-abelian generalization to reduced `C*`-algebras of discrete torsion-free groups.
-/

namespace OMA.S_mo_64615

theorem main :
    ∀ (K : Type) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
      (α β F : K ≃* K),
      Continuous α → Continuous α.symm →
      Continuous β → Continuous β.symm →
      Continuous F → Continuous F.symm →
      ∃ (αd βd Fd : MulAut (ContinuousMonoidHom K Circle)),
        (∀ (χ : ContinuousMonoidHom K Circle) (k : K), αd χ k = χ (α k)) ∧
        (∀ (χ : ContinuousMonoidHom K Circle) (k : K), βd χ k = χ (β k)) ∧
        (∀ (χ : ContinuousMonoidHom K Circle) (k : K), Fd χ k = χ (F k)) ∧
        ((∀ k : K, α k = F (β (F.symm k))) →
          ∀ χ : ContinuousMonoidHom K Circle, αd χ = Fd.symm (βd (Fd χ))) := by
  sorry

end OMA.S_mo_64615
