import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Weak notions of Kan fibrations

Source: https://mathoverflow.net/questions/149349

A map can have fillers on the original simplices with images simplicially
homotopic to the prescribed simplices relative to the horns, while its
fibre comparison fails to surject on path components. The identity
subdivision is sufficient for the fillers in this example.

The source has two components, each the nerve of the groupoid with exactly
one arrow between each pair of its two objects. The target is one such
nerve. The map sends each source component to a different target vertex.
The graph inclusion into the product with the target is a simplicial
homotopy equivalence. The second projection is a Kan fibration, so its
fibre computes the homotopy fibre of the example map.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet
open scoped SSet.modelCategoryQuillen

namespace OMA.S_mo_149349

/-- The nerve of a disjoint union, indexed by `L`, of groupoids with vertex
set `V` and a unique arrow between each ordered pair of vertices. -/
def tuples (L V : Type) : SSet where
  obj d := L × (Fin (d.unop.len + 1) → V)
  map f := ↾fun x => (x.1, x.2 ∘ f.unop.toOrderHom)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev X := tuples Bool Bool
abbrev Y := tuples Unit Bool

/-- Collapse each component to the corresponding vertex in the target. -/
def f : X ⟶ Y where
  app _ := ↾fun x => ((), fun _ => x.1)
  naturality _ _ _ := rfl

abbrev E : SSet := X ⊗ Y

noncomputable def graph : X ⟶ E := lift (𝟙 X) f
noncomputable def project : E ⟶ Y := snd X Y
noncomputable def retract : E ⟶ X := fst X Y

/-- The target vertex at which the fibres are taken. -/
def base : Y _⦋0⦌ := ((), fun _ => false)

/-- The strict fibre of the example map over the chosen vertex. -/
def strictFiber : X.Subcomplex := (Subcomplex.ofSimplex base).preimage f

/-- The fibre of the Kan fibration replacing the example map. -/
noncomputable def homotopyFiber : E.Subcomplex :=
  (Subcomplex.ofSimplex base).preimage project

/-- A map of strict fibres obtained from the graph inclusion. -/
noncomputable def comparison : (strictFiber : SSet) ⟶ (homotopyFiber : SSet) where
  app d := ↾fun x => ⟨graph.app d x.1, by
    change project.app d (graph.app d x.1) ∈ (Subcomplex.ofSimplex base).obj d
    have h : graph ≫ project = f := by simp [graph, project]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h d) x.1) ▸ x.2⟩
  naturality d e g := by
    apply TypeCat.homEquiv.injective
    funext x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (graph.naturality g) x.1

/-- The projected filler can be joined to the prescribed simplex by an
ordinary simplicial homotopy constant in the interval direction on the horn. -/
def WeakFilling : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)) (u : (Λ[n + 1, i] : SSet) ⟶ X)
    (b : (Δ[n + 1] : SSet) ⟶ Y), u ≫ f = Λ[n + 1, i].ι ≫ b →
    ∃ (a : (Δ[n + 1] : SSet) ⟶ X) (h : (Δ[n + 1] ⊗ Δ[1] : SSet) ⟶ Y),
      Λ[n + 1, i].ι ≫ a = u ∧
      ι₀ ≫ h = a ≫ f ∧ ι₁ ≫ h = b ∧
      (Λ[n + 1, i].ι ▷ Δ[1]) ≫ h = fst (Λ[n + 1, i] : SSet) Δ[1] ≫ u ≫ f

theorem main :
    KanComplex X ∧ KanComplex Y ∧ Fibration project ∧ graph ≫ project = f ∧
    graph ≫ retract = 𝟙 X ∧ Nonempty (Homotopy (retract ≫ graph) (𝟙 E)) ∧
    WeakFilling ∧ ¬ Function.Surjective (mapπ₀ comparison) := by
  sorry

end OMA.S_mo_149349
