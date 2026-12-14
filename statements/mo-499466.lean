import Mathlib

/-!
# Reflexive graphs as presheaves

Source: https://mathoverflow.net/questions/499466
Credit: @marcusbuffett

The indexing category is the opposite of the walking reflexive pair.
In the indexing category the source and target arrows go from vertices
to edges. Following either of them by the reflexion is the identity on
vertices. Presheaves reverse the arrows, so the chosen loop of a vertex
has that vertex as both endpoints.
-/

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.S_mo_499466

universe u

abbrev Shape := WalkingReflexivePairᵒᵖ

open WalkingReflexivePair

abbrev sourceArrow : op zero ⟶ op one := Quiver.Hom.op (Hom.left : one ⟶ zero)
abbrev targetArrow : op zero ⟶ op one := Quiver.Hom.op (Hom.right : one ⟶ zero)
abbrev loopArrow : op one ⟶ op zero := Quiver.Hom.op (Hom.reflexion : zero ⟶ one)

structure GraphData where
  vertices : Type u
  edges : Type u
  source : edges → vertices
  target : edges → vertices
  loop : vertices → edges

def read (F : Shapeᵒᵖ ⥤ Type u) : GraphData.{u} where
  vertices := F.obj (op (op .zero))
  edges := F.obj (op (op .one))
  source := F.map (sourceArrow.op)
  target := F.map (targetArrow.op)
  loop := F.map (loopArrow.op)

theorem main :
    (sourceArrow ≫ loopArrow =
      𝟙 (op WalkingReflexivePair.zero)) ∧
    (targetArrow ≫ loopArrow =
      𝟙 (op WalkingReflexivePair.zero)) ∧
    ∀ G : GraphData.{u},
      (∃ F : Shapeᵒᵖ ⥤ Type u, read F = G) ↔
        ∀ v : G.vertices, G.source (G.loop v) = v ∧ G.target (G.loop v) = v := by
  sorry

end OMA.S_mo_499466
