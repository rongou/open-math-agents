import Mathlib

/-! # Holonomy determines a principal bundle with connection (parallel transport formulation)
Source: https://mathoverflow.net/questions/338595

Use the groupoid of paths modulo thin homotopy (not ordinary homotopy) for a manifold.
The argument applies to any connected path groupoid. A connection is described by its
parallel transport between the principal homogeneous fibers. Isomorphisms in this
description are equivariant fiber isomorphisms intertwining all transports.
-/
namespace OMA.S_mo_338595
open CategoryTheory
universe u v w t
structure Transport (X : Type u) [Groupoid.{v} X] (G : Type w) [Group G] where
  F : X → Type t
  act : {x : X} → F x → G → F x
  unit : ∀ {x} (p : F x), act p 1 = p
  assoc : ∀ {x} (p : F x) g h, act (act p g) h = act p (g*h)
  principal : ∀ {x} (p : F x), Function.Bijective (act p)
  move : ∀ {x y}, (x ⟶ y) → F x ≃ F y
  ident : ∀ {x} (p : F x), move (𝟙 x) p = p
  comp : ∀ {x y z} (a : x ⟶ y) (b : y ⟶ z) p, move (a ≫ b) p = move b (move a p)
  equivariant : ∀ {x y} (a : x ⟶ y) p g, move a (act p g) = act (move a p) g

/-- Equality of the based group-valued holonomies gives a unique framed
isomorphism of principal fibers carrying one parallel transport to the other. -/
theorem main : ∀ {X : Type u} [Groupoid.{v} X] {G : Type w} [Group G]
    (P Q : Transport.{u,v,w,t} X G) (o : X) (connected : ∀ y, Nonempty (o ⟶ y))
    (p : P.F o) (q : Q.F o),
    (∀ (l : o ⟶ o) g, P.move l p = P.act p g ↔ Q.move l q = Q.act q g) →
    ∃! e : ∀ y, P.F y ≃ Q.F y, e o p = q ∧
      (∀ y (a : P.F y) g, e y (P.act a g) = Q.act (e y a) g) ∧
      (∀ x y (a : x ⟶ y) b, e y (P.move a b) = Q.move a (e x b)) := by sorry
end OMA.S_mo_338595
