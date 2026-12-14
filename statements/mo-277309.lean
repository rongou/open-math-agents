import Mathlib

namespace OMA.S_mo_277309

/-- A small groupoid over a base space `M`. -/
structure SmallGroupoid (M : Type) where
  Mor : Type
  src : Mor → M
  tgt : Mor → M
  id : M → Mor
  comp : ∀ g h : Mor, tgt g = src h → Mor
  inv : Mor → Mor
  src_id : ∀ x, src (id x) = x
  tgt_id : ∀ x, tgt (id x) = x
  src_comp : ∀ g h (e : tgt g = src h), src (comp g h e) = src g
  tgt_comp : ∀ g h (e : tgt g = src h), tgt (comp g h e) = tgt h
  comp_id_left : ∀ g, comp (id (src g)) g (tgt_id (src g)) = g
  comp_id_right : ∀ g, comp g (id (tgt g)) (src_id (tgt g)).symm = g
  src_inv : ∀ g, src (inv g) = tgt g
  tgt_inv : ∀ g, tgt (inv g) = src g
  comp_inv_left : ∀ g, comp (inv g) g (tgt_inv g) = id (tgt g)
  comp_inv_right : ∀ g, comp g (inv g) (src_inv g).symm = id (src g)

/-- A groupoid is transitive if every pair of base points is connected by a morphism. -/
def IsTransitiveGroupoid {M : Type} (G : SmallGroupoid M) : Prop :=
  ∀ x y : M, ∃ g : G.Mor, G.src g = x ∧ G.tgt g = y

/-- An anchored bundle over `M`, modeling the anchor map `A → TM` of a Lie algebroid. -/
structure AnchoredBundle (M : Type) where
  Fiber : M → Type
  Tangent : M → Type
  anchor : ∀ x : M, Fiber x → Tangent x

/-- A Lie algebroid is transitive if its anchor map is surjective at every point. -/
def IsTransitiveAlgebroid {M : Type} (A : AnchoredBundle M) : Prop :=
  ∀ x : M, Function.Surjective (A.anchor x)

/-- Integration condition for a 0-dimensional (discrete) manifold: tangent spaces,
    algebroid fibers, and source fibers of the integrating groupoid are 0-dimensional. -/
def IntegratesZeroDim {M : Type} (G : SmallGroupoid M) (A : AnchoredBundle M) : Prop :=
  (∀ x : M, Subsingleton (A.Tangent x)) ∧
  (∀ x : M, Subsingleton {g : G.Mor // G.src g = x}) ∧
  (∀ x : M, Subsingleton (A.Fiber x))

/-- An integrable and transitive Lie algebroid does not necessarily have a transitive
    integrating Lie groupoid (counterexample: the unit groupoid over a disconnected
    0-dimensional manifold). -/
theorem main :
    ∃ (M : Type) (G : SmallGroupoid M) (A : AnchoredBundle M),
      IsTransitiveAlgebroid A ∧ IntegratesZeroDim G A ∧ ¬ IsTransitiveGroupoid G := by
  sorry

end OMA.S_mo_277309
