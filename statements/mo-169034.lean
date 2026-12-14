import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.S_mo_169034

/-- The objects of the site are sets equipped with an equivalence relation. -/
structure EqSpace where
  carrier : Type
  rel : carrier → carrier → Prop
  equiv : Equivalence rel

/-- A map preserving a binary relation. The target relation need not be transitive. -/
structure RelMap {A B : Type} (r : A → A → Prop) (s : B → B → Prop) : Type 1 where
  fn : A → B
  respects : ∀ {x y}, r x y → s (fn x) (fn y)

namespace RelMap

def comp {A B D : Type} {r : A → A → Prop} {s : B → B → Prop} {t : D → D → Prop}
    (f : RelMap r s) (g : RelMap s t) : RelMap r t :=
  ⟨g.fn ∘ f.fn, fun h => g.respects (f.respects h)⟩

end RelMap

instance : Category EqSpace where
  Hom X Y := RelMap X.rel Y.rel
  id _ := ⟨id, fun h => h⟩
  comp := RelMap.comp

abbrev indiscrete (A : Type) : EqSpace :=
  ⟨A, fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩

abbrev point : EqSpace := indiscrete Unit
abbrev probe : EqSpace := indiscrete Bool
abbrev base : EqSpace := indiscrete (Fin 3)
abbrev bitGroup : EqSpace :=
  ⟨ZMod 2, Eq, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩

def atPoint {X : EqSpace} (x : X.carrier) : point ⟶ X :=
  ⟨fun _ => x, fun _ => X.equiv.refl x⟩

def endpoints {A : Type} {r : A → A → Prop} (hr : Equivalence r) (x y : A)
    (h : r x y) : RelMap probe.rel r :=
  ⟨fun b => if b then y else x, by
    intro a b _
    cases a <;> cases b
    · exact hr.refl x
    · exact h
    · exact hr.symm h
    · exact hr.refl y⟩

/-- A sieve covers when it contains every map from the indiscrete two-point space. -/
def topology : GrothendieckTopology EqSpace where
  sieves X := {S | ∀ f : probe ⟶ X, S f}
  top_mem' _ _ := trivial
  pullback_stable' _ _ _ f hf g := hf (g ≫ f)
  transitive' _ _ hS R hR f := by
    have h : R (𝟙 probe ≫ f) := hR (hS f) (𝟙 probe)
    simpa only [Category.id_comp] using h

/-- The equivalence relation on a disjoint union, with no relations across summands. -/
inductive SumRel {I : Type} (A : I → EqSpace) : (Σ i, (A i).carrier) → (Σ i, (A i).carrier) → Prop
  | same {i : I} {x y : (A i).carrier} : (A i).rel x y → SumRel A ⟨i, x⟩ ⟨i, y⟩

abbrev sumSpace {I : Type} (A : I → EqSpace) : EqSpace where
  carrier := Σ i, (A i).carrier
  rel := SumRel A
  equiv :=
    { refl := fun x => .same ((A x.1).equiv.refl x.2)
      symm := by intro _ _ h; cases h with | same h => exact .same ((A _).equiv.symm h)
      trans := by
        intro _ _ _ h k
        cases h
        cases k with | same k => exact .same ((A _).equiv.trans ‹_› k) }

def sumInclusion {I : Type} (A : I → EqSpace) (i : I) : A i ⟶ sumSpace A :=
  ⟨fun x => ⟨i, x⟩, fun h => SumRel.same h⟩

/-- An image has an open cover if, on every probe, it is the union of its liftable subobjects.
Here all morphisms are admissible, so the subobjects supply the admissible monomorphisms. -/
def ImagesCoveredByMonos : Prop :=
  ∀ {X Y : EqSpace} (f : X ⟶ Y) (q : probe ⟶ Y),
    (∃ g : probe ⟶ X, g ≫ f = q) ↔
      ∃ (Z : EqSpace) (m : Z ⟶ Y), Mono m ∧
        (∃ l : Z ⟶ X, l ≫ f = m) ∧ (∃ k : probe ⟶ Z, k ≫ m = q)

/-- The sums in the site and their Yoneda images are coproducts with disjoint injections.
The monos jointly cover since every probe of a sum factors through a summand. -/
def SumsCompatible (hJ : topology.Subcanonical) : Prop :=
  ∀ {I : Type} (A : I → EqSpace),
    Nonempty (IsColimit (Cofan.mk (sumSpace A) (sumInclusion A))) ∧
    Sieve.ofArrows A (sumInclusion A) ∈ topology (sumSpace A) ∧
    (∀ i, Mono (sumInclusion A i)) ∧
    (∀ {i j} (_ : i ≠ j) {Y : EqSpace} (a : Y ⟶ A i) (b : Y ⟶ A j),
      a ≫ sumInclusion A i = b ≫ sumInclusion A j → Nonempty (IsInitial Y)) ∧
    Nonempty (IsColimit (Cofan.mk _ fun i => (@GrothendieckTopology.yoneda _ _ topology hJ).map
      (sumInclusion A i)))

/-- The complementary summand of a representable sheaf is representable. -/
def SummandsRepresented (hJ : topology.Subcanonical) : Prop :=
  let Y := @GrothendieckTopology.yoneda _ _ topology hJ
  ∀ {F G : Sheaf topology (Type 1)} {X : EqSpace}
    (f : F ⟶ Y.obj X) (g : G ⟶ Y.obj X),
    Nonempty (IsColimit (BinaryCofan.mk f g)) → ∃ W : EqSpace, Nonempty (F ≅ Y.obj W)

/-- Maps to a fixed set with a binary relation form a presheaf on the site. -/
abbrev sections {A : Type} (r : A → A → Prop) : EqSpaceᵒᵖ ⥤ Type 1 where
  obj X := RelMap X.unop.rel r
  map f := TypeCat.ofHom (RelMap.comp f.unop)

def twist (i j : Fin 3) : ZMod 2 :=
  if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0

abbrev Vertex := Fin 3 × ZMod 2

/-- The reflexive six-cycle that projects onto the three-point indiscrete space. -/
def edge (p q : Vertex) : Prop :=
  q.2 = p.2 + twist p.1 q.1

abbrev total : EqSpaceᵒᵖ ⥤ Type 1 := sections edge

def projection : total ⟶ yoneda.obj base where
  app _ := TypeCat.ofHom fun p => ⟨fun x => (p.fn x).1, fun _ => trivial⟩
  naturality _ _ _ := by rfl

/-- Translation by a section of the representable group with discrete relation. -/
def translate {X : EqSpace} (p : total.obj (op X)) (g : X ⟶ bitGroup) :
    total.obj (op X) :=
  ⟨fun x => ((p.fn x).1, (p.fn x).2 + g.fn x), by
    intro x y h
    change (p.fn y).2 + g.fn y = ((p.fn x).2 + g.fn x) + twist (p.fn x).1 (p.fn y).1
    rw [p.respects h, g.respects h]
    abel⟩

def groupZero (X : EqSpace) : X ⟶ bitGroup :=
  ⟨fun _ => 0, fun _ => rfl⟩

def groupAdd {X : EqSpace} (g h : X ⟶ bitGroup) : X ⟶ bitGroup :=
  ⟨fun x => g.fn x + h.fn x, fun e => congrArg₂ (· + ·) (g.respects e) (h.respects e)⟩

def groupNeg {X : EqSpace} (g : X ⟶ bitGroup) : X ⟶ bitGroup :=
  ⟨fun x => -g.fn x, fun e => congrArg Neg.neg (g.respects e)⟩

/-- The Yoneda form of an internal group: group laws on each set of sections and
naturality under restriction. Finite products in the site represent products of sections. -/
def InternalGroupLaws : Prop :=
  (∀ {X : EqSpace} (g h k : X ⟶ bitGroup),
    groupAdd (groupAdd g h) k = groupAdd g (groupAdd h k) ∧
    groupAdd (groupZero X) g = g ∧ groupAdd g (groupZero X) = g ∧
    groupAdd (groupNeg g) g = groupZero X ∧ groupAdd g (groupNeg g) = groupZero X) ∧
  (∀ {X Y : EqSpace} (f : X ⟶ Y) (g h : Y ⟶ bitGroup),
    f ≫ groupZero Y = groupZero X ∧ f ≫ groupAdd g h = groupAdd (f ≫ g) (f ≫ h) ∧
    f ≫ groupNeg g = groupNeg (f ≫ g))

/-- The relation recovered by evaluating a presheaf on the two-point probe. -/
def probeRelated (F : EqSpaceᵒᵖ ⥤ Type 1) (p q : F.obj (op point)) : Prop :=
  ∃ a : F.obj (op probe),
    F.map (atPoint (X := probe) false).op a = p ∧
    F.map (atPoint (X := probe) true).op a = q

def vertex (p : Vertex) : total.obj (op point) :=
  ⟨fun _ => p, by
    intro _ _ _
    change p.2 = p.2 + twist p.1 p.1
    have hh : ∀ i : Fin 3, twist i i = 0 := by decide
    rw [hh, add_zero]⟩

/--
A counterexample to representability of geometric-groupoid torsors.
The admissible class is all morphisms. The groupoid has one object, the terminal space, with
arrow space the discrete additive group of order two. The local surjectivity of the projection
makes it a sheaf epimorphism. Naturality, the action laws and the unique translation between
sections in each fiber give the principal action. The last equivalence identifies the encoded
relation with restriction of actual presheaf sections to the probe's endpoints.

Definition of geometric context: Toën, A Master Course on Algebraic Stacks, Definition 2.1.1.
Every admissibility axiom involving pullbacks or locality follows from finite limits and the
choice of all morphisms. The image cover is checked at the probe because it generates the
topology, so equality of image sheaves is equivalent to equality of their sections on the probe.

Source: https://mathoverflow.net/questions/169034
-/
theorem main :
    HasFiniteLimits EqSpace ∧
    (∃ hJ : topology.Subcanonical, SumsCompatible hJ ∧ SummandsRepresented hJ) ∧
    ImagesCoveredByMonos ∧ Nonempty (IsTerminal point) ∧ InternalGroupLaws ∧
    Presieve.IsSheaf topology total ∧ Presheaf.IsLocallySurjective topology projection ∧
    (∀ {X Y : EqSpace} (f : X ⟶ Y) (p : total.obj (op Y)) (g : Y ⟶ bitGroup),
      total.map f.op (translate p g) = translate (total.map f.op p) (f ≫ g)) ∧
    (∀ {X : EqSpace} (p : total.obj (op X)) (g h : X ⟶ bitGroup),
      translate p (groupZero X) = p ∧
      translate (translate p g) h = translate p (groupAdd g h) ∧
      projection.app (op X) (translate p g) = projection.app (op X) p) ∧
    (∀ {X : EqSpace} (p q : total.obj (op X)),
      projection.app (op X) p = projection.app (op X) q →
      ∃! g : X ⟶ bitGroup, translate p g = q) ∧
    (∀ p q : Vertex, probeRelated total (vertex p) (vertex q) ↔ edge p q) ∧
    ¬ ∃ X : EqSpace, Nonempty (total ≅ yoneda.obj X) := by sorry

end OMA.S_mo_169034
