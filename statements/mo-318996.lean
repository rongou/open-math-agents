import Mathlib

/-!
# Toposes and material set universes

Source: https://mathoverflow.net/questions/318996

We formalize the converse in the question's example. Is every elementary topos equivalent
to the category of sets and internal functions of an ordinary two-valued material set
model? The category has one object per set in the model and one morphism per function graph
in the model. This is the model-level correspondence discussed in
https://mathoverflow.net/questions/318996#comment795416_318996.

The material universe below records only the fragment needed for this converse. In a model
of ZF, extensionality and pairing give the extensional membership relation, a singleton,
and injective Kuratowski pairs. Products and separation give the identity and composite
graphs, and replacement gives constant graphs. The encoding allows externally ill-founded
models, and requires graph codes only for these operations. Thus a counterexample even for
this fragment rules out a converse with ZF or stronger material axioms.
-/

namespace OMA.S_mo_318996

open CategoryTheory CategoryTheory.Limits

/-- The external type of elements of a set of the material model. -/
abbrev Elements {U : Type 1} (mem : U → U → Prop) (a : U) :=
  {x : U // mem x a}

/-- A function of external element types is internal if its graph is a set of the model. -/
def Coded {U : Type 1} (mem : U → U → Prop) (pair : U → U → U)
    {a b : U} (f : Elements mem a → Elements mem b) : Prop :=
  ∃ graph : U, ∀ p : U, mem p graph ↔ ∃ x : Elements mem a, p = pair x.val (f x).val

/-- A fragment of a material set universe sufficient to define its category of sets. -/
structure MaterialUniverse where
  Carrier : Type 1
  mem : Carrier → Carrier → Prop
  extensional : ∀ a b, (∀ x, mem x a ↔ mem x b) → a = b
  one : Carrier
  point : Carrier
  mem_one : ∀ x, mem x one ↔ x = point
  pair : Carrier → Carrier → Carrier
  pair_injective : Function.Injective2 pair
  identity : ∀ a, Coded mem pair (id : Elements mem a → Elements mem a)
  compose : ∀ {a b c : Carrier} {f : Elements mem a → Elements mem b}
    {g : Elements mem b → Elements mem c},
      Coded mem pair f → Coded mem pair g → Coded mem pair (g ∘ f)
  constant : ∀ (a : Carrier) {b : Carrier} (y : Elements mem b),
    Coded mem pair (fun _ : Elements mem a => y)

structure MaterialUniverse.Obj (M : MaterialUniverse) where
  asSet : M.Carrier

/-- With extensionality and injective ordered pairs, a coded function uniquely specifies
its internal graph. -/
def MaterialUniverse.Hom {M : MaterialUniverse} (a b : M.Obj) :=
  {f : Elements M.mem a.asSet → Elements M.mem b.asSet // Coded M.mem M.pair f}

instance (M : MaterialUniverse) : Category M.Obj where
  Hom := MaterialUniverse.Hom
  id a := ⟨id, M.identity a.asSet⟩
  comp f g := ⟨g.val ∘ f.val, M.compose f.property g.property⟩

/-- Every elementary topos can be presented as the category of sets of a material set
universe, up to equivalence. -/
theorem main :
    ∀ (C : Type 2) [Category.{1} C] [CartesianMonoidalCategory C],
      HasFiniteLimits C → MonoidalClosed C → HasSubobjectClassifier C →
        ∃ M : MaterialUniverse, Nonempty (M.Obj ≌ C) := by
  sorry

end OMA.S_mo_318996
