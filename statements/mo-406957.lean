import Mathlib

/-!
# Is this principle of internalization of external injections inconsistent?

Source: https://mathoverflow.net/questions/406957
Asked by Zuhair Al-Johar.
Credit: @evnsnclr

The claim is that there is no first-order model of the stated set and class axioms
in which, for each positive depth and each pair of internally infinite sets, some
class injection has an internal iterated image at that depth for every set input.

In the opening paragraph and the first displayed axiom, each set has a class
representative. The embedding `toClass` implements this and interprets mixed
equality. Membership on the set sort is the induced restriction of class membership.
For the third displayed axiom, class comprehension uses first-order formulas in
membership and the predicate of being a set. Quantification over sets translates
to quantification relativized to that predicate, and free set parameters can be
passed as class representatives. The ZF schemas use the pure membership language,
as required by the opening paragraph and the asker's comments about Replacement.

In the two lines defining the recursive image, a function is represented by its
graph of Kuratowski pairs. An input off the domain of `J` contributes no value to
the direct image. Successor images use the stated class comprehension convention
with set members. To belong to `V`, the resulting class must have a set representative.
The internalization schema ranges over external positive natural numbers, and
its lowercase `s` ranges over the whole set sort. Its existential class graph is
within the scope of the depth and the two sets.

In the final displayed definition of infinitude, the finite initial segments of
ω are represented by the von Neumann ordinals below the model's least inductive
set. The lowercase `f` is an internal set graph, with the same injection convention
as the uppercase `J`.

An ordinary model with the two indicated sorts is used in the semantic formulation
of inconsistency. First-order completeness and downward Löwenheim–Skolem give
a countable model whenever the schema is consistent.

Controls used a partial graph on hereditarily finite sets. The recursive image
agreed with direct tree substitution on 768 inputs across depths 1–3, and depth
zero agreed with graph lookup on 64 input-output pairs. For finite ordinals of
sizes 0–5, the graph conditions gave an injection exactly when the source size
was at most the target size in all 36 cases. Four invalid graphs were rejected.
On the first three finite ordinals, all 32,768 choices of source, target and
Kuratowski graph agreed with the corresponding conditions on ordered pairs.
-/

namespace OMA.S_mo_406957

open FirstOrder

universe u

inductive SetRelation : ℕ → Type
  | mem : SetRelation 2

inductive ClassRelation : ℕ → Type
  | mem : ClassRelation 2
  | isSet : ClassRelation 1

def setLanguage : Language := ⟨fun _ => Empty, SetRelation⟩

def classLanguage : Language := ⟨fun _ => Empty, ClassRelation⟩

structure ClassModel (S C : Type u) where
  toClass : S ↪ C
  mem : C → C → Prop

variable {S C : Type u}

def ClassModel.setMem (M : ClassModel S C) (x y : S) : Prop :=
  M.mem (M.toClass x) (M.toClass y)

def ClassModel.isSet (M : ClassModel S C) (X : C) : Prop :=
  ∃ x : S, M.toClass x = X

abbrev setStructure (r : S → S → Prop) : setLanguage.Structure S where
  funMap := fun f => Empty.elim f
  RelMap := fun rel => match rel with
    | .mem => fun v => r (v 0) (v 1)

abbrev ClassModel.classStructure (M : ClassModel S C) : classLanguage.Structure C where
  funMap := fun f => Empty.elim f
  RelMap := fun rel => match rel with
    | .mem => fun v => M.mem (v 0) (v 1)
    | .isSet => fun v => M.isSet (v 0)

def setRealize {n : ℕ} (r : S → S → Prop) (φ : setLanguage.Formula (Fin n))
    (v : Fin n → S) : Prop :=
  letI := setStructure r
  φ.Realize v

def ClassModel.classRealize {n : ℕ} (M : ClassModel S C)
    (φ : classLanguage.Formula (Fin n)) (v : Fin n → C) : Prop :=
  letI := M.classStructure
  φ.Realize v

def IsSubset (r : S → S → Prop) (a b : S) : Prop :=
  ∀ x, r x a → r x b

def IsEmptySet (r : S → S → Prop) (a : S) : Prop :=
  ∀ x, ¬ r x a

def IsSuccessor (r : S → S → Prop) (a b : S) : Prop :=
  ∀ x, r x b ↔ r x a ∨ x = a

def IsInductive (r : S → S → Prop) (a : S) : Prop :=
  (∃ z, r z a ∧ IsEmptySet r z) ∧
    (∀ x, r x a → ∃ y, r y a ∧ IsSuccessor r x y)

def IsOmega (r : S → S → Prop) (w : S) : Prop :=
  IsInductive r w ∧ ∀ a, IsInductive r a → IsSubset r w a

def IsUnorderedPair (r : S → S → Prop) (a b p : S) : Prop :=
  ∀ x, r x p ↔ x = a ∨ x = b

def IsOrderedPair (r : S → S → Prop) (a b p : S) : Prop :=
  ∃ s t, IsUnorderedPair r a a s ∧ IsUnorderedPair r a b t ∧ IsUnorderedPair r s t p

structure SatisfiesZF (r : S → S → Prop) : Prop where
  extensionality : ∀ a b, (∀ x, r x a ↔ r x b) → a = b
  empty : ∃ a, IsEmptySet r a
  pairing : ∀ a b, ∃ p, IsUnorderedPair r a b p
  union : ∀ a, ∃ b, ∀ x, r x b ↔ ∃ y, r y a ∧ r x y
  powerSet : ∀ a, ∃ b, ∀ x, r x b ↔ IsSubset r x a
  infinity : ∃ a, IsInductive r a
  foundation : ∀ a, (∃ x, r x a) → ∃ y, r y a ∧ ∀ z, r z a → ¬ r z y
  separation : ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1)))
    (p : Fin n → S) (a : S), ∃ b, ∀ x,
      r x b ↔ r x a ∧ setRealize r φ (Fin.cons x p)
  replacement : ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 2)))
    (p : Fin n → S) (a : S),
      (∀ x, r x a → ∃! y, setRealize r φ (Fin.cons x (Fin.cons y p))) →
        ∃ b, ∀ y, r y b ↔ ∃ x, r x a ∧ setRealize r φ (Fin.cons x (Fin.cons y p))

structure SatisfiesClassAxioms (M : ClassModel S C) : Prop where
  extensionality : ∀ X Y, (∀ Z, M.mem Z X ↔ M.mem Z Y) → X = Y
  membersAreSets : ∀ X Y, M.mem X Y → M.isSet X
  comprehension : ∀ (n : ℕ) (φ : classLanguage.Formula (Fin (n + 1))) (p : Fin n → C),
    ∃ X, ∀ y : S, M.mem (M.toClass y) X ↔ M.classRealize φ (Fin.cons (M.toClass y) p)

def GraphValue (r : S → S → Prop) (graph : S → Prop) (a b : S) : Prop :=
  ∃ p, graph p ∧ IsOrderedPair r a b p

def IsInjection (r : S → S → Prop) (graph : S → Prop) (x y : S) : Prop :=
  (∀ p, graph p → ∃ a b, r a x ∧ r b y ∧ IsOrderedPair r a b p) ∧
  (∀ a, r a x → ∃! b, r b y ∧ GraphValue r graph a b) ∧
  (∀ a a' b, GraphValue r graph a b → GraphValue r graph a' b → a = a')

def IsTarskiInfinite (r : S → S → Prop) (x : S) : Prop :=
  ¬ ∃ w α f, IsOmega r w ∧ r α w ∧ IsInjection r (fun p => r p f) x α

def ClassModel.iteratedImage (M : ClassModel S C) (J : C) : ℕ → S → C → Prop
  | 0, s, Z =>
    ∃ t : S, GraphValue M.setMem (fun p => M.mem (M.toClass p) J) s t ∧ M.toClass t = Z
  | n + 1, s, Z =>
    ∀ t : S, M.mem (M.toClass t) Z ↔
      ∃ b : S, M.setMem b s ∧ M.iteratedImage J n b (M.toClass t)

def SatisfiesInternalization (M : ClassModel S C) : Prop :=
  ∃ V : C, (∀ X : C, M.mem X V ↔ M.isSet X) ∧
    ∀ (n : ℕ), 0 < n →
      ∀ x y : S, IsTarskiInfinite M.setMem x → IsTarskiInfinite M.setMem y →
        ∃ J : C, IsInjection M.setMem (fun p => M.mem (M.toClass p) J) x y ∧
          ∀ s : S, ∃ Z : C, M.iteratedImage J n s Z ∧ M.mem Z V

theorem main :
    ¬ ∃ (S C : Type u) (M : ClassModel S C),
      SatisfiesZF M.setMem ∧ SatisfiesClassAxioms M ∧ SatisfiesInternalization M := by
  sorry

end OMA.S_mo_406957
