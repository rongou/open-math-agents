import Mathlib

/-!
# Partial orders with separable linear extensions

Source: https://mathoverflow.net/questions/271154 (Ashutosh)
Credit: @Eloitor

The positive consistency conjecture, using satisfiability in first-order ZFC.
The model may be externally ill-founded. All sets, including order relations,
dense sets and functions witnessing countability, must belong to the model.

The question does not further specify separability. We use separability in
the order topology, allowing jumps. See also arXiv:2512.01065, Definition 2.1,
for the distinction between topological and order-theoretic separability.
-/

namespace OMA.S_mo_271154

open FirstOrder

/-- The only nonlogical symbol is binary membership. -/
inductive SetRelation : ℕ → Type
  | mem : SetRelation 2

def setLanguage : Language where
  Functions := fun _ => Empty
  Relations := SetRelation

section Semantics

variable {M : Type} (E : M → M → Prop)

abbrev interpretation : setLanguage.Structure M where
  funMap f _ := Empty.elim f
  RelMap r v := match r with
    | .mem => E (v 0) (v 1)

/-- Definability with arbitrary parameters from M implements both first-order
schemes. Each formula uses only finitely many of the named parameters. -/
def Schemes : Prop :=
  letI := interpretation E
  (∀ s : Set M, (Set.univ : Set M).Definable₁ setLanguage s →
    ∀ a, ∃ b, ∀ x, E x b ↔ E x a ∧ x ∈ s) ∧
  (∀ r : Set (M × M), (Set.univ : Set M).Definable₂ setLanguage r →
    ∀ a, (∀ x, E x a → ∃! y, (x, y) ∈ r) →
      ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ (x, y) ∈ r)

def SubsetOf (a b : M) : Prop := ∀ x, E x a → E x b

def PowerSetOf (p a : M) : Prop := ∀ x, E x p ↔ SubsetOf E x a

def PairOf (p x y : M) : Prop := ∀ z, E z p ↔ z = x ∨ z = y

/-- Kuratowski ordered pair. -/
def OrderedPairOf (p x y : M) : Prop :=
  ∃ s t, PairOf E s x x ∧ PairOf E t x y ∧ PairOf E p s t

def Relates (r x y : M) : Prop := ∃ p, E p r ∧ OrderedPairOf E p x y

def RelationOn (r a b : M) : Prop :=
  ∀ p, E p r → ∃ x y, E x a ∧ E y b ∧ OrderedPairOf E p x y

def FunctionFrom (f a b : M) : Prop :=
  RelationOn E f a b ∧ ∀ x, E x a → ∃! y, E y b ∧ Relates E f x y

def Injects (a b : M) : Prop :=
  ∃ f, FunctionFrom E f a b ∧ ∀ x y z, Relates E f x z → Relates E f y z → x = y

def UnionOf (u a : M) : Prop := ∀ z, E z u ↔ ∃ x, E x a ∧ E z x

def InductiveSet (a : M) : Prop :=
  (∃ e, E e a ∧ ∀ x, ¬ E x e) ∧
  ∀ x, E x a → ∃ s, E s a ∧ ∀ y, E y s ↔ E y x ∨ y = x

/-- The axioms are evaluated using E throughout, including Foundation and Choice. -/
structure ModelsZFC : Prop where
  extensionality : ∀ a b, (∀ x, E x a ↔ E x b) → a = b
  emptySet : ∃ a, ∀ x, ¬ E x a
  pairing : ∀ x y, ∃ p, PairOf E p x y
  unionSet : ∀ a, ∃ u, UnionOf E u a
  powerSet : ∀ a, ∃ p, PowerSetOf E p a
  infinity : ∃ a, InductiveSet E a
  foundation : ∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y x → ¬ E y a
  separationAndReplacement : Schemes E
  choice : ∀ a, (∀ x, E x a → ∃ y, E y x) →
    ∃ u f, UnionOf E u a ∧ FunctionFrom E f a u ∧
      ∀ x y, Relates E f x y → E y x

def IsOmega (w : M) : Prop :=
  InductiveSet E w ∧ ∀ a, InductiveSet E a → SubsetOf E w a

def TransitiveSet (a : M) : Prop := ∀ x, E x a → SubsetOf E x a

/-- In ZF, the ordinals are precisely the transitive sets of transitive sets. -/
def IsOrdinal (a : M) : Prop :=
  TransitiveSet E a ∧ ∀ x, E x a → TransitiveSet E x

/-- The least ordinal that does not inject into a (the Hartogs number). -/
def NextCardinal (a b : M) : Prop :=
  IsOrdinal E b ∧ ¬ Injects E b a ∧ ∀ c, E c b → Injects E c a

abbrev Members (a : M) := {x : M // E x a}

/-- Restrict a coded relation to the elements of a. -/
def OnMembers (a r : M) (x y : Members E a) : Prop :=
  Relates E r x.val y.val

/-- Optional endpoints include the two kinds of open rays and the whole space. -/
def InBasicOpen {X : Type} (le : X → X → Prop) (lo hi : Option X) (x : X) : Prop :=
  (∀ l ∈ lo, le l x ∧ l ≠ x) ∧ (∀ h ∈ hi, le x h ∧ x ≠ h)

/-- An internal subset meeting every nonempty basic open set. -/
def DenseInOrder (a r d : M) : Prop :=
  SubsetOf E d a ∧
  ∀ lo hi : Option (Members E a),
    (∃ x, InBasicOpen (OnMembers E a r) lo hi x) →
      ∃ x : Members E a, E x.val d ∧ InBasicOpen (OnMembers E a r) lo hi x

/-- A linear order on a extending the restriction of p, with an internally
at most countable dense subset. The chosen extension may depend on a. -/
def HasSeparableExtension (w p a : M) : Prop :=
  ∃ r d, RelationOn E r a a ∧ IsLinearOrder (Members E a) (OnMembers E a r) ∧
    (∀ x y : Members E a, OnMembers E a p x y → OnMembers E a r x y) ∧
    Injects E d w ∧ DenseInOrder E a r d

end Semantics

/-- In some model of ZFC the continuum exceeds ℵ₁ and a single partial order
on ω₂ admits separable linear extensions on every proper ordinal initial
segment, but none on the full domain. Here the continuum is measured by
the internal power set of ω, which must not inject into ω₁. -/
theorem main :
    ∃ (M : Type) (E : M → M → Prop), ModelsZFC E ∧
      ∃ w w₁ w₂ reals p : M,
        IsOmega E w ∧ NextCardinal E w w₁ ∧ NextCardinal E w₁ w₂ ∧
        PowerSetOf E reals w ∧ ¬ Injects E reals w₁ ∧
        RelationOn E p w₂ w₂ ∧ IsPartialOrder (Members E w₂) (OnMembers E w₂ p) ∧
        (∀ a, E a w₂ → HasSeparableExtension E w p a) ∧
        ¬ HasSeparableExtension E w p w₂ := by
  sorry

end OMA.S_mo_271154
