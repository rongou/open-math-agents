import Mathlib

namespace OMA.S_mo_351894

universe u

open FirstOrder

inductive SetRelation (P : Type) : ℕ → Type
  | mem : SetRelation P 2
  | predicate : P → SetRelation P 1

def setLanguage (P : Type) : Language :=
  ⟨fun _ => Empty, SetRelation P⟩

abbrev setStructure {P : Type} (M : ZFSet.{u}) (pred : P → Set ZFSet.{u}) :
    (setLanguage P).Structure {x : ZFSet.{u} // x ∈ M} where
  funMap := fun f => nomatch f
  RelMap := fun {n} (r : SetRelation P n) =>
    match r with
    | .mem => fun x => (x 0).1 ∈ (x 1).1
    | .predicate p => fun x => (x 0).1 ∈ pred p

def pureRealize {n : ℕ} (M : ZFSet.{u})
    (φ : (setLanguage Empty).Formula (Fin n))
    (a : Fin n → {x : ZFSet.{u} // x ∈ M}) : Prop :=
  letI := setStructure M (fun p : Empty => nomatch p)
  φ.Realize a

def definableSubsets (F M : ZFSet.{u}) : ZFSet.{u} :=
  letI := setStructure M (fun _ : Unit => F.toSet)
  ZFSet.sep (fun X =>
    ∃ (n : ℕ) (φ : (setLanguage Unit).Formula (Fin (n + 1)))
      (a : Fin n → {x : ZFSet.{u} // x ∈ M}),
      ∀ x : {x : ZFSet.{u} // x ∈ M}, x.1 ∈ X ↔ φ.Realize (Fin.cons x a))
    M.powerset

noncomputable def constructibleLevel (F : ZFSet.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn α ∅
    (fun _ L => definableSubsets F L)
    (fun δ _ earlier => ZFSet.sUnion (ZFSet.range fun i : δ.ToType =>
      earlier i.toOrd.1 i.toOrd.2))

def wellOrdersIn (M a r : ZFSet.{u}) : Prop :=
  r ⊆ a.prod a ∧
  (∀ x ∈ a, ZFSet.pair x x ∉ r) ∧
  (∀ x ∈ a, ∀ y ∈ a, ∀ z ∈ a,
    ZFSet.pair x y ∈ r → ZFSet.pair y z ∈ r → ZFSet.pair x z ∈ r) ∧
  (∀ x ∈ a, ∀ y ∈ a, x = y ∨ ZFSet.pair x y ∈ r ∨ ZFSet.pair y x ∈ r) ∧
  (∀ b ∈ M, b ⊆ a → b ≠ ∅ → ∃ x ∈ b, ∀ y ∈ b, ZFSet.pair y x ∉ r)

def satisfiesZFCMinus (M : ZFSet.{u}) : Prop :=
  M.IsTransitive ∧ ZFSet.omega ∈ M ∧
  (∀ x ∈ M, ∀ y ∈ M, insert x ({y} : ZFSet.{u}) ∈ M) ∧
  (∀ x ∈ M, x.sUnion ∈ M) ∧
  (∀ x ∈ M, ∃ r ∈ M, wellOrdersIn M x r) ∧
  (∀ (a : {x : ZFSet.{u} // x ∈ M}) (n : ℕ)
      (φ : (setLanguage Empty).Formula (Fin (n + 1)))
      (p : Fin n → {x : ZFSet.{u} // x ∈ M}),
    ZFSet.sep (fun x => ∃ z : {x : ZFSet.{u} // x ∈ M},
      z.1 = x ∧ pureRealize M φ (Fin.cons z p)) a.1 ∈ M) ∧
  (∀ (a : {x : ZFSet.{u} // x ∈ M}) (n : ℕ)
      (φ : (setLanguage Empty).Formula (Fin (n + 2)))
      (p : Fin n → {x : ZFSet.{u} // x ∈ M}),
    (∀ x : {x : ZFSet.{u} // x ∈ M}, x.1 ∈ a.1 →
      ∃! y : {x : ZFSet.{u} // x ∈ M}, pureRealize M φ (Fin.cons x (Fin.cons y p))) →
    ∃ b : {x : ZFSet.{u} // x ∈ M},
      ∀ y : {x : ZFSet.{u} // x ∈ M}, y.1 ∈ b.1 ↔
        ∃ x : {x : ZFSet.{u} // x ∈ M}, x.1 ∈ a.1 ∧
          pureRealize M φ (Fin.cons x (Fin.cons y p)))

noncomputable def graph {a : ZFSet.{u}} (f : {x : ZFSet.{u} // x ∈ a} → ZFSet.{u}) :
    ZFSet.{u} :=
  ZFSet.range fun x => ZFSet.pair x.1 (f x)

def truthSet (a : ZFSet.{u})
    (p : {x : ZFSet.{u} // x ∈ a} → Prop) : ZFSet.{u} :=
  ZFSet.sep (fun x => ∃ h : x ∈ a, p ⟨x, h⟩) a

structure Mouse where
  carrier : ZFSet.{u}
  measure : ZFSet.{u}
  critical : ZFSet.{u}
  transitive : carrier.IsTransitive
  critical_mem : critical ∈ carrier
  measure_subset : measure ⊆ carrier

abbrev Carrier (M : Mouse.{u}) := {x : ZFSet.{u} // x ∈ M.carrier}

abbrev Index (M : Mouse.{u}) := {x : ZFSet.{u} // x ∈ M.critical}

def InternalFunction (M : Mouse.{u}) :=
  {f : Index M → Carrier M // graph (fun i => (f i).1) ∈ M.carrier}

def isModelUltrafilter (M : Mouse.{u}) : Prop :=
  M.critical.IsOrdinal ∧ ZFSet.omega ⊆ M.critical ∧
  (∀ β ∈ M.critical, ∀ f : {x : ZFSet.{u} // x ∈ β} → Index M,
    graph (fun i => (f i).1) ∈ M.carrier → ¬ Function.Bijective f) ∧
  M.critical ∈ M.measure ∧ (∅ : ZFSet.{u}) ∉ M.measure ∧
  (∀ X ∈ M.measure, X ⊆ M.critical) ∧
  (∀ X ∈ M.measure, ∀ Y ∈ M.carrier, X ⊆ Y → Y ⊆ M.critical → Y ∈ M.measure) ∧
  (∀ X ∈ M.measure, ∀ Y ∈ M.measure, X ∩ Y ∈ M.measure) ∧
  (∀ X ∈ M.carrier, X ⊆ M.critical → X ∈ M.measure ∨ M.critical \ X ∈ M.measure) ∧
  (∀ α ∈ M.critical, ZFSet.sep (fun ξ => α ∈ ξ) M.critical ∈ M.measure) ∧
  (∀ f : InternalFunction M,
    truthSet M.critical (fun i => (f.1 i).1 ∈ M.measure) ∈ M.carrier) ∧
  (∀ f : InternalFunction M,
    truthSet M.critical (fun i => (f.1 i).1 ∈ i.1) ∈ M.measure →
      ∃ γ ∈ M.critical, truthSet M.critical (fun i => (f.1 i).1 = γ) ∈ M.measure)

def isPremouse (M : Mouse.{u}) : Prop :=
  satisfiesZFCMinus M.carrier ∧ isModelUltrafilter M ∧
    ∃ ζ : Ordinal.{u}, M.carrier = constructibleLevel M.measure ζ

def isUltrapower (M N : Mouse.{u}) (j : Carrier M → Carrier N) : Prop :=
  ∃ collapse : InternalFunction M → Carrier N,
    Function.Surjective collapse ∧
    (∀ f g, collapse f = collapse g ↔
      truthSet M.critical (fun i => f.1 i = g.1 i) ∈ M.measure) ∧
    (∀ f g, (collapse f).1 ∈ (collapse g).1 ↔
      truthSet M.critical (fun i => (f.1 i).1 ∈ (g.1 i).1) ∈ M.measure) ∧
    (∀ f, (collapse f).1 ∈ N.measure ↔
      truthSet M.critical (fun i => (f.1 i).1 ∈ M.measure) ∈ M.measure) ∧
    (∀ x f, (∀ i, f.1 i = x) → j x = collapse f) ∧
    (∀ x, ∃ f : InternalFunction M, ∀ i, f.1 i = x)

structure Iteration (length : Ordinal.{u}) where
  stage : Set.Iic length → Mouse.{u}
  embed : (a b : Set.Iic length) → Carrier (stage a) → Carrier (stage b)

def isIteration {length : Ordinal.{u}} (I : Iteration length) : Prop :=
  (∀ a x, I.embed a a x = x) ∧
  (∀ a b c, a ≤ b → b ≤ c → ∀ x, I.embed b c (I.embed a b x) = I.embed a c x) ∧
  (∀ a b, a ≤ b →
    Function.Injective (I.embed a b) ∧
    (∀ x y, (I.embed a b x).1 ∈ (I.embed a b y).1 ↔ x.1 ∈ y.1) ∧
    (∀ x, (I.embed a b x).1 ∈ (I.stage b).measure ↔ x.1 ∈ (I.stage a).measure) ∧
    (I.embed a b ⟨(I.stage a).critical, (I.stage a).critical_mem⟩).1 =
      (I.stage b).critical) ∧
  (∀ a b : Set.Iic length, (a : Ordinal.{u}) + 1 = b →
    isUltrapower (I.stage a) (I.stage b) (I.embed a b)) ∧
  (∀ b : Set.Iic length, Order.IsSuccLimit (b : Ordinal.{u}) →
    ∀ y : Carrier (I.stage b), ∃ a : Set.Iic length, a < b ∧
      ∃ x : Carrier (I.stage a), I.embed a b x = y)

def iteratesAt (M N : Mouse.{u}) (α : Ordinal.{u}) : Prop :=
  ∃ I : Iteration α, isIteration I ∧ I.stage ⟨0, Set.mem_Iic.mpr zero_le⟩ = M ∧
    I.stage ⟨α, Set.mem_Iic.mpr le_rfl⟩ = N

def isIterate (M N : Mouse.{u}) : Prop :=
  ∃ α : Ordinal.{u}, iteratesAt M N α

def iterablePremouse (M : Mouse.{u}) : Prop :=
  isPremouse M ∧ ∀ α : Ordinal.{u}, ∃ N : Mouse.{u}, iteratesAt M N α

def comparisonAt (M N : Mouse.{u}) (ζ η : Ordinal.{u}) : Prop :=
  ∃ (F : ZFSet.{u}) (A B : Mouse.{u}),
    isIterate M A ∧ isIterate N B ∧
    A.carrier = constructibleLevel F ζ ∧ A.measure = F ∩ A.carrier ∧
    B.carrier = constructibleLevel F η ∧ B.measure = F ∩ B.carrier

def ltIP (M N : Mouse.{u}) : Prop :=
  ∃ ζ η : Ordinal.{u}, comparisonAt M N ζ η ∧ ζ < η

/--
Ldddd, https://mathoverflow.net/questions/351894

For iterable set premice, if some pair of iterates witnesses a strict comparison
in one direction, every pair of iterates compared with a common predicate
restricting to both measures gives that same strict direction. This is the
well-definedness question in part (**), using the corrected definition of the
strict relation in Edit II.

The sentence defining a ZFC-minus premouse uses Kanamori's M-ultrafilter
convention (The Higher Infinite, second edition, section 19). The ultrafilter
is internally normal and weakly amenable over an internal infinite cardinal.
Normality is expressed by tails and the regressive-function condition.
The sentence specifying ZFC minus Powerset uses pure membership Separation and
Replacement and the internal well-ordering principle. For transitive sets,
Extensionality and Foundation are automatic and Infinity is expressed by
membership of omega. The levels denoted by L with a bracketed predicate start
with the empty set, use first-order definability with parameters and the unary
predicate at successors, and take unions at limits.

The question indexes iterations by all ordinals. Here they range over all
ordinals of the same universe as the ambient ZF sets. Stage zero is included.
Successors are transitive collapses of ultrapowers using the functions whose
graphs belong to the source model. Limit stages are transitive direct limits.
The common predicate in a comparison is a set, and its restrictions must
agree with both measures, as in the displayed definition of the strict relation.

Lean checks confirmed that levels zero and one are the empty set and its
singleton, that zero-length iteration takes a structure to itself, and that
comparison at equal heights gives equal carriers and measures. The finite
hierarchy checks precede any stage with an internal infinite cardinal.

Not stated here: Parts (1)* and (1)+ ask about common predecessors and the
iteration relation between premice with equal comparison heights. The
well-ordering question also asks for order properties beyond well-definedness.
-/
theorem main : ∀ (M N : Mouse.{u}), iterablePremouse M → iterablePremouse N →
    ltIP M N → ∀ {ζ η : Ordinal.{u}}, comparisonAt M N ζ η → ζ < η := by
  sorry

end OMA.S_mo_351894
