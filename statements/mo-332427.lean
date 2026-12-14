import Mathlib

namespace OMA.S_mo_332427

universe u

open FirstOrder

/-- The only nonlogical symbol of the language of set theory is binary membership. -/
inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

def membershipLanguage : Language :=
  ⟨fun _ => Empty, MembershipSymbol⟩

instance membershipStructure (s : ZFSet.{u}) : membershipLanguage.Structure s where
  funMap f := nomatch f
  RelMap r := match r with
    | .mem => fun args => (args 0).val ∈ (args 1).val

/-- Subsets of a set definable over its membership structure with finitely many parameters. -/
def definableSubsets (s : ZFSet.{u}) : ZFSet.{u} :=
  (ZFSet.powerset s).sep fun t =>
    ∃ (n : ℕ) (φ : membershipLanguage.Formula (Fin (n + 1))) (p : Fin n → s),
      ∀ x : s, x.val ∈ t ↔ φ.Realize (Fin.cons x p)

/-- The constructible hierarchy, beginning at the empty set. -/
noncomputable def constructibleLevel (α : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn (motive := fun _ => ZFSet.{u}) α ∅
    (fun _ s => definableSubsets s)
    (fun lam _ levels => ZFSet.iUnion (fun β : Set.Iio lam => levels β.val β.property))

/-- For ordinals α below λ, cardinality as computed using surjections in L_λ. -/
def IsCardinalAt (lam α : Ordinal.{u}) : Prop :=
  ∀ ξ < α, ¬ ∃ f ∈ constructibleLevel lam,
    ZFSet.IsFunc ξ.toZFSet α.toZFSet f ∧
      ∀ y ∈ α.toZFSet, ∃ x ∈ ξ.toZFSet, ZFSet.pair x y ∈ f

def IsSuccessorCardinalAt (lam μ : Ordinal.{u}) : Prop :=
  IsCardinalAt lam μ ∧
    ∃ κ < μ, IsCardinalAt lam κ ∧
      ∀ α, κ < α → α < μ → ¬ IsCardinalAt lam α

/-- Semantic axioms of ZF with Power Set omitted, in the membership structure on s. -/
structure ModelsZFMinus (s : ZFSet.{u}) : Prop where
  extensionality : ∀ a b : s, (∀ x : s, x.val ∈ a.val ↔ x.val ∈ b.val) → a = b
  emptySet : ∃ a : s, ∀ x : s, x.val ∉ a.val
  pairing : ∀ a b : s, ∃ c : s, ∀ x : s, x.val ∈ c.val ↔ x = a ∨ x = b
  union : ∀ a : s, ∃ b : s, ∀ x : s,
    x.val ∈ b.val ↔ ∃ y : s, y.val ∈ a.val ∧ x.val ∈ y.val
  infinity : ∃ a : s,
    (∃ e : s, e.val ∈ a.val ∧ ∀ z : s, z.val ∉ e.val) ∧
    ∀ x : s, x.val ∈ a.val → ∃ y : s, y.val ∈ a.val ∧
      ∀ z : s, z.val ∈ y.val ↔ z.val ∈ x.val ∨ z = x
  foundation : ∀ a : s, (∃ x : s, x.val ∈ a.val) →
    ∃ b : s, b.val ∈ a.val ∧ ∀ x : s, x.val ∈ a.val → x.val ∉ b.val
  separation : ∀ (a : s) (n : ℕ) (φ : membershipLanguage.Formula (Fin (n + 1)))
      (p : Fin n → s), ∃ b : s, ∀ x : s,
    x.val ∈ b.val ↔ x.val ∈ a.val ∧ φ.Realize (Fin.cons x p)
  replacement : ∀ (a : s) (n : ℕ) (φ : membershipLanguage.Formula (Fin (n + 2)))
      (p : Fin n → s),
    (∀ x : s, x.val ∈ a.val → ∃! y : s, φ.Realize (Fin.cons x (Fin.cons y p))) →
    ∃ b : s, ∀ y : s, y.val ∈ b.val ↔
      ∃ x : s, x.val ∈ a.val ∧ φ.Realize (Fin.cons x (Fin.cons y p))

/--
Ramez L. Sami, https://mathoverflow.net/questions/332427.

Let λ be a limit ordinal and let μ < λ be infinite. If μ is a successor
cardinal in L_λ, then L_μ satisfies ZF without Power Set.

The question's limit and infinite conditions are expressed as `Order.IsSuccLimit λ`
and ω ≤ μ. The notation L_α denotes Gödel's constructible hierarchy, starting
at the empty set, taking definable subsets with finite tuples of parameters
at successors, and taking unions at limits. In accordance with the question's
cardinal convention, a cardinal below λ admits no surjection from a smaller
ordinal whose Kuratowski graph belongs to L_λ. A successor cardinal μ has
a greatest such cardinal below it. The question defines ZF⁻ as Zermelo–Fraenkel
minus Power Set. The axioms, including full Separation and Replacement, are
evaluated in the membership structure on L_μ.

The appendix gives a proof of Sami's Proposition 3.8 at
https://arxiv.org/abs/1910.04481.

Checks used finite powerset enumeration to obtain sizes 0, 1, and 2 for L_0,
L_1, and L_2, then verified in Lean that the stages are respectively ∅, {∅},
and {∅, {∅}}. The enumeration applies because every subset of a finite set
is definable with parameters. A separate Lean check verified that ω cannot
be a successor cardinal in L_λ, since every finite ordinal is a cardinal
under the surjection convention.

Not stated here: the fallback question about surjections onto arbitrary elements
of L_λ and the request for references, since the title asks for the implication above.
-/
theorem main :
    ∀ (lam μ : Ordinal.{u}), Order.IsSuccLimit lam → μ < lam → Ordinal.omega0 ≤ μ →
      IsSuccessorCardinalAt lam μ → ModelsZFMinus (constructibleLevel μ) := by
  sorry

end OMA.S_mo_332427
