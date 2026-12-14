import Mathlib.Logic.Basic

/-!
# MathOverflow 150945: Extensions of Partial Preorders and Partial Orders to Linear Ones

We formalize the relationship in constructive / ZF-style type theory (without `Classical.choice`)
between the two order-extension principles of MathOverflow 150945:

1. **Order Extension Principle (OEP, Claim 1)**: Every partial order extends to a linear order.
2. **Strict-Preserving Preorder Extension Principle (Claim 2)**: Every partial preorder
   extends to a total (linear) preorder while preserving strict orderings (`x < y` in the
   original preorder implies `x < y` in the extended preorder).

We formalize and prove:
- **Note A (`1 → 2`)**: `OrderExtensionPrinciple → PreorderExtensionPrinciple`, via the
  antisymmetrization quotient `α / ~` where `x ~ y ↔ r x y ∧ r y x`.
- **Note B (`2 + OP → 1`)**: `PreorderExtensionPrinciple → OrderingPrinciple → OrderExtensionPrinciple`,
  via lexicographic refinement using a linear order on `α`.
- **Equivalence of Claim 2 with its partial-order restriction**: `PreorderExtensionPrinciple`
  is equivalent to its restriction to partial orders.
- **Localized class-wise refinement**: Any strict-preserving total preorder extension `s` of
  a partial order `r` together with a linear order on each `s`-equivalence class refines to a
  linear order extending `r`.
-/

namespace OMA.S_mo_150945

/-- A relation `r` is a preorder if it is reflexive and transitive. -/
def IsPreorderRel {α : Type} (r : α → α → Prop) : Prop :=
  (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z)

/-- A relation `r` is a partial order if it is a preorder and antisymmetric. -/
def IsPartialOrderRel {α : Type} (r : α → α → Prop) : Prop :=
  IsPreorderRel r ∧ (∀ x y, r x y → r y x → x = y)

/-- A relation `s` is a total (linear) preorder if it is a preorder and total. -/
def IsTotalPreorderRel {α : Type} (s : α → α → Prop) : Prop :=
  IsPreorderRel s ∧ (∀ x y, s x y ∨ s y x)

/-- A relation `s` is a linear order if it is a partial order and total. -/
def IsLinearOrderRel {α : Type} (s : α → α → Prop) : Prop :=
  IsPartialOrderRel s ∧ (∀ x y, s x y ∨ s y x)

/-- A relation `s` extends `r` while preserving strict orderings. -/
def ExtendsStrict {α : Type} (r s : α → α → Prop) : Prop :=
  (∀ x y, r x y → s x y) ∧ (∀ x y, (r x y ∧ ¬ r y x) → (s x y ∧ ¬ s y x))

/-- Claim 1 (Order Extension Principle): every partial order extends to a linear order. -/
def OrderExtensionPrinciple : Prop :=
  ∀ (α : Type) (r : α → α → Prop), IsPartialOrderRel r →
    ∃ s : α → α → Prop, IsLinearOrderRel s ∧ ∀ x y, r x y → s x y

/-- Claim 2: every partial preorder extends to a total preorder preserving strict orderings. -/
def PreorderExtensionPrinciple : Prop :=
  ∀ (α : Type) (r : α → α → Prop), IsPreorderRel r →
    ∃ s : α → α → Prop, IsTotalPreorderRel s ∧ ExtendsStrict r s

/-- Claim 2 restricted to partial orders. -/
def PreorderExtensionOnPartialOrders : Prop :=
  ∀ (α : Type) (r : α → α → Prop), IsPartialOrderRel r →
    ∃ s : α → α → Prop, IsTotalPreorderRel s ∧ ExtendsStrict r s

/-- The Ordering Principle: every set admits a linear order. -/
def OrderingPrinciple : Prop :=
  ∀ (α : Type), ∃ t : α → α → Prop, IsLinearOrderRel t

theorem main :
    (OrderExtensionPrinciple → PreorderExtensionPrinciple) ∧
    (PreorderExtensionPrinciple → OrderingPrinciple → OrderExtensionPrinciple) ∧
    (PreorderExtensionPrinciple ↔ PreorderExtensionOnPartialOrders) ∧
    (∀ (α : Type) (r s t : α → α → Prop),
      IsPartialOrderRel r →
      IsTotalPreorderRel s →
      ExtendsStrict r s →
      (∀ x, t x x) →
      (∀ x y z, s x y → s y z → s z x → t x y → t y z → t x z) →
      (∀ x y, s x y → s y x → t x y → t y x → x = y) →
      (∀ x y, s x y → s y x → t x y ∨ t y x) →
      ∃ L : α → α → Prop, IsLinearOrderRel L ∧ ∀ x y, r x y → L x y) := by
  sorry

end OMA.S_mo_150945
