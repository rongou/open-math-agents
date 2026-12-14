import Mathlib

namespace OMA.S_mo_289876

universe u v

/-- Formulas in the language of membership with equality. The context records
the available free variables. Conjunctions and existential blocks have arity
strictly below the given cardinal. Negation supplies disjunction and universal
blocks. -/
inductive Formula (bound : Cardinal.{u}) : Type u → Type (u + 1) where
  | equal {Γ : Type u} (x y : Γ) : Formula bound Γ
  | member {Γ : Type u} (x y : Γ) : Formula bound Γ
  | neg {Γ : Type u} (body : Formula bound Γ) : Formula bound Γ
  | conj {Γ : Type u} (arity : Ordinal.{u}) (small : arity.card < bound)
      (parts : arity.ToType → Formula bound Γ) : Formula bound Γ
  | existsBlock {Γ : Type u} (arity : Ordinal.{u}) (small : arity.card < bound)
      (body : Formula bound (Sum Γ arity.ToType)) : Formula bound Γ

/-- Satisfaction with all variables ranging over the given domain. -/
def Formula.satisfies {bound : Cardinal.{u}} {D : Type v} (mem : D → D → Prop) :
    {Γ : Type u} → Formula bound Γ → (Γ → D) → Prop
  | _, .equal x y, assignment => assignment x = assignment y
  | _, .member x y, assignment => mem (assignment x) (assignment y)
  | _, .neg body, assignment => ¬ body.satisfies mem assignment
  | _, .conj _ _ parts, assignment => ∀ i, (parts i).satisfies mem assignment
  | _, .existsBlock arity _ body, assignment =>
      ∃ witnesses : arity.ToType → D, body.satisfies mem (Sum.elim assignment witnesses)

def IsElementary (bound : Cardinal.{u}) (M : Set ZFSet.{u}) (j : ZFSet.{u} → M) : Prop :=
  ∀ (arity : Ordinal.{u}), arity.card < bound →
    ∀ (φ : Formula bound arity.ToType) (a : arity.ToType → ZFSet.{u}),
      φ.satisfies (fun x y => x ∈ y) a ↔
        φ.satisfies (fun x y : M => x.val ∈ y.val) (j ∘ a)

def HasCriticalPoint (κ : Cardinal.{u}) (M : Set ZFSet.{u}) (j : ZFSet.{u} → M) : Prop :=
  (j κ.ord.toZFSet).val ≠ κ.ord.toZFSet ∧
    ∀ α : Ordinal.{u}, α < κ.ord → (j α.toZFSet).val = α.toZFSet

def HasEmbedding (κ bound : Cardinal.{u}) : Prop :=
  ∃ (M : Set ZFSet.{u}) (j : ZFSet.{u} → M),
    (∀ ⦃x y : ZFSet.{u}⦄, y ∈ M → x ∈ y → x ∈ M) ∧
      HasCriticalPoint κ M j ∧ IsElementary bound M j

/--
https://mathoverflow.net/questions/289876 — Beau Madison Mount.

The question asks whether requiring L_{κ,κ}-elementarity adds strength.
At each κ, if there is a first-order elementary embedding of V into a
transitive class with critical point κ, there is an L_{κ,κ}-elementary
embedding of V into a transitive class with the same critical point.

The opening sentence specifies j : V → M and crit(j) = κ. Here V is the
entire Mathlib ZFSet universe and M is a transitive subclass, as in the
usual large-cardinal embedding convention of that sentence. The critical
point is the least moved von Neumann ordinal. The phrase larger infinitary
language uses the same membership language with equality as L_{ω,ω}.
In L_{κ,κ}, Boolean operations, quantifier blocks, and free parameter
tuples have size strictly below κ. The semantics are external, comparing
truth in V with truth as relativized to M, as in the question's use of φ^M.

Not stated here: absolute existence, which depends on a large-cardinal
assumption, and the κ⁺ obstruction, which the question gives as motivation.
The comparison concerns existence with the specified critical point.
The answer gives a measurable-cardinal ultrapower as a witness
(https://mathoverflow.net/a/289878).

Finite control in Lean: with membership interpreted by < on Fin 2,
a singleton conjunction of the formula asserting that a parameter has a
predecessor holds at 1 and fails at 0, as direct enumeration predicts.
-/
theorem main :
    ∀ κ : Cardinal.{u}, HasEmbedding κ Cardinal.aleph0 → HasEmbedding κ κ := by
  sorry

end OMA.S_mo_289876
