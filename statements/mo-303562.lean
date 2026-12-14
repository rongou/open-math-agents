import Mathlib.Data.Set.Basic

/-!
# Analytical comprehension implies full comprehension in second-order arithmetic

Source: https://mathoverflow.net/questions/303562
Credit: @yhay81

The question asks whether comprehension for formulas in the analytical
hierarchy (all second-order quantifiers in front of an arithmetical body)
implies comprehension for all formulas of second-order arithmetic, without
using countable choice. As noted in the comment, the answer is yes: every
first-order quantifier can be simulated by a second-order quantifier over
singleton sets, allowing all second-order quantifiers to be pulled to the
front.

We formalize the syntax and semantics of second-order arithmetic (with de
Bruijn indices for first-order and second-order variables), define
`IsArithmetical` (no second-order quantifiers) and `IsAnalytical` (a block of
second-order quantifiers in front of an arithmetical matrix), and prove that
over any second-order domain `M : Set (Set ℕ)` containing all singletons:
1. Every formula `φ` is equivalent over `M` to an analytical formula `ψ`.
2. Comprehension for analytical formulas (`SatisfiesComp M IsAnalytical`)
   implies comprehension for all formulas (`SatisfiesComp M (fun _ => True)`).
-/

namespace OMA.S_mo_303562

/-- First-order terms in the language of second-order arithmetic. -/
inductive Term : Type
  | var : ℕ → Term
  | zero : Term
  | succ : Term → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term

/-- Evaluate a first-order term under a first-order variable assignment. -/
def evalTerm (ρN : ℕ → ℕ) : Term → ℕ
  | Term.var k => ρN k
  | Term.zero => 0
  | Term.succ t => evalTerm ρN t + 1
  | Term.add t₁ t₂ => evalTerm ρN t₁ + evalTerm ρN t₂
  | Term.mul t₁ t₂ => evalTerm ρN t₁ * evalTerm ρN t₂

/-- Formulas of second-order arithmetic with de Bruijn indices for first-order
and second-order variables. -/
inductive Formula : Type
  | eq : Term → Term → Formula
  | mem : Term → ℕ → Formula
  | neg : Formula → Formula
  | and : Formula → Formula → Formula
  | exNat : Formula → Formula
  | exSet : Formula → Formula
  | allSet : Formula → Formula

/-- Prepend a value at de Bruijn index 0. -/
def consEnv {α : Type} (x : α) (ρ : ℕ → α) : ℕ → α
  | 0 => x
  | k + 1 => ρ k

/-- Standard semantics of second-order arithmetic in a model `(ℕ, M)` where
second-order quantifiers range over `M : Set (Set ℕ)`. -/
def eval (M : Set (Set ℕ)) : Formula → (ℕ → ℕ) → (ℕ → Set ℕ) → Prop
  | Formula.eq t₁ t₂, ρN, _ => evalTerm ρN t₁ = evalTerm ρN t₂
  | Formula.mem t X, ρN, ρS => evalTerm ρN t ∈ ρS X
  | Formula.neg φ, ρN, ρS => ¬ eval M φ ρN ρS
  | Formula.and φ ψ, ρN, ρS => eval M φ ρN ρS ∧ eval M ψ ρN ρS
  | Formula.exNat φ, ρN, ρS => ∃ n : ℕ, eval M φ (consEnv n ρN) ρS
  | Formula.exSet φ, ρN, ρS => ∃ S ∈ M, eval M φ ρN (consEnv S ρS)
  | Formula.allSet φ, ρN, ρS => ∀ S ∈ M, eval M φ ρN (consEnv S ρS)

/-- Arithmetical formulas: no second-order quantifiers. -/
inductive IsArithmetical : Formula → Prop
  | eq (t₁ t₂ : Term) : IsArithmetical (Formula.eq t₁ t₂)
  | mem (t : Term) (X : ℕ) : IsArithmetical (Formula.mem t X)
  | neg {φ : Formula} : IsArithmetical φ → IsArithmetical (Formula.neg φ)
  | and {φ ψ : Formula} : IsArithmetical φ → IsArithmetical ψ → IsArithmetical (Formula.and φ ψ)
  | exNat {φ : Formula} : IsArithmetical φ → IsArithmetical (Formula.exNat φ)

/-- Analytical formulas: a block of second-order quantifiers in front of an
arithmetical formula. -/
inductive IsAnalytical : Formula → Prop
  | arith {φ : Formula} : IsArithmetical φ → IsAnalytical φ
  | exSet {φ : Formula} : IsAnalytical φ → IsAnalytical (Formula.exSet φ)
  | allSet {φ : Formula} : IsAnalytical φ → IsAnalytical (Formula.allSet φ)

/-- Comprehension schema for a class `P` of formulas in a model `(ℕ, M)`. -/
def SatisfiesComp (M : Set (Set ℕ)) (P : Formula → Prop) : Prop :=
  ∀ (φ : Formula), P φ →
    ∀ (ρN : ℕ → ℕ) (ρS : ℕ → Set ℕ),
      (∀ k : ℕ, ρS k ∈ M) →
      {n : ℕ | eval M φ (consEnv n ρN) ρS} ∈ M

theorem main :
    ∀ (M : Set (Set ℕ)),
      (∀ n : ℕ, ({n} : Set ℕ) ∈ M) →
      (∀ φ : Formula, ∃ ψ : Formula, IsAnalytical ψ ∧
        ∀ (ρN : ℕ → ℕ) (ρS : ℕ → Set ℕ),
          (∀ k : ℕ, ρS k ∈ M) → (eval M φ ρN ρS ↔ eval M ψ ρN ρS)) ∧
      (SatisfiesComp M IsAnalytical → SatisfiesComp M (fun _ => True)) := by
  sorry

end OMA.S_mo_303562
