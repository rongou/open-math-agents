import Mathlib

/-!
# Finite-variable fragments of `Δ₀`-formulas

Source: https://mathoverflow.net/questions/263701
Credit: @futurum-dev

Question (MathOverflow 263701, 2017). "Consider sets definable in the usual structure of
arithmetic `(ℕ, 0, 1, +, ×)` by `Δ₀`-formulas, i.e., formulas with bounded quantifiers. […] Is
anything known about the finite variable hierarchy, in which formulas are stratified by the number
of (distinct) variables that occur? In particular, does it collapse or is it strict?"

`main` states the answer given on MathOverflow (https://mathoverflow.net/a/264081): the hierarchy
collapses.
There is a fixed `K` such that every set of natural numbers that is definable by a `Δ₀` formula
(with any number of variables) is already definable by a `Δ₀` formula in which at most `K`
distinct variables occur.

Conventions. Terms are built from variables, `0`, `1`, `+`, `·`; atomic formulas are equations
between terms (the language has no other relation symbol); bounded quantifiers are `∃ xᵢ ≤ t` with
`xᵢ` not occurring in the term `t`. Every variable occurrence counts, free or bound, and a
variable may be quantified again after it has been used, as usual in finite variable logics.
(The question's follow-up, about what happens when neither hierarchy collapses, has a
presupposition that this answer removes.)
-/

namespace OMA.S_mo_263701

/-- Terms of the language `(0, 1, +, ·)` of arithmetic in the variables `x₀, x₁, x₂, …`. -/
inductive Tm : Type
  | var : ℕ → Tm
  | zero : Tm
  | one : Tm
  | add : Tm → Tm → Tm
  | mul : Tm → Tm → Tm

/-- The value of a term in the standard model `ℕ` under an assignment `v` of the variables. -/
def Tm.eval : Tm → (ℕ → ℕ) → ℕ
  | .var i, v => v i
  | .zero, _ => 0
  | .one, _ => 1
  | .add s t, v => s.eval v + t.eval v
  | .mul s t, v => s.eval v * t.eval v

/-- The variables occurring in a term. -/
def Tm.vars : Tm → Finset ℕ
  | .var i => {i}
  | .zero => ∅
  | .one => ∅
  | .add s t => s.vars ∪ t.vars
  | .mul s t => s.vars ∪ t.vars

/-- `Δ₀` formulas: built from equations `s = t` between terms by negation, conjunction and the
bounded quantifier `∃ xᵢ ≤ t, φ`. Disjunction, implication and the bounded universal quantifier
`∀ xᵢ ≤ t, φ` are the usual abbreviations (`¬ ∃ xᵢ ≤ t, ¬ φ`), which use the same variables. -/
inductive Fm : Type
  | eq : Tm → Tm → Fm
  | neg : Fm → Fm
  | and : Fm → Fm → Fm
  | bex : ℕ → Tm → Fm → Fm

/-- Truth of a formula in `(ℕ, 0, 1, +, ·)` under an assignment `v` of the variables. -/
def Fm.Holds : Fm → (ℕ → ℕ) → Prop
  | .eq s t, v => s.eval v = t.eval v
  | .neg φ, v => ¬ φ.Holds v
  | .and φ ψ, v => φ.Holds v ∧ ψ.Holds v
  | .bex i t φ, v => ∃ m, m ≤ t.eval v ∧ φ.Holds (Function.update v i m)

/-- All the variables that occur in a formula, free or bound. -/
def Fm.vars : Fm → Finset ℕ
  | .eq s t => s.vars ∪ t.vars
  | .neg φ => φ.vars
  | .and φ ψ => φ.vars ∪ ψ.vars
  | .bex i t φ => insert i (t.vars ∪ φ.vars)

/-- Well-formedness of the bounded quantifiers: in `∃ xᵢ ≤ t, φ` the variable `xᵢ` does not occur
in the bound `t`. -/
def Fm.Proper : Fm → Prop
  | .eq _ _ => True
  | .neg φ => φ.Proper
  | .and φ ψ => φ.Proper ∧ ψ.Proper
  | .bex i t φ => i ∉ t.vars ∧ φ.Proper

/-- The set `S ⊆ ℕ` is defined, in the free variable `x₀`, by a `Δ₀` formula in which at most `k`
distinct variables occur: level `k` of the finite variable hierarchy. -/
def DefinableWith (k : ℕ) (S : Set ℕ) : Prop :=
  ∃ φ : Fm, φ.Proper ∧ φ.vars.card ≤ k ∧ ∀ v : ℕ → ℕ, φ.Holds v ↔ v 0 ∈ S

/-- The finite variable hierarchy of `Δ₀`-definable sets collapses to a fixed finite level. -/
theorem main :
    ∃ K : ℕ, ∀ S : Set ℕ, (∃ k : ℕ, DefinableWith k S) → DefinableWith K S := by
  sorry

end OMA.S_mo_263701
