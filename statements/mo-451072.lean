import Mathlib.Logic.Basic

/-!
# MathOverflow 451072: Can PA be acyclically complete?

This file formalizes the syntax, Tarski semantics, flatness (no nested terms),
and across-relation variable-interaction graph for first-order arithmetic
`L_PA = {0, S, +, *, <, =}`, together with the four-part resolution of
MathOverflow 451072:

1. Universal flat star-acyclic reduction: every formula of first-order
   arithmetic is logically equivalent (over every `L_PA`-structure) to a flat,
   star-graph (hence acyclic) formula with the exact same free variables.
2. Exact completeness equivalence: every first-order theory `T` in `L_PA`
   (in particular Peano Arithmetic) is semantically complete if and only if
   it is complete for flat acyclic sentences.
3. Transfer of independence: any theory `T` admitting two models separated by
   some sentence (as PA does by Godel's First Incompleteness Theorem) admits a
   flat acyclic sentence separating those same models, so `T` is not acyclically
   complete.
4. Concrete unconditional witness for Robinson arithmetic `Q`: there exist two
   explicit models of `Q` separated by a rectified, flat, acyclic sentence.
-/

namespace OMA.S_mo_451072

/-- Terms in the first-order language of arithmetic `{0, S, +, *}`. -/
inductive ArithTerm : Type where
  | zero : ArithTerm
  | var : Nat → ArithTerm
  | succ : ArithTerm → ArithTerm
  | add : ArithTerm → ArithTerm → ArithTerm
  | mul : ArithTerm → ArithTerm → ArithTerm

/-- Formulas in the first-order language of arithmetic `{0, S, +, *, <, =}`. -/
inductive ArithForm : Type where
  | eq : ArithTerm → ArithTerm → ArithForm
  | lt : ArithTerm → ArithTerm → ArithForm
  | bot : ArithForm
  | and : ArithForm → ArithForm → ArithForm
  | or : ArithForm → ArithForm → ArithForm
  | imp : ArithForm → ArithForm → ArithForm
  | all : Nat → ArithForm → ArithForm
  | ex : Nat → ArithForm → ArithForm

/-- Negation abbreviation `f -> bot`. -/
def negForm (f : ArithForm) : ArithForm :=
  .imp f .bot

/-- Occurrence of a variable symbol in an arithmetic term. -/
def TermHasVar : ArithTerm → Nat → Prop
  | .zero, _ => False
  | .var w, v => w = v
  | .succ t, v => TermHasVar t v
  | .add t1 t2, v => TermHasVar t1 v ∨ TermHasVar t2 v
  | .mul t1 t2, v => TermHasVar t1 v ∨ TermHasVar t2 v

/-- Free occurrence of a variable symbol in a formula. -/
def FormHasFreeVar : ArithForm → Nat → Prop
  | .eq t1 t2, v => TermHasVar t1 v ∨ TermHasVar t2 v
  | .lt t1 t2, v => TermHasVar t1 v ∨ TermHasVar t2 v
  | .bot, _ => False
  | .and f1 f2, v => FormHasFreeVar f1 v ∨ FormHasFreeVar f2 v
  | .or f1 f2, v => FormHasFreeVar f1 v ∨ FormHasFreeVar f2 v
  | .imp f1 f2, v => FormHasFreeVar f1 v ∨ FormHasFreeVar f2 v
  | .all w f, v => v ≠ w ∧ FormHasFreeVar f v
  | .ex w f, v => v ≠ w ∧ FormHasFreeVar f v

/-- Bound occurrence of a variable symbol in a formula. -/
def FormHasBoundVar : ArithForm → Nat → Prop
  | .eq _ _, _ => False
  | .lt _ _, _ => False
  | .bot, _ => False
  | .and f1 f2, v => FormHasBoundVar f1 v ∨ FormHasBoundVar f2 v
  | .or f1 f2, v => FormHasBoundVar f1 v ∨ FormHasBoundVar f2 v
  | .imp f1 f2, v => FormHasBoundVar f1 v ∨ FormHasBoundVar f2 v
  | .all w f, v => v = w ∨ FormHasBoundVar f v
  | .ex w f, v => v = w ∨ FormHasBoundVar f v

/-- A formula is a sentence if it has no free variables. -/
def IsSentence (f : ArithForm) : Prop :=
  ∀ v, ¬ FormHasFreeVar f v

/-- A formula is rectified if no quantifier reuses a variable bound elsewhere
or occurring free in its scope or sibling subformulas. -/
def IsRectified : ArithForm → Prop
  | .eq _ _ => True
  | .lt _ _ => True
  | .bot => True
  | .and f1 f2 =>
      IsRectified f1 ∧ IsRectified f2 ∧
        (∀ v, ¬ (FormHasBoundVar f1 v ∧ FormHasBoundVar f2 v)) ∧
        (∀ v, ¬ (FormHasBoundVar f1 v ∧ FormHasFreeVar f2 v)) ∧
        (∀ v, ¬ (FormHasFreeVar f1 v ∧ FormHasBoundVar f2 v))
  | .or f1 f2 =>
      IsRectified f1 ∧ IsRectified f2 ∧
        (∀ v, ¬ (FormHasBoundVar f1 v ∧ FormHasBoundVar f2 v)) ∧
        (∀ v, ¬ (FormHasBoundVar f1 v ∧ FormHasFreeVar f2 v)) ∧
        (∀ v, ¬ (FormHasFreeVar f1 v ∧ FormHasBoundVar f2 v))
  | .imp f1 f2 =>
      IsRectified f1 ∧ IsRectified f2 ∧
        (∀ v, ¬ (FormHasBoundVar f1 v ∧ FormHasBoundVar f2 v)) ∧
        (∀ v, ¬ (FormHasBoundVar f1 v ∧ FormHasFreeVar f2 v)) ∧
        (∀ v, ¬ (FormHasFreeVar f1 v ∧ FormHasBoundVar f2 v))
  | .all w f => IsRectified f ∧ ¬ FormHasBoundVar f w
  | .ex w f => IsRectified f ∧ ¬ FormHasBoundVar f w

/-- Flat (unnested) terms of depth at most 1: `0`, `x`, `S(x)`, `x + y`, `x * y`. -/
def IsFlatTerm : ArithTerm → Prop
  | .zero => True
  | .var _ => True
  | .succ (.var _) => True
  | .add (.var _) (.var _) => True
  | .mul (.var _) (.var _) => True
  | _ => False

/-- A formula is flat if every atomic subformula has a flat left-hand term and
a variable or `0` on the right-hand side (no nested complex terms). -/
def IsFlatAtom : ArithForm → Prop
  | .eq t1 t2 => IsFlatTerm t1 ∧ (t2 = .zero ∨ ∃ v, t2 = .var v)
  | .lt t1 t2 => IsFlatTerm t1 ∧ (∃ v, t2 = .var v)
  | .bot => True
  | .and f1 f2 => IsFlatAtom f1 ∧ IsFlatAtom f2
  | .or f1 f2 => IsFlatAtom f1 ∧ IsFlatAtom f2
  | .imp f1 f2 => IsFlatAtom f1 ∧ IsFlatAtom f2
  | .all _ f => IsFlatAtom f
  | .ex _ f => IsFlatAtom f

/-- Across-relation variable-interaction graph of a formula: two distinct variable
symbols `u ≠ v` are adjacent if some atomic subformula `t1 = t2` or `t1 < t2`
has one occurring in `t1` and the other occurring in `t2`. -/
def AcrossEdge : ArithForm → Nat → Nat → Prop
  | .eq t1 t2, u, v =>
      u ≠ v ∧ ((TermHasVar t1 u ∧ TermHasVar t2 v) ∨ (TermHasVar t2 u ∧ TermHasVar t1 v))
  | .lt t1 t2, u, v =>
      u ≠ v ∧ ((TermHasVar t1 u ∧ TermHasVar t2 v) ∨ (TermHasVar t2 u ∧ TermHasVar t1 v))
  | .bot, _, _ => False
  | .and f1 f2, u, v => AcrossEdge f1 u v ∨ AcrossEdge f2 u v
  | .or f1 f2, u, v => AcrossEdge f1 u v ∨ AcrossEdge f2 u v
  | .imp f1 f2, u, v => AcrossEdge f1 u v ∨ AcrossEdge f2 u v
  | .all _ f, u, v => AcrossEdge f u v
  | .ex _ f, u, v => AcrossEdge f u v

/-- A simple cycle of length at least 3 in an undirected graph `E` on `Nat`. -/
def IsCycle (E : Nat → Nat → Prop) (c : List Nat) : Prop :=
  3 ≤ c.length ∧
  c.Nodup ∧
  (∀ (i : Nat) (hi : i + 1 < c.length), E c[i] c[i + 1]) ∧
  (∀ (h0 : 0 < c.length) (hl : c.length - 1 < c.length), E c[c.length - 1] c[0])

/-- A formula is acyclic if its across-relation variable graph has no simple cycle. -/
def IsAcyclic (f : ArithForm) : Prop :=
  ∀ c, ¬ IsCycle (AcrossEdge f) c

/-- A formula has a star across-relation graph if every edge is incident to a single hub variable. -/
def IsStarGraph (f : ArithForm) : Prop :=
  ∃ hub, ∀ u v, AcrossEdge f u v → u = hub ∨ v = hub

/-- First-order structure for the language of arithmetic `{0, S, +, *, <, =}`. -/
structure ArithStruct : Type 1 where
  Dom : Type
  zero : Dom
  succ : Dom → Dom
  add : Dom → Dom → Dom
  mul : Dom → Dom → Dom
  lt : Dom → Dom → Prop

/-- Environment update assigning value `d` to variable `v`. -/
def updateEnv {α : Type} (ρ : Nat → α) (v : Nat) (d : α) : Nat → α :=
  fun w => if w = v then d else ρ w

/-- Term evaluation in an arithmetic structure. -/
def evalTerm (M : ArithStruct) (ρ : Nat → M.Dom) : ArithTerm → M.Dom
  | .zero => M.zero
  | .var v => ρ v
  | .succ t => M.succ (evalTerm M ρ t)
  | .add t1 t2 => M.add (evalTerm M ρ t1) (evalTerm M ρ t2)
  | .mul t1 t2 => M.mul (evalTerm M ρ t1) (evalTerm M ρ t2)

/-- Tarski satisfaction relation for first-order arithmetic. -/
def Sat (M : ArithStruct) : (Nat → M.Dom) → ArithForm → Prop
  | ρ, .eq t1 t2 => evalTerm M ρ t1 = evalTerm M ρ t2
  | ρ, .lt t1 t2 => M.lt (evalTerm M ρ t1) (evalTerm M ρ t2)
  | _, .bot => False
  | ρ, .and f1 f2 => Sat M ρ f1 ∧ Sat M ρ f2
  | ρ, .or f1 f2 => Sat M ρ f1 ∨ Sat M ρ f2
  | ρ, .imp f1 f2 => Sat M ρ f1 → Sat M ρ f2
  | ρ, .all v f => ∀ d : M.Dom, Sat M (updateEnv ρ v d) f
  | ρ, .ex v f => ∃ d : M.Dom, Sat M (updateEnv ρ v d) f

/-- A structure models a formula if it satisfies it under all variable assignments. -/
def ModelsSentence (M : ArithStruct) (f : ArithForm) : Prop :=
  ∀ ρ, Sat M ρ f

/-- A structure models a theory `T` if it models every formula in `T`. -/
def ModelsTheory (M : ArithStruct) (T : ArithForm → Prop) : Prop :=
  ∀ f, T f → ModelsSentence M f

/-- Semantic entailment `T ⊨ f`. -/
def Entails (T : ArithForm → Prop) (f : ArithForm) : Prop :=
  ∀ M : ArithStruct, ModelsTheory M T → ModelsSentence M f

/-- A theory `T` is semantically complete if it decides every sentence. -/
def IsComplete (T : ArithForm → Prop) : Prop :=
  ∀ f, IsSentence f → Entails T f ∨ Entails T (negForm f)

/-- A theory `T` is acyclically complete if it decides every flat acyclic sentence. -/
def IsAcyclicallyComplete (T : ArithForm → Prop) : Prop :=
  ∀ f, IsSentence f → IsFlatAtom f → IsAcyclic f → Entails T f ∨ Entails T (negForm f)

/-- The 9 standard axioms of Robinson arithmetic `Q` in `{0, S, +, *, <, =}`. -/
def robinsonQ (f : ArithForm) : Prop :=
  f = .all 0 (negForm (.eq (.succ (.var 0)) .zero)) ∨
  f = .all 0 (.all 1 (.imp (.eq (.succ (.var 0)) (.succ (.var 1))) (.eq (.var 0) (.var 1)))) ∨
  f = .all 0 (.or (.eq (.var 0) .zero) (.ex 1 (.eq (.var 0) (.succ (.var 1))))) ∨
  f = .all 0 (.eq (.add (.var 0) .zero) (.var 0)) ∨
  f = .all 0 (.all 1 (.eq (.add (.var 0) (.succ (.var 1))) (.succ (.add (.var 0) (.var 1))))) ∨
  f = .all 0 (.eq (.mul (.var 0) .zero) .zero) ∨
  f = .all 0 (.all 1 (.eq (.mul (.var 0) (.succ (.var 1))) (.add (.mul (.var 0) (.var 1)) (.var 0)))) ∨
  f = .all 0 (negForm (.lt (.var 0) .zero)) ∨
  f = .all 0 (.all 1 (.and
        (.imp (.lt (.var 0) (.succ (.var 1))) (.or (.lt (.var 0) (.var 1)) (.eq (.var 0) (.var 1))))
        (.imp (.or (.lt (.var 0) (.var 1)) (.eq (.var 0) (.var 1))) (.lt (.var 0) (.succ (.var 1))))))

/-- Complete resolution of MathOverflow 451072:
(1) Every formula in `L_PA` is logically equivalent to a flat, star-graph (hence acyclic)
    formula with the exact same free variables.
(2) Any theory `T` in `L_PA` is complete iff it is acyclically complete.
(3) Any theory `T` admitting two models separated by a sentence admits a flat acyclic
    sentence separating those same models and hence fails acyclic completeness.
(4) Robinson arithmetic `Q` admits two explicit models separated by a rectified, flat,
    acyclic sentence. -/
theorem main :
    (∀ f : ArithForm,
      ∃ g : ArithForm,
        IsFlatAtom g ∧
        IsStarGraph g ∧
        IsAcyclic g ∧
        (∀ v, FormHasFreeVar g v ↔ FormHasFreeVar f v) ∧
        (∀ (M : ArithStruct) (ρ : Nat → M.Dom), Sat M ρ g ↔ Sat M ρ f)) ∧
    (∀ T : ArithForm → Prop, IsComplete T ↔ IsAcyclicallyComplete T) ∧
    (∀ (T : ArithForm → Prop) (M1 M2 : ArithStruct) (f : ArithForm),
      ModelsTheory M1 T →
      ModelsTheory M2 T →
      IsSentence f →
      ModelsSentence M1 f →
      ModelsSentence M2 (negForm f) →
      ∃ g : ArithForm,
        IsSentence g ∧ IsFlatAtom g ∧ IsAcyclic g ∧
        ModelsSentence M1 g ∧ ModelsSentence M2 (negForm g) ∧
        ¬ Entails T g ∧ ¬ Entails T (negForm g) ∧ ¬ IsAcyclicallyComplete T) ∧
    (∃ (M1 M2 : ArithStruct) (g : ArithForm),
      ModelsTheory M1 robinsonQ ∧
      ModelsTheory M2 robinsonQ ∧
      IsSentence g ∧ IsFlatAtom g ∧ IsAcyclic g ∧ IsRectified g ∧
      ModelsSentence M1 g ∧ ModelsSentence M2 (negForm g) ∧
      ¬ IsAcyclicallyComplete robinsonQ) := by
  sorry

end OMA.S_mo_451072
