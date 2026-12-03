import Mathlib

/-!
# Upward confluence in the interaction calculus

Source: https://mathoverflow.net/questions/303045

The question asks for two configurations of an interaction system with a common reduct
and no common predecessor under zero or more reduction steps.

Formalization notes:
* The finite signature has `n` agent symbols and assigns an arity to each. Terms are
  wire names or agents with exactly the prescribed number of arguments. A configuration
  has an ordered interface and a list of equations, with at most two occurrences of
  each wire name.
* An interaction system has at most one rule for each unordered pair of agents. A rule
  is stored in one orientation and lists the terms wired to its auxiliary ports.
  Each name used by a rule
  occurs exactly twice. Application freshens the rule names before replacing an active
  pair with the corresponding port equations.
* Indirection replaces the other occurrence of the name from a binding equation by its
  right-hand term. This applies in the interface or in another equation, at any depth.
  Equation permutation, reversal, and fresh renaming of bound names represent the
  structural identifications on configurations. These moves are included in the
  reflexive transitive closure, which gives reduction modulo those identifications.
* `main` asks for the requested configurations in some interaction system. Upward
  confluence for other choices of rules is compatible with this existential claim.
-/

namespace OMA.S_mo_303045

open Function

variable {α : Type} {arity : α → ℕ}

inductive Term (arity : α → ℕ) where
  | var (name : ℕ)
  | agent (label : α) (args : Fin (arity label) → Term arity)

def Term.names (x : ℕ) : Term arity → ℕ
  | .var y => if x = y then 1 else 0
  | .agent _ args => ∑ i, (args i).names x

def Term.rename (ρ : ℕ → ℕ) : Term arity → Term arity
  | .var x => .var (ρ x)
  | .agent a args => .agent a (fun i => (args i).rename ρ)

inductive Term.SubstOnce (x : ℕ) (u : Term arity) : Term arity → Term arity → Prop where
  | here : SubstOnce x u (.var x) u
  | down {a : α} {args : Fin (arity a) → Term arity} {i : Fin (arity a)} {t : Term arity}
      (h : SubstOnce x u (args i) t) :
      SubstOnce x u (.agent a args) (.agent a (Function.update args i t))

structure Config (arity : α → ℕ) where
  interface : List (Term arity)
  equations : List (Term arity × Term arity)

def Config.names (c : Config arity) (x : ℕ) : ℕ :=
  (c.interface.map (Term.names x)).sum +
    (c.equations.map (fun e => e.1.names x + e.2.names x)).sum

def Config.Linear (c : Config arity) : Prop := ∀ x, c.names x ≤ 2

def Config.rename (c : Config arity) (ρ : ℕ → ℕ) : Config arity :=
  ⟨c.interface.map (Term.rename ρ), c.equations.map (fun e => (e.1.rename ρ, e.2.rename ρ))⟩

structure Pattern (a b : α) (arity : α → ℕ) where
  left : Fin (arity a) → Term arity
  right : Fin (arity b) → Term arity

def Pattern.names {a b : α} (p : Pattern a b arity) (x : ℕ) : ℕ :=
  (∑ i, (p.left i).names x) + ∑ i, (p.right i).names x

structure System (arity : α → ℕ) where
  rule : (a b : α) → Option (Pattern a b arity)
  uniqueOrientation : ∀ a b, a ≠ b → (rule a b).isSome → rule b a = none
  linear : ∀ a b p, rule a b = some p → ∀ x, p.names x = 0 ∨ p.names x = 2

inductive Move (S : System arity) : Config arity → Config arity → Prop where
  | permute {I E E'} (h : E.Perm E') : Move S ⟨I, E⟩ ⟨I, E'⟩
  | flipEq {I E t u} : Move S ⟨I, (t, u) :: E⟩ ⟨I, (u, t) :: E⟩
  | rename {c : Config arity} {x y : ℕ} (hx : c.names x = 2) (hy : c.names y = 0) :
      Move S c (c.rename (Equiv.swap x y))
  | collect {I J E x u t t'} (h : Term.SubstOnce x u t t') :
      Move S ⟨I ++ t :: J, (.var x, u) :: E⟩ ⟨I ++ t' :: J, E⟩
  | indirect {I E x u t t' r} (h : Term.SubstOnce x u t t') :
      Move S ⟨I, (.var x, u) :: (t, r) :: E⟩ ⟨I, (t', r) :: E⟩
  | interact {I E a b} {args : Fin (arity a) → Term arity}
      {args' : Fin (arity b) → Term arity} {p : Pattern a b arity}
      (h : S.rule a b = some p) (ρ : ℕ ≃ ℕ)
      (fresh : ∀ x, p.names x ≠ 0 →
        (Config.mk I ((.agent a args, .agent b args') :: E)).names (ρ x) = 0) :
      Move S ⟨I, (.agent a args, .agent b args') :: E⟩
        ⟨I, List.ofFn (fun i => (args i, (p.left i).rename ρ)) ++
          List.ofFn (fun i => (args' i, (p.right i).rename ρ)) ++ E⟩

def Reaches (S : System arity) (c d : Config arity) : Prop :=
  Relation.ReflTransGen (fun s t => Move S s t ∧ s.Linear ∧ t.Linear) c d

theorem main : ∃ (n : ℕ) (arity : Fin n → ℕ) (S : System arity) (c₁ c₂ c : Config arity),
    c₁.Linear ∧ c₂.Linear ∧ c.Linear ∧ Reaches S c₁ c ∧ Reaches S c₂ c ∧
      ¬ ∃ d : Config arity, d.Linear ∧ Reaches S d c₁ ∧ Reaches S d c₂ := by
  sorry

end OMA.S_mo_303045
