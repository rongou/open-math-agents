import Mathlib
/-!
# The triangle-coloring constraints are 2-SAT
In the question, encode black by true and white by false. A man's triple
has at least two black balls exactly when all three pairwise positive
clauses hold; a woman's triple has at least two white balls exactly when
all three pairwise negative clauses hold. Thus the existence of the requested
coloring is exactly satisfiability of the explicitly displayed 2-CNF.
Source: https://mathoverflow.net/questions/375795
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_375795
abbrev Triple (V : Type) := V × V × V

def blackCount {V : Type} (b : V → Bool) (t : Triple V) : ℕ :=
  (b t.1).toNat + (b t.2.1).toNat + (b t.2.2).toNat

def feasible {V : Type} (M W : Set (Triple V)) (b : V → Bool) : Prop :=
  (∀ t ∈ M, 2 ≤ blackCount b t) ∧ (∀ t ∈ W, blackCount b t ≤ 1)

def cnf {V : Type} (M W : Set (Triple V)) (b : V → Bool) : Prop :=
  (∀ t ∈ M, (b t.1 || b t.2.1) = true ∧ (b t.1 || b t.2.2) = true ∧
               (b t.2.1 || b t.2.2) = true) ∧
  (∀ t ∈ W, (!b t.1 || !b t.2.1) = true ∧ (!b t.1 || !b t.2.2) = true ∧
               (!b t.2.1 || !b t.2.2) = true)

theorem main : ∀ (V : Type) (M W : Set (Triple V)),
  (∃ b : V → Bool, feasible M W b) ↔ ∃ b : V → Bool, cnf M W b := by sorry
end OMA.S_mo_375795