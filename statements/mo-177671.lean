import Mathlib

namespace OMA.S_mo_177671

inductive Term where
  | var : ℕ → Term
  | one : Term
  | mul : Term → Term → Term
  | inv : Term → Term

def Term.eval {G : Type} [Group G] (v : ℕ → G) : Term → G
  | .var n => v n
  | .one => 1
  | .mul a b => a.eval v * b.eval v
  | .inv a => (a.eval v)⁻¹

abbrev Equation := Term × Term

def Equation.Holds {G : Type} [Group G] (v : ℕ → G) (e : Equation) : Prop :=
  e.1.eval v = e.2.eval v

structure Clause where
  equations : List Equation
  inequalities : List Equation

def Clause.Models (G : Type) [Group G] (c : Clause) : Prop :=
  ∀ v : ℕ → G, (∃ e ∈ c.equations, e.Holds v) ∨
    (∃ e ∈ c.inequalities, ¬ e.Holds v)

def Clause.SourceHorn (c : Clause) : Prop := c.inequalities.length ≤ 1

def ctClause : Clause :=
  { equations := [(.var 0, .one),
      (.mul (.var 1) (.var 2), .mul (.var 2) (.var 1))]
    inequalities := [(.mul (.var 0) (.var 1), .mul (.var 1) (.var 0)),
      (.mul (.var 0) (.var 2), .mul (.var 2) (.var 0))] }

/-- The centralizer of every nonidentity element is commutative. These are
commutative-transitive (CT) groups. -/
def CT (G : Type) [Group G] : Prop :=
  ∀ x : G, x ≠ 1 → ∀ y z : G,
    x * y = y * x → x * z = z * x → y * z = z * y

def Abelian (G : Type) [Group G] : Prop := ∀ x y : G, x * y = y * x

/--
Title: Is there any research of universal algebras axiomatized by non-Horn clauses?
Source: https://mathoverflow.net/questions/177671

An example, respecting the source's convention (at most one inequality), is the
class of commutative-transitive groups. Relative to the group identities it is
axiomatized by the clause
x=1 ∨ xy≠yx ∨ xz≠zx ∨ yz=zy.
This clause has two inequalities, hence is non-Horn in the stated convention.
The characterization is uniform over all groups, not just a finite example.
A structural property of the class: a product of two nontrivial groups is CT
exactly when both factors are abelian. No claim that the class has no alternative
Horn axiomatization under the source's unusual convention is made.
-/
theorem main :
    ¬ ctClause.SourceHorn ∧
    (∀ (G : Type) [Group G], ctClause.Models G ↔ CT G) ∧
    (∀ (G : Type) [Group G], Abelian G → CT G) ∧
    (∀ (G H : Type) [Group G] [Group H] [Nontrivial G] [Nontrivial H],
      CT (G × H) ↔ Abelian G ∧ Abelian H) := by
  sorry

end OMA.S_mo_177671
