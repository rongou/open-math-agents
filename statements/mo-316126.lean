import Mathlib

namespace OMA.S_mo_316126

/-- A quandle is a type equipped with two binary operations `op` (`⋆`) and `invOp` (`⋆̄`)
satisfying idempotence (Q1), right-invertibility (Q2), and right self-distributivity (Q3). -/
structure Quandle (Q : Type) where
  op : Q → Q → Q
  invOp : Q → Q → Q
  q1 : ∀ a : Q, op a a = a
  q2_left : ∀ a b : Q, invOp (op a b) b = a
  q2_right : ∀ a b : Q, op (invOp a b) b = a
  q3 : ∀ a b c : Q, op (op a b) c = op (op a c) (op b c)

/-- A single undirected combinatorial arrow step in a quandle `Q`:
either `a ⋆ b = c` or `a ⋆̄ b = c` for some `b : Q`. -/
def ArrowStep {Q : Type} (q : Quandle Q) (a c : Q) : Prop :=
  (∃ b : Q, q.op a b = c) ∨ (∃ b : Q, q.invOp a b = c)

/-- Combinatorial path connectivity in a quandle `Q`: reflexive-transitive closure
of `ArrowStep`. -/
def PathConnected {Q : Type} (q : Quandle Q) (a c : Q) : Prop :=
  Relation.ReflTransGen (ArrowStep q) a c

/-- For any group `G`, conjugation `a ⋆ b = b⁻¹ * a * b` and `a ⋆̄ b = b * a * b⁻¹`
defines a quandle structure on `G`, and two elements of `G` are connected by a
combinatorial path in this quandle if and only if they are conjugate in `G`. -/
theorem main :
    ∀ (G : Type) [Group G],
      ∃ q : Quandle G,
        (∀ a b : G, q.op a b = b⁻¹ * a * b) ∧
        (∀ a b : G, q.invOp a b = b * a * b⁻¹) ∧
        (∀ a c : G, PathConnected q a c ↔ IsConj a c) := by sorry

end OMA.S_mo_316126
