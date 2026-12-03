import Mathlib

/-!
# Refining an intersection–union move through an intermediate segment

Kei Yuen Chan, *Construction of simple quotients of Bernstein-Zelevinsky derivatives and
highest derivative multisegments III: properties of minimal sequences*, Lemma 8.3.
https://arxiv.org/abs/2601.00674

Fix the cuspidal line and describe its segments by integer endpoints. For two linked
segments and an intermediate segment linked to either of them, the order places the
elementary move involving the intermediate segment between the move on the original
pair and the original triple. Empty intersections contribute no segment.
-/

namespace OMA.S_arxiv_2601_00674

abbrev Multisegment := Multiset (ℤ × ℤ)

def seg (a b : ℤ) : Multisegment := if a ≤ b then {(a, b)} else 0

def LinkedBefore (a b c d : ℤ) : Prop := a < c ∧ c ≤ b + 1 ∧ b < d

def merged (a b c d : ℤ) : Multisegment := seg a d + seg c b

inductive Step : Multisegment → Multisegment → Prop
  | merge (a b c d : ℤ) (rest : Multisegment) (linked : LinkedBefore a b c d) :
      Step (seg a b + seg c d + rest) (merged a b c d + rest)

def Below (m n : Multisegment) : Prop := Relation.ReflTransGen Step n m

theorem main : ∀ (a b c d e f : ℤ), LinkedBefore a b c d →
    a ≤ e → e ≤ c → b ≤ f → f ≤ d →
    (LinkedBefore a b e f →
      Below (merged a b c d + seg e f) (merged a b e f + seg c d) ∧
      Below (merged a b e f + seg c d) (seg a b + seg c d + seg e f)) ∧
    (LinkedBefore e f c d →
      Below (merged a b c d + seg e f) (merged e f c d + seg a b) ∧
      Below (merged e f c d + seg a b) (seg a b + seg c d + seg e f)) := by
  sorry

end OMA.S_arxiv_2601_00674
