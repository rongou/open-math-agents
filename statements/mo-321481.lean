import Mathlib.Topology.Basic

/-!
# 3 questions around the Stone space of the free $\sigma$-algebra on $\omega_1$ free generators

Source: https://mathoverflow.net/questions/321481 (question body, item (ii)).

Item (ii) of the question recalls the regular closed algebra of a topological space $X$
(whose Stone space is the absolute / Gleason cover $E X$).

We formalize the Boolean algebra structure on the family of regular closed subsets
`RegClosed X := {F : Set X // closure (interior F) = F}` of any topological space $X$:
there exists a `BooleanAlgebra (RegClosed X)` instance whose order is set inclusion `⊆`,
with bottom `∅`, top `Set.univ`, join `A ∪ B`, meet `closure (interior (A ∩ B))`, and
complement `closure Aᶜ`.

Conventions: regular closed subsets are `RegClosed X := {F : Set X // closure (interior F) = F}`
ordered by inclusion `A.1 ⊆ B.1`.

Credit: @yhay81

Not stated here: the Stone space $Y$ of the free $\sigma$-algebra on $\omega_1$ generators
and the open characterization questions (1)-(3) in the thread.
-/

namespace OMA.S_mo_321481

def RegClosed (X : Type) [TopologicalSpace X] : Type :=
  {F : Set X // closure (interior F) = F}

theorem main :
    ∀ (X : Type) [TopologicalSpace X],
      ∃ inst : BooleanAlgebra (RegClosed X),
        (∀ A B : RegClosed X, @LE.le _ inst.toLE A B ↔ A.1 ⊆ B.1) ∧
        ((@Bot.bot _ inst.toBot).1 = (∅ : Set X)) ∧
        ((@Top.top _ inst.toTop).1 = (Set.univ : Set X)) ∧
        (∀ A B : RegClosed X, (@Max.max _ inst.toMax A B).1 = A.1 ∪ B.1) ∧
        (∀ A B : RegClosed X, (@Min.min _ inst.toMin A B).1 = closure (interior (A.1 ∩ B.1))) ∧
        (∀ A : RegClosed X, (@Compl.compl _ inst.toCompl A).1 = closure (A.1ᶜ)) := by
  sorry

end OMA.S_mo_321481
