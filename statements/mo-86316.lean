import Mathlib

namespace OMA.S_mo_86316

/--
Title: How to argue about state transitions?
Source: https://mathoverflow.net/questions/86316

For a transition between state spaces, this gives the exact criterion for a
pre-state expression to be representable by a post-state expression.  The
interpretations `preEval` and `postEval` are the denotations of the two
expression languages; `complete` says that the post-state language can denote
any observable of the post-state.  Thus the result explicitly relates
expression values in the two states, rather than merely naming observables.
-/
theorem main : ∀ {α β γ P Q : Type} (preEval : P → α → γ)
    (postEval : Q → β → γ) [Inhabited γ]
    (complete : ∀ g : β → γ, ∃ q : Q, ∀ y, postEval q y = g y)
    (T : α → β) (p : P),
    (∃ q : Q, ∀ s, postEval q (T s) = preEval p s) ↔
      (∀ x y, T x = T y → preEval p x = preEval p y) := by
  sorry

end OMA.S_mo_86316
