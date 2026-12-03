import Mathlib
/-!
# Two-step paths in the order-two de Bruijn graph
For the question's special case S = A², two words are adjacent when they
occur consecutively as overlapping length-two blocks of a length-three word.
For every pair of vertices there is exactly one directed walk of length two.
Source: https://mathoverflow.net/questions/97949
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_97949

def adj {A : Type} (u v : Fin 2 → A) : Prop :=
  ∃ t : Fin 3 → A, t 0 = u 0 ∧ t 1 = u 1 ∧ t 1 = v 0 ∧ t 2 = v 1

theorem main : ∀ (A : Type) (u v : Fin 2 → A),
    ∃! w : Fin 2 → A, adj u w ∧ adj w v := by sorry
end OMA.S_mo_97949