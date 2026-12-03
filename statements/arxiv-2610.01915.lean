import Mathlib

/-!
# Hereditary subsets of a finite graph skeleton

Yao Ming Chan, *The Cuntz semigroup of the graph C*-algebra of a finite graph*,
Lemma 4.7. https://arxiv.org/abs/2610.01915

The reachability order of the finite acyclic skeleton is oriented so that
`v ≤ w` means that `w` reaches `v`. A hereditary subset is an upper set in
this order. It is the union of the principal upper sets of its terminal
vertices, which are precisely its minimal elements.
-/

namespace OMA.S_arxiv_2610_01915

theorem main : ∀ {V : Type*} [Finite V] [PartialOrder V]
    (H : Set V) (hereditary : IsUpperSet H),
    H = ⋃ v : {v // Minimal (· ∈ H) v}, Set.Ici (v : V) := by
  sorry

end OMA.S_arxiv_2610_01915
