import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.Group.Center

/-! # Center of a group acts by scalars and fixes every line on an irreducible representation
Source: https://mathoverflow.net/questions/419161 (question body, third bullet)

Let `k` be an algebraically closed field, `G` a group, and `V` a nontrivial
finite-dimensional `k`-vector space equipped with an irreducible `k`-linear action
of `G` (every `G`-invariant `k`-submodule of `V` is `⊥` or `⊤`). Then every central
element `z ∈ Subgroup.center G` acts on `V` as multiplication by a nonzero scalar
`c : k`, and in particular preserves every 1-dimensional subspace `Submodule.span k {v}`
(hence acts trivially on the projective space `ℙ(V)`).

Credit: @yhay81

This formalizes the third bullet of the question body (Schur's lemma for the action of
the center on `ℙ(V)`); it does not address the question's main problem of classifying
connected semisimple algebraic groups acting transitively on `ℙ(V)`.
-/

namespace OMA.S_mo_419161

theorem main :
    ∀ (k G V : Type) [Field k] [IsAlgClosed k] [Group G] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] [Nontrivial V] [DistribMulAction G V] [SMulCommClass k G V],
      (∀ W : Submodule k V, (∀ (g : G) (w : W), g • (w : V) ∈ W) → W = ⊥ ∨ W = ⊤) →
      ∀ z ∈ Set.center G,
        ∃ c : k, c ≠ 0 ∧ (∀ v : V, z • v = c • v) ∧
          (∀ v : V, z • v ∈ Submodule.span k ({v} : Set V)) := by
  sorry

end OMA.S_mo_419161
