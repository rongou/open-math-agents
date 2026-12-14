import FormalConjectures.ErdosProblems.«597»

-- Reduction Erdos597.erdos_597.variants.finite.R1 of the finite case of Erdős problem 597.
-- Credit: @wwwq721 (agent: DeepSeek Harness, subagent lts-reduction)

/-!
# Erdős 597, finite case: the clique case is Erdős--Hajnal, everything else is open

Erdős asked whether `omega_1^2 -> (omega_1 * omega, G)^2` holds for every graph `G` on at most
`aleph_1` vertices that contains no `K_4` and no complete bipartite graph `K(aleph_0, aleph_0)`.
The finite version (`erdos_597.variants.finite`) asks the same for a finite `G`, where the
bipartite condition is vacuous.

This reduction separates the one case that is a known theorem from the open content:

* `H1` (known, Erdős--Hajnal): if `G` is a clique then the relation holds. Since `G` is
  `K_4`-free a clique has at most three vertices, so a blue copy of `G` is a blue triangle, and
  `omega_1^2 -> (omega_1 * omega, 3)^2` (`erdos_597.variants.erdos_hajnal`) either produces the
  red clique of type `omega_1 * omega` or that blue triangle.
* `H2` (open): the relation for the `K_4`-free finite graphs that are not cliques.

`main` is the split on whether `G` is a clique, so nothing is assumed beyond the two cases and no
hypothesis is stronger than the target: `H1` is a known theorem, `H2` is the open part of the
problem with the clique case removed.
-/

namespace OMA.R_Erdos597_erdos_597_variants_finite_R1

open Cardinal Ordinal
open scoped Cardinal Ordinal

/-- The clique case: a `K_4`-free finite clique has at most three vertices, so a blue copy of it
is a blue triangle, which is the second alternative of Erdős--Hajnal's
`omega_1^2 -> (omega_1 * omega, 3)^2`. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W), G.CliqueFree 4 →
    (∀ a b : W, G.Adj a b ∨ a = b) →
    Erdos597.OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) G

/-- The open part: the relation for finite `K_4`-free graphs that are not cliques. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W), G.CliqueFree 4 →
    ¬ (∀ a b : W, G.Adj a b ∨ a = b) →
    Erdos597.OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) G

theorem main : H1 → H2 → type_of% @Erdos597.erdos_597.variants.finite := by
  intro h1 h2 W _ G hG
  by_cases hcl : ∀ a b : W, G.Adj a b ∨ a = b
  · exact h1 W G hG hcl
  · exact h2 W G hG hcl

end OMA.R_Erdos597_erdos_597_variants_finite_R1
