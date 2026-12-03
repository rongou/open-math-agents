import FormalConjectures.ErdosProblems.«151»
import Mathlib

/-!
# Erdős 151, four-clique-free variant: the triangle-free case is discharged

Split the target into two cases. If `G` is triangle-free (`CliqueFree 3`) the bound
`tau(G) ≤ n - H n` is the already-known triangle-free comparison; its short proof is
reproduced below, so no hypothesis is needed for this case. The remaining case is a
`K4`-free graph that contains a triangle.

The proof of the triangle-free case is the standard complement argument: take an
independent set of size `H n`; if a maximal clique of size at least two avoided its
complement, two of its vertices would lie in the independent set and be adjacent.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R4

/-- The triangle-free case of the comparison. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

/-- The remaining case: `K4`-free graphs that contain a triangle. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 → ¬ G.CliqueFree 3 →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

/-- The triangle-free comparison of Erdős 151. -/
theorem H1_proof : H1 := λ n G g => by
  have ⟨I, i, r⟩ := (Nat.sSup_mem ⟨0, λ _ _ => ⟨∅, by simp, rfl⟩⟩
    ⟨_, λ _ h => let ⟨s, i⟩ := h G g; i.2 ▸ s.card_le_univ⟩ :
    Erdos151.H n ∈ _) G g
  refine Nat.sInf_le ⟨Iᶜ, λ t ⟨⟨c, _⟩, d⟩ => ?_, by simp [I.card_compl, r]; rfl⟩
  simp
  by_contra! h
  have ⟨_, p, _, q, e⟩ := Finset.one_lt_card.1 d
  exact i.mono h p q e (c p q e)

theorem main : H1 → H2 → type_of% @Erdos151.erdos_151.variants.cliqueFree_four := by
  intro h1 h2 n G h4
  by_cases h3 : G.CliqueFree 3
  · exact h1 n G h3
  · exact h2 n G h4 h3

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R4
