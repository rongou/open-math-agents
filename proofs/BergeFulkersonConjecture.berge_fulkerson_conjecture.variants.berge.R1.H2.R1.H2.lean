import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-! A perfect matching of the remaining vertices extends the prescribed matching. -/

-- Credit: @JasperFrancois
-- uses note #437341
open SimpleGraph

namespace BergeMatchingExtension
variable {V : Type*} {G : SimpleGraph V}

theorem extend_of_residual_perfect (F : G.Subgraph) (hF : F.IsMatching)
    (N : (G.induce F.vertsᶜ).Subgraph) (hN : N.IsPerfectMatching) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ F ≤ M := by
  let emb : G.induce F.vertsᶜ ↪g G := SimpleGraph.Embedding.induce F.vertsᶜ
  let T := N.map emb.toHom
  have matching : T.IsMatching := SimpleGraph.Subgraph.IsMatching.map emb.toHom emb.injective hN.1
  have verts : T.verts = F.vertsᶜ := by
    ext v
    constructor
    · rintro ⟨x, _, rfl⟩
      exact x.property
    · intro hv
      exact ⟨⟨v,hv⟩, hN.2 ⟨v,hv⟩, rfl⟩
  have disjoint : Disjoint F.support T.support := by
    rw [hF.support_eq_verts, matching.support_eq_verts, verts]
    exact disjoint_compl_right
  refine ⟨F ⊔ T, ⟨hF.sup matching disjoint, ?_⟩, le_sup_left⟩
  apply SimpleGraph.Subgraph.isSpanning_iff.mpr
  rw [SimpleGraph.Subgraph.verts_sup, verts, Set.union_compl_self]

theorem extend_of_no_tutte_violator [Finite V] (F : G.Subgraph) (hF : F.IsMatching)
    (no : ∀ u, ¬ (G.induce F.vertsᶜ).IsTutteViolator u) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ F ≤ M := by
  obtain ⟨N,hN⟩ := SimpleGraph.tutte.mpr no
  exact extend_of_residual_perfect F hF N hN

end BergeMatchingExtension

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R1_H2_R1.H2 := by
  intro V _ G F matching no
  exact BergeMatchingExtension.extend_of_no_tutte_violator F matching no
