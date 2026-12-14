import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1

/-!
# Fan–Raspaud triples from a matching that crosses odd three-edge cuts once

Give the edges of such a perfect matching weight one and the remaining edges
weight two. The weighted degrees are five. The odd cuts also have capacity at
least five, so deleting up to four edges of the chosen matching preserves a
perfect matching, by weighted incidence counting in Tutte's theorem.
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H2_R1

open SimpleGraph BergeFulkersonConjecture
open scoped Classical

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G → G.IsBridgeless → ∀ P Q : G.Subgraph,
    P.IsPerfectMatching → Q.IsPerfectMatching →
    (∀ A : Set V, Odd A.ncard →
      let cut := Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2
      cut.card = 3 → (cut.filter fun p => s(p.1, p.2) ∈ P.edgeSet).card ≤ 1) →
    (P.edgeSet ∩ Q.edgeSet).ncard ≤ 4 →
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ∀ e ∈ P.edgeSet ∩ Q.edgeSet, e ∉ M.edgeSet

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G → G.IsBridgeless →
    (∀ N : G.Subgraph, N.IsPerfectMatching →
      2 < {c : (G.deleteEdges N.edgeSet).ConnectedComponent | Odd c.supp.ncard}.ncard) →
    (∀ P Q : G.Subgraph, P.IsPerfectMatching → Q.IsPerfectMatching →
      (∀ A : Set V, Odd A.ncard →
        let cut := Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2
        cut.card = 3 → (cut.filter fun p => s(p.1, p.2) ∈ P.edgeSet).card ≤ 1) →
      4 < (P.edgeSet ∩ Q.edgeSet).ncard) →
    ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)

theorem main : H1 → H2 →
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1.H2 := by
  classical
  intro four remain V _ _ G _ cubic bridgeless oddness
  by_cases hard : ∀ P Q : G.Subgraph, P.IsPerfectMatching → Q.IsPerfectMatching →
      (∀ A : Set V, Odd A.ncard →
        let cut := Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2
        cut.card = 3 → (cut.filter fun p => s(p.1, p.2) ∈ P.edgeSet).card ≤ 1) →
      4 < (P.edgeSet ∩ Q.edgeSet).ncard
  · exact remain G cubic bridgeless oddness hard
  · push Not at hard
    obtain ⟨P, Q, hP, hQ, cuts, small⟩ := hard
    obtain ⟨M, hM, avoids⟩ := four G cubic bridgeless P Q hP hQ cuts small
    refine ⟨![P, Q, M], ?_, ?_⟩
    · intro i
      fin_cases i <;> first | exact hP | exact hQ | exact hM
    · rintro e ⟨p, q, m⟩
      exact avoids e ⟨p, q⟩ m

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H2_R1
