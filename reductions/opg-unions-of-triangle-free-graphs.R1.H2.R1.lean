import OMAReductions.R_opg_unions_of_triangle_free_graphs_R1
import Mathlib

-- Source: reductions/opg-unions-of-triangle-free-graphs.R1.lean
namespace OMA.R_opg_unions_of_triangle_free_graphs_R1_H2_R1

open SimpleGraph

private def Arrow : Prop :=
  ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
    ∀ color : V → V → ℕ, (∀ u v, color u v = color v u) →
      ∃ (s : Finset V) (i : ℕ), G.IsNClique 3 s ∧
        ∀ u ∈ s, ∀ v ∈ s, u ≠ v → color u v = i

private lemma obstruct {V : Type} (G : SimpleGraph V)
    (arrow : ∀ color : V → V → ℕ, (∀ u v, color u v = color v u) →
      ∃ (s : Finset V) (i : ℕ), G.IsNClique 3 s ∧
        ∀ u ∈ s, ∀ v ∈ s, u ≠ v → color u v = i) :
    ¬ ∃ H : ℕ → SimpleGraph V, (∀ n, (H n).CliqueFree 3) ∧ G = ⨆ n, H n := by
  classical
  rintro ⟨H,free,rfl⟩
  let index := fun f : ℕ → Prop => if h : ∃ i, f i then Nat.find h else 0
  let color := fun u v : V => index (fun i => (H i).Adj u v)
  have sym : ∀ u v, color u v = color v u := by
    intro u v
    apply congrArg index
    funext i
    exact propext ⟨fun h => h.symm, fun h => h.symm⟩
  obtain ⟨s,i,⟨clique,size⟩,mono⟩ := arrow color sym
  apply free i s
  refine ⟨?_, size⟩
  intro u hu v hv ne
  have hit := SimpleGraph.iSup_adj.mp (clique hu hv ne)
  rw [← mono u hu v hv ne]
  unfold color index
  rw [dif_pos hit]
  exact Nat.find_spec hit

def H1 : Prop :=
  Cardinal.continuum.{0} = Cardinal.aleph.{0} 2 → Arrow

def H2 : Prop :=
  Cardinal.aleph.{0} 1 < Cardinal.continuum.{0} →
  Cardinal.continuum.{0} ≠ Cardinal.aleph.{0} 2 → Arrow

theorem main : H1 → H2 → OMA.R_opg_unions_of_triangle_free_graphs_R1.H2 := by
  intro equal other nch
  have h : Arrow := by
    by_cases h₂ : Cardinal.continuum.{0} = Cardinal.aleph.{0} 2
    · exact equal h₂
    · exact other (lt_of_le_of_ne Cardinal.aleph_one_le_continuum (Ne.symm nch)) h₂
  obtain ⟨V,G,free,arrow⟩ := h
  have bad := obstruct G arrow
  refine ⟨V,G,?_,free,bad⟩
  exact ⟨fun hc => by
    letI : Countable V := hc
    exact bad (OMA.R_opg_unions_of_triangle_free_graphs_R1.countable_union_triangle_free G)⟩

end OMA.R_opg_unions_of_triangle_free_graphs_R1_H2_R1
