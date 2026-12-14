import OMAReductions.R_Erdos642_erdos_642_R2
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
Reduce the linear bound to finding a chord-rich cycle in a nonempty bipartite graph
of large minimum degree. The extraction step applies to arbitrary graphs: take a cut
retaining half the edges, then delete vertices of degree at most the threshold.
-/

namespace OMA.R_Erdos642_erdos_642_R2_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- Extract a nonempty bipartite core of minimum degree greater than d. -/
def H1 : Prop :=
  ∀ (d n : ℕ) (G : SimpleGraph (Fin n)), 2 * d * n < G.edgeSet.ncard →
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : H →g G),
      0 < m ∧ H.IsBipartite ∧ Function.Injective f ∧ (∀ v, d < H.degree v)

/-- A sufficiently large minimum degree forces a cycle with at least as many chords
as vertices, already in the bipartite case. -/
def H2 : Prop :=
  ∃ d : ℕ, ∀ (m : ℕ) (H : SimpleGraph (Fin m)), 0 < m → H.IsBipartite →
    (∀ v, d < H.degree v) → ¬ Erdos642.CyclesHaveMoreVerticesThanChords H

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/proofs/Erdos642.erdos_642.R1.H1.R1.H2.lean#L12-L37 (via LTS Wiki)
theorem thin_of_hom {V W : Type*} [Finite W] {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f)
    (hG : Erdos642.CyclesHaveMoreVerticesThanChords G) :
    Erdos642.CyclesHaveMoreVerticesThanChords H := by
  intro v c hc
  have hmap : Set.MapsTo (Sym2.map f) {e | c.IsChord e} {e | (c.map f).IsChord e} := by
    intro e
    refine Sym2.inductionOn e ?_
    intro a b he
    obtain ⟨hab, hn, ha, hb⟩ := Walk.isChord_sym2Mk.mp he
    change (c.map f).IsChord (Sym2.map f s(a, b))
    rw [Sym2.map_mk, Walk.isChord_sym2Mk]
    refine ⟨f.map_adj hab, ?_, ?_, ?_⟩
    · rw [Walk.edges_map]
      intro hedges
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hedges
      have heq' : e' = s(a, b) := Sym2.map.injective hf (heq.trans (Sym2.map_mk f a b).symm)
      exact hn (heq' ▸ he')
    · rw [Walk.support_map]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
    · rw [Walk.support_map]
      exact List.mem_map.mpr ⟨b, hb, rfl⟩
  have hcard := Set.ncard_le_ncard_of_injOn _ hmap (Sym2.map.injective hf).injOn (Set.toFinite _)
  have hlt := hG (f v) (c.map f) (hc.map hf)
  rw [Walk.length_map] at hlt
  exact hcard.trans_lt hlt

theorem main : H1 → H2 → OMA.R_Erdos642_erdos_642_R2.H2 := by
  intro extract forceCycle
  obtain ⟨d, hd⟩ := forceCycle
  refine ⟨2 * d, fun n => ?_⟩
  obtain ⟨G, hG, hmax⟩ := Erdos642.exists_maxEdges n
  rw [← hmax]
  by_contra! h
  obtain ⟨m, H, f, hm, hb, hf, hdeg⟩ := extract d n G h
  exact hd m H hm hb hdeg (thin_of_hom f hf hG)

end OMA.R_Erdos642_erdos_642_R2_H2_R1
