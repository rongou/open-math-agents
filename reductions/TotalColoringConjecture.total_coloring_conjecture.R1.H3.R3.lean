import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

-- Credit: @IndigoDosSantos

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R3

open SimpleGraph Finset

private theorem fresh_colour {k : ℕ} (forbidden : Finset (Fin k))
    (h : forbidden.card < k) : ∃ c, c ∉ forbidden := by
  obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card (s := forbidden) (t := univ)
    (by simpa using h)
  exact ⟨c, hc⟩

private theorem incident_subtype_card_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (univ.filter fun e : G.edgeSet => u ∈ (e : Sym2 V)).card ≤ G.degree u := by
  rw [← G.card_incidenceFinset_eq_degree u]
  apply card_le_card_of_injOn Subtype.val
  · intro e he
    simp only [coe_filter, mem_univ, true_and] at he
    rw [Finset.mem_coe, SimpleGraph.mem_incidenceFinset]
    exact ⟨e.2, he⟩
  · intro a _ b _ h
    exact Subtype.ext h

/-- Restore the missing edge first, then recolour its low-degree endpoint. -/
private theorem restore_edge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    {k : ℕ} (hSmall : 2 * G.degree u < k) (hSum : G.degree u + G.degree v ≤ k)
    (hcol : (G.deleteEdges {s(u, v)}).TotalColorable k) :
    G.TotalColorable k := by
  classical
  let K := G.deleteEdges {s(u, v)}
  let e : G.edgeSet := ⟨s(u, v), by simpa using huv⟩
  obtain ⟨c, hcV, hcE, hcVE⟩ := hcol
  let keep (f : G.edgeSet) (hf : f ≠ e) : K.edgeSet :=
    ⟨f.val, by
      change f.val ∈ (G.deleteEdges {s(u, v)}).edgeSet
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact ⟨f.property, fun h => hf (Subtype.ext (Set.mem_singleton_iff.mp h))⟩⟩
  let old : G.edgeSet → Fin k := fun f =>
    if hf : f = e then c (.inl v) else c (.inr (keep f hf))
  let incident (w : V) : Finset G.edgeSet := univ.filter (fun f => w ∈ (f : Sym2 V))
  have mem_incident (w : V) (f : G.edgeSet) : f ∈ incident w ↔ w ∈ (f : Sym2 V) := by
    simp [incident]
  have card_incident (w : V) : (incident w).card ≤ G.degree w := incident_subtype_card_le G w
  have huE : u ∈ (e : Sym2 V) := Sym2.mem_mk_left u v
  have hvE : v ∈ (e : Sym2 V) := Sym2.mem_mk_right u v
  have card_other (w : V) (hw : w ∈ (e : Sym2 V)) :
      ((incident w).erase e).card + 1 ≤ G.degree w :=
    (card_erase_add_one ((mem_incident w e).mpr hw)).le.trans (card_incident w)
  let around := (incident u).erase e ∪ (incident v).erase e
  have hAround : around.card + 1 < k := by
    have h := card_union_le ((incident u).erase e) ((incident v).erase e)
    change around.card ≤ ((incident u).erase e).card + ((incident v).erase e).card at h
    have hu := card_other u huE
    have hv := card_other v hvE
    omega
  let edgeForbidden := insert (c (.inl v)) (around.image old)
  obtain ⟨a, ha⟩ := fresh_colour edgeForbidden (by
    exact ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)).trans_lt hAround)
  have haV : a ≠ c (.inl v) := by
    intro h
    apply ha
    rw [h]
    exact mem_insert_self _ _
  have haE (f : G.edgeSet) (hf : f ≠ e)
      (hMeet : ∃ w, w ∈ (e : Sym2 V) ∧ w ∈ (f : Sym2 V)) : a ≠ old f := by
    intro h
    apply ha
    rw [h]
    apply mem_insert_of_mem
    refine mem_image.mpr ⟨f, ?_, rfl⟩
    obtain ⟨w, hw, hwf⟩ := hMeet
    change w ∈ s(u, v) at hw
    rcases Sym2.mem_iff.mp hw with h | h
    · exact mem_union_left _ (mem_erase.mpr ⟨hf, (mem_incident u f).mpr (h ▸ hwf)⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hf, (mem_incident v f).mpr (h ▸ hwf)⟩)
  let edges := Function.update old e a
  have heNew : edges e = a := Function.update_self _ _ _
  have heOld (f : G.edgeSet) (hf : f ≠ e) : edges f = old f := Function.update_of_ne hf _ _
  have heKeep (f : G.edgeSet) (hf : f ≠ e) : edges f = c (.inr (keep f hf)) := by
    rw [heOld f hf]
    simp [old, hf]
  let neighbours := (G.neighborFinset u).image (fun w => c (.inl w))
  let atU := (incident u).image edges
  let vertexForbidden := neighbours ∪ atU
  obtain ⟨b, hb⟩ := fresh_colour vertexForbidden (by
    calc
      vertexForbidden.card ≤ neighbours.card + atU.card := card_union_le _ _
      _ ≤ (G.neighborFinset u).card + (incident u).card :=
        Nat.add_le_add card_image_le card_image_le
      _ ≤ G.degree u + G.degree u := by
        rw [G.card_neighborFinset_eq_degree]
        exact Nat.add_le_add_left (card_incident u) _
      _ < k := by omega)
  have hbV (w : V) (huw : G.Adj u w) : b ≠ c (.inl w) := by
    intro h
    apply hb
    rw [h]
    exact mem_union_left _ (mem_image.mpr ⟨w, (G.mem_neighborFinset u w).mpr huw, rfl⟩)
  have hbE (f : G.edgeSet) (hf : u ∈ (f : Sym2 V)) : b ≠ edges f := by
    intro h
    apply hb
    rw [h]
    exact mem_union_right _ (mem_image.mpr ⟨f, (mem_incident u f).mpr hf, rfl⟩)
  let vertices := Function.update (fun w : V => c (.inl w)) u b
  have hvNew : vertices u = b := Function.update_self _ _ _
  have hvOld (w : V) (hw : w ≠ u) : vertices w = c (.inl w) := Function.update_of_ne hw _ _
  refine ⟨Sum.elim vertices edges, ?_, ?_, ?_⟩
  · intro x y hxy
    change vertices x ≠ vertices y
    by_cases hx : x = u
    · subst x
      rw [hvNew, hvOld y (G.ne_of_adj hxy).symm]
      exact hbV y hxy
    · by_cases hy : y = u
      · subst y
        rw [hvOld x hx, hvNew]
        exact (hbV x hxy.symm).symm
      · have hk : K.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by
          intro he
          have heq : s(x, y) = s(u, v) := Set.mem_singleton_iff.mp he
          have hX : x ∈ s(u, v) := heq ▸ Sym2.mem_mk_left x y
          have hY : y ∈ s(u, v) := heq ▸ Sym2.mem_mk_right x y
          exact G.ne_of_adj hxy (((Sym2.mem_iff.mp hX).resolve_left hx).trans
            ((Sym2.mem_iff.mp hY).resolve_left hy).symm)⟩
        rw [hvOld x hx, hvOld y hy]
        exact hcV x y hk
  · intro f g hne hMeet
    change edges f ≠ edges g
    by_cases hf : f = e
    · subst f
      rw [heNew, heOld g hne.symm]
      exact haE g hne.symm hMeet
    · by_cases hg : g = e
      · subst g
        rw [heOld f hf, heNew]
        exact (haE f hf (hMeet.imp fun _ h => ⟨h.2, h.1⟩)).symm
      · rw [heKeep f hf, heKeep g hg]
        exact hcE _ _ (fun he => hne (Subtype.ext
          (congrArg (fun t : K.edgeSet => t.val) he))) hMeet
  · intro w f hwf
    change vertices w ≠ edges f
    by_cases hw : w = u
    · subst w
      rw [hvNew]
      exact hbE f hwf
    · rw [hvOld w hw]
      by_cases hf : f = e
      · subst f
        change w ∈ s(u, v) at hwf
        have h : w = v := (Sym2.mem_iff.mp hwf).resolve_left hw
        rw [h, heNew]
        exact haV.symm
      · rw [heKeep f hf]
        exact hcVE w (keep f hf) hwf

/-- The residual graphs with a non-isolated vertex below half the palette size. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    6 ≤ D → G.maxDegree ≤ D →
    (∃ u, 0 < G.degree u ∧ 2 * G.degree u < D + 2) →
    (∀ u v, G.Adj u v → 2 * G.degree u < D + 2 → D + 2 < G.degree u + G.degree v) →
    G.TotalColorable (D + 2)

/-- The residual graphs of high minimum degree after isolated vertices are ignored. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    6 ≤ D → G.maxDegree ≤ D →
    (∀ u, G.degree u = 0 ∨ D + 2 ≤ 2 * G.degree u) →
    G.TotalColorable (D + 2)

theorem main : H1 → H2 → OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1.H3 := by
  intro mixed high V _ _ G _ hDelta
  classical
  let D := G.maxDegree
  suffices colour : ∀ m : ℕ, ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      K.edgeFinset.card = m → K.maxDegree ≤ D → K.TotalColorable (D + 2) by
    exact Nat.sInf_le (colour G.edgeFinset.card G rfl le_rfl)
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih K _ hSize hBound
  by_cases hRemove : ∃ u v, K.Adj u v ∧ 2 * K.degree u < D + 2 ∧ K.degree u + K.degree v ≤ D + 2
  · obtain ⟨u, v, huv, hu, hsum⟩ := hRemove
    let J := K.deleteEdges {s(u, v)}
    have hEdge : s(u, v) ∈ K.edgeFinset := by simpa using huv
    have hErase : J.edgeFinset = K.edgeFinset.erase s(u, v) := by
      ext e
      simp [J, and_comm]
    have hLess : J.edgeFinset.card < m := by
      rw [hErase, ← hSize]
      exact card_erase_lt_of_mem hEdge
    have hSubgraph : J.maxDegree ≤ D := by
      apply SimpleGraph.maxDegree_le_of_forall_degree_le
      intro w
      exact (SimpleGraph.degree_le_of_le (v := w) (K.deleteEdges_le {s(u, v)})).trans
        ((K.degree_le_maxDegree w).trans hBound)
    exact restore_edge K huv hu hsum (ih _ hLess J rfl hSubgraph)
  · by_cases hLow : ∃ u, 0 < K.degree u ∧ 2 * K.degree u < D + 2
    · refine mixed K D hDelta hBound hLow ?_
      intro u v huv hu
      exact lt_of_not_ge fun h => hRemove ⟨u, v, huv, hu, h⟩
    · refine high K D hDelta hBound ?_
      intro u
      by_cases h : K.degree u = 0
      · exact Or.inl h
      · exact Or.inr (le_of_not_gt (fun hu => hLow ⟨u, Nat.pos_of_ne_zero h, hu⟩))

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R3
