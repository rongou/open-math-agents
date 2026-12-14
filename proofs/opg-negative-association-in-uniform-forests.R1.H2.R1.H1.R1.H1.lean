import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1

-- Credit: @zy32tang
/-
The bridge case in the preceding reduction pairs forests by insertion.
For an arbitrary edge use deletion instead: its image consists exactly
of the extendible forests that omit the edge. The remainder is blocked.
-/

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests

theorem OMA.solution : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1.H1 := by
  intro V _ G f S hf hS
  classical
  let allF := {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ S ⊆ F}
  let marked := {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ insert f S ⊆ F}
  let blocked := {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧
    S ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}
  let del := fun F : Set (Sym2 V) => F \ {f}
  have contains {F} (h : F ∈ marked) : f ∈ F := h.2.2 (Set.mem_insert _ _)
  have undo {F} (h : F ∈ marked) : insert f (del F) = F := by
    rw [show del F = F \ {f} from rfl, Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem (contains h)]
  have inj : Set.InjOn del marked := by
    intro F hF H hH e
    exact (undo hF).symm.trans ((congrArg (insert f) e).trans (undo hH))
  have avoids (F) : f ∉ del F := fun h => h.2 rfl
  have partition : allF = (marked ∪ del '' marked) ∪ blocked := by
    ext F
    constructor
    · rintro ⟨sub, ac, req⟩
      by_cases mem : f ∈ F
      · exact Or.inl (Or.inl ⟨sub, ac, Set.insert_subset mem req⟩)
      by_cases ok : (fromEdgeSet (insert f F)).IsAcyclic
      · refine Or.inl (Or.inr ⟨insert f F, ⟨Set.insert_subset hf sub, ok, ?_⟩, ?_⟩)
        · exact Set.insert_subset (Set.mem_insert _ _) (req.trans (Set.subset_insert _ _))
        · ext x
          by_cases e : x = f <;> simp [del, e, mem]
      · exact Or.inr ⟨sub, ac, req, mem, ok⟩
    · rintro ((h | ⟨H, hH, rfl⟩) | h)
      · exact ⟨h.1, h.2.1, (Set.subset_insert f S).trans h.2.2⟩
      · refine ⟨Set.sdiff_subset.trans hH.1, hH.2.1.anti (fromEdgeSet_mono Set.sdiff_subset), ?_⟩
        intro x hx
        exact ⟨hH.2.2 (Set.mem_insert_of_mem _ hx), fun e => hS ((Set.mem_singleton_iff.mp e) ▸ hx)⟩
      · exact ⟨h.1, h.2.1, h.2.2.1⟩
  have separate : Disjoint marked (del '' marked) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ h ⟨F, _, rfl⟩
    exact avoids F (contains h)
  have unpaired : Disjoint (marked ∪ del '' marked) blocked := by
    refine Set.disjoint_left.mpr ?_
    rintro _ (h | ⟨F, hF, rfl⟩) b
    · exact b.2.2.2.1 (contains h)
    · exact b.2.2.2.2 (by rw [undo hF]; exact hF.2.1)
  change allF.ncard = 2 * marked.ncard + blocked.ncard
  rw [partition, Set.ncard_union_eq unpaired, Set.ncard_union_eq separate, inj.ncard_image, two_mul]
