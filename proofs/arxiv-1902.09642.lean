import OMAStatements.S_arxiv_1902_09642
import Mathlib

theorem OMA.aux_open_1902 {X : Type*} [TopologicalSpace X] (P : Set X → Prop) :
    IsOpen {z | ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ P U} := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨U, hU, hz, he⟩
  exact ⟨U, fun w hw => ⟨U, hU, hw, he⟩, hU, hz⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_09642.main := by
  classical
  intro R _
  have hJ : IsClosed (OMA.S_arxiv_1902_09642.julia R) := by
    unfold OMA.S_arxiv_1902_09642.julia
    exact (OMA.aux_open_1902 _).isClosed_compl
  have key : OMA.S_arxiv_1902_09642.symmetries R =
      {g : OMA.S_arxiv_1902_09642.Rotation |
        ∀ z ∈ OMA.S_arxiv_1902_09642.julia R, g.val.1 z ∈ OMA.S_arxiv_1902_09642.julia R} ∩
      {g : OMA.S_arxiv_1902_09642.Rotation |
        ∀ z ∈ OMA.S_arxiv_1902_09642.julia R, g.val.2 z ∈ OMA.S_arxiv_1902_09642.julia R} := by
    ext g
    obtain ⟨_, m, rfl⟩ := g
    have e1 : ∀ z, (OMA.S_arxiv_1902_09642.evaluation m).2
        ((OMA.S_arxiv_1902_09642.evaluation m).1 z) = z := fun z => inv_smul_smul _ _
    have e2 : ∀ z, (OMA.S_arxiv_1902_09642.evaluation m).1
        ((OMA.S_arxiv_1902_09642.evaluation m).2 z) = z := fun z => smul_inv_smul _ _
    change ((OMA.S_arxiv_1902_09642.evaluation m).1 '' OMA.S_arxiv_1902_09642.julia R =
        OMA.S_arxiv_1902_09642.julia R) ↔
      ((∀ z ∈ OMA.S_arxiv_1902_09642.julia R,
          (OMA.S_arxiv_1902_09642.evaluation m).1 z ∈ OMA.S_arxiv_1902_09642.julia R) ∧
        ∀ z ∈ OMA.S_arxiv_1902_09642.julia R,
          (OMA.S_arxiv_1902_09642.evaluation m).2 z ∈ OMA.S_arxiv_1902_09642.julia R)
    constructor
    · intro h
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · rw [← h]
        exact Set.mem_image_of_mem _ hz
      · rw [← h] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        rw [e1]
        exact hw
    · rintro ⟨h1, h2⟩
      apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        exact h1 z hz
      · intro z hz
        exact ⟨_, h2 z hz, e2 z⟩
  rw [key]
  apply IsClosed.inter
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      hJ.preimage ((continuous_apply z).comp (continuous_fst.comp continuous_subtype_val))
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      hJ.preimage ((continuous_apply z).comp (continuous_snd.comp continuous_subtype_val))
