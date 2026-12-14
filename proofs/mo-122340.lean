import OMAStatements.S_mo_122340

open OMA.S_mo_122340

namespace OMA.P_mo_122340

theorem pt_iff {V : Type*} [Fintype V] [DecidableEq V] (s : Finset (Finset V)) :
    partitionTest s ↔ ∃ P : Finpartition (Finset.univ : Finset V), P.parts = s := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨Finpartition.ofExistsUnique s (fun p _ => Finset.subset_univ p) ?_ h0, rfl⟩
    intro a _
    have := (Finset.card_eq_one_iff_existsUnique).1 (h1 a)
    simpa only [Finset.mem_filter] using this
  · rintro ⟨P, rfl⟩
    refine ⟨P.bot_notMem, fun v => ?_⟩
    apply (Finset.card_eq_one_iff_existsUnique).2
    simpa only [Finset.mem_filter] using P.existsUnique_mem (Finset.mem_univ v)

end OMA.P_mo_122340

theorem OMA.solution : type_of% @OMA.S_mo_122340.main := by
  intro V _ _ G _
  have key : ∀ s, s ∈ search G ↔
      ∃ P : Finpartition (Finset.univ : Finset V), P.parts = s ∧ acceptable G P.parts := by
    intro s
    unfold search
    rw [Finset.mem_filter, OMA.P_mo_122340.pt_iff]
    constructor
    · rintro ⟨_, ⟨P, rfl⟩, h⟩
      exact ⟨P, rfl, h⟩
    · rintro ⟨P, rfl, h⟩
      refine ⟨?_, ⟨P, rfl⟩, h⟩
      rw [Finset.mem_powerset]
      intro c _
      exact Finset.mem_powerset.2 (Finset.subset_univ c)
  refine ⟨key, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨P, hP⟩
    exact h P.parts ((key _).2 ⟨P, rfl, hP⟩)
  · intro h s hs
    obtain ⟨P, _, hP⟩ := (key s).1 hs
    exact h ⟨P, hP⟩
