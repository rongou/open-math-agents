import OMAStatements.S_mo_253431
open OMA.S_mo_253431
theorem OMA.solution : type_of% @OMA.S_mo_253431.main := fun n A B C => by
  have hn (s : Face n) : neg A s ↔ s.val ⊆ remaining A :=
    ⟨fun h v hv => by simpa [remaining] using h ⟨{v}, by simp⟩ (by simpa using hv),
     fun h t ht ha => let ⟨v, hv⟩ := t.2; (by simpa [remaining] using h (ht hv) : ¬ _) (A.down (by simpa using hv) ha)⟩
  refine ⟨hn, fun h => ?_⟩
  by_cases hr : (remaining A).Nonempty
  · exact (h ⟨_, hr⟩ ((hn _).2 subset_rfl)).imp (fun b s hs => B.down ((hn s).1 hs) b) fun c s hs => C.down ((hn s).1 hs) c
  · exact .inl fun s hs => (hr (s.2.imp fun v hv => (hn s).1 hs hv)).elim
