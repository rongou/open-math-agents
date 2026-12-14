import OMAStatements.S_arxiv_2003_14233
open Filter
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14233.main := fun G g b => by
  refine ⟨fun ⟨f, hf⟩ s hs => tendsto_atTop.2 fun k => (tendsto_atTop.1 hs ((Finset.range k).sup f + 1)).mono fun n hn => ?_, fun h => ?_⟩
  · by_contra! c
    linarith [Finset.le_sup (f := f) (Finset.mem_range.2 c), hf (s n)]
  · have hb k : ∃ m, ∀ x, b x = k → g x ≤ m := by
      by_contra! H
      choose s hs using H
      obtain ⟨n, hn⟩ := (tendsto_atTop.1 (h s (tendsto_atTop.2 fun k => (eventually_ge_atTop k).mono fun n hn => hn.trans (hs n).2.le)) (k + 1)).exists
      exact absurd (hs n).1 (by omega)
    choose f hf using hb
    exact ⟨f, fun x => hf _ x rfl⟩
