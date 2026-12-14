import OMAStatements.S_arxiv_2310_06742
open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_06742.main := by
  intro X M Y A _ _ _ _ π Q W d _ _ _ _ _
  refine ⟨?_, ?_⟩
  · have h : ∀ y : Y, ∃ a : A, univ.inf' univ_nonempty
        (fun a => ∑ x, d x a * W (Q x) y * π x) = ∑ x, d x a * W (Q x) y * π x := by
      intro y
      obtain ⟨a, _, ha⟩ := exists_mem_eq_inf' (univ_nonempty (α := A))
        (fun a => ∑ x, d x a * W (Q x) y * π x)
      exact ⟨a, ha⟩
    choose g hg using h
    exact ⟨g, sum_congr rfl fun y _ => (hg y).symm⟩
  · rintro _ ⟨g, rfl⟩
    exact sum_le_sum fun y _ => inf'_le _ (mem_univ _)
