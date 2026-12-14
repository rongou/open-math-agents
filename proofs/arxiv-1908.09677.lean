import OMAStatements.S_arxiv_1908_09677

open OMA.S_arxiv_1908_09677

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_09677.main := by
  intro L a
  constructor
  · simp only [twist, Pi.neg_apply, Finset.sum_neg_distrib]
    ring
  · intro f u _
    simp [algebraicAdjoint, darboux, potential]
