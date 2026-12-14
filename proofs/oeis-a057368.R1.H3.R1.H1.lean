import OMAReductions.R_oeis_a057368_R1_H3_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a057368_R1_H3_R1.H1 := by
  intro n hp h4 h5
  have h2 := hp.two_le
  interval_cases n <;> first | omega | (norm_num at hp; done) | (refine ⟨2, ?_⟩; norm_num; done) | (refine ⟨10, ?_⟩; norm_num; done) | (refine ⟨4, ?_⟩; norm_num; done) | (refine ⟨6, ?_⟩; norm_num; done) | (refine ⟨8, ?_⟩; norm_num; done) | (refine ⟨20, ?_⟩; norm_num; done) | (refine ⟨14, ?_⟩; norm_num; done) | (refine ⟨12, ?_⟩; norm_num; done) | (refine ⟨26, ?_⟩; norm_num; done) | (refine ⟨22, ?_⟩; norm_num; done) | (refine ⟨18, ?_⟩; norm_num; done) | (refine ⟨30, ?_⟩; norm_num; done) | (refine ⟨24, ?_⟩; norm_num; done) | (refine ⟨16, ?_⟩; norm_num; done) | (refine ⟨40, ?_⟩; norm_num; done) | (refine ⟨58, ?_⟩; norm_num; done) | (refine ⟨38, ?_⟩; norm_num; done) | (refine ⟨36, ?_⟩; norm_num; done) | (refine ⟨34, ?_⟩; norm_num; done) | (refine ⟨32, ?_⟩; norm_num; done) | (refine ⟨28, ?_⟩; norm_num; done) | (refine ⟨50, ?_⟩; norm_num; done)
