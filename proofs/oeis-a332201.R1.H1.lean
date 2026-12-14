import OMAReductions.R_oeis_a332201_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a332201_R1.H1 := by
  intro n hn
  obtain ⟨hl, hu⟩ := abs_le.mp hn
  interval_cases n <;> intro h4 h5 <;> first
    | (exfalso; omega)
    | (refine ⟨0, 0, 0, ?_⟩; norm_num; done)
    | (refine ⟨1, 0, 0, ?_⟩; norm_num; done)
    | (refine ⟨1, 1, 0, ?_⟩; norm_num; done)
    | (refine ⟨1, 1, 1, ?_⟩; norm_num; done)
    | (refine ⟨-1, 0, 0, ?_⟩; norm_num; done)
    | (refine ⟨-1, -1, 0, ?_⟩; norm_num; done)
    | (refine ⟨-1, -1, -1, ?_⟩; norm_num; done)
    | (refine ⟨2, -1, -1, ?_⟩; norm_num; done)
    | (refine ⟨2, -1, 0, ?_⟩; norm_num; done)
    | (refine ⟨2, 0, 0, ?_⟩; norm_num; done)
    | (refine ⟨2, 1, 0, ?_⟩; norm_num; done)
    | (refine ⟨2, 1, 1, ?_⟩; norm_num; done)
    | (refine ⟨3, -2, -2, ?_⟩; norm_num; done)
    | (refine ⟨-2, 1, 1, ?_⟩; norm_num; done)
    | (refine ⟨-2, 1, 0, ?_⟩; norm_num; done)
    | (refine ⟨-2, 0, 0, ?_⟩; norm_num; done)
    | (refine ⟨-2, -1, 0, ?_⟩; norm_num; done)
    | (refine ⟨-2, -1, -1, ?_⟩; norm_num; done)
    | (refine ⟨-3, 2, 2, ?_⟩; norm_num; done)
