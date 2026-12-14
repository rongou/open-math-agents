import OMAStatements.S_mo_234939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234939.main := by
  intro N
  refine ⟨(N.factorial : ℤ), by positivity, ?_⟩
  intro H hfin hm
  by_contra! hle
  apply hm
  have hmem : N.factorial • (1 : ℤ) ∈ H :=
    H.nsmul_mem_of_index_ne_zero_of_dvd hfin.index_ne_zero 1 fun m hm_pos hm_le =>
      Nat.dvd_factorial hm_pos (hm_le.trans hle)
  simpa using hmem
