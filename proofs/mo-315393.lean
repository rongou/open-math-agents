import OMAStatements.S_mo_315393
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315393.main := by
  refine ⟨by rw [bernoulli_two]; norm_num, ?_, fun k hk h1 => bernoulli_eq_zero_of_odd hk h1⟩
  intro p hp h
  rw [bernoulli_two] at h
  have h6 : ((6 : ℚ)⁻¹).num = 1 := by
    first | rfl | decide +kernel | norm_num [Rat.inv_def] | simp
  rw [h6] at h
  exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
