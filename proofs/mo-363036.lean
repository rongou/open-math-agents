import OMAStatements.S_mo_363036
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_363036.main := by
  refine ⟨AddCircle (1 : ℝ), inferInstance, ⟨0⟩, isCompact_univ,
    fun x => x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), continuous_id.add continuous_const, ?_⟩
  intro x hx
  have h : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    have := congrArg (fun y => y - x) hx
    simpa using this
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hn
  have h1 : (n : ℝ) * 2 = 1 := by linarith
  have h2 : (n * 2 : ℤ) = 1 := by exact_mod_cast h1
  omega
