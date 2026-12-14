import OMAStatements.S_mse_807649
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_807649.main := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro x y u v hx hy hu hv h
  obtain ⟨c, rfl⟩ := hu
  obtain ⟨d, rfl⟩ := hv
  simp only [pow_add] at h ⊢
  have hlt : y ^ d < x ^ c := by
    contrapose! h
    exact Nat.mul_le_mul h h
  nlinarith [pow_pos hy d]
