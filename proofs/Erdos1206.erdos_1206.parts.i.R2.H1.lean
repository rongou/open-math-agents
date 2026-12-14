import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R2
import Mathlib

-- Step Erdos1206.erdos_1206.parts.i.R2.H1: hypothesis H1 of reduction Erdos1206.erdos_1206.parts.i.R2
-- Credit: @muhuuh
-- Take c = 1/k: from N ≤ k·|S| we get (1/k)·N ≤ |S| with the same Sidon set S.

open Filter
theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R2.H1 := by
  rintro ⟨k, hk, hev⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / k, by positivity, ?_⟩
  filter_upwards [hev] with N ⟨S, h1, h2, h3⟩
  refine ⟨S, h1, h2, ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hkpos]
  exact_mod_cast h3.trans_eq (mul_comm ..)
