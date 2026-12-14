import OMAReductions.R_Erdos963_erdos_963_parts_ii_R2
import Mathlib

-- Bridge: a set of n reals has at least 2^(log2 n) elements, so the hypothesis applies with k = log2 n.
theorem OMA.solution : OMA.R_Erdos963_erdos_963_parts_ii_R2.H1 := by
  intro h n hn
  apply Erdos963.le_f
  intro A hA
  apply h (Nat.log 2 n) A
  rw [hA]
  exact Nat.pow_log_le_self 2 (by omega)
