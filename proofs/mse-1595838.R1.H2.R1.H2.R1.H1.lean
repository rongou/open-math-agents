import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1

-- Step mse-1595838.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mse-1595838.R1.H2.R1.H2.R1
-- Credit: @Stewasev

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R1_H2_R1.H1 := by
  intro h n m hn hnm hm hdvd
  have hne : m ≠ 2 * n := by
    rintro rfl
    exact hdvd (Dvd.intro 2 (by ring))
  have key := h n (m - n) hn (by omega) (by omega)
  have hm' : n + (m - n) = m := by omega
  rw [hm'] at key
  exact key
