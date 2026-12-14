import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R3.H1 := by
  constructor
  · intro u v hu hu2 hv hv2 h0 h1
    have hdu : 1 - u 2 ≠ 0 := by linarith
    have hdv : 1 - v 2 ≠ 0 := by linarith
    have e0 : u 0 * (1 - v 2) = v 0 * (1 - u 2) := by
      rw [div_eq_div_iff hdu hdv] at h0
      exact h0
    have e1 : u 1 * (1 - v 2) = v 1 * (1 - u 2) := by
      rw [div_eq_div_iff hdu hdv] at h1
      exact h1
    have hsq : (1 + u 2) * (1 - v 2) * ((1 - u 2) * (1 - v 2)) =
        (1 + v 2) * (1 - u 2) * ((1 - u 2) * (1 - v 2)) := by
      have hu' : u 0 ^ 2 + u 1 ^ 2 = (1 - u 2) * (1 + u 2) := by linarith
      have hv' : v 0 ^ 2 + v 1 ^ 2 = (1 - v 2) * (1 + v 2) := by linarith
      calc
        (1 + u 2) * (1 - v 2) * ((1 - u 2) * (1 - v 2))
            = ((1 - u 2) * (1 + u 2)) * (1 - v 2) ^ 2 := by ring
        _ = (u 0 ^ 2 + u 1 ^ 2) * (1 - v 2) ^ 2 := by rw [hu']
        _ = (u 0 * (1 - v 2)) ^ 2 + (u 1 * (1 - v 2)) ^ 2 := by ring
        _ = (v 0 * (1 - u 2)) ^ 2 + (v 1 * (1 - u 2)) ^ 2 := by rw [e0, e1]
        _ = (v 0 ^ 2 + v 1 ^ 2) * (1 - u 2) ^ 2 := by ring
        _ = ((1 - v 2) * (1 + v 2)) * (1 - u 2) ^ 2 := by rw [hv']
        _ = (1 + v 2) * (1 - u 2) * ((1 - u 2) * (1 - v 2)) := by ring
    have hmul : (1 - u 2) * (1 - v 2) ≠ 0 := mul_ne_zero hdu hdv
    have h2 : (1 + u 2) * (1 - v 2) = (1 + v 2) * (1 - u 2) := mul_right_cancel₀ hmul hsq
    have hu2v2 : u 2 = v 2 := by linarith
    have hu0v0 : u 0 = v 0 := by
      rw [hu2v2] at e0
      exact mul_right_cancel₀ hdv e0
    have hu1v1 : u 1 = v 1 := by
      rw [hu2v2] at e1
      exact mul_right_cancel₀ hdv e1
    ext i
    fin_cases i
    · exact hu0v0
    · exact hu1v1
    · exact hu2v2
  · intro u n hu2
    have hdu : 1 - u 2 ≠ 0 := by linarith
    constructor
    · intro h
      field_simp [hdu]
      linarith
    · intro h
      have h' : (n 0 * (u 0 / (1 - u 2)) + n 1 * (u 1 / (1 - u 2)) + n 2) * (1 - u 2) = 0 := by
        rw [h, zero_mul]
      have hid : (n 0 * (u 0 / (1 - u 2)) + n 1 * (u 1 / (1 - u 2)) + n 2) * (1 - u 2) =
          n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) := by
        field_simp [hdu]
      linarith
