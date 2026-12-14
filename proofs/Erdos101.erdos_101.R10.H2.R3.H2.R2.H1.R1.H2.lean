import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R1.H2 := by
  intro U C hU hC
  intro I n hn m hm u hu v hv huv hnu hnv hmu hmv
  simp only [I] at hnu hnv hmu hmv
  obtain ⟨hus, hu2⟩ := hU u hu
  obtain ⟨hvs, hv2⟩ := hU v hv
  obtain ⟨hnn, hns⟩ := hC n hn
  obtain ⟨hmn, hms⟩ := hC m hm
  obtain ⟨c0, hc0⟩ : ∃ c : ℝ, c = n 1 * m 2 - n 2 * m 1 := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = n 2 * m 0 - n 0 * m 2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = n 0 * m 1 - n 1 * m 0 := ⟨_, rfl⟩
  have hP : c2 = 0 := by
    by_contra hP
    have a0 : u 0 * c2 = (1 - u 2) * c0 := by
      rw [hc0, hc2]; linear_combination m 1 * hnu - n 1 * hmu
    have a1 : u 1 * c2 = (1 - u 2) * c1 := by
      rw [hc1, hc2]; linear_combination (-m 0) * hnu + n 0 * hmu
    have b0 : v 0 * c2 = (1 - v 2) * c0 := by
      rw [hc0, hc2]; linear_combination m 1 * hnv - n 1 * hmv
    have b1 : v 1 * c2 = (1 - v 2) * c1 := by
      rw [hc1, hc2]; linear_combination (-m 0) * hnv + n 0 * hmv
    have hc2p : 0 < c2 ^ 2 := by positivity
    have hQ : 0 ≤ c0 ^ 2 + c1 ^ 2 := by positivity
    have eu : (1 - u 2) * ((1 - u 2) * (c0 ^ 2 + c1 ^ 2)) = (1 - u 2) * ((1 + u 2) * c2 ^ 2) := by
      linear_combination (c2 ^ 2) * hus - (u 0 * c2 + (1 - u 2) * c0) * a0
        - (u 1 * c2 + (1 - u 2) * c1) * a1
    have ev : (1 - v 2) * ((1 - v 2) * (c0 ^ 2 + c1 ^ 2)) = (1 - v 2) * ((1 + v 2) * c2 ^ 2) := by
      linear_combination (c2 ^ 2) * hvs - (v 0 * c2 + (1 - v 2) * c0) * b0
        - (v 1 * c2 + (1 - v 2) * c1) * b1
    have eu' := mul_left_cancel₀ (by linarith : (1 - u 2) ≠ 0) eu
    have ev' := mul_left_cancel₀ (by linarith : (1 - v 2) ≠ 0) ev
    have h2 : u 2 = v 2 := by
      have : (u 2 - v 2) * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) = 0 := by linear_combination ev' - eu'
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have h0 : u 0 = v 0 := by
      apply mul_right_cancel₀ hP; rw [a0, b0, h2]
    have h1 : u 1 = v 1 := by
      apply mul_right_cancel₀ hP; rw [a1, b1, h2]
    apply huv
    funext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hdot : (n 0 * m 0 + n 1 * m 1) ^ 2 = 1 := by
    have : (n 0 * m 0 + n 1 * m 1) ^ 2 + c2 ^ 2 = (n 0 ^ 2 + n 1 ^ 2) * (m 0 ^ 2 + m 1 ^ 2) := by
      rw [hc2]; ring
    rw [hP, hnn, hmn] at this; linarith
  have hfac : (n 0 * m 0 + n 1 * m 1 - 1) * (n 0 * m 0 + n 1 * m 1 + 1) = 0 := by
    linear_combination hdot
  rcases mul_eq_zero.mp hfac with hd | hd
  · have hs : (n 0 - m 0) ^ 2 + (n 1 - m 1) ^ 2 = 0 := by
      linear_combination hnn + hmn - 2 * hd
    have e0 : n 0 = m 0 := by
      have h : (n 0 - m 0) ^ 2 = 0 := by linarith [sq_nonneg (n 0 - m 0), sq_nonneg (n 1 - m 1)]
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      linarith
    have e1 : n 1 = m 1 := by
      have h : (n 1 - m 1) ^ 2 = 0 := by linarith [sq_nonneg (n 1 - m 1), sq_nonneg (n 0 - m 0)]
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      linarith
    have e2 : n 2 = m 2 := by
      have : (n 2 - m 2) * (1 - u 2) = 0 := by
        rw [e0, e1] at hnu; linear_combination hnu - hmu
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exfalso; linarith
    funext i; fin_cases i
    · exact e0
    · exact e1
    · exact e2
  · exfalso
    have hs : (n 0 + m 0) ^ 2 + (n 1 + m 1) ^ 2 = 0 := by
      linear_combination hnn + hmn + 2 * hd
    have e0 : n 0 = - m 0 := by
      have h : (n 0 + m 0) ^ 2 = 0 := by linarith [sq_nonneg (n 0 + m 0), sq_nonneg (n 1 + m 1)]
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      linarith
    have e1 : n 1 = - m 1 := by
      have h : (n 1 + m 1) ^ 2 = 0 := by linarith [sq_nonneg (n 1 + m 1), sq_nonneg (n 0 + m 0)]
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      linarith
    rcases hns with h | ⟨h, h'⟩ <;> rcases hms with g | ⟨g, g'⟩
    all_goals linarith
