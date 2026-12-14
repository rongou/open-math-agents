import OMAStatements.S_arxiv_2006_11762

open OMA.S_arxiv_2006_11762

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11762.main := by
  intro d x y hne hne_neg
  set a := ‖x + y‖
  set b := ‖x - y‖
  have ha : 0 < a := norm_pos_iff.mpr fun h => hne_neg (eq_neg_of_add_eq_zero_left h)
  have hb : 0 < b := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hab : 0 < a + b := add_pos ha hb
  have hab' : a + b ≠ 0 := hab.ne'
  have ha2 : a ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 := by
    simpa [a] using norm_add_sq_real x y
  have hb2 : b ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
    simpa [b] using norm_sub_sq_real x y
  have hu : ‖x‖ ^ 2 + ‖y‖ ^ 2 = (a ^ 2 + b ^ 2) / 2 := by linarith
  have hc : inner ℝ x y = (a ^ 2 - b ^ 2) / 4 := by linarith
  have htau : tauMinus x y = (a - b) / (a + b) := by
    unfold tauMinus
    refold_let a b
    rw [hu, hc]
    have hden : (a ^ 2 + b ^ 2) / 2 + b * a ≠ 0 := by nlinarith
    field_simp
    ring
  have hQ : calQ x y (tauMinus x y) *
      (b * a + ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y ^ 2) = -(2 * b * a) * calD x y := by
    unfold calQ calD
    rw [htau, hc]
    rw [sub_sub, add_assoc, hu]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, hQ, ?_⟩
  · intro hinner
    have hab_ne : a - b ≠ 0 := by
      intro h0
      apply hinner
      rw [hc]
      nlinarith
    have hab2 : a ^ 2 - b ^ 2 ≠ 0 := by rw [(Commute.all a b).sq_sub_sq]; exact mul_ne_zero hab' hab_ne
    refine ⟨?_, ?_⟩
    · rw [htau, hu, hc]
      field_simp
      ring
    · unfold calR
      rw [htau, hu, hc]
      field_simp
      ring
  · rw [htau, lt_div_iff₀ hab, div_lt_iff₀ hab]
    constructor <;> linarith
  · rw [htau]; field_simp; ring
  · rw [htau]; field_simp; ring
  · intro hden
    rw [div_mul_eq_mul_div, eq_div_iff hden]
    exact hQ
