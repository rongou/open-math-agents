import OMAStatements.S_arxiv_2006_07189

open OMA.S_arxiv_2006_07189

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_07189.main := by
  intro x₁ x₂ h₁ h₁₂ h₂
  dsimp
  let d := x₂ - x₁
  let s := x₂ + x₁
  have hd : 0 ≤ d := sub_nonneg.mpr h₁₂
  have hd' : d ≤ 1 := by dsimp [d]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hs' : s ≤ 2 := by dsimp [s]; linarith
  have hsin : d ≤ Real.sin (Real.pi / 2 * d) := Real.le_sin_mul hd hd'
  have hid : Real.cos (Real.pi * x₁) - Real.cos (Real.pi * x₂) =
      2 * Real.sin (Real.pi / 2 * s) * Real.sin (Real.pi / 2 * d) := by
    rw [Real.cos_sub_cos]
    rw [show (Real.pi * x₁ + Real.pi * x₂) / 2 = Real.pi / 2 * s by dsimp [s]; ring]
    rw [show (Real.pi * x₁ - Real.pi * x₂) / 2 = -(Real.pi / 2 * d) by dsimp [d]; ring]
    rw [Real.sin_neg]
    ring
  have hscale : 0 ≤ Real.sqrt 2 / Real.pi ^ 2 := by positivity
  constructor
  · intro h
    have hs₁ : s ≤ 1 := by dsimp [s]; linarith
    have hsin₂ := Real.le_sin_mul hs hs₁
    have hp := mul_le_mul hsin₂ hsin hd (hs.trans hsin₂)
    have ha : 0 ≤ s * d := mul_nonneg hs hd
    have hb : d * s / 8 ≤ Real.cos (Real.pi * x₁) - Real.cos (Real.pi * x₂) := by
      rw [hid]
      nlinarith
    calc
      _ = (Real.sqrt 2 / Real.pi ^ 2) * (d * s / 8) := by dsimp [d, s]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hscale
  · intro h
    have ht : 0 ≤ 2 - s := sub_nonneg.mpr hs'
    have ht' : 2 - s ≤ 1 := by dsimp [s]; linarith
    have hsin₂ := Real.le_sin_mul ht ht'
    rw [show Real.pi / 2 * (2 - s) = Real.pi - Real.pi / 2 * s by ring,
      Real.sin_pi_sub] at hsin₂
    have hp := mul_le_mul hsin₂ hsin hd (ht.trans hsin₂)
    have ha : 0 ≤ (2 - s) * d := mul_nonneg ht hd
    have hb : d * (1 - s / 2) / 2 ≤ Real.cos (Real.pi * x₁) - Real.cos (Real.pi * x₂) := by
      rw [hid]
      nlinarith
    calc
      _ = (Real.sqrt 2 / Real.pi ^ 2) * (d * (1 - s / 2) / 2) := by dsimp [d, s]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hscale
