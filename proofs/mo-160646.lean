import OMAStatements.S_mo_160646

open OMA.S_mo_160646

namespace OMA.P_mo_160646

lemma key (x y : ℂ) (hx : x ^ 2 = 12) (hy : y ^ 2 = -1) :
    (1 + x * y) / 13 * (1 + 4 * ((1 + x * y) / 13) + ((1 + x * y) / 13) ^ 2) *
        (1 - (1 - x * y) / 13) ^ 4 =
      (1 - x * y) / 13 * (1 + 4 * ((1 - x * y) / 13) + ((1 - x * y) / 13) ^ 2) *
        (1 - (1 + x * y) / 13) ^ 4 := by
  linear_combination
    (2 * x * y ^ 3 * (x ^ 4 * y ^ 4 + 12 * x ^ 2 * y ^ 4 + 3780 * x ^ 2 * y ^ 2 + 144 * y ^ 4
      + 45360 * y ^ 2 + 650016) / 62748517) * hx
    + (3456 * x * y * (y ^ 2 + 14) * (y ^ 2 + 300) / 62748517) * hy

lemma normlt (s : ℝ) (hs : s ^ 2 = 12) (hpos : 0 < s) (c : ℝ) (hc : c = 1 ∨ c = -1) :
    ‖(1 + (c * s : ℝ) * Complex.I) / 13‖ < 1 := by
  have h4 : s < 4 := by nlinarith
  rw [norm_div]
  have h13 : ‖(13 : ℂ)‖ = 13 := by simp
  rw [h13, div_lt_one (by norm_num)]
  calc ‖(1 : ℂ) + ((c * s : ℝ) : ℂ) * Complex.I‖
      ≤ ‖(1 : ℂ)‖ + ‖((c * s : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = 1 + |c * s| := by simp
    _ < 13 := by
      rcases hc with hc | hc <;> subst hc <;> simp [abs_of_pos hpos] <;> linarith

end OMA.P_mo_160646

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160646.main) := by
  rintro ⟨g, hg⟩
  obtain ⟨s, hs, hpos⟩ : ∃ s : ℝ, s ^ 2 = 12 ∧ 0 < s :=
    ⟨2 * Real.sqrt 3, by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num, by positivity⟩
  have hz := hg _ (OMA.P_mo_160646.normlt s hs hpos 1 (Or.inl rfl))
  have hw := hg _ (OMA.P_mo_160646.normlt s hs hpos (-1) (Or.inr rfl))
  have hsC : (s : ℂ) ^ 2 = 12 := by exact_mod_cast hs
  have hne : ∀ c : ℝ, c = 1 ∨ c = -1 →
      (1 - (1 + ((c * s : ℝ) : ℂ) * Complex.I) / 13) ^ 4 ≠ 0 := by
    intro c hc h
    have h1 := pow_eq_zero_iff (n := 4) (by norm_num) |>.mp h
    have h2 : ((c * s : ℝ) : ℂ) * Complex.I = 12 := by linear_combination -13 * h1
    have h3 := congrArg Complex.re h2
    simp at h3
  have heq : liNegThree ((1 + ((1 * s : ℝ) : ℂ) * Complex.I) / 13)
      = liNegThree ((1 + ((-1 * s : ℝ) : ℂ) * Complex.I) / 13) := by
    unfold liNegThree
    rw [div_eq_div_iff (hne 1 (Or.inl rfl)) (hne (-1) (Or.inr rfl))]
    push_cast
    have := OMA.P_mo_160646.key (s : ℂ) Complex.I hsC Complex.I_sq
    linear_combination this
  rw [heq, hw] at hz
  have h5 := congrArg Complex.im hz
  simp at h5
  linarith
