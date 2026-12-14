import OMAStatements.S_mo_445333
import Mathlib

lemma OMA.re_star_mul_self_445333 (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp [Complex.normSq_apply, Complex.mul_re]

theorem OMA.solution : type_of% @OMA.S_mo_445333.main := by
  intro φ μ hμ j horth hlen hcw v
  set n := Complex.normSq μ with hn_def
  set u := j v with hu
  set A := OMA.S_mo_445333.coframe μ v with hA
  set Bv := OMA.S_mo_445333.coframe μ u with hB
  have hexp : 0 < Real.exp (2 * φ) := Real.exp_pos _
  have h1 : (star A * Bv).re = 0 := by
    have := horth v
    unfold OMA.S_mo_445333.metricPair at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hexp.ne'
    · exact h
  have h2 : Complex.normSq Bv = Complex.normSq A := by
    have := hlen v
    unfold OMA.S_mo_445333.metricPair at this
    have := mul_left_cancel₀ hexp.ne' this
    rwa [OMA.re_star_mul_self_445333, OMA.re_star_mul_self_445333] at this
  -- Bv = ε I A
  obtain ⟨ε, hε, hBA⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Bv = (ε : ℂ) * Complex.I * A := by
    set c := star A * Bv with hc
    have hcn : c.im ^ 2 = (Complex.normSq A) ^ 2 := by
      have e1 : Complex.normSq c = Complex.normSq A * Complex.normSq A := by
        rw [hc, Complex.normSq_mul, h2]; simp
      rw [Complex.normSq_apply, h1] at e1
      nlinarith
    have hcI : c = (c.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [h1]
    have hAc : (Complex.normSq A : ℂ) * Bv = A * c := by
      rw [hc, ← mul_assoc, Complex.star_def, Complex.mul_conj]
    by_cases hA0 : A = 0
    · have : Bv = 0 := by
        rw [hA0, map_zero] at h2
        exact Complex.normSq_eq_zero.mp h2
      exact ⟨1, Or.inl rfl, by rw [this, hA0]; simp⟩
    have hnA : (Complex.normSq A : ℂ) ≠ 0 := by
      exact_mod_cast (Complex.normSq_pos.mpr hA0).ne'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcn with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      apply mul_left_cancel₀ hnA
      rw [hAc, hcI, h]; push_cast; ring
    · refine ⟨-1, Or.inr rfl, ?_⟩
      apply mul_left_cancel₀ hnA
      rw [hAc, hcI, h]; push_cast; ring
  -- invert the coframe
  have hBA' : u + μ * star u = (ε : ℂ) * Complex.I * (v + μ * star v) := hBA
  have hs : star u + star μ * u = -((ε : ℂ) * Complex.I) * (star v + star μ * v) := by
    have := congrArg star hBA'
    simp only [star_add, star_mul, star_star, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_conj] at this
    simp only [Complex.star_def]
    linear_combination this
  have hmn : μ * star μ = (n : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
  have E3 : ((1 : ℂ) - n) * u =
      (ε : ℂ) * Complex.I * ((1 + (n : ℂ)) * v + 2 * μ * star v) := by
    linear_combination hBA' - μ * hs + (u + (ε : ℂ) * Complex.I * v) * hmn
  set W := (1 + (n : ℂ)) * v + 2 * μ * star v with hW
  by_cases hv : v = 0
  · have hu0 : u = 0 := by rw [hu, hv, map_zero]
    have hW0 : W = 0 := by rw [hW, hv]; simp
    rw [hu0, hW0]; simp
  have hnn : n = ‖μ‖ ^ 2 := by rw [hn_def, Complex.normSq_eq_norm_sq]
  have hm1 : ‖μ‖ ≠ 1 := by
    intro h; apply hμ; rw [hnn, h]; norm_num
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hP : 0 < (star v * W).re := by
    have e : star v * W = ((1 + n : ℝ) : ℂ) * (star v * v) + 2 * (μ * star v ^ 2) := by
      rw [hW]; push_cast; ring
    have hb : |(μ * star v ^ 2).re| ≤ ‖μ‖ * ‖v‖ ^ 2 :=
      (Complex.abs_re_le_norm _).trans (by simp [norm_mul, norm_pow])
    have e2 : (star v * W).re = (1 + n) * ‖v‖ ^ 2 + 2 * (μ * star v ^ 2).re := by
      rw [e, Complex.add_re, Complex.re_ofReal_mul, OMA.re_star_mul_self_445333,
        Complex.normSq_eq_norm_sq]
      simp
    rw [e2, hnn]
    have hb' := (abs_le.mp hb).1
    have hne : ‖μ‖ - 1 ≠ 0 := sub_ne_zero.mpr hm1
    have hpos : 0 < (‖μ‖ - 1) ^ 2 * ‖v‖ ^ 2 :=
      mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))) (by positivity)
    nlinarith
  have hIm : (star v * u).im < 0 := hcw v hv
  have E4 : (1 - n) * (star v * u).im = ε * (star v * W).re := by
    have e : ((1 - n : ℝ) : ℂ) * (star v * u) = (ε : ℂ) * (Complex.I * (star v * W)) := by
      push_cast; linear_combination star v * E3
    have := congrArg Complex.im e
    rwa [Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.I_mul_im] at this
  rcases hε with rfl | rfl
  · have hneg : 1 - n < 0 := by nlinarith
    rw [abs_of_neg hneg, eq_div_iff (Complex.ofReal_ne_zero.mpr (by intro h; linarith))]
    push_cast
    push_cast at E3
    linear_combination -E3
  · have hpos : 0 < 1 - n := by nlinarith
    rw [abs_of_pos hpos, eq_div_iff (Complex.ofReal_ne_zero.mpr (by intro h; linarith))]
    push_cast
    push_cast at E3
    linear_combination E3

