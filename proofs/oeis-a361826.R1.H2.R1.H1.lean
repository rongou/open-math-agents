import OMAReductions.R_oeis_a361826_R1_H2_R1

-- Step oeis-a361826.R1.H2.R1.H1
-- Credit: @shingokmg
-- Method: f(t) = t - q sin² t rises on [0, t₀] (t₀ = arcsin(1/q)/2), falls on [t₀, π/4] and is negative
-- on [π/4, π/2] since q ≥ 4; so its positive values on [0, π/2] are exactly (0, f(t₀)] (IVT).

namespace OMA.P_oeis_a361826_R1_H2_R1_H1

open Real Set

lemma hd (q t : ℝ) : HasDerivAt (fun t => t - q * sin t ^ 2) (1 - q * sin (2 * t)) t := by
  have h1 := ((hasDerivAt_sin t).pow 2).const_mul q
  have h2 := (hasDerivAt_id' t).sub h1
  have e : (fun t => t - q * sin t ^ 2) = (fun x => x) - fun y => q * (sin ^ 2) y := by
    ext y; simp
  rw [e, sin_two_mul]
  refine h2.congr_deriv ?_
  simp

lemma sq_half (t : ℝ) (h1 : π / 4 ≤ t) (h2 : t ≤ π / 2) : 1 / 2 ≤ sin t ^ 2 := by
  have hs : sin (π / 4) ≤ sin t :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h2 h1
  rw [sin_pi_div_four] at hs
  have h0 : 0 ≤ √2 / 2 := by positivity
  have := mul_le_mul hs hs h0 (h0.trans hs)
  have h22 : √2 / 2 * (√2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  nlinarith

end OMA.P_oeis_a361826_R1_H2_R1_H1

open Real Set OMA.P_oeis_a361826_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a361826_R1_H2_R1.H1 := by
  intro q D hq hD
  set f : ℝ → ℝ := fun t => t - q * sin t ^ 2 with hf
  set t0 := arcsin (1 / q) / 2 with ht0
  have hq1 : 1 / q ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hq0 : 0 < 1 / q := by positivity
  have ha0 : 0 ≤ arcsin (1 / q) := arcsin_nonneg.mpr hq0.le
  have ha1 : arcsin (1 / q) ≤ π / 2 := arcsin_le_pi_div_two _
  have hsa : sin (2 * t0) = 1 / q := by
    rw [ht0, show 2 * (arcsin (1 / q) / 2) = arcsin (1 / q) by ring]
    exact sin_arcsin (by linarith) hq1
  have ht00 : 0 ≤ t0 := by rw [ht0]; linarith
  have ht0pi : t0 ≤ π / 4 := by rw [ht0]; linarith
  have hcont : Continuous f := by rw [hf]; fun_prop
  have hderiv : ∀ t, deriv f t = 1 - q * sin (2 * t) := fun t => (hd q t).deriv
  have hdiff : Differentiable ℝ f := fun t => (hd q t).differentiableAt
  -- increasing on [0, t0]
  have hmono : MonotoneOn f (Icc 0 t0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn (hdiff.differentiableOn.mono (fun _ _ => trivial)) (fun x hx => ?_)
    rw [interior_Icc] at hx
    rw [hderiv]
    have : sin (2 * x) ≤ sin (2 * t0) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, pi_pos]) (by linarith) (by linarith [hx.2])
    rw [hsa] at this
    have : q * sin (2 * x) ≤ q * (1 / q) := mul_le_mul_of_nonneg_left this (by linarith)
    rw [mul_one_div_cancel (by linarith)] at this
    linarith
  have hanti : AntitoneOn f (Icc t0 (π / 4)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn (hdiff.differentiableOn.mono (fun _ _ => trivial)) (fun x hx => ?_)
    rw [interior_Icc] at hx
    rw [hderiv]
    have : sin (2 * t0) ≤ sin (2 * x) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [hx.2]) (by linarith [hx.1])
    rw [hsa] at this
    have : q * (1 / q) ≤ q * sin (2 * x) := mul_le_mul_of_nonneg_left this (by linarith)
    rw [mul_one_div_cancel (by linarith)] at this
    linarith
  have hft0 : f t0 = arcsin (1 / q) / 2 - q * sin (arcsin (1 / q) / 2) ^ 2 := rfl
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, hDt⟩
    change D = f t at hDt
    rw [← hft0, hDt]
    rcases le_total t t0 with h | h
    · exact hmono ⟨h0, h⟩ ⟨ht00, le_rfl⟩ h
    rcases le_total t (π / 4) with h' | h'
    · exact hanti ⟨le_rfl, ht0pi⟩ ⟨h, h'⟩ h
    · exfalso
      have := sq_half t h' h1
      have hpi := pi_lt_d2
      have : f t ≤ π / 2 - q / 2 := by
        simp only [hf]; nlinarith
      linarith
  · intro hle
    rw [← hft0] at hle
    have hf0 : f 0 = 0 := by simp [hf]
    have := intermediate_value_Icc ht00 hcont.continuousOn ⟨by rw [hf0]; exact hD.le, hle⟩
    obtain ⟨t, ⟨h0, h1⟩, hft⟩ := this
    exact ⟨t, ⟨h0, by linarith [pi_pos]⟩, hft.symm⟩
