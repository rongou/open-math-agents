import OMAStatements.S_mo_413170

namespace OMA.P_mo_413170

open Filter Topology

private lemma hasDerivAt_quad (A B C t : ℝ) :
    HasDerivAt (fun x : ℝ => A + B * x + C * x ^ 2) (B + 2 * C * t) t := by
  have h1 : HasDerivAt (fun x : ℝ => B * x) B t := by
    simpa using (hasDerivAt_id t).const_mul B
  have h2 : HasDerivAt (fun x : ℝ => C * x ^ 2) (2 * C * t) t := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact (hp.const_mul C).congr_deriv (by ring)
  exact ((h1.const_add A).add h2).congr_deriv (by ring)

private lemma deriv_log_quad_near_zero {A B C : ℝ} (hA : 0 < A) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun x : ℝ => Real.log (A + B * x + C * x ^ 2)) t =
        (B + 2 * C * t) / (A + B * t + C * t ^ 2) := by
  have hcont : Continuous (fun x : ℝ => A + B * x + C * x ^ 2) := by fun_prop
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < A + B * t + C * t ^ 2 :=
    hcont.continuousAt.eventually (Ioi_mem_nhds (by simpa using hA))
  filter_upwards [hpos] with t ht
  exact ((hasDerivAt_quad A B C t).log ht.ne').deriv

private lemma deriv_deriv_log_quad_zero {A B C : ℝ} (hA : 0 < A) :
    deriv (deriv (fun x : ℝ => Real.log (A + B * x + C * x ^ 2))) 0 =
      (2 * C * A - B ^ 2) / A ^ 2 := by
  have hev := deriv_log_quad_near_zero (A := A) (B := B) (C := C) hA
  rw [Filter.EventuallyEq.deriv_eq hev]
  have hnum : HasDerivAt (fun t : ℝ => B + 2 * C * t) (2 * C) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (2 * C) * t) (2 * C) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * C)
    exact (h1.const_add B).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ => A + B * t + C * t ^ 2) B 0 := by
    simpa using hasDerivAt_quad A B C 0
  have hA0 : A + B * 0 + C * (0 : ℝ) ^ 2 ≠ 0 := by simpa using hA.ne'
  have hq := hnum.fun_div hden hA0
  simpa [pow_two] using hq.deriv

private lemma norm_add_smul_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a ξ : V) (z : ℂ) :
    ‖a + z • ξ‖ ^ 2 = ‖a‖ ^ 2 + 2 * (z * inner ℂ a ξ).re + ‖z‖ ^ 2 * ‖ξ‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ) a (z • ξ), inner_smul_right, norm_smul, mul_pow]
  rfl

private lemma fubiniStudyForm_diag_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a ξ : V) :
    OMA.S_mo_413170.fubiniStudyForm a ξ ξ =
      (((‖ξ‖ ^ 2 * ‖a‖ ^ 2 - ‖inner ℂ a ξ‖ ^ 2) / ‖a‖ ^ 4 : ℝ) : ℂ) := by
  unfold OMA.S_mo_413170.fubiniStudyForm
  have h1 : inner ℂ ξ ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ξ]
  have h2 : inner ℂ ξ a * inner ℂ a ξ = ((‖inner ℂ a ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm a ξ]
    simpa [Complex.ofReal_pow] using Complex.conj_mul' (inner ℂ a ξ)
  rw [h1, h2]
  push_cast
  ring

end OMA.P_mo_413170

theorem OMA.solution : type_of% @OMA.S_mo_413170.main := by
  open Filter Topology in
  intro V _ _ a ha
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have ha_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos ha_pos
  have ha4_ne : ((‖a‖ ^ 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ξ η
    unfold OMA.S_mo_413170.fubiniStudyForm
    simp only [map_div₀, map_sub, map_mul, Complex.conj_ofReal, inner_conj_symm]
    ring
  · intro c hc ξ η
    unfold OMA.S_mo_413170.fubiniStudyForm
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hcc : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.ofReal_pow] using Complex.conj_mul' c
    have hnorm : ‖c • a‖ = ‖c‖ * ‖a‖ := norm_smul c a
    rw [hnorm, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right]
    simp only [mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
    have h1 : starRingEnd ℂ c * (c * inner ℂ ξ η) = ((‖c‖ ^ 2 : ℝ) : ℂ) * inner ℂ ξ η := by
      rw [← mul_assoc, hcc]
    have h2 : (starRingEnd ℂ c * (c * inner ℂ ξ a)) * (starRingEnd ℂ c * (c * inner ℂ a η)) =
        ((‖c‖ ^ 4 : ℝ) : ℂ) * (inner ℂ ξ a * inner ℂ a η) := by
      calc (starRingEnd ℂ c * (c * inner ℂ ξ a)) * (starRingEnd ℂ c * (c * inner ℂ a η))
          = (starRingEnd ℂ c * c) * (starRingEnd ℂ c * c) * (inner ℂ ξ a * inner ℂ a η) := by ring
        _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ) * (inner ℂ ξ a * inner ℂ a η) := by rw [hcc]
        _ = ((‖c‖ ^ 4 : ℝ) : ℂ) * (inner ℂ ξ a * inner ℂ a η) := by push_cast; ring
    rw [h1, h2]
    have hc_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have ha_ne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    push_cast
    field_simp [hc_ne, ha_ne]
  · intro c ξ
    constructor
    · unfold OMA.S_mo_413170.fubiniStudyForm
      rw [inner_smul_left, inner_smul_left]
      have haa : inner ℂ a a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℂ) a
      rw [haa]
      ring
    · unfold OMA.S_mo_413170.fubiniStudyForm
      rw [inner_smul_right, inner_smul_right]
      have haa : inner ℂ a a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℂ) a
      rw [haa]
      ring
  · intro ξ
    rw [OMA.P_mo_413170.fubiniStudyForm_diag_eq]
    refine ⟨Complex.ofReal_im _, ?_, ?_⟩
    · rw [Complex.ofReal_re]
      apply div_nonneg _ (by positivity)
      have hcs : ‖inner ℂ a ξ‖ ≤ ‖a‖ * ‖ξ‖ := norm_inner_le_norm a ξ
      have hsq : ‖inner ℂ a ξ‖ ^ 2 ≤ (‖a‖ * ‖ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs 2
      nlinarith
    · intro horth hξ
      rw [Complex.ofReal_re, horth, norm_zero, zero_pow two_ne_zero, sub_zero]
      have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      positivity
  · intro ξ ρ
    refine ⟨?_, ?_, ?_⟩
    · have hx_eq : (fun x : ℝ => Real.log (‖a + (x : ℂ) • ξ‖ ^ 2)) =
          fun x : ℝ => Real.log (‖a‖ ^ 2 + (2 * (inner ℂ a ξ).re) * x + ‖ξ‖ ^ 2 * x ^ 2) := by
        ext x
        congr 1
        rw [OMA.P_mo_413170.norm_add_smul_sq]
        simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        ring
      have hy_eq : (fun y : ℝ => Real.log (‖a + ((y : ℂ) * Complex.I) • ξ‖ ^ 2)) =
          fun y : ℝ => Real.log (‖a‖ ^ 2 + (-2 * (inner ℂ a ξ).im) * y + ‖ξ‖ ^ 2 * y ^ 2) := by
        ext y
        congr 1
        rw [OMA.P_mo_413170.norm_add_smul_sq]
        have hre : (((y : ℂ) * Complex.I) * inner ℂ a ξ).re = -y * (inner ℂ a ξ).im := by
          simp
        have hnorm : ‖(y : ℂ) * Complex.I‖ ^ 2 = y ^ 2 := by
          simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [hre, hnorm]
        ring
      rw [hx_eq, hy_eq,
        OMA.P_mo_413170.deriv_deriv_log_quad_zero ha_sq_pos,
        OMA.P_mo_413170.deriv_deriv_log_quad_zero ha_sq_pos,
        OMA.P_mo_413170.fubiniStudyForm_diag_eq, Complex.ofReal_re]
      have hnsq : ‖inner ℂ a ξ‖ ^ 2 = (inner ℂ a ξ).re ^ 2 + (inner ℂ a ξ).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [hnsq]
      have ha4 : ‖a‖ ^ 4 ≠ 0 := by positivity
      field_simp
      ring
    · have hu_eq : (fun u : ℝ => Real.log (‖a‖ ^ 2 + u ^ 2 * ρ)) =
          fun u : ℝ => Real.log (‖a‖ ^ 2 + 0 * u + ρ * u ^ 2) := by
        ext u; congr 1; ring
      rw [hu_eq, OMA.P_mo_413170.deriv_deriv_log_quad_zero ha_sq_pos]
      have ha2 : ‖a‖ ^ 2 ≠ 0 := ha_sq_pos.ne'
      field_simp
      ring
    · have hinner_ev : ∀ᶠ u in 𝓝 (0 : ℝ),
          deriv (fun x : ℝ => Real.log (‖a + (x : ℂ) • ξ‖ ^ 2 + u ^ 2 * ρ)) 0 =
            (2 * (inner ℂ a ξ).re) / (‖a‖ ^ 2 + u ^ 2 * ρ) := by
        have hcont : Continuous (fun u : ℝ => ‖a‖ ^ 2 + u ^ 2 * ρ) := by fun_prop
        have hpos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < ‖a‖ ^ 2 + u ^ 2 * ρ :=
          hcont.continuousAt.eventually (Ioi_mem_nhds (by simpa using ha_sq_pos))
        filter_upwards [hpos] with u hu
        have hrew : (fun x : ℝ => Real.log (‖a + (x : ℂ) • ξ‖ ^ 2 + u ^ 2 * ρ)) =
            fun x : ℝ => Real.log ((‖a‖ ^ 2 + u ^ 2 * ρ) + (2 * (inner ℂ a ξ).re) * x + ‖ξ‖ ^ 2 * x ^ 2) := by
          ext x
          congr 1
          rw [OMA.P_mo_413170.norm_add_smul_sq]
          simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          ring
        rw [hrew]
        have hd := OMA.P_mo_413170.hasDerivAt_quad (‖a‖ ^ 2 + u ^ 2 * ρ) (2 * (inner ℂ a ξ).re) (‖ξ‖ ^ 2) 0
        have hlog := hd.log (by simpa using hu.ne')
        simpa using hlog.deriv
      rw [Filter.EventuallyEq.deriv_eq hinner_ev]
      have hden : HasDerivAt (fun u : ℝ => ‖a‖ ^ 2 + u ^ 2 * ρ) 0 0 := by
        have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * (0 : ℝ)) 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
        have hm := (hp.mul_const ρ).const_add (‖a‖ ^ 2)
        simpa using hm
      have hq := (hasDerivAt_const (0 : ℝ) (2 * (inner ℂ a ξ).re)).fun_div hden (by simpa using ha_sq_pos.ne')
      simpa using hq.deriv
