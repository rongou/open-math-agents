import OMAStatements.S_mo_154302
import Mathlib
-- Credit: @pankajarm

open scoped ContDiff
open Complex Metric

namespace OMA.X154302
open OMA.S_mo_154302

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cr_of_radial (J : Space E → Space E →L[ℝ] Space E) (u : Space E → ℝ) (z : Space E)
    (hJ : ∀ v, J z (J z v) = -v) (hu : DifferentiableAt ℝ u z)
    (hr : HasFDerivAt (radial J u) (form J u z) z) :
    CR J (fun z => (u z : ℂ) + I * (radial J u z : ℂ)) z := by
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp z hu.hasFDerivAt
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp z hr).const_mul I
  have h3 := h1.add h2
  have h3' : HasFDerivAt (fun z => (u z : ℂ) + I * (radial J u z : ℂ)) _ z := h3
  intro v
  rw [h3'.fderiv]
  simp [form, hJ]
  linear_combination ((fderiv ℝ u z v : ℝ) : ℂ) * Complex.I_sq

theorem im_hasFDerivAt (J : Space E → Space E →L[ℝ] Space E) (F : Space E → ℂ) (z : Space E)
    (hF : DifferentiableAt ℝ F z) (hCR : CR J F z) :
    HasFDerivAt (fun z => (F z).im) (form J (fun z => (F z).re) z) z := by
  have hre : HasFDerivAt (fun z => (F z).re) (Complex.reCLM.comp (fderiv ℝ F z)) z :=
    Complex.reCLM.hasFDerivAt.comp z hF.hasFDerivAt
  have him : HasFDerivAt (fun z => (F z).im) (Complex.imCLM.comp (fderiv ℝ F z)) z :=
    Complex.imCLM.hasFDerivAt.comp z hF.hasFDerivAt
  convert him using 1
  rw [form, hre.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  have := congrArg Complex.im (hCR v)
  simp at this
  simp
  linarith

end OMA.X154302

namespace OMA.X154302
open OMA.S_mo_154302

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem radial_eq (J : Space E → Space E →L[ℝ] Space E) (F : Space E → ℂ) (r : ℝ) (hr : 0 < r)
    (hF : ∀ z ∈ ball (0 : Space E) r, ContDiffAt ℝ ∞ F z ∧ (F z = 0 ↔ divisor z) ∧ CR J F z)
    (z : Space E) (hz : z ∈ ball (0 : Space E) r) :
    radial J (fun z => (F z).re) z = (F z).im := by
  have hseg : ∀ t ∈ Set.uIcc (0:ℝ) 1, t • z ∈ ball (0 : Space E) r := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg z, ht.2]
  have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun t : ℝ => (F (t • z)).im) ((fderiv ℝ F (t • z) z).im) t := by
    intro t ht
    have hd : DifferentiableAt ℝ F (t • z) :=
      ((hF _ (hseg t ht)).1).differentiableAt (by simp)
    have h1 : HasDerivAt (fun t : ℝ => t • z) z t := by
      simpa using (hasDerivAt_id t).smul_const z
    have := (Complex.imCLM.hasFDerivAt.comp (t • z) hd.hasFDerivAt).comp_hasDerivAt t h1
    exact this
  have hcont : ContinuousOn (fun t : ℝ => (fderiv ℝ F (t • z) z).im) (Set.uIcc 0 1) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have hc : ContinuousAt (fderiv ℝ F) (t • z) :=
      ((hF _ (hseg t ht)).1.fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : ContinuousAt (fun t : ℝ => fderiv ℝ F (t • z)) t :=
      ContinuousAt.comp (f := fun t : ℝ => t • z) hc (by fun_prop)
    exact Complex.continuous_im.continuousAt.comp (h2.clm_apply continuousAt_const)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hcongr : radial J (fun z => (F z).re) z = ∫ t in (0:ℝ)..1, (fderiv ℝ F (t • z) z).im := by
    unfold radial
    apply intervalIntegral.integral_congr
    intro t ht
    have hd : DifferentiableAt ℝ F (t • z) :=
      ((hF _ (hseg t ht)).1).differentiableAt (by simp)
    have h1 := im_hasFDerivAt J F (t • z) hd (hF _ (hseg t ht)).2.2
    have h2 := Complex.imCLM.hasFDerivAt.comp (t • z) hd.hasFDerivAt
    have := h1.unique h2
    simp only
    rw [this]
    rfl
  have h0 : F 0 = 0 := ((hF 0 (mem_ball_self hr)).2.1).2 rfl
  rw [hcongr, hint]
  simp [h0]

theorem normal_facts (L : Space E →L[ℝ] Space E) (hJJ : ∀ v, L (L v) = -v)
    (hdiv : ∀ v : Space E, divisor v → divisor (L v)) :
    (L (0,1,0)).2.1 * (L (0,1,0)).2.1 + (L (0,1,0)).2.2 * (L (0,0,1)).2.1 = -1 ∧
    (L (0,1,0)).2.1 * (L (0,1,0)).2.2 + (L (0,1,0)).2.2 * (L (0,0,1)).2.2 = 0 := by
  set e1 := L (0,1,0) with he1
  have hdecomp : e1 = (e1.1, 0, 0) + e1.2.1 • ((0:E), (1:ℝ), (0:ℝ)) + e1.2.2 • ((0:E), (0:ℝ), (1:ℝ)) :=
    Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  have h := hJJ (0,1,0)
  rw [← he1, hdecomp, map_add, map_add, map_smul, map_smul, ← he1] at h
  have hd0 : (L (e1.1, 0, 0)).2 = 0 := hdiv _ rfl
  have h21 := congrArg (fun v : Space E => v.2.1) h
  have h22 := congrArg (fun v : Space E => v.2.2) h
  have hd1 : (L (e1.1, 0, 0)).2.1 = 0 := by rw [hd0]; rfl
  have hd2 : (L (e1.1, 0, 0)).2.2 = 0 := by rw [hd0]; rfl
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
    Prod.snd_neg, Prod.fst_neg, hd1, hd2] at h21 h22
  constructor <;> linarith

theorem normal_apply (L : Space E →L[ℝ] Space E)
    (hdiv : ∀ v : Space E, divisor v → divisor (L v)) (w : Space E) :
    (L w).2.1 = w.2.1 * (L (0,1,0)).2.1 + w.2.2 * (L (0,0,1)).2.1 ∧
    (L w).2.2 = w.2.1 * (L (0,1,0)).2.2 + w.2.2 * (L (0,0,1)).2.2 := by
  have hdecomp : w = (w.1, 0, 0) + w.2.1 • ((0:E), (1:ℝ), (0:ℝ)) + w.2.2 • ((0:E), (0:ℝ), (1:ℝ)) :=
    Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  have hd0 : (L (w.1, 0, 0)).2 = 0 := hdiv _ rfl
  have hd1 : (L (w.1, 0, 0)).2.1 = 0 := by rw [hd0]; rfl
  have hd2 : (L (w.1, 0, 0)).2.2 = 0 := by rw [hd0]; rfl
  have key : L w = L (w.1, 0, 0) + w.2.1 • L (0, 1, 0) + w.2.2 • L (0, 0, 1) := by
    conv_lhs => rw [hdecomp]
    simp only [map_add, map_smul]
  rw [key]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, hd1, hd2]
  constructor <;> ring

noncomputable def pp (J : Space E → Space E →L[ℝ] Space E) (x : E) : ℝ := (J (x, 0, 0) (0, 1, 0)).2.1
noncomputable def qq (J : Space E → Space E →L[ℝ] Space E) (x : E) : ℝ := (J (x, 0, 0) (0, 1, 0)).2.2
noncomputable def aa (J : Space E → Space E →L[ℝ] Space E) (x : E) : ℝ := (qq J x)⁻¹
noncomputable def bb (J : Space E → Space E →L[ℝ] Space E) (x : E) : ℝ := pp J x * (qq J x)⁻¹

noncomputable def Fn (J : Space E → Space E →L[ℝ] Space E) (z : Space E) : ℂ :=
  ((z.2.1 - z.2.2 * bb J z.1 : ℝ) : ℂ) + I * ((z.2.2 * aa J z.1 : ℝ) : ℂ)

theorem smooth_pq (J : Space E → Space E →L[ℝ] Space E) (x : E)
    (hJ : ContDiffAt ℝ ∞ J (x, 0, 0)) (hq : qq J x ≠ 0) :
    ContDiffAt ℝ ∞ (aa J) x ∧ ContDiffAt ℝ ∞ (bb J) x := by
  have hinc : ContDiffAt ℝ ∞ (fun x : E => ((x, 0, 0) : Space E)) x :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  have hJ' : ContDiffAt ℝ ∞ (fun x : E => J (x, 0, 0)) x := hJ.comp x hinc
  have hv : ContDiffAt ℝ ∞ (fun x : E => J (x, 0, 0) (0, 1, 0)) x :=
    hJ'.clm_apply contDiffAt_const
  have hp : ContDiffAt ℝ ∞ (pp J) x :=
    (contDiff_fst.contDiffAt).comp x ((contDiff_snd.contDiffAt).comp x hv)
  have hq' : ContDiffAt ℝ ∞ (qq J) x :=
    (contDiff_snd.contDiffAt).comp x ((contDiff_snd.contDiffAt).comp x hv)
  have ha : ContDiffAt ℝ ∞ (aa J) x := hq'.inv hq
  exact ⟨ha, hp.mul ha⟩

theorem Fn_smooth (J : Space E → Space E →L[ℝ] Space E) (z : Space E)
    (ha : ContDiffAt ℝ ∞ (aa J) z.1) (hb : ContDiffAt ℝ ∞ (bb J) z.1) :
    ContDiffAt ℝ ∞ (Fn J) z := by
  have h21 : ContDiffAt ℝ ∞ (fun z : Space E => z.2.1) z :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have h22 : ContDiffAt ℝ ∞ (fun z : Space E => z.2.2) z :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have ha' : ContDiffAt ℝ ∞ (fun z : Space E => aa J z.1) z := ha.comp z contDiffAt_fst
  have hb' : ContDiffAt ℝ ∞ (fun z : Space E => bb J z.1) z := hb.comp z contDiffAt_fst
  have hf1 := h21.sub (h22.mul hb')
  have hf2 := h22.mul ha'
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hf1).add
    (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hf2))

theorem Fn_fderiv (J : Space E → Space E →L[ℝ] Space E) (z : Space E) (hz : z.2 = 0)
    (ha : DifferentiableAt ℝ (aa J) z.1) (hb : DifferentiableAt ℝ (bb J) z.1) (w : Space E) :
    fderiv ℝ (Fn J) z w = ((w.2.1 - w.2.2 * bb J z.1 : ℝ) : ℂ) + I * ((w.2.2 * aa J z.1 : ℝ) : ℂ) := by
  let P1 : Space E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ E (ℝ × ℝ))
  let P2 : Space E →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ E (ℝ × ℝ))
  have hP1 : HasFDerivAt (fun z : Space E => z.2.1) P1 z := P1.hasFDerivAt
  have hP2 : HasFDerivAt (fun z : Space E => z.2.2) P2 z := P2.hasFDerivAt
  have hA := ha.hasFDerivAt.comp z (hasFDerivAt_fst (p := z))
  have hB := hb.hasFDerivAt.comp z (hasFDerivAt_fst (p := z))
  have hf2 := hP2.mul hA
  have hf1 := hP1.sub (hP2.mul hB)
  have hF := (Complex.ofRealCLM.hasFDerivAt.comp z hf1).add
    ((Complex.ofRealCLM.hasFDerivAt.comp z hf2).const_mul I)
  have hF' : HasFDerivAt (Fn J) _ z := hF
  have h22 : z.2.2 = 0 := by rw [hz]; rfl
  rw [hF'.fderiv]
  simp [h22, P1, P2]
  ring

theorem part2 (J : Space E → Space E →L[ℝ] Space E) (R : ℝ) (hR : 0 < R)
    (hJ : ∀ z ∈ ball (0 : Space E) R, ContDiffAt ℝ ∞ J z ∧
        (∀ v, J z (J z v) = -v) ∧ (divisor z → ∀ v, divisor v → divisor (J z v))) :
    ∃ r > (0 : ℝ), r ≤ R ∧ ∃ F : Space E → ℂ, ∀ z ∈ ball (0 : Space E) r,
      ContDiffAt ℝ ∞ F z ∧ (F z = 0 ↔ divisor z) ∧
      (divisor z → CR J F z ∧ fderiv ℝ F z (0, 1, 0) ≠ 0) := by
  refine ⟨R, hR, le_rfl, Fn J, fun z hz => ?_⟩
  have hx : ((z.1, 0, 0) : Space E) ∈ ball (0 : Space E) R := by
    rw [mem_ball_zero_iff] at hz ⊢
    calc ‖((z.1, 0, 0) : Space E)‖ = ‖z.1‖ := by simp [Prod.norm_def]
      _ ≤ ‖z‖ := norm_fst_le z
      _ < R := hz
  obtain ⟨hJs, hJJ, hJd⟩ := hJ _ hx
  have hdiv := hJd rfl
  obtain ⟨hf1, hf2⟩ := normal_facts (J (z.1, 0, 0)) hJJ hdiv
  have hq : qq J z.1 ≠ 0 := by
    intro h0
    have : pp J z.1 * pp J z.1 = -1 := by
      have := hf1
      simp only [pp, qq] at h0 ⊢
      rw [h0] at this
      linarith
    nlinarith [sq_nonneg (pp J z.1)]
  obtain ⟨ha, hb⟩ := smooth_pq J z.1 hJs hq
  have haq : aa J z.1 ≠ 0 := inv_ne_zero hq
  refine ⟨Fn_smooth J z ha hb, ?_, ?_⟩
  · unfold Fn divisor
    rw [Complex.ext_iff]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im]
    constructor
    · rintro ⟨h1, h2⟩
      have h22 : z.2.2 = 0 := by
        have : z.2.2 * aa J z.1 = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · exact absurd h haq
      rw [h22] at h1
      exact Prod.ext (by simpa using h1) h22
    · intro h
      rw [h]
      simp
  · intro hzd
    have hzd' : z.2 = 0 := hzd
    have hda := ha.differentiableAt (by simp)
    have hdb := hb.differentiableAt (by simp)
    have hzz : z = (z.1, 0, 0) := Prod.ext rfl hzd'
    refine ⟨?_, ?_⟩
    · intro w
      rw [Fn_fderiv J z hzd' hda hdb, Fn_fderiv J z hzd' hda hdb]
      obtain ⟨hw1, hw2⟩ := normal_apply (J z) (hzz ▸ hdiv) w
      rw [hw1, hw2, hzz]
      simp only
      set p := (J (z.1, 0, 0) (0, 1, 0)).2.1 with hp
      set q := (J (z.1, 0, 0) (0, 1, 0)).2.2 with hq'
      set m1 := (J (z.1, 0, 0) (0, 0, 1)).2.1
      set m2 := (J (z.1, 0, 0) (0, 0, 1)).2.2
      have hqa : q * aa J z.1 = 1 := by
        simp only [aa, qq]; rw [← hq']; exact mul_inv_cancel₀ hq
      have hbq : bb J z.1 = p * aa J z.1 := rfl
      have hm2 : m2 = -p := by
        have : q * (m2 + p) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hq
        · linarith
      rw [hbq, hm2]
      set a := aa J z.1
      set s := w.2.1
      set t := w.2.2
      apply Complex.ext
      · simp
        linear_combination (-s) * hqa
      · simp
        linear_combination (-(s * p + t * m1)) * hqa + t * a * hf1
    · rw [Fn_fderiv J z hzd' hda hdb]
      simp

end OMA.X154302

theorem OMA.solution : type_of% @OMA.S_mo_154302.main := by
  intro E _ _ _ J R hR hJ
  refine ⟨⟨?_, ?_⟩, OMA.X154302.part2 J R hR hJ⟩
  · rintro ⟨r, hr, hrR, F, hF⟩
    refine ⟨r, hr, hrR, fun z => (F z).re, fun z hz => ?_⟩
    have hev : OMA.S_mo_154302.radial J (fun z => (F z).re) =ᶠ[nhds z] fun z => (F z).im := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using
        OMA.X154302.radial_eq J F r hr hF y hy
    obtain ⟨hc, hzero, hcr⟩ := hF z hz
    refine ⟨Complex.reCLM.contDiff.contDiffAt.comp z hc,
      (Complex.imCLM.contDiff.contDiffAt.comp z hc).congr_of_eventuallyEq hev,
      (OMA.X154302.im_hasFDerivAt J F z (hc.differentiableAt (by simp)) hcr).congr_of_eventuallyEq hev,
      ?_⟩
    rw [OMA.X154302.radial_eq J F r hr hF z hz, ← hzero, Complex.ext_iff]
    simp
  · rintro ⟨r, hr, hrR, u, hu⟩
    refine ⟨r, hr, hrR, fun z => (u z : ℂ) + I * (OMA.S_mo_154302.radial J u z : ℂ),
      fun z hz => ?_⟩
    obtain ⟨hu1, hr1, hr2, hr3⟩ := hu z hz
    have hzR : z ∈ ball (0 : OMA.S_mo_154302.Space E) R := ball_subset_ball hrR hz
    refine ⟨?_, ?_, OMA.X154302.cr_of_radial J u z (hJ z hzR).2.1
      (hu1.differentiableAt (by simp)) hr2⟩
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hu1).add
        (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hr1))
    · rw [← hr3, Complex.ext_iff]
      simp
