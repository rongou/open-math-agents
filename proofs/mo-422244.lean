import OMAStatements.S_mo_422244

namespace OMA.P_mo_422244

open OMA.S_mo_422244

private lemma hasDerivAt_ofReal_id (r : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
  simpa using (hasDerivAt_id r).ofReal_comp

private lemma hasDerivAt_exp_I_mul (κ r : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)))
      (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ))) r := by
  have harg : HasDerivAt (fun x : ℝ => Complex.I * ((κ * x : ℝ) : ℂ)) (Complex.I * (κ : ℂ)) r := by
    have h1 : HasDerivAt (fun x : ℝ => ((κ * x : ℝ) : ℂ)) (κ : ℂ) r := by
      have h0 : HasDerivAt (fun x : ℝ => κ * x) κ r := by
        simpa [mul_one] using (hasDerivAt_id r).const_mul κ
      exact h0.ofReal_comp
    exact h1.const_mul Complex.I
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (Complex.I * (κ : ℂ))) r :=
    (Complex.hasDerivAt_exp (Complex.I * ((κ * r : ℝ) : ℂ))).comp r harg
  have heq : Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (Complex.I * (κ : ℂ)) =
      Complex.I * (κ : ℂ) * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) := by ring
  rw [heq] at hexp
  exact hexp

private lemma hasDerivAt_sqrt_ofReal {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => ((Real.sqrt x : ℝ) : ℂ))
      (1 / (2 * ((Real.sqrt r : ℝ) : ℂ))) r := by
  have h := (Real.hasDerivAt_sqrt (ne_of_gt hr)).ofReal_comp
  simpa using h

private lemma norm_exp_I_mul (a : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I a

private lemma tendsto_one_div_atTop_zero :
    Filter.Tendsto (fun r : ℝ => (1 : ℝ) / r) Filter.atTop (nhds 0) := by
  simpa [one_div] using tendsto_inv_atTop_zero

private lemma part1 :
    ∀ (κ : ℝ),
      ∃ (dG3 d2G3 : ℝ → ℂ),
        (∀ r : ℝ, 0 < r →
          HasDerivAt (green3D κ) (dG3 r) r ∧
          HasDerivAt dG3 (d2G3 r) r ∧
          d2G3 r + (2 / (r : ℂ)) * dG3 r + ((κ ^ 2 : ℝ) : ℂ) * green3D κ r = 0) ∧
        Filter.Tendsto (fun r : ℝ => -(4 * (Real.pi : ℂ) * ((r ^ 2 : ℝ) : ℂ)) * dG3 r)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
        Filter.Tendsto (fun r : ℝ => (r : ℂ) * (dG3 r - Complex.I * (κ : ℂ) * green3D κ r))
          Filter.atTop (nhds 0) := by
  intro κ
  let dG3 : ℝ → ℂ := fun r =>
    (Complex.I * (κ : ℂ) * (r : ℂ) - 1) * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) /
      (4 * (Real.pi : ℂ) * (r : ℂ) ^ 2)
  let d2G3 : ℝ → ℂ := fun r =>
    (-(((κ : ℂ) ^ 2) * (r : ℂ) ^ 2) - 2 * Complex.I * (κ : ℂ) * (r : ℂ) + 2) *
      Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) /
      (4 * (Real.pi : ℂ) * (r : ℂ) ^ 3)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  refine ⟨dG3, d2G3, ?_, ?_, ?_⟩
  · intro r hr
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    have h4pi : (4 : ℂ) * (Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hpi
    have hden1 : 4 * (Real.pi : ℂ) * (r : ℂ) ≠ 0 := mul_ne_zero h4pi hrC
    have hden2 : 4 * (Real.pi : ℂ) * (r : ℂ) ^ 2 ≠ 0 := mul_ne_zero h4pi (pow_ne_zero 2 hrC)
    have hd1 : HasDerivAt (green3D κ) (dG3 r) r := by
      have hnum := hasDerivAt_exp_I_mul κ r
      have hden : HasDerivAt (fun x : ℝ => 4 * (Real.pi : ℂ) * (x : ℂ)) (4 * (Real.pi : ℂ)) r := by
        simpa [mul_one] using (hasDerivAt_ofReal_id r).const_mul (4 * (Real.pi : ℂ))
      have hq := hnum.div hden hden1
      have heq : (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
          (4 * (Real.pi : ℂ) * (r : ℂ)) -
          Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (4 * (Real.pi : ℂ))) /
          (4 * (Real.pi : ℂ) * (r : ℂ)) ^ 2 = dG3 r := by
        dsimp [dG3]
        field_simp [hpi, hrC]
      rw [heq] at hq
      exact hq
    have hd2 : HasDerivAt dG3 (d2G3 r) r := by
      have hlin : HasDerivAt (fun x : ℝ => Complex.I * (κ : ℂ) * (x : ℂ) - 1)
          (Complex.I * (κ : ℂ)) r := by
        have h1 : HasDerivAt (fun x : ℝ => Complex.I * (κ : ℂ) * (x : ℂ))
            (Complex.I * (κ : ℂ)) r := by
          simpa [mul_one] using (hasDerivAt_ofReal_id r).const_mul (Complex.I * (κ : ℂ))
        exact h1.sub_const 1
      have hnum := hlin.mul (hasDerivAt_exp_I_mul κ r)
      have hden : HasDerivAt (fun x : ℝ => 4 * (Real.pi : ℂ) * (x : ℂ) ^ 2)
          (4 * (Real.pi : ℂ) * (2 * (r : ℂ))) r := by
        have hsq : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2) (2 * (r : ℂ)) r := by
          have h0 : HasDerivAt (fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)) ((2 * r : ℝ) : ℂ) r := by
            have hr2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
              simpa [pow_one] using hasDerivAt_pow 2 r
            exact hr2.ofReal_comp
          simpa [Complex.ofReal_pow, Complex.ofReal_mul] using h0
        exact hsq.const_mul (4 * (Real.pi : ℂ))
      have hq := hnum.div hden hden2
      change HasDerivAt dG3
        (((Complex.I * (κ : ℂ) * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) +
          (Complex.I * (κ : ℂ) * (r : ℂ) - 1) *
            (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)))) *
          (4 * (Real.pi : ℂ) * (r : ℂ) ^ 2) -
          (Complex.I * (κ : ℂ) * (r : ℂ) - 1) * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
            (4 * (Real.pi : ℂ) * (2 * (r : ℂ)))) /
          (4 * (Real.pi : ℂ) * (r : ℂ) ^ 2) ^ 2) r at hq
      have heq : ((Complex.I * (κ : ℂ) * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) +
          (Complex.I * (κ : ℂ) * (r : ℂ) - 1) *
            (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)))) *
          (4 * (Real.pi : ℂ) * (r : ℂ) ^ 2) -
          (Complex.I * (κ : ℂ) * (r : ℂ) - 1) * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
            (4 * (Real.pi : ℂ) * (2 * (r : ℂ)))) /
          (4 * (Real.pi : ℂ) * (r : ℂ) ^ 2) ^ 2 = d2G3 r := by
        dsimp [d2G3]
        field_simp [hpi, hrC]
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [heq] at hq
      exact hq
    refine ⟨hd1, hd2, ?_⟩
    dsimp [dG3, d2G3, green3D]
    push_cast
    field_simp [hpi, hrC]
    ring
  · have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        -(4 * (Real.pi : ℂ) * ((r ^ 2 : ℝ) : ℂ)) * dG3 r =
          (1 - Complex.I * (κ : ℂ) * (r : ℂ)) * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
      dsimp [dG3]
      push_cast
      field_simp [hpi, hrC]
      ring
    refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
    have hcont : ContinuousAt
        (fun r : ℝ => (1 - Complex.I * (κ : ℂ) * (r : ℂ)) *
          Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ))) 0 := by
      have h1 : ContinuousAt (fun r : ℝ => (1 : ℂ) - Complex.I * (κ : ℂ) * (r : ℂ)) 0 :=
        continuousAt_const.sub (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
      have h2 : ContinuousAt (fun r : ℝ => Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ))) 0 :=
        Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul
            (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul continuousAt_id)))
      exact h1.mul h2
    have htend := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using htend
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ᶠ r : ℝ in Filter.atTop,
        ‖(r : ℂ) * (dG3 r - Complex.I * (κ : ℂ) * green3D κ r)‖ =
          1 / (4 * Real.pi * r) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
      have hsimp : (r : ℂ) * (dG3 r - Complex.I * (κ : ℂ) * green3D κ r) =
          -Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) / (4 * (Real.pi : ℂ) * (r : ℂ)) := by
        dsimp [dG3, green3D]
        field_simp [hpi, hrC]
        ring
      rw [hsimp, norm_div, norm_neg, norm_exp_I_mul]
      have hden_norm : ‖4 * (Real.pi : ℂ) * (r : ℂ)‖ = 4 * Real.pi * r := by
        have hcast : (4 * (Real.pi : ℂ) * (r : ℂ)) = ((4 * Real.pi * r : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hden_norm]
    refine Filter.Tendsto.congr' (hnorm.mono fun _ h => h.symm) ?_
    have h1 : Filter.Tendsto (fun r : ℝ => (1 / (4 * Real.pi)) * (1 / r)) Filter.atTop (nhds 0) := by
      simpa using tendsto_one_div_atTop_zero.const_mul (1 / (4 * Real.pi))
    refine h1.congr fun r => ?_
    ring

private lemma hasDerivAt_green2DFar (κ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (green2DFar κ c)
      (c * (Complex.I * (κ : ℂ) - 1 / (2 * (r : ℂ))) *
        Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) / ((Real.sqrt r : ℝ) : ℂ)) r := by
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hsrC : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsr_pos)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hsq : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by
    exact_mod_cast Real.sq_sqrt (le_of_lt hr)
  have hnum := (hasDerivAt_exp_I_mul κ r).const_mul c
  have hden := hasDerivAt_sqrt_ofReal hr
  have hq := hnum.div hden hsrC
  have heq : (c * (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ))) *
      ((Real.sqrt r : ℝ) : ℂ) -
      c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (1 / (2 * ((Real.sqrt r : ℝ) : ℂ)))) /
      ((Real.sqrt r : ℝ) : ℂ) ^ 2 =
      c * (Complex.I * (κ : ℂ) - 1 / (2 * (r : ℂ))) *
        Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) / ((Real.sqrt r : ℝ) : ℂ) := by
    field_simp [hsrC, hrC]
    ring_nf
    rw [hsq]
  rw [heq] at hq
  exact hq

private lemma part2 :
    ((3 - 1 : ℝ) * (3 - 3) / 4 = 0 ∧ (2 - 1 : ℝ) * (2 - 3) / 4 = -(1 / 4 : ℝ)) ∧
    (∀ (κ : ℝ) (c : ℂ), c ≠ 0 →
      ∃ (dF d2F : ℝ → ℂ),
        ∀ r : ℝ, 0 < r →
          HasDerivAt (green2DFar κ c) (dF r) r ∧
          HasDerivAt dF (d2F r) r ∧
          d2F r + (1 / (r : ℂ)) * dF r + ((κ ^ 2 : ℝ) : ℂ) * green2DFar κ c r =
            (1 / (4 * ((r ^ 2 : ℝ) : ℂ))) * green2DFar κ c r ∧
          d2F r + (1 / (r : ℂ)) * dF r + ((κ ^ 2 : ℝ) : ℂ) * green2DFar κ c r ≠ 0) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro κ c hc
  let dF : ℝ → ℂ := fun r =>
    c * (Complex.I * (κ : ℂ) - 1 / (2 * (r : ℂ))) *
      Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) / ((Real.sqrt r : ℝ) : ℂ)
  let d2F : ℝ → ℂ := fun r =>
    c * (-((κ : ℂ) ^ 2) - Complex.I * (κ : ℂ) / (r : ℂ) + 3 / (4 * (r : ℂ) ^ 2)) *
      Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) / ((Real.sqrt r : ℝ) : ℂ)
  refine ⟨dF, d2F, ?_⟩
  intro r hr
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hsrC : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsr_pos)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have h2rC : (2 : ℂ) * (r : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hrC
  have hd1 : HasDerivAt (green2DFar κ c) (dF r) r := hasDerivAt_green2DFar κ c hr
  have hd2 : HasDerivAt dF (d2F r) r := by
    have hcoeff : HasDerivAt (fun x : ℝ => Complex.I * (κ : ℂ) - 1 / (2 * (x : ℂ)))
        (1 / (2 * (r : ℂ) ^ 2)) r := by
      have hden : HasDerivAt (fun x : ℝ => 2 * (x : ℂ)) 2 r := by
        simpa [mul_one] using (hasDerivAt_ofReal_id r).const_mul (2 : ℂ)
      have hinv : HasDerivAt (fun x : ℝ => (1 : ℂ) / (2 * (x : ℂ)))
          ((0 * (2 * (r : ℂ)) - 1 * 2) / (2 * (r : ℂ)) ^ 2) r :=
        (hasDerivAt_const r (1 : ℂ)).div hden h2rC
      have hsub := (hasDerivAt_const r (Complex.I * (κ : ℂ))).sub hinv
      have heq : 0 - (0 * (2 * (r : ℂ)) - 1 * 2) / (2 * (r : ℂ)) ^ 2 =
          1 / (2 * (r : ℂ) ^ 2) := by
        field_simp [hrC]; ring
      rw [heq] at hsub
      exact hsub
    have hprod := hcoeff.mul (hasDerivAt_green2DFar κ c hr)
    change HasDerivAt (fun x : ℝ => (Complex.I * (κ : ℂ) - 1 / (2 * (x : ℂ))) * green2DFar κ c x)
      (1 / (2 * (r : ℂ) ^ 2) * green2DFar κ c r +
        (Complex.I * (κ : ℂ) - 1 / (2 * (r : ℂ))) *
          (c * (Complex.I * (κ : ℂ) - 1 / (2 * (r : ℂ))) *
            Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) / ((Real.sqrt r : ℝ) : ℂ))) r at hprod
    have hfun : (fun x : ℝ => (Complex.I * (κ : ℂ) - 1 / (2 * (x : ℂ))) * green2DFar κ c x) = dF := by
      ext x
      dsimp [dF, green2DFar]
      ring
    rw [hfun] at hprod
    have heq : 1 / (2 * (r : ℂ) ^ 2) * green2DFar κ c r +
        (Complex.I * (κ : ℂ) - 1 / (2 * (r : ℂ))) *
          (c * (Complex.I * (κ : ℂ) - 1 / (2 * (r : ℂ))) *
            Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) / ((Real.sqrt r : ℝ) : ℂ)) = d2F r := by
      dsimp [d2F, green2DFar]
      field_simp [hrC, hsrC]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [heq] at hprod
    exact hprod
  have hres : d2F r + (1 / (r : ℂ)) * dF r + ((κ ^ 2 : ℝ) : ℂ) * green2DFar κ c r =
      (1 / (4 * ((r ^ 2 : ℝ) : ℂ))) * green2DFar κ c r := by
    dsimp [dF, d2F, green2DFar]
    push_cast
    field_simp [hrC, hsrC]
    ring
  refine ⟨hd1, hd2, hres, ?_⟩
  rw [hres]
  dsimp [green2DFar]
  have h1 : (1 : ℂ) / (4 * ((r ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    push_cast
    exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hrC))
  have h2 : c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) / ((Real.sqrt r : ℝ) : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero hc (Complex.exp_ne_zero _)) hsrC
  exact mul_ne_zero h1 h2

private lemma part3 :
    (∀ r : ℝ, 0 < r →
        HasDerivAt green2DLaplace (-(1 / (2 * Real.pi * r))) r ∧
        HasDerivAt (fun x => -(1 / (2 * Real.pi * x))) (1 / (2 * Real.pi * r ^ 2)) r ∧
        (1 / (2 * Real.pi * r ^ 2)) + (1 / r) * (-(1 / (2 * Real.pi * r))) = 0 ∧
        -(2 * Real.pi * r) * (-(1 / (2 * Real.pi * r))) = 1) ∧
    (∀ (κ γ r : ℝ), 0 < κ → 0 < r →
        ∃ dH : ℂ,
          HasDerivAt (hankelLead2D κ γ) dH r ∧
          -(2 * (Real.pi : ℂ) * (r : ℂ)) * dH = 1) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
  constructor
  · intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hd1 : HasDerivAt green2DLaplace (-(1 / (2 * Real.pi * r))) r := by
      have h1 := ((Real.hasDerivAt_log hr0).neg).div_const (2 * Real.pi)
      have heq : -r⁻¹ / (2 * Real.pi) = -(1 / (2 * Real.pi * r)) := by
        field_simp [hpi, hr0]
      rw [heq] at h1
      exact h1
    have hd2 : HasDerivAt (fun x => -(1 / (2 * Real.pi * x))) (1 / (2 * Real.pi * r ^ 2)) r := by
      have hden : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) r := by
        simpa [mul_one] using (hasDerivAt_id r).const_mul (2 * Real.pi)
      have hq := ((hasDerivAt_const r (1 : ℝ)).div hden (by positivity)).neg
      have heq : -((0 * (2 * Real.pi * r) - 1 * (2 * Real.pi)) / (2 * Real.pi * r) ^ 2) =
          1 / (2 * Real.pi * r ^ 2) := by
        field_simp [hpi, hr0]
        ring
      rw [heq] at hq
      exact hq
    refine ⟨hd1, hd2, ?_, ?_⟩
    · field_simp [hpi, hr0]; ring
    · field_simp [hpi, hr0]
  · intro κ γ r hκ hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hκ0 : κ ≠ 0 := ne_of_gt hκ
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
    refine ⟨-(1 / (2 * (Real.pi : ℂ) * (r : ℂ))), ?_, ?_⟩
    · have hlog : HasDerivAt (fun x : ℝ => Real.log (κ * x / 2) + γ) (1 / r) r := by
        have hlin : HasDerivAt (fun x : ℝ => κ * x / 2) (κ / 2) r := by
          have h0 : HasDerivAt (fun x : ℝ => κ * x) κ r := by
            simpa [mul_one] using (hasDerivAt_id r).const_mul κ
          exact h0.div_const 2
        have hcomp := (Real.hasDerivAt_log (by positivity : κ * r / 2 ≠ 0)).comp r hlin
        have hadd := hcomp.add_const γ
        have heq : (κ * r / 2)⁻¹ * (κ / 2) = 1 / r := by field_simp [hκ0, hr0]
        rw [heq] at hadd
        exact hadd
      have hreal := (hlog.const_mul (2 / Real.pi)).ofReal_comp
      have hfull := ((hreal.const_mul Complex.I).const_add (1 : ℂ)).const_mul (Complex.I / 4)
      have heq : (Complex.I / 4) * (Complex.I * (((2 / Real.pi) * (1 / r) : ℝ) : ℂ)) =
          -(1 / (2 * (Real.pi : ℂ) * (r : ℂ))) := by
        push_cast
        field_simp [hpiC, hrC]
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [heq] at hfull
      exact hfull
    · field_simp [hpiC, hrC]

private lemma harmonicNum_nonneg : ∀ m : ℕ, 0 ≤ harmonicNum m
  | 0 => le_rfl
  | m + 1 => by
    rw [harmonicNum]
    exact add_nonneg (harmonicNum_nonneg m) (by positivity)

private lemma harmonicNum_le : ∀ m : ℕ, harmonicNum m ≤ (m : ℝ)
  | 0 => by simp [harmonicNum]
  | m + 1 => by
    rw [harmonicNum]
    have hih := harmonicNum_le m
    have h1 : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.succ_pos m
    push_cast at h1 ⊢
    linarith

private lemma abs_besselJ0Coeff_le : ∀ m : ℕ, |besselJ0Coeff m| ≤ 1 / (4 : ℝ) ^ m
  | 0 => by simp [besselJ0Coeff]
  | m + 1 => by
    rw [besselJ0Coeff, abs_div, abs_neg]
    have hih := abs_besselJ0Coeff_le m
    have hpos : (0 : ℝ) < 4 * ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [abs_of_pos hpos]
    have hge : (4 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    calc |besselJ0Coeff m| / (4 * ((m + 1 : ℕ) : ℝ) ^ 2)
        ≤ (1 / (4 : ℝ) ^ m) / (4 * ((m + 1 : ℕ) : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hih (le_of_lt hpos)
      _ ≤ (1 / (4 : ℝ) ^ m) / 4 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hge
      _ = 1 / (4 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; ring

private lemma part4 :
    ∀ m : ℕ,
      (((2 * m + 2 : ℕ) : ℝ) ^ 2 * besselJ0Coeff (m + 1) + besselJ0Coeff m = 0) ∧
      (((2 * m + 2 : ℕ) : ℝ) ^ 2 * neumannS0Coeff (m + 1) + neumannS0Coeff m +
        2 * ((2 * m + 2 : ℕ) : ℝ) * besselJ0Coeff (m + 1) = 0) ∧
      |besselJ0Coeff m| ≤ 1 / (4 : ℝ) ^ m ∧
      |neumannS0Coeff m| ≤ (m : ℝ) / (4 : ℝ) ^ m := by
  intro m
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hj : ((2 * m + 2 : ℕ) : ℝ) ^ 2 * besselJ0Coeff (m + 1) + besselJ0Coeff m = 0 := by
    rw [besselJ0Coeff]
    push_cast
    field_simp [hm1]
    ring
  have hy : ((2 * m + 2 : ℕ) : ℝ) ^ 2 * neumannS0Coeff (m + 1) + neumannS0Coeff m +
      2 * ((2 * m + 2 : ℕ) : ℝ) * besselJ0Coeff (m + 1) = 0 := by
    simp only [neumannS0Coeff, besselJ0Coeff, harmonicNum]
    push_cast
    field_simp [hm1]
    ring
  have ha := abs_besselJ0Coeff_le m
  have hb : |neumannS0Coeff m| ≤ (m : ℝ) / (4 : ℝ) ^ m := by
    rw [neumannS0Coeff, abs_mul, abs_neg, abs_of_nonneg (harmonicNum_nonneg m)]
    calc |besselJ0Coeff m| * harmonicNum m
        ≤ (1 / (4 : ℝ) ^ m) * (m : ℝ) :=
          mul_le_mul ha (harmonicNum_le m) (harmonicNum_nonneg m) (by positivity)
      _ = (m : ℝ) / (4 : ℝ) ^ m := by ring
  exact ⟨hj, hy, ha, hb⟩

private lemma part5 :
    ∀ (κ : ℝ) (c : ℂ), 0 < κ →
      ∃ (dOut dIn : ℝ → ℂ),
        (∀ r : ℝ, 0 < r →
          HasDerivAt (green2DFar κ c) (dOut r) r ∧
          HasDerivAt (green2DFar (-κ) c) (dIn r) r) ∧
        Filter.Tendsto
          (fun r : ℝ => ((Real.sqrt r : ℝ) : ℂ) *
            (dOut r - Complex.I * (κ : ℂ) * green2DFar κ c r))
          Filter.atTop (nhds 0) ∧
        (c ≠ 0 → ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R ≤ r →
          κ * ‖c‖ ≤ ‖((Real.sqrt r : ℝ) : ℂ) *
            (dIn r - Complex.I * (κ : ℂ) * green2DFar (-κ) c r)‖) := by
  intro κ c hκ
  let dOut : ℝ → ℂ := fun r =>
    c * (Complex.I * (κ : ℂ) - 1 / (2 * (r : ℂ))) *
      Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) / ((Real.sqrt r : ℝ) : ℂ)
  let dIn : ℝ → ℂ := fun r =>
    c * (Complex.I * ((-κ : ℝ) : ℂ) - 1 / (2 * (r : ℂ))) *
      Complex.exp (Complex.I * (((-κ) * r : ℝ) : ℂ)) / ((Real.sqrt r : ℝ) : ℂ)
  refine ⟨dOut, dIn, ?_, ?_, ?_⟩
  · intro r hr
    exact ⟨hasDerivAt_green2DFar κ c hr, hasDerivAt_green2DFar (-κ) c hr⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ᶠ r : ℝ in Filter.atTop,
        ‖((Real.sqrt r : ℝ) : ℂ) * (dOut r - Complex.I * (κ : ℂ) * green2DFar κ c r)‖ =
          ‖c‖ / (2 * r) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
      have hsrC : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hr))
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
      have hsimp : ((Real.sqrt r : ℝ) : ℂ) * (dOut r - Complex.I * (κ : ℂ) * green2DFar κ c r) =
          -(c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ))) / (2 * (r : ℂ)) := by
        dsimp [dOut, green2DFar]
        field_simp [hsrC, hrC]
        ring
      rw [hsimp, norm_div, norm_neg, norm_mul, norm_exp_I_mul, mul_one]
      have hden : ‖2 * (r : ℂ)‖ = 2 * r := by
        have hcast : (2 * (r : ℂ)) = ((2 * r : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hden]
    refine Filter.Tendsto.congr' (hnorm.mono fun _ h => h.symm) ?_
    have h1 : Filter.Tendsto (fun r : ℝ => (‖c‖ / 2) * (1 / r)) Filter.atTop (nhds 0) := by
      simpa using tendsto_one_div_atTop_zero.const_mul (‖c‖ / 2)
    refine h1.congr fun r => ?_
    ring
  · intro _hc
    refine ⟨1, zero_lt_one, ?_⟩
    intro r hr1
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hsrC : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hr))
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    have hsimp : ((Real.sqrt r : ℝ) : ℂ) * (dIn r - Complex.I * (κ : ℂ) * green2DFar (-κ) c r) =
        c * (-(2 : ℂ) * Complex.I * (κ : ℂ) - 1 / (2 * (r : ℂ))) *
          Complex.exp (Complex.I * (((-κ) * r : ℝ) : ℂ)) := by
      dsimp [dIn, green2DFar]
      push_cast
      field_simp [hsrC, hrC]
      ring
    rw [hsimp, norm_mul, norm_mul, norm_exp_I_mul, mul_one]
    have him : (-(2 : ℂ) * Complex.I * (κ : ℂ) - 1 / (2 * (r : ℂ))).im = -(2 * κ) := by
      have h2r : (1 / (2 * (r : ℂ))) = (((1 / (2 * r)) : ℝ) : ℂ) := by push_cast; ring
      rw [h2r]
      simp [Complex.sub_im, Complex.mul_im]
    have hge : 2 * κ ≤ ‖-(2 : ℂ) * Complex.I * (κ : ℂ) - 1 / (2 * (r : ℂ))‖ := by
      have h1 := Complex.abs_im_le_norm (-(2 : ℂ) * Complex.I * (κ : ℂ) - 1 / (2 * (r : ℂ)))
      rw [him, abs_neg, abs_of_pos (by positivity)] at h1
      exact h1
    have hge' : κ ≤ ‖-(2 : ℂ) * Complex.I * (κ : ℂ) - 1 / (2 * (r : ℂ))‖ := by linarith
    have hc_nn : 0 ≤ ‖c‖ := norm_nonneg c
    nlinarith

end OMA.P_mo_422244

theorem OMA.solution : type_of% @OMA.S_mo_422244.main :=
  ⟨OMA.P_mo_422244.part1,
   OMA.P_mo_422244.part2,
   OMA.P_mo_422244.part3,
   OMA.P_mo_422244.part4,
   OMA.P_mo_422244.part5⟩
