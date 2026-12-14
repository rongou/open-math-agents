import OMAStatements.S_mo_375632

open Filter Set MeasureTheory Real
open scoped Topology

namespace OMA.Aux
open OMA.S_mo_375632

lemma imb (n : ℕ) : imbalance n = -4 := by
  simp [imbalance]; ring

lemma gint : Integrable (fun t : ℝ => Real.exp (-(t^2))) := by
  have := integrable_exp_neg_mul_sq (b := 1) one_pos
  simpa using this

lemma L1 {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Ioi a, Real.exp (-(t^2))) - ∫ t in Ioi b, Real.exp (-(t^2))
      = ∫ t in a..b, Real.exp (-(t^2)) :=
  intervalIntegral.integral_Ioi_sub_Ioi gint.integrableOn hab

lemma int_lower {x : ℝ} (hx : 0 ≤ x) :
    x * Real.exp (-(x^2)) ≤ ∫ t in (0:ℝ)..x, Real.exp (-(t^2)) := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hx
    (f := fun _ => Real.exp (-(x^2))) (g := fun t => Real.exp (-(t^2)))
    intervalIntegrable_const gint.intervalIntegrable (fun t ht => by
      apply Real.exp_le_exp.2
      have : t^2 ≤ x^2 := pow_le_pow_left₀ ht.1 ht.2 2
      linarith)
  simpa using h

lemma int_upper {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0:ℝ)..x, Real.exp (-(t^2)) ≤ x := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hx
    (g := fun _ => (1:ℝ)) (f := fun t => Real.exp (-(t^2)))
    gint.intervalIntegrable intervalIntegrable_const (fun t ht => by
      rw [Real.exp_le_one_iff]; nlinarith)
  simpa using h

lemma erfc0 : erfc 0 = 1 := by
  have := integral_gaussian_Ioi 1
  simp only [neg_mul, one_mul, div_one] at this
  rw [erfc, this]
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp

lemma erfc_eq {x : ℝ} (hx : 0 ≤ x) :
    erfc x = 1 - (2 / √π) * ∫ t in (0:ℝ)..x, Real.exp (-(t^2)) := by
  have h1 := L1 hx
  have h0 := erfc0
  unfold erfc at *
  rw [← h1, mul_sub, h0]; ring

lemma erfc_nonneg (x : ℝ) : 0 ≤ erfc x := by
  unfold erfc
  apply mul_nonneg (by positivity)
  exact setIntegral_nonneg measurableSet_Ioi (fun t _ => (Real.exp_pos _).le)

lemma erfc_anti {x y : ℝ} (hxy : x ≤ y) : erfc y ≤ erfc x := by
  have h1 := L1 hxy
  have h2 : 0 ≤ ∫ t in x..y, Real.exp (-(t^2)) :=
    intervalIntegral.integral_nonneg hxy (fun _ _ => (Real.exp_pos _).le)
  unfold erfc
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

lemma erfc_le (x : ℝ) : erfc x ≤ (2 / √π) * Real.exp 1 * Real.exp (-x) := by
  unfold erfc
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_exp_neg_Ioi, ← integral_const_mul]
  apply setIntegral_mono_on gint.integrableOn
    ((integrableOn_exp_neg_Ioi x).const_mul _) measurableSet_Ioi
  intro t _
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith [sq_nonneg (t - 1/2)]

lemma summ {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => erfc ((n+1 : ℝ) * c)) := by
  have hg : Summable (fun n : ℕ => (2 / √π) * Real.exp 1 * Real.exp (-c) * Real.exp (-c) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))).mul_left _
  refine Summable.of_nonneg_of_le (fun n => erfc_nonneg _) (fun n => ?_) hg
  refine (erfc_le _).trans (le_of_eq ?_)
  have : Real.exp (-c) * Real.exp (-c) ^ n = Real.exp (-((n+1 : ℝ) * c)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  rw [mul_assoc _ (Real.exp (-c)), this]

lemma erfc_pos_half : 0 < erfc (1/2) := by
  rw [erfc_eq (by norm_num)]
  have h := int_upper (x := 1/2) (by norm_num)
  have hp : 1 < √π := by
    rw [show (1:ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
  have : (2 / √π) * ∫ t in (0:ℝ)..(1/2), Real.exp (-(t^2)) ≤ (2/√π) * (1/2) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have : (2/√π) * (1/2) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  linarith

end OMA.Aux

open OMA.Aux OMA.S_mo_375632 in
theorem OMA.solution : type_of% @OMA.S_mo_375632.main := by
  have hcut : Tendsto cutoff (𝓝[>] (0 : ℝ)) atBot := by
    rw [tendsto_atBot]
    intro M
    obtain ⟨N, hN⟩ := exists_nat_gt (-M / (4 * erfc (1/2)))
    have hN0 : (0:ℝ) < N + 1 := by positivity
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 / (4 * (N+1)^2) by positivity)] with β hβ
    have hs : 0 < √β := Real.sqrt_pos.2 hβ.1
    have hs2 : √β < 1 / (2 * (N+1)) := by
      rw [show 1 / (2 * ((N:ℝ)+1)) = √(1 / (4 * (N+1)^2)) by
        rw [show 1 / (4 * ((N:ℝ)+1)^2) = (1 / (2 * (N+1)))^2 by field_simp; ring,
          Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_lt_sqrt hβ.1.le hβ.2
    have hsum := summ hs
    have hle : (N:ℝ) * erfc (1/2) ≤ ∑' n : ℕ, erfc ((n+1 : ℝ) * √β) := by
      calc (N:ℝ) * erfc (1/2) = ∑ n ∈ Finset.range N, erfc (1/2) := by simp
        _ ≤ ∑ n ∈ Finset.range N, erfc ((n+1 : ℝ) * √β) := by
          apply Finset.sum_le_sum
          intro n hn
          apply erfc_anti
          have : (n:ℝ) + 1 ≤ N := by
            have := Finset.mem_range.1 hn; exact_mod_cast this
          calc ((n:ℝ)+1) * √β ≤ (N+1) * (1 / (2 * (N+1))) := by
                apply mul_le_mul (by linarith) hs2.le hs.le hN0.le
            _ = 1/2 := by field_simp
        _ ≤ _ := hsum.sum_le_tsum _ (fun n _ => erfc_nonneg _)
    have hc : cutoff β = -4 * ∑' n : ℕ, erfc ((n+1 : ℝ) * √β) := by
      rw [cutoff, ← tsum_mul_left]
      congr 1; ext n; rw [imb]; push_cast; ring
    have hpos := erfc_pos_half
    rw [div_lt_iff₀ (by positivity)] at hN
    rw [hc]; nlinarith
  have hsqrt : Tendsto (fun β : ℝ => √β) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have hsq : Tendsto (fun β => erfc (Real.sqrt β)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hl : Tendsto (fun β : ℝ => 1 - (2 / √π) * √β) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      simpa using (hsqrt.const_mul (2 / √π)).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun β => ?_) (fun β => ?_)
    · show 1 - (2 / √π) * √β ≤ erfc √β
      rw [erfc_eq (Real.sqrt_nonneg _)]
      have := mul_le_mul_of_nonneg_left (int_upper (Real.sqrt_nonneg β))
        (show (0:ℝ) ≤ 2 / √π by positivity)
      linarith
    · show erfc √β ≤ 1
      rw [← erfc0]; exact erfc_anti (Real.sqrt_nonneg _)
  refine ⟨⟨?_, ?_, ?_, ?_, hcut, ?_⟩, hsq, ?_⟩
  · intro s hs
    rw [continuedEta, zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith), ← tsum_mul_left]
    congr 1; ext n; rw [imb]; push_cast; ring
  · refine DifferentiableOn.analyticAt (s := {1}ᶜ) (fun z hz => ?_) ?_
    · exact ((differentiableAt_riemannZeta hz).const_mul _).differentiableWithinAt
    · exact isOpen_compl_singleton.mem_nhds (by simp)
  · rw [continuedEta, riemannZeta_zero]; norm_num
  · intro β hβ
    have := (summ (Real.sqrt_pos.2 hβ)).mul_left (-4)
    refine this.congr (fun n => ?_); rw [imb]; push_cast; ring
  · rintro ⟨f, hf, hfe⟩
    have h1 : Tendsto f (𝓝[>] (0:ℝ)) atBot := hcut.congr' hfe.symm
    exact not_tendsto_nhds_of_tendsto_atBot h1 _
      (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  · rintro ⟨f, hf, hfe⟩
    have hf0 : f 0 = 1 := tendsto_nhds_unique
      (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hsq.congr' hfe.symm)
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 hf.differentiableAt.hasDerivAt.isBigO_sub
    set k : ℝ := (2 / √π) * Real.exp (-1) with hk
    have hkpos : 0 < k := by positivity
    have hev : ∀ᶠ β in 𝓝[>] (0:ℝ), C * √β < k := by
      have : Tendsto (fun β : ℝ => C * √β) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        simpa using hsqrt.const_mul C
      exact this.eventually (gt_mem_nhds hkpos)
    obtain ⟨β, hβ, hfβ, hCβ, hlt⟩ := ((show ∀ᶠ β in 𝓝[>] (0:ℝ), β ∈ Ioo 0 1 from Ioo_mem_nhdsGT (by norm_num)).and
      (hfe.and ((show ∀ᶠ x in 𝓝[>] (0:ℝ), ‖f x - f 0‖ ≤ C * ‖x - 0‖ from nhdsWithin_le_nhds hC).and hev))).exists
    have hs : 0 < √β := Real.sqrt_pos.2 hβ.1
    simp only [Real.norm_eq_abs, sub_zero, hf0, hfβ] at hCβ
    rw [erfc_eq hs.le] at hCβ
    have hJ := int_lower hs.le
    rw [Real.sq_sqrt hβ.1.le] at hJ
    have he : Real.exp (-1) ≤ Real.exp (-β) := Real.exp_le_exp.2 (by linarith [hβ.2])
    have hJ' : √β * k ≤ (2 / √π) * ∫ t in (0:ℝ)..√β, Real.exp (-(t^2)) := by
      have := mul_le_mul_of_nonneg_left hJ (show (0:ℝ) ≤ 2 / √π by positivity)
      have h2 := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ (2 / √π) * √β by positivity)
      rw [hk]; nlinarith
    have hpos : 0 ≤ (2 / √π) * ∫ t in (0:ℝ)..√β, Real.exp (-(t^2)) := by linarith [mul_nonneg hs.le hkpos.le]
    rw [show 1 - (2 / √π) * (∫ t in (0:ℝ)..√β, Real.exp (-(t^2))) - 1
        = -((2 / √π) * ∫ t in (0:ℝ)..√β, Real.exp (-(t^2))) by ring, abs_neg,
      abs_of_nonneg hpos, abs_of_pos hβ.1] at hCβ
    have hbb : β = √β * √β := (Real.mul_self_sqrt hβ.1.le).symm
    have : √β * k ≤ √β * (C * √β) := by nlinarith
    have := le_of_mul_le_mul_left this hs
    linarith
