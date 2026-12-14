import OMAStatements.S_mo_391022

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace OMA.S_mo_391022

private theorem q0 (t : ℝ) :
    volume (Ioc (0 : ℝ) t) ≠ ⊤ := by
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

private noncomputable def q1 (t : ℝ) : RealL2 :=
  indicatorConstLp 2 measurableSet_Ioc (q0 t) 1

private noncomputable def q2 (t : ℝ) : RealL2 :=
  |t|⁻¹ • q1 (t ^ 2)

private theorem q3 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ⟪q1 a, q1 b⟫_ℝ = min a b := by
  unfold q1
  rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc
    measurableSet_Ioc (q0 a) (q0 b)]
  have hset : Ioc 0 a ∩ Ioc 0 b = Ioc 0 (min a b) := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, le_min_iff]
    tauto
  rw [hset]
  rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_min ha hb)]

private theorem q4 (a : ℝ) (ha : 0 ≤ a) :
    ‖q1 a‖ ^ 2 = a := by
  rw [← real_inner_self_eq_norm_sq, q3 a a ha ha, min_self]

private theorem q5 :
    Continuous (fun t : ℝ => q1 (t ^ 2)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hdist (s : ℝ) : dist (q1 (s ^ 2)) (q1 (t ^ 2)) =
      Real.sqrt (s ^ 2 - 2 * min (s ^ 2) (t ^ 2) + t ^ 2) := by
    calc
      _ = Real.sqrt (‖q1 (s ^ 2) - q1 (t ^ 2)‖ ^ 2) := by
        rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
      _ = _ := by rw [norm_sub_sq_real, q4 _ (sq_nonneg s),
        q4 _ (sq_nonneg t), q3 _ _ (sq_nonneg s) (sq_nonneg t)]
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simp_rw [hdist]
  have hc : Continuous (fun s : ℝ => Real.sqrt (s ^ 2 - 2 * min (s ^ 2) (t ^ 2) + t ^ 2)) := by
    fun_prop
  have ht : t ^ 2 - 2 * min (t ^ 2) (t ^ 2) + t ^ 2 = 0 := by simp; ring
  simpa only [ContinuousAt, ht, Real.sqrt_zero] using hc.continuousAt (x := t)

private theorem q6 : q2 0 = 0 := by simp [q2]

private theorem q7 (t : ℝ) (ht : t ≠ 0) : ‖q2 t‖ = 1 := by
  have h : ‖q1 (t ^ 2)‖ = |t| := by
    nlinarith [q4 (t ^ 2) (sq_nonneg t), sq_abs t,
      norm_nonneg (q1 (t ^ 2)), abs_nonneg t]
  simp [q2, norm_smul, Real.norm_eq_abs, abs_abs, h, ht]

private noncomputable def q8 (w : RealL2) (t : ℝ) : RealL2 :=
  ((Lp.memLp w).indicator (s := Ioc 0 (t ^ 2)) measurableSet_Ioc).toLp
    ((Ioc 0 (t ^ 2)).indicator w)

private theorem q9 (w : RealL2) (t : ℝ) :
    ⇑(q8 w t) =ᵐ[volume] (Ioc 0 (t ^ 2)).indicator w :=
  MemLp.coeFn_toLp _

private theorem q10 (w : RealL2) (t : ℝ) :
    ‖q8 w t‖ ^ 2 = ∫ x in Ioc 0 (t ^ 2), ⟪w x, w x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [q9 w t] with x hx
  rw [hx]
  by_cases h : x ∈ Ioc (0 : ℝ) (t ^ 2) <;> simp [h]

private theorem q11 (w : RealL2) (t : ℝ) :
    ⟪q2 t, w⟫_ℝ = ⟪q2 t, q8 w t⟫_ℝ := by
  simp only [q2, real_inner_smul_left, q1, L2.inner_indicatorConstLp_one]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) (t ^ 2)) measurableSet_Ioc,
    ae_restrict_of_ae (q9 w t)] with x hx he
  simp [he, hx]

private theorem q12 (w : RealL2) :
    Tendsto (fun t : ℝ => ‖q8 w t‖) (𝓝 0) (𝓝 0) := by
  have hm : Tendsto (volume ∘ fun t : ℝ => Ioc 0 (t ^ 2)) (𝓝 0) (𝓝 0) := by
    change Tendsto (fun t : ℝ => volume (Ioc 0 (t ^ 2))) (𝓝 0) (𝓝 0)
    simp only [Real.volume_Ioc, sub_zero]
    have hc : Continuous (fun t : ℝ => ENNReal.ofReal (t ^ 2)) :=
      ENNReal.continuous_ofReal.comp (continuous_id.pow 2)
    simpa [ContinuousAt] using hc.continuousAt (x := 0)
  have h := (L2.integrable_inner (𝕜 := ℝ) w w).tendsto_setIntegral_nhds_zero hm
  simp_rw [← q10] at h
  simpa [Function.comp_def, Real.sqrt_sq, norm_nonneg] using
    (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp h

private theorem q13 : WeaklyContinuous q2 := by
  intro w
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst t
    rw [ContinuousAt, q6, inner_zero_left]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (q12 w)
    intro s
    by_cases hs : s = 0
    · simp [hs, q6]
    · rw [q11 w s]
      simpa only [q7 s hs, one_mul] using
        (norm_inner_le_norm (𝕜 := ℝ) (q2 s) (q8 w s))
  · have hp : ContinuousAt q2 t := by
      exact ((continuous_abs.continuousAt.inv₀ (abs_ne_zero.mpr ht)).smul
        q5.continuousAt)
    exact hp.inner continuousAt_const

private theorem q14 (ε : ℝ) (hε : 0 < ε) (hsmall : ε < 1 / 2) :
    ∃ v : ℝ → RealL2, WeaklyContinuous v ∧ v 0 = 0 ∧
      (∀ t, ‖v t‖ ^ 2 ≤ ε * (1 + ‖v t‖ ^ 4)) ∧
      (∀ t ≠ 0, ‖v t‖ = Real.sqrt ε⁻¹ ∧ 1 < ‖v t‖) := by
  let c := Real.sqrt ε⁻¹
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = ε⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hε.le)
  have hmul : ε * c ^ 2 = 1 := by rw [hc2, mul_inv_cancel₀ hε.ne']
  have hlarge : 1 < c := by
    by_contra! h
    have hh : c ^ 2 ≤ 1 := by nlinarith
    have hh' := mul_le_mul_of_nonneg_left hh hε.le
    linarith
  refine ⟨fun t => c • q2 t, ?_, by simp [q6], ?_, ?_⟩
  · intro w
    simp only [real_inner_smul_left]
    exact (continuous_const : Continuous fun _ : ℝ => c).mul (q13 w)
  · intro t
    by_cases ht : t = 0
    · simp [ht, q6, hε.le]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, q7 _ ht, mul_one]
      calc
        c ^ 2 = ε * c ^ 4 := by linear_combination -c ^ 2 * hmul
        _ ≤ ε * (1 + c ^ 4) := by gcongr; linarith
  · intro t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, q7 _ ht, mul_one]
    exact ⟨rfl, hlarge⟩

private theorem q15 (ε : ℝ) (v : ℝ → RealL2) (hε : 0 < ε) (hsmall : ε < 1 / 2)
    (hc : Continuous fun t => ‖v t‖) (hzero : ‖v 0‖ ≤ 1)
    (hineq : ∀ t, ‖v t‖ ^ 2 ≤ ε * (1 + ‖v t‖ ^ 4)) (t : ℝ) :
    ‖v t‖ ^ 2 ≤ 2 * ε := by
  have hnever (s : ℝ) : ‖v s‖ ≠ 1 := by
    intro hs
    have hh := hineq s
    rw [hs] at hh
    norm_num at hh
    linarith
  have hlt : ‖v t‖ < 1 := by
    by_contra! ht
    have hrange : (1 : ℝ) ∈ (fun s => ‖v s‖) '' univ :=
      (isPreconnected_univ.image _ hc.continuousOn).ordConnected.out
        (mem_image_of_mem _ (mem_univ 0)) (mem_image_of_mem _ (mem_univ t)) ⟨hzero, ht⟩
    obtain ⟨s, -, hs⟩ := hrange
    exact hnever s hs
  have hfour : ‖v t‖ ^ 4 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg (v t)) hlt.le 4
  calc
    _ ≤ ε * (1 + ‖v t‖ ^ 4) := hineq t
    _ ≤ ε * (1 + 1) := mul_le_mul_of_nonneg_left (by linarith only [hfour]) hε.le
    _ = _ := by ring

private theorem q16 (u v : RealL2) :
    Integrable (fun x => u x * v x) volume := by
  simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) u v

private theorem q17 (u : RealL2) :
    Integrable (fun x => u x ^ 2) volume := by
  simpa only [pow_two] using q16 u u

private theorem q18 (u : RealL2) : (∫ x, u x ^ 2) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, pow_two]

private theorem q19 (u v : RealL2) :
    (∫ x, ‖u x * v x‖) ≤ ‖u‖ * ‖v‖ := by
  have hmem (f : RealL2) : MemLp (⇑f) (ENNReal.ofReal 2) volume := by
    simpa using Lp.memLp f
  have hsqrt (f : RealL2) : (∫ x, ‖f x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖f‖ := by
    have hs : (∫ x, ‖f x‖ ^ (2 : ℝ)) = ‖f‖ ^ 2 := by
      simpa [Real.rpow_two, Real.norm_eq_abs] using q18 f
    rw [hs, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  simpa only [norm_mul, hsqrt] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (hmem u) (hmem v)

/-- The one-dimensional Sobolev bound follows by integrating the derivative
of the square and using the fact that a nonzero constant cannot belong to
`L¹(ℝ)`. -/
private theorem q20 (u v : RealL2) (uRep : ℝ → ℝ)
    (hrep : uRep =ᵐ[volume] ⇑u)
    (hftc : ∀ a b, uRep b ^ 2 - uRep a ^ 2 = 2 * (∫ x in a..b, u x * v x))
    (b : ℝ) : uRep b ^ 2 ≤ 2 * ‖u‖ * ‖v‖ := by
  have hab (a : ℝ) : uRep b ^ 2 - uRep a ^ 2 ≤ 2 * ‖u‖ * ‖v‖ := by
    rw [hftc]
    have h : ‖∫ x in a..b, u x * v x‖ ≤ ∫ x, ‖u x * v x‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
        (setIntegral_le_integral (q16 u v).norm
          (Eventually.of_forall fun _ => norm_nonneg _))
    have hi := h.trans (q19 u v)
    rw [Real.norm_eq_abs] at hi
    linarith [le_abs_self (∫ x in a..b, u x * v x)]
  by_contra! h
  let δ := uRep b ^ 2 - 2 * ‖u‖ * ‖v‖
  have hδ : 0 < δ := sub_pos.mpr h
  have hint : Integrable (fun _ : ℝ => δ) volume := by
    refine (q17 u).mono' aestronglyMeasurable_const ?_
    filter_upwards [hrep] with x hx
    change ‖δ‖ ≤ u x ^ 2
    rw [Real.norm_eq_abs, abs_of_pos hδ, ← hx]
    exact sub_le_comm.mp (hab x)
  have hfin := (integrable_const_iff_isFiniteMeasure hδ.ne').mp hint
  have hlt := hfin.measure_univ_lt_top
  have hvolume : (volume : Measure ℝ) univ = ⊤ := Real.volume_univ
  exact (ne_of_lt hlt) hvolume

private theorem q21 (u v : RealL2) (uRep : ℝ → ℝ)
    (hrep : uRep =ᵐ[volume] ⇑u)
    (hftc : ∀ a b, uRep b ^ 2 - uRep a ^ 2 = 2 * (∫ x in a..b, u x * v x)) :
    (∫ x, u x ^ 6) ≤ 4 * ‖u‖ ^ 4 * ‖v‖ ^ 2 := by
  let K := 2 * ‖u‖ * ‖v‖
  have hbound : ∀ᵐ x ∂volume, u x ^ 6 ≤ K ^ 2 * u x ^ 2 := by
    filter_upwards [hrep] with x hx
    have hs : u x ^ 2 ≤ K := by rw [← hx]; exact q20 u v uRep hrep hftc x
    have hh := pow_le_pow_left₀ (sq_nonneg (u x)) hs 2
    calc
      _ = (u x ^ 2) ^ 2 * u x ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  calc
    (∫ x, u x ^ 6) ≤ ∫ x, K ^ 2 * u x ^ 2 :=
      integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
        ((q17 u).const_mul _) hbound
    _ = _ := by rw [integral_const_mul, q18]; dsimp [K]; ring

private theorem q22 (v : ℝ → RealL2) (mass : ℝ) (potential : ℝ → ℝ)
    (hmass : 4 / 3 * mass ^ 4 ≤ 1 / 2) (hzero : 0 ≤ potential 0)
    (hpotential : ∀ t, potential t ≤ 4 * mass ^ 4 * ‖v t‖ ^ 2)
    (henergy : ∀ t, ‖v t‖ ^ 2 - potential t / 3 = ‖v 0‖ ^ 2 - potential 0 / 3)
    (t : ℝ) : ‖v t‖ ^ 2 ≤ 2 * ‖v 0‖ ^ 2 := by
  have hm := mul_le_mul_of_nonneg_right hmass (sq_nonneg ‖v t‖)
  nlinarith only [hm, hzero, hpotential t, henergy t]

private theorem q23 (u v : ℝ → RealL2) (uRep : ℝ → ℝ → ℝ)
    (hrep : ∀ t, uRep t =ᵐ[volume] ⇑(u t))
    (hftc : ∀ t a b, uRep t b ^ 2 - uRep t a ^ 2 =
      2 * (∫ x in a..b, u t x * v t x))
    (hmass : ∀ t, ‖u t‖ = ‖u 0‖) (hsmall : 4 / 3 * ‖u 0‖ ^ 4 ≤ 1 / 2)
    (henergy : ∀ t, ‖v t‖ ^ 2 - (∫ x, u t x ^ 6) / 3 =
      ‖v 0‖ ^ 2 - (∫ x, u 0 x ^ 6) / 3)
    (t : ℝ) : ‖v t‖ ^ 2 ≤ 2 * ‖v 0‖ ^ 2 ∧
      ‖u t‖ + ‖v t‖ ≤ 2 * (‖u 0‖ + ‖v 0‖) := by
  have hpotential (s : ℝ) : (∫ x, u s x ^ 6) ≤ 4 * ‖u 0‖ ^ 4 * ‖v s‖ ^ 2 := by
    rw [← hmass s]
    exact q21 (u s) (v s) (uRep s) (hrep s) (hftc s)
  have hzero : 0 ≤ (∫ x, u 0 x ^ 6) := integral_nonneg fun _ => by positivity
  have hsq := q22 v ‖u 0‖ (fun s => ∫ x, u s x ^ 6)
    hsmall hzero hpotential henergy t
  have hv : ‖v t‖ ≤ 2 * ‖v 0‖ := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by positivity : 0 ≤ 2 * ‖v 0‖) (by decide : (2 : ℕ) ≠ 0)
    nlinarith [sq_nonneg ‖v 0‖]
  exact ⟨hsq, by rw [hmass t]; linarith [norm_nonneg (u 0)]⟩

end OMA.S_mo_391022

theorem OMA.solution : type_of% @OMA.S_mo_391022.main :=
  ⟨OMA.S_mo_391022.q14, OMA.S_mo_391022.q15,
    OMA.S_mo_391022.q23⟩
