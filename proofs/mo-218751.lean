import OMAStatements.S_mo_218751

/-!
A point minimizes distance to c exactly when its open disk of comparison
contains no closer point. Inserting the point itself leaves that open
disk unchanged. The Mecke identity turns the expected nearest count into
intensity times the disk void probability. Completing the square gives
the two-query identity. For harmonic functions, pass to polar coordinates
and apply the circle mean value theorem at each radius.
-/
section
noncomputable section
open MeasureTheory Metric Set
open scoped Real ENNReal
namespace OMA.S_mo_218751

lemma density_nonneg {a : ℝ} (ha : 0 ≤ a) (c z : ℂ) : 0 ≤ density a c z :=
  mul_nonneg ha (Real.exp_pos _).le

lemma density_continuous (a : ℝ) (c : ℂ) : Continuous (density a c) := by
  unfold density
  fun_prop

lemma mass {a : ℝ} (ha : 0 < a) (c : ℂ) : ∫ z, density a c z = 1 := by
  unfold density
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun w : ℂ ↦ Real.exp (-(Real.pi*a)*‖w‖^2)) c,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  rw [Complex.finrank_real_complex]
  norm_num
  field_simp [ne_of_gt ha, Real.pi_ne_zero]

lemma center_square (a b : ℝ) (hab : a+b ≠ 0) (c z w : ℂ) :
    a*‖w-c‖^2+b*‖z-w‖^2 =
      a*b/(a+b)*‖z-c‖^2 +
      (a+b)*‖w - ((a:ℂ)*c+(b:ℂ)*z)/((a+b:ℝ):ℂ)‖^2 := by
  have hsq (v : ℂ) : ‖v‖^2 = v.re^2 + v.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hdiv (x : ℂ) (s : ℝ) :
      (x / (s:ℂ)).re = x.re / s ∧ (x / (s:ℂ)).im = x.im / s := by
    simp [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im]
  simp only [hsq, Complex.sub_re, Complex.sub_im, (hdiv _ _).1, (hdiv _ _).2,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add]
  field_simp
  ring

/-- Density for two successive queries in fresh independent clouds. -/
theorem compose {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c z : ℂ) :
    ∫ w, density a c w * density b w z = density (a*b/(a+b)) c z := by
  let m : ℂ := ((a:ℂ)*c+(b:ℂ)*z)/((a+b:ℝ):ℂ)
  have h : ∀ w : ℂ, density a c w * density b w z =
      density (a*b/(a+b)) c z * density (a+b) m w := by
    intro w
    unfold density
    rw [mul_mul_mul_comm, mul_mul_mul_comm (a*b/(a+b)), ← Real.exp_add, ← Real.exp_add]
    congr 1
    · field_simp
    · congr 1
      have he := center_square a b (by positivity) c z w
      dsimp [m]
      linear_combination -Real.pi * he
  simp_rw [h]
  rw [integral_const_mul, mass (by positivity), mul_one]

end OMA.S_mo_218751
end

section
noncomputable section
open Set MeasureTheory Metric Classical
open scoped ENNReal Real
namespace OMA.S_mo_218751

lemma void_iff (η : Measure ℂ) (c : ℂ) (r : ℝ) :
    η (ball c r) = 0 ↔ ∀ q : ℚ, (q:ℝ) < r → η (ball c (q:ℝ)) = 0 := by
  constructor
  · intro h q hq
    exact measure_mono_null (ball_subset_ball hq.le) h
  · intro h
    have hs : ball c r = ⋃ q : {q : ℚ // (q:ℝ) < r}, ball c (q:ℝ) := by
      ext x
      simp only [mem_ball, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨q,hxq,hqr⟩ := exists_rat_btwn hx
        exact ⟨⟨q,hqr⟩,hxq⟩
      · rintro ⟨q,hq⟩
        exact hq.trans q.property
    rw [hs,measure_iUnion_null_iff]
    exact fun q ↦ h q q.property

lemma measurable_void (c : ℂ) :
    MeasurableSet {p : ℂ × Measure ℂ | p.2 (ball c (dist p.1 c)) = 0} := by
  have hh : {p : ℂ × Measure ℂ | p.2 (ball c (dist p.1 c)) = 0} =
      ⋂ q : ℚ, {p : ℂ × Measure ℂ | (q:ℝ) < dist p.1 c → p.2 (ball c (q:ℝ)) = 0} := by
    ext p
    simpa only [mem_ofPred_eq, mem_iInter] using void_iff p.2 c (dist p.1 c)
  rw [hh]
  apply MeasurableSet.iInter fun q : ℚ ↦ ?_
  have eq : {p : ℂ × Measure ℂ | (q:ℝ) < dist p.1 c → p.2 (ball c (q:ℝ)) = 0} =
      {p | ¬ (q:ℝ) < dist p.1 c} ∪ {p | p.2 (ball c (q:ℝ)) = 0} := by ext; simp [imp_iff_not_or]
  rw [eq]
  exact (measurableSet_lt (measurable_const (a := (q:ℝ))) (show Measurable (fun p : ℂ × Measure ℂ ↦ dist p.1 c) from measurable_fst.dist measurable_const)).compl.union
    (measurableSet_eq_fun ((Measure.measurable_coe measurableSet_ball).comp measurable_snd) measurable_const)

theorem nearest_count_formula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {points : Ω → Measure ℂ} (hpoints : Measurable points) {a : ℝ}
    (ha : 0 ≤ a) (hm : AddOneMecke P points a) (hv : DiskVoids P points a)
    (c : ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    (∫⁻ ω, nearestCount c s (points ω) ∂P) =
      ∫⁻ z in s, ENNReal.ofReal (a * Real.exp (-(Real.pi*a)*‖z-c‖^2)) := by
  classical
  let G : ℂ × Measure ℂ → ℝ≥0∞ := fun p ↦
    if p.1 ∈ s ∧ p.2 (ball c (dist p.1 c)) = 0 then 1 else 0
  have hG : Measurable G :=
    Measurable.ite ((hs.preimage measurable_fst).inter (measurable_void c)) measurable_const measurable_const
  change (∫⁻ ω, ∫⁻ z, G (z,points ω) ∂points ω ∂P) = _
  rw [hm G hG]
  have inner (z : ℂ) : (∫⁻ ω, G (z,points ω + Measure.dirac z) ∂P) =
      s.indicator (fun z ↦ ENNReal.ofReal (Real.exp (-(Real.pi*a)*‖z-c‖^2))) z := by
    have hnot : z ∉ ball c (dist z c) := by simp [mem_ball]
    have hz (ω : Ω) : (points ω + Measure.dirac z) (ball c (dist z c)) =
        points ω (ball c (dist z c)) := by simp [Measure.add_apply,Measure.dirac_apply' _ measurableSet_ball,hnot]
    by_cases h : z ∈ s
    · let S := {ω | points ω (ball c (dist z c)) = 0}
      have hS : MeasurableSet S :=
        measurableSet_eq_fun ((Measure.measurable_coe measurableSet_ball).comp hpoints) measurable_const
      calc
        _ = ∫⁻ ω, S.indicator 1 ω ∂P := by
          apply lintegral_congr
          intro ω
          simp [G,h,hz,Set.indicator,S]
        _ = P S := lintegral_indicator_one hS
        _ = _ := by simpa [S,h,dist_eq_norm] using hv c (dist z c) dist_nonneg
    · simp [G,h]
  simp_rw [inner]
  rw [lintegral_indicator hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [ENNReal.ofReal_mul ha]
end OMA.S_mo_218751
end

section
noncomputable section
open Set MeasureTheory Metric Real InnerProductSpace
open scoped Real ENNReal
namespace OMA.S_mo_218751

lemma polar_fubini (F : ℂ → ℝ) (hc : Continuous F) (hi : Integrable F) :
    (∫ z, F z) = ∫ r in Ioi (0:ℝ), ∫ θ in Ioo (-π) π,
      r * F (Complex.polarCoord.symm (r,θ)) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ p.1 * F (Complex.polarCoord.symm p)
  have hg : Continuous g := by
    dsimp only [g]; simp only [Complex.polarCoord_symm_apply]; fun_prop
  have hset : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π := rfl
  have hgint : IntegrableOn g polarCoord.target := by
    refine ⟨hg.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc
      _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • ‖F (Complex.polarCoord.symm p)‖ₑ := by
        apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
        intro p hp
        simp [g,enorm_mul,Real.enorm_eq_ofReal (le_of_lt hp.1)]
      _ = _ := Complex.lintegral_comp_polarCoord_symm (fun z ↦ ‖F z‖ₑ)
      _ < ∞ := hi.hasFiniteIntegral
  calc
    _ = ∫ p in polarCoord.target, g p := (Complex.integral_comp_polarCoord_symm F).symm
    _ = _ := by
      rw [hset,Measure.volume_eq_prod] at hgint ⊢
      exact setIntegral_prod g hgint

lemma angular_mean (f : ℂ → ℝ) (c : ℂ) (r : ℝ) :
    (∫ θ in Ioo (-π) π, f (c + Complex.polarCoord.symm (r,θ))) =
    2*π*circleAverage f c r := by
  have h (t : ℝ) : c + Complex.polarCoord.symm (r,t) = circleMap c r t := by
    simp [circleMap,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  simp_rw [h]
  rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  have hp : Function.Periodic (fun t ↦ f (circleMap c r t)) (2*π) :=
    fun t ↦ congrArg f (periodic_circleMap c r t)
  have he := hp.intervalIntegral_add_eq (-π) 0
  have h2 : -π + 2*π = π := by ring
  simp only [h2,zero_add] at he
  rw [he,circleAverage_def,smul_eq_mul]
  field_simp [Real.pi_ne_zero]

theorem harmonic_mean {a : ℝ} (ha : 0 < a) (c : ℂ) (f : ℂ → ℝ)
    (hf : HarmonicOnNhd f univ) (hi : Integrable (fun z ↦ density a c z * f z)) :
    (∫ z, density a c z * f z) = f c := by
  have hc : Continuous f := continuousOn_univ.mp hf.continuousOn
  let k : ℂ → ℝ := fun z ↦ density a 0 z
  have hkc : Continuous k := density_continuous a 0
  have hki : Integrable k := by
    by_contra hn
    have := integral_undef hn
    change (∫ z, density a 0 z) = 0 at this
    rw [mass ha] at this
    norm_num at this
  let F : ℂ → ℝ := fun z ↦ k z * f (c+z)
  have hFc : Continuous F := by dsimp [F]; fun_prop
  have he (z : ℂ) : F z = density a c (z+c) * f (z+c) := by
    simp [F,k,density,add_comm c z]
  have hFi : Integrable F := by
    simp_rw [show F = fun z ↦ density a c (z+c) * f (z+c) from funext he]
    exact (measurePreserving_add_right volume c).integrable_comp_emb
      (Homeomorph.addRight c).measurableEmbedding |>.2 hi
  have hk (r θ : ℝ) : k (Complex.polarCoord.symm (r,θ)) =
      a * exp (-(π*a)*|r|^2) := by
    simp [k,density]
  have hm (r : ℝ) : circleAverage f c r = f c :=
    (hf.mono (subset_univ _)).circleAverage_eq
  calc
    _ = ∫ z, F z := by
      simp_rw [he]
      exact (integral_add_right_eq_self (fun z ↦ density a c z * f z) c).symm
    _ = ∫ z, k z * f c := by
      rw [polar_fubini F hFc hFi,polar_fubini (fun z ↦ k z * f c) (hkc.mul continuous_const) (hki.mul_const (f c))]
      congr 1
      funext r
      simp only [F,hk,← mul_assoc,integral_const_mul,angular_mean,hm]
      simp [Real.volume_Ioo,measureReal_def]
      ring_nf
      rw [ENNReal.toReal_ofReal (by positivity)]
      ring
    _ = f c := by rw [integral_mul_const,show (∫ z, k z) = 1 from mass ha _,one_mul]

end OMA.S_mo_218751
end

open OMA.S_mo_218751 in
theorem OMA.solution : type_of% @OMA.S_mo_218751.main := by
  refine ⟨?_, fun _ ha c ↦ mass ha c, fun _ _ ha hb c z ↦ compose ha hb c z,
    fun _ ha c f hf hi ↦ harmonic_mean ha c f hf hi⟩
  intro Ω m P points a hpoints ha hm hv c s hs
  exact nearest_count_formula hpoints ha.le hm hv c hs
