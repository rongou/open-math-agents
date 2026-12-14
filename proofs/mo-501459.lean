import OMAStatements.S_mo_501459
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_501459.main := by
  constructor
  · intro n D _ hD Ω _ μ f hf u
    let ν : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict D
    have : IsFiniteMeasure ν :=
      isFiniteMeasure_restrict.mpr (hD.measure_lt_top (μ := volume)).ne
    have hmem (g : BoundedContinuousFunction ℝ ℝ) :
        MemLp (fun x => g (u x)) 2 ν :=
      MemLp.of_bound (g.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
        ‖g‖ (ae_of_all _ fun x => g.norm_coe_le_norm (u x))
    let T (g : BoundedContinuousFunction ℝ ℝ) := (hmem g).toLp (fun x => g (u x))
    have hT (g : BoundedContinuousFunction ℝ ℝ) :
        T g =ᵐ[ν] fun x => g (u x) := (hmem g).coeFn_toLp
    refine ⟨T ∘ f, fun ω => hT (f ω), ?_⟩
    -- The sup norm controls the output distance through the L² norm of the constant one.
    have hcont : Continuous T := by
      apply LipschitzWith.continuous (K := ‖Lp.const 2 ν (1 : ℝ)‖₊)
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro g h
      rw [dist_eq_norm_sub, dist_eq_norm_sub, mul_comm]
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_sub (T g) (T h), hT g, hT h, Lp.coeFn_const 2 ν (1 : ℝ)]
        with x hsub hg hh hone
      simpa only [hsub, Pi.sub_apply, hg, hh, hone, Function.const_apply, norm_one, mul_one,
        BoundedContinuousFunction.sub_apply]
        using (g - h).norm_coe_le_norm (u x)
    exact hcont.comp_aestronglyMeasurable hf
  · intro h
    let D : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict D
    have : IsFiniteMeasure ν :=
      isFiniteMeasure_restrict.mpr (Metric.isBounded_ball.measure_lt_top (μ := volume)).ne
    have : NeZero ν :=
      ⟨mt Measure.restrict_eq_zero.mp (Metric.measure_ball_pos volume _ zero_lt_one).ne'⟩
    let : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let g : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup Real.sin Real.continuous_sin 1
        (fun x => by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one x)
    have hlip : ∀ᵐ _ω ∂μ, ∃ K : ℝ, ∀ u v : Lp ℝ 2 ν,
        eLpNorm (fun x => g (u x) - g (v x)) 2 ν ≤
          ENNReal.ofReal K * eLpNorm (fun x => u x - v x) 2 ν := by
      refine ae_of_all _ fun _ => ⟨1, fun u v => ?_⟩
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      refine ae_of_all _ fun x => ?_
      simpa only [g, BoundedContinuousFunction.coe_ofNormedAddCommGroup, one_mul,
        Real.norm_eq_abs] using Real.abs_sin_sub_sin_le (u x) (v x)
    obtain ⟨_, a, b, hab⟩ :=
      (h 1 D Metric.isOpen_ball Metric.isBounded_ball Unit μ (fun _ => g)
        aestronglyMeasurable_const hlip).exists
    let C : ℝ →+ Lp ℝ 2 ν := Lp.const 2 ν
    -- An affine representation would give an affine identity on constant functions.
    have hC (t : ℝ) : C (Real.sin t) = a + b (C t) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_const 2 ν (Real.sin t), hab (C t), Lp.coeFn_const 2 ν t,
        Lp.coeFn_add a (b (C t))] with x hsin ht hc hadd
      change C (Real.sin t) x = (a + b (C t)) x
      rw [hsin, hadd]
      change C t x = t at hc
      simpa only [g, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Function.comp_apply,
        Pi.add_apply, Function.const_apply, hc] using ht
    have ha : a = 0 := by simpa using (hC 0).symm
    have hhalf : C 1 = b (C (Real.pi / 2)) := by
      simpa only [ha, zero_add, Real.sin_pi_div_two] using hC (Real.pi / 2)
    have hpi : b (C Real.pi) = 0 := by
      simpa only [ha, zero_add, Real.sin_pi, map_zero] using (hC Real.pi).symm
    have hsum : C (1 + 1) = 0 := by
      rw [map_add, hhalf, ← map_add, ← map_add, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring,
        hpi]
    have hbad : ∀ᵐ _x ∂ν, (1 : ℝ) + 1 = 0 := by
      have htwo := Lp.coeFn_const 2 ν ((1 : ℝ) + 1)
      change C (1 + 1) =ᵐ[ν] Function.const _ (1 + 1) at htwo
      rw [hsum] at htwo
      filter_upwards [htwo, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := ν)] with x hx hz
      exact hx.symm.trans hz
    obtain ⟨_, hzero⟩ := hbad.exists
    norm_num at hzero
