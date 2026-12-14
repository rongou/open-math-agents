import OMAStatements.S_mo_406170

open MeasureTheory Filter Topology
open scoped ContDiff

namespace OMA.H406170
open OMA.S_mo_406170

lemma spatial_comb {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {b : Space d → Space d}
    {f1 f2 h1 h2 : Space d → ℝ} (α β : ℝ) (H1 : Spatial A b f1 h1) (H2 : Spatial A b f2 h2) :
    Spatial A b (fun x => α * f1 x + β * f2 x) (fun x => α * h1 x + β * h2 x) := by
  obtain ⟨g1, q1, hg1, hq1, hs1⟩ := H1
  obtain ⟨g2, q2, hg2, hq2, hs2⟩ := H2
  refine ⟨fun x i => α * g1 x i + β * g2 x i, fun x i => α * q1 x i + β * q2 x i, ?_, ?_, ?_⟩
  · intro x i
    exact ((hg1 x i).const_mul α).add ((hg2 x i).const_mul β)
  · intro x i
    have heq : flux A b (fun x => α * f1 x + β * f2 x) (fun x i => α * g1 x i + β * g2 x i) i
        = fun y => α * flux A b f1 g1 i y + β * flux A b f2 g2 i y := by
      funext y
      unfold flux
      rw [show ∑ j, A i j * (α * g1 y j + β * g2 y j)
          = α * ∑ j, A i j * g1 y j + β * ∑ j, A i j * g2 y j by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring]
      ring
    unfold Partial
    rw [heq]
    exact ((hq1 x i).const_mul α).add ((hq2 x i).const_mul β)
  · intro x
    simp only
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs1, hs2]

end OMA.H406170

open OMA.S_mo_406170 in
theorem OMA.solution : type_of% @OMA.S_mo_406170.main := by
  intro d A b v u hv sv hu unique htest
  obtain ⟨c, w, hc, hw, sw, Hv, Hw, hint⟩ := htest
  set z : ℝ → Space d → ℝ := fun t x =>
    Real.exp (-c * t) * v x + (1 - Real.exp (-c * t)) * w x with hzdef
  have hz0 : z 0 = v := by funext x; simp [z]
  have hzc : ∀ t, Continuous (z t) := by
    intro t
    exact (sv.continuous.const_mul _).add (sw.continuous.const_mul _)
  have hz : Solves A b v z := by
    refine ⟨hz0, ?_, ?_, ?_⟩
    · have hfe : (fun t => ∫ x, |z t x - v x|)
          = fun t => |1 - Real.exp (-c * t)| * ∫ x, |w x - v x| := by
        funext t
        rw [← integral_const_mul]
        congr 1
        funext x
        simp only [z]
        rw [← abs_mul]
        congr 1
        ring
      rw [hfe]
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have hcont : Continuous (fun t : ℝ => |1 - Real.exp (-c * t)| * ∫ x, |w x - v x|) := by
        fun_prop
      have := hcont.tendsto 0
      simpa using this
    · apply ContDiff.contDiffOn
      have h1 : ContDiff ℝ ∞ (fun p : ℝ × Space d => v p.2) := sv.comp contDiff_snd
      have h2 : ContDiff ℝ ∞ (fun p : ℝ × Space d => w p.2) := sw.comp contDiff_snd
      have h3 : ContDiff ℝ ∞ (fun p : ℝ × Space d => Real.exp (-c * p.1)) :=
        Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
      exact (h3.mul h1).add ((contDiff_const.sub h3).mul h2)
    · intro t ht
      have he : 0 < Real.exp (-c * t) := Real.exp_pos _
      have he1 : Real.exp (-c * t) < 1 := by
        rw [Real.exp_lt_one_iff]; nlinarith
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro x
        exact add_pos_of_pos_of_nonneg (mul_pos he (hv.1 x))
          (mul_nonneg (by linarith) (hw.1 x).le)
      · exact (hv.2.1.const_mul _).add (hw.2.1.const_mul _)
      · simp only [z]
        rw [integral_add (hv.2.1.const_mul _) (hw.2.1.const_mul _), integral_const_mul,
          integral_const_mul, hv.2.2, hw.2.2]
        ring
      · refine ⟨_, OMA.H406170.spatial_comb (Real.exp (-c * t)) (1 - Real.exp (-c * t)) Hv Hw, ?_⟩
        intro x
        have hE := ((hasDerivAt_id' t).const_mul (-c)).exp
        have := (hE.mul_const (v x)).add ((hE.const_sub 1).mul_const (w x))
        exact this.congr_deriv (by ring)
  have hueq : ∀ t, 0 ≤ t → u t = z t := by
    intro t ht
    rcases ht.lt_or_eq with ht | ht
    · exact unique z hz t ht
    · subst ht; rw [hu.1, hz0]
  have hbound : ∀ t, 0 ≤ t → ∀ x, ‖z t x * Real.log (z t x)‖
      ≤ (v x + w x) * (|Real.log (v x)| + |Real.log (w x)|) := by
    intro t ht x
    have he : 0 < Real.exp (-c * t) := Real.exp_pos _
    have he1 : Real.exp (-c * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have hvx := hv.1 x
    have hwx := hw.1 x
    set e := Real.exp (-c * t)
    have hzx : z t x = e * v x + (1 - e) * w x := rfl
    have hzpos : 0 < z t x := by
      rw [hzx]; exact add_pos_of_pos_of_nonneg (mul_pos he hvx) (mul_nonneg (by linarith) hwx.le)
    have hzle : z t x ≤ v x + w x := by
      rw [hzx]; nlinarith
    have hlog : |Real.log (z t x)| ≤ |Real.log (v x)| + |Real.log (w x)| := by
      rcases le_total (v x) (w x) with h | h
      · have a1 : v x ≤ z t x := by rw [hzx]; nlinarith
        have a2 : z t x ≤ w x := by rw [hzx]; nlinarith
        have l1 := Real.log_le_log hvx a1
        have l2 := Real.log_le_log hzpos a2
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (Real.log (v x)), abs_nonneg (Real.log (w x))]
        · linarith [le_abs_self (Real.log (w x)), abs_nonneg (Real.log (v x))]
      · have a1 : w x ≤ z t x := by rw [hzx]; nlinarith
        have a2 : z t x ≤ v x := by rw [hzx]; nlinarith
        have l1 := Real.log_le_log hwx a1
        have l2 := Real.log_le_log hzpos a2
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (Real.log (w x)), abs_nonneg (Real.log (v x))]
        · linarith [le_abs_self (Real.log (v x)), abs_nonneg (Real.log (w x))]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hzpos]
    exact mul_le_mul hzle hlog (abs_nonneg _) (by linarith)
  have hmeas : ∀ t, AEStronglyMeasurable (fun x => z t x * Real.log (z t x)) volume := by
    intro t
    exact ((hzc t).measurable.mul (Real.measurable_log.comp (hzc t).measurable)).aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [hueq t ht]
    exact Integrable.mono' hint (hmeas t) (Eventually.of_forall (hbound t ht))
  · have hcongr : (fun t => ∫ x, z t x * Real.log (z t x)) =ᶠ[𝓝[>] 0]
        (fun t => ∫ x, u t x * Real.log (u t x)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hueq t (le_of_lt ht)]
    refine Tendsto.congr' hcongr ?_
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => (v x + w x) * (|Real.log (v x)| + |Real.log (w x)|))
    · exact Eventually.of_forall hmeas
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Eventually.of_forall (hbound t (le_of_lt ht))
    · exact hint
    · refine Eventually.of_forall (fun x => ?_)
      have hc1 : Continuous (fun t => z t x) := by
        simp only [z]; fun_prop
      have h1 := hc1.tendsto 0
      rw [hz0] at h1
      exact (h1.mul (h1.log (ne_of_gt (hv.1 x)))).mono_left nhdsWithin_le_nhds
