import OMAStatements.S_mo_122273
import Mathlib

open MeasureTheory

theorem mo122273_fub (h : ℝ × ℝ → ℝ) (hc : Continuous h) :
    ∫ z in {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}, h z =
      ∫ s in Set.Icc (0:ℝ) 1, ∫ t in Set.Icc (0:ℝ) (1 - s), h (s, t) := by
  set T0 : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} with hT0
  have hcl : IsClosed T0 := by
    refine IsClosed.inter (isClosed_le continuous_const continuous_fst)
      (IsClosed.inter (isClosed_le continuous_const continuous_snd)
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have hsub : T0 ⊆ Set.Icc ((0:ℝ), (0:ℝ)) (1, 1) := by
    rintro ⟨s, t⟩ ⟨h1, h2, h3⟩
    simp only [Set.mem_Icc, Prod.mk_le_mk]
    exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩
  have hcpt : IsCompact T0 := isCompact_Icc.of_isClosed_subset hcl hsub
  have hint : Integrable (T0.indicator h) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hcl.measurableSet).mpr (hc.continuousOn.integrableOn_compact hcpt)
  rw [← integral_indicator hcl.measurableSet, Measure.volume_eq_prod, integral_prod _ hint,
    ← integral_indicator measurableSet_Icc]
  congr 1
  ext s
  by_cases hs : s ∈ Set.Icc (0:ℝ) 1
  · rw [Set.indicator_of_mem hs, ← integral_indicator measurableSet_Icc]
    congr 1
    ext t
    by_cases ht : t ∈ Set.Icc (0:ℝ) (1 - s)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem]
      exact ⟨hs.1, ht.1, by linarith [ht.2]⟩
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem]
      rintro ⟨h1, h2, h3⟩
      exact ht ⟨h2, by linarith⟩
  · rw [Set.indicator_of_notMem hs]
    have : ∀ t, T0.indicator h (s, t) = 0 := by
      intro t
      rw [Set.indicator_of_notMem]
      rintro ⟨h1, h2, h3⟩
      exact hs ⟨h1, by linarith⟩
    simp [this]


theorem mo122273_inner (A B C k s : ℝ) (hs : s ≤ 1) :
    ∫ t in Set.Icc (0:ℝ) (1 - s), k * (A * s ^ 2 + 2 * B * s * t + C * t ^ 2) =
      k * (A * s ^ 2 * (1 - s) + B * s * (1 - s) ^ 2 + C * (1 - s) ^ 3 / 3) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => k * (A * s ^ 2 * t + B * s * t ^ 2 + C * t ^ 3 / 3))]
  · ring
  · intro t _
    have := ((((hasDerivAt_id t).const_mul (A * s ^ 2)).add
      ((hasDerivAt_pow 2 t).const_mul (B * s))).add
      (((hasDerivAt_pow 3 t).const_mul C).div_const 3)).const_mul k
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat, id, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl,
      show (4:ℕ) - 1 = 3 from rfl, pow_one]
    ring
  · exact (by fun_prop : Continuous fun t : ℝ => k * (A * s ^ 2 + 2 * B * s * t + C * t ^ 2)).intervalIntegrable _ _

theorem mo122273_outer (A B C k : ℝ) :
    ∫ s in Set.Icc (0:ℝ) 1, k * (A * s ^ 2 * (1 - s) + B * s * (1 - s) ^ 2 + C * (1 - s) ^ 3 / 3) =
      k / 12 * (A + B + C) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => k * (A * (s ^ 3 / 3 - s ^ 4 / 4) + B * (s ^ 2 / 2 - 2 * s ^ 3 / 3 + s ^ 4 / 4)
      + C * (-(1 - s) ^ 4 / 12)))]
  · norm_num; ring
  · intro s _
    have h1 := hasDerivAt_pow 2 s
    have h2 := hasDerivAt_pow 3 s
    have h3 := hasDerivAt_pow 4 s
    have h4 := ((hasDerivAt_id s).const_sub 1).pow 4
    have := ((((h2.div_const 3).sub (h3.div_const 4)).const_mul A).add
      ((((h1.div_const 2).sub ((h2.const_mul 2).div_const 3)).add (h3.div_const 4)).const_mul B)
      |>.add ((h4.neg.div_const 12).const_mul C)).const_mul k
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat, id, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl,
      show (4:ℕ) - 1 = 3 from rfl, pow_one]
    ring
  · exact (by fun_prop : Continuous fun s : ℝ =>
      k * (A * s ^ 2 * (1 - s) + B * s * (1 - s) ^ 2 + C * (1 - s) ^ 3 / 3)).intervalIntegrable _ _

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_122273.main := by
  rintro ⟨a, b⟩ ⟨c, d⟩
  simp only
  set D := a * d - b * c with hDdef
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a, b) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (c, d)
  have hL : ∀ z : ℝ × ℝ, L z = (z.1 * a + z.2 * c, z.1 * b + z.2 * d) := by
    intro z; simp [L]
  set T0 : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} with hT0
  have hcl : IsClosed T0 := by
    refine IsClosed.inter (isClosed_le continuous_const continuous_fst)
      (IsClosed.inter (isClosed_le continuous_const continuous_snd)
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have htri : OMA.S_mo_122273.triangle (a, b) (c, d) = L '' T0 := by
    ext x
    simp only [OMA.S_mo_122273.triangle, Set.mem_setOf_eq, Set.mem_image, hL, hT0]
    constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      exact ⟨(s, t), ⟨hs, ht, hst⟩, by simp [Prod.ext_iff]⟩
    · rintro ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
      exact ⟨s, t, hs, ht, hst, by simp [Prod.ext_iff]⟩
  have hdet : LinearMap.det (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = D := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, hL, D]
    ring
  rw [htri]
  by_cases hD : D = 0
  · have hnull : volume ((L : ℝ × ℝ → ℝ × ℝ) '' T0) = 0 := by
      have := MeasureTheory.Measure.addHaar_image_linearMap volume
        (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) T0
      rw [hdet, hD] at this
      simpa using this
    rw [setIntegral_measure_zero _ hnull, hD]
    simp
  · have hinj : Set.InjOn L T0 := by
      intro z _ w _ h
      rw [hL, hL, Prod.ext_iff] at h
      obtain ⟨h1, h2⟩ := h
      have e1 : (z.1 - w.1) * D = 0 := by simp only at h1 h2; linear_combination d * h1 - c * h2
      have e2 : (z.2 - w.2) * D = 0 := by simp only at h1 h2; linear_combination a * h2 - b * h1
      exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right hD))
        (sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_right hD))
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hcl.measurableSet
      (fun z _ => L.hasFDerivAt.hasFDerivWithinAt) hinj]
    have hdet' : (L : ℝ × ℝ →L[ℝ] ℝ × ℝ).det = D := hdet
    simp only [hdet', smul_eq_mul, hL]
    rw [mo122273_fub _ (by fun_prop)]
    have hin : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ t in Set.Icc (0:ℝ) (1 - s),
        |D| * (((s, t).1 * a + (s, t).2 * c) ^ 2 + ((s, t).1 * b + (s, t).2 * d) ^ 2) =
        |D| * ((a ^ 2 + b ^ 2) * s ^ 2 * (1 - s) + (a * c + b * d) * s * (1 - s) ^ 2 +
          (c ^ 2 + d ^ 2) * (1 - s) ^ 3 / 3) := by
      intro s hs
      rw [← mo122273_inner (a ^ 2 + b ^ 2) (a * c + b * d) (c ^ 2 + d ^ 2) |D| s hs.2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only
      ring
    rw [setIntegral_congr_fun measurableSet_Icc hin, mo122273_outer]
