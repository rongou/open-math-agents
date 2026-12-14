import OMAStatements.S_mo_349136

open OMA.S_mo_349136
open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_349136.main := by
  classical
  intro X _ _ _ _ _ ε δ hε hδ hδ1
  let p : X := Classical.choice inferInstance
  let a := ENNReal.ofReal (1 - δ)
  let b := ENNReal.ofReal δ
  have ha : 0 ≤ 1 - δ := by linarith
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← ENNReal.ofReal_add ha hδ]
    simp
  let K : Kernel X X :=
    ⟨fun x => a • Measure.dirac x + b • Measure.dirac p, by
      apply Measure.measurable_of_measurable_coe
      intro s hs
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      exact (measurable_const.mul ((Measure.measurable_coe hs).comp
        Measure.measurable_dirac)).add measurable_const⟩
  have hk (x : X) : K x = a • Measure.dirac x + b • Measure.dirac p := rfl
  have hK : IsMarkovKernel K := by
    constructor
    intro x
    constructor
    rw [hk, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    simpa using hab
  have hcomp (μ : Measure X) [IsProbabilityMeasure μ] :
      K ∘ₘ μ = a • μ + b • Measure.dirac p := by
    ext s hs
    rw [Measure.bind_apply hs K.aemeasurable]
    simp_rw [hk, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    have hm : Measurable (fun x : X => Measure.dirac x s) :=
      (Measure.measurable_coe hs).comp Measure.measurable_dirac
    rw [lintegral_add_left (f := fun x : X => a * Measure.dirac x s) (measurable_const.mul hm) (fun _ => b * Measure.dirac p s)]
    rw [lintegral_const_mul a hm, lintegral_const, measure_univ, mul_one]
    have he : (∫⁻ x, Measure.dirac x s ∂μ) = μ s := by
      calc
        _ = (Kernel.id ∘ₘ μ) s := by
          rw [Measure.bind_apply hs Kernel.id.aemeasurable]
          rfl
        _ = _ := by rw [Measure.id_comp]
    rw [he]
  have hreal (μ : Measure X) [IsProbabilityMeasure μ] (s : Set X) :
      (a • μ + b • Measure.dirac p).real s =
        (1 - δ) * μ.real s + δ * (Measure.dirac p).real s := by
    have hf (c : ℝ) (ν : Measure X) [IsProbabilityMeasure ν] :
        (ENNReal.ofReal c • ν) s ≠ ∞ := by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν s)
    rw [measureReal_add_apply (hf _ μ) (hf _ (Measure.dirac p))]
    simp [a, b, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hδ]
  have hbound (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (s : Set X) : |μ.real s - ν.real s| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [measureReal_nonneg (μ := μ) (s := s),
      measureReal_nonneg (μ := ν) (s := s),
      measureReal_le_one (μ := μ) (s := s), measureReal_le_one (μ := ν) (s := s)]
  have hn : Nonempty {s : Set X // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  refine ⟨K, hK, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hk, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    have hx : x ∉ {y : X | ε < dist y x} := by
      simp [not_lt.mpr hε.le]
    rw [Measure.dirac_apply, Set.indicator_of_notMem hx]
    simp only [Pi.zero_apply, smul_eq_mul, mul_zero, zero_add]
    dsimp [b]
    calc
      _ ≤ ENNReal.ofReal δ * 1 :=
        by gcongr; exact prob_le_one (μ := Measure.dirac p)
      _ = _ := mul_one _
  · intro μ ν _ _
    rw [hcomp μ, hcomp ν]
    unfold tv
    apply ciSup_le
    intro s
    rw [hreal μ, hreal ν]
    rw [show (1 - δ) * μ.real s.val + δ * (Measure.dirac p).real s.val -
        ((1 - δ) * ν.real s.val + δ * (Measure.dirac p).real s.val) =
        (1 - δ) * (μ.real s.val - ν.real s.val) by ring, abs_mul, abs_of_nonneg ha]
    apply mul_le_mul_of_nonneg_left _ ha
    apply le_ciSup _ s
    exact ⟨1, by rintro _ ⟨t, rfl⟩; exact hbound μ ν t.val⟩
  · intro x y
    unfold tv
    apply ciSup_le
    intro s
    rw [hk, hk, hreal (Measure.dirac x), hreal (Measure.dirac y)]
    rw [show (1 - δ) * (Measure.dirac x).real s.val + δ * (Measure.dirac p).real s.val -
        ((1 - δ) * (Measure.dirac y).real s.val + δ * (Measure.dirac p).real s.val) =
        (1 - δ) * ((Measure.dirac x).real s.val - (Measure.dirac y).real s.val) by ring,
        abs_mul, abs_of_nonneg ha]
    calc
      _ ≤ (1 - δ) * 1 := mul_le_mul_of_nonneg_left (hbound _ _ _) ha
      _ = _ := mul_one _
  · intro h
    refine ⟨id, measurable_id, ?_, fun x => by simpa using hε.le⟩
    apply Kernel.ext
    intro x
    rw [hk, Kernel.deterministic_apply]
    simp [a, b, h]
