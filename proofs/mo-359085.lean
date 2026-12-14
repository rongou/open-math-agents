import OMAStatements.S_mo_359085

open OMA.S_mo_359085
open MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_359085

lemma variation_singleton {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : ComplexMeasure X) (x : X) : μ.variation {x} = ‖μ {x}‖ₑ := by
  have hx : MeasurableSet ({x} : Set X) := measurableSet_singleton x
  calc
    μ.variation {x} = (μ.variation.restrict {x}) {x} := by
      rw [Measure.restrict_apply hx, Set.inter_self]
    _ = (μ.restrict {x}).variation {x} := by rw [VectorMeasure.variation_restrict hx]
    _ = ‖μ {x}‖ₑ := by
      rw [VectorMeasure.restrict_singleton, VectorMeasure.variation_dirac, Measure.smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_singleton x), smul_eq_mul, mul_one]

end OMA.P_mo_359085

theorem OMA.solution : type_of% @OMA.S_mo_359085.main := by
  constructor
  · intro X ι _ _ _ T
    dsimp only
    constructor
    · intro E hE
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i b
        constructor
        · intro h P hsub hdisj _
          exact ((T i).le_variation hE hsub hdisj).trans h
        · intro h
          by_contra! hlt
          obtain ⟨P, hsub, hdisj, hmeas, hgt⟩ := (T i).exists_lt_sum_of_lt_variation hE hlt
          exact (not_lt_of_ge (h P hsub hdisj hmeas)) hgt
      · rw [Measure.sum_apply _ hE, tsum_fintype]
      · rw [Measure.sum_apply_eq_zero' hE]
        simp only [VectorMeasure.variation_apply_eq_zero hE]
      · rw [Measure.restrict_sum _ hE]
        simp only [VectorMeasure.variation_restrict hE]
    · intro x
      refine ⟨fun i => OMA.P_mo_359085.variation_singleton (T i) x, ?_⟩
      rw [Measure.sum_apply _ (measurableSet_singleton x), tsum_fintype]
      simp only [OMA.P_mo_359085.variation_singleton]
  · rintro z ⟨f, h⟩
    have hzero : (volume.withDensity f) {z} = 0 := measure_singleton z
    have hone : (VectorMeasure.dirac z (1 : ℂ)).variation {z} = 1 := by
      rw [VectorMeasure.variation_dirac, enorm_one, one_smul,
        Measure.dirac_apply_of_mem (Set.mem_singleton z)]
    rw [h, hzero] at hone
    exact zero_ne_one hone
