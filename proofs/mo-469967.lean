import OMAStatements.S_mo_469967
import Mathlib

open MeasureTheory Complex Filter
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_469967.main := by
  classical
  intro ι _ μ translate j f g hm hi hu hf ht
  let F := OMA.S_mo_469967.thetaProduct f
  let p : ℂ → ℂ := fun z => F z * (starRingEnd ℂ) (g z)
  change ∫ z, p z ∂(∑ i, Measure.map (translate i) μ) = 0
  rw [integral_finset_sum_measure]
  · have he (i : ι) : (∫ z, p z ∂Measure.map (translate i) μ) = ∫ z, p (translate i z) ∂μ :=
      integral_map (hm i).aemeasurable (hi i).aestronglyMeasurable
    simp_rw [he]
    rw [← integral_finset_sum]
    · calc
        (∫ z, ∑ i, p (translate i z) ∂μ) = ∫ z : ℂ, (0 : ℂ) ∂μ := by
          apply integral_congr_ae
          have hfu : ∀ᵐ z ∂μ, ∀ i, F (translate i z) = j i z * F z := ae_all_iff.mpr hf
          filter_upwards [hfu, ht] with z hz hzt
          calc
            (∑ i, p (translate i z)) = ∑ i, F z * (starRingEnd ℂ) ((starRingEnd ℂ) (j i z) * g (translate i z)) := by
              apply Finset.sum_congr rfl
              intro i _
              dsimp only [p]
              rw [hz i, map_mul]
              simp only [starRingEnd_apply, star_star]
              ring
            _ = F z * (starRingEnd ℂ) (∑ i, (starRingEnd ℂ) (j i z) * g (translate i z)) := by
              rw [map_sum, Finset.mul_sum]
            _ = 0 := by simp [hzt]
        _ = 0 := integral_zero _ _
    · intro i _
      exact (hi i).comp_aemeasurable (hm i).aemeasurable
  · exact fun i _ => hi i
