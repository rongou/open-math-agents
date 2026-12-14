import OMAStatements.S_mo_186348
import Mathlib
open OMA.S_mo_186348 MeasureTheory Set
open scoped ENNReal BigOperators
private theorem envLip {K : Set E} {n : ℕ} [NeZero n] (z : Fin n → K) (a : Fin n → ℝ) : LipschitzWith 1 (envelope z a) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  apply sub_le_iff_le_add.mp
  apply Finset.le_inf'
  intro i hi
  have h := Finset.inf'_le (s := Finset.univ) (fun j => a j + dist x (z j)) hi
  change envelope z a x ≤ _ at h
  linarith [dist_triangle x y (z i)]

theorem OMA.solution : type_of% @OMA.S_mo_186348.main := by
  intro K _ P _ _ n _
  have hpoint : ∀ z : Fin n → K, empiricalW P z = dualCost P z := by
    intro z
    apply le_antisymm
    · apply iSup_le
      intro f
      apply le_trans _ (le_iSup _ (fun i => f.val (z i)))
      apply ENNReal.ofReal_le_ofReal
      apply sub_le_sub_right
      apply integral_mono (f.property.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ((envLip _ _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      intro x
      apply Finset.le_inf'
      intro i hi
      simpa using f.property.le_add_mul x (z i)
    · apply iSup_le
      intro a
      apply le_trans _ (le_iSup _ (⟨envelope z a, envLip z a⟩ : {f : K → ℝ // LipschitzWith 1 f}))
      apply ENNReal.ofReal_le_ofReal
      apply sub_le_sub_left
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro i hi
      simpa only [envelope, dist_self, add_zero] using (Finset.inf'_le (s := Finset.univ) (fun j => a j + dist (z i) (z j)) hi)
  constructor
  · apply LowerSemicontinuous.measurable
    apply lowerSemicontinuous_iSup
    intro f
    apply Continuous.lowerSemicontinuous
    apply ENNReal.continuous_ofReal.comp
    have hf := f.property.continuous
    fun_prop
  · exact ⟨hpoint, lintegral_congr hpoint⟩
