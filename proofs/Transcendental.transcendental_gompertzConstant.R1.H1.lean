-- Credit: @longvvy
import OMAReductions.R_Transcendental_transcendental_gompertzConstant_R1

/-! Translation of the Gompertz integral to the positive half-line. -/

open MeasureTheory

theorem OMA.solution : OMA.R_Transcendental_transcendental_gompertzConstant_R1.H1 := by
  change gompertzConstant = - ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) / (u + 1)
  let f : ℝ → ℝ := fun t => Real.exp (-t) / t
  have hpre : (fun u : ℝ => u + 1) ⁻¹' Set.Ioi (1 : ℝ) = Set.Ioi 0 := by
    ext u
    change (1 : ℝ) < u + 1 ↔ 0 < u
    constructor <;> intro h <;> linarith only [h]
  have hshift := (measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding f (Set.Ioi 1)
  rw [hpre] at hshift
  unfold gompertzConstant
  change -Real.exp 1 * (∫ t in Set.Ioi (1 : ℝ), f t) = _
  rw [← hshift, neg_mul, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  dsimp [f]
  rw [← mul_div_assoc, ← Real.exp_add]
  rw [show 1 + -(u + 1) = -u by ring]
