import OMAStatements.S_mo_438954
import Mathlib
open MeasureTheory
open scoped ENNReal
open OMA.S_mo_438954
private lemma halfsum (t : ℝ≥0∞) : (2:ℝ≥0∞)⁻¹ * t + (2:ℝ≥0∞)⁻¹ * t = t := by
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
private lemma prob (r : ℝ) : IsProbabilityMeasure (law r) := ⟨by
  simp [law, pairLaw, Measure.add_apply, ENNReal.inv_two_add_inv_two]⟩
private lemma supported (r : ℝ) (hr : 0 < r) : ∀ᵐ x ∂law r, |x| = r := by
  rw [ae_iff]
  have hm : MeasurableSet {x : ℝ | ¬ |x| = r} := (isClosed_eq continuous_abs continuous_const).measurableSet.compl
  simp [law, pairLaw, Measure.add_apply, Measure.dirac_apply' _ hm, abs_of_pos hr]

theorem OMA.solution : type_of% @OMA.S_mo_438954.main := by
  constructor
  · refine fun r _ => ⟨prob r, ?_⟩
    simp [law, pairLaw, halfsum]
  intro a b ha hb
  apply le_antisymm
  · let γ := pairLaw (a,b) (-a,-b)
    have hm : γ.map Prod.fst = law a ∧ γ.map Prod.snd = law b := by
      constructor <;> simp [γ, law, pairLaw, measurable_fst, measurable_snd]
    refine iInf_le_of_le ⟨γ,hm⟩ ?_
    have he : (-a + b)^2 = (a-b)^2 := by ring
    simp [γ, pairLaw, he, halfsum]
  · refine le_iInf fun γ => ?_
    have h₁ : ∀ᵐ p ∂γ.val, |p.1| = a :=
      ae_of_ae_map (p := (|·| = a)) measurable_fst.aemeasurable (by rw [γ.2.1]; exact supported a ha)
    have h₂ : ∀ᵐ p ∂γ.val, |p.2| = b :=
      ae_of_ae_map (p := (|·| = b)) measurable_snd.aemeasurable (by rw [γ.2.2]; exact supported b hb)
    have := prob a
    have hm : γ.val Set.univ = 1 := by
      simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using congrArg (· Set.univ) γ.2.1
    calc
      _ = ∫⁻ _p : ℝ × ℝ, ENNReal.ofReal ((a-b)^2) ∂γ.val := by simp [hm]
      _ ≤ _ := lintegral_mono_ae (by
        filter_upwards [h₁,h₂] with p hp hq
        rw [← hp, ← hq]
        exact ENNReal.ofReal_le_ofReal (sq_le_sq.2 (abs_abs_sub_abs_le _ _)))

