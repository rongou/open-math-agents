import OMAStatements.S_mo_290664
import Mathlib

open MeasureTheory ProbabilityTheory Set

lemma OMA.S_mo_290664.measurable_offDiag {n : ℕ} (i j : Fin n) :
    Measurable (fun z : OMA.S_mo_290664.Edges n → ℝ => OMA.S_mo_290664.offDiag z i j) := by
  unfold OMA.S_mo_290664.offDiag
  by_cases h : i < j
  · simp only [h, dif_pos]
    exact measurable_pi_apply _
  · by_cases h2 : j < i
    · simp only [h, h2, dif_pos, dif_neg, not_false_eq_true]
      exact measurable_pi_apply _
    · simp only [h, h2, dif_neg, not_false_eq_true]
      exact measurable_const

theorem OMA.solution : type_of% @OMA.S_mo_290664.main := by
  intro Ω _ P _ n X hX hInd hUniform t C row
  have hC : C = Set.pi univ (fun _ : OMA.S_mo_290664.Edges n => Icc (0 : ℝ) 1) := by
    ext z
    exact ⟨fun h e _ => h e, fun h e => h e (mem_univ e)⟩
  have hmap : P.map (fun ω e => X e ω) =
      (volume : Measure (OMA.S_mo_290664.Edges n → ℝ)).restrict C := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun e => (hX e).aemeasurable)).1 hInd, hC, volume_pi,
      Measure.restrict_pi_pi]
    simp only [hUniform]
  have hrow : ∀ i, Measurable (fun z : OMA.S_mo_290664.Edges n → ℝ => row z i) := by
    intro i
    exact measurable_const.add
      (Finset.measurable_sum _ (fun j _ => OMA.S_mo_290664.measurable_offDiag i j))
  have hF : Measurable (fun ω e => X e ω) := measurable_pi_lambda _ hX
  have key : ∀ S : Set (OMA.S_mo_290664.Edges n → ℝ), MeasurableSet S →
      P ((fun ω e => X e ω) ⁻¹' S) = volume (S ∩ C) := by
    intro S hS
    rw [← Measure.map_apply hF hS, hmap, Measure.restrict_apply hS]
  constructor
  · refine key {z | ∀ i, row z i ≤ t} ?_
    have h1 : {z : OMA.S_mo_290664.Edges n → ℝ | ∀ i, row z i ≤ t} = ⋂ i, {z | row z i ≤ t} := by
      ext z
      simp
    rw [h1]
    exact MeasurableSet.iInter (fun i => measurableSet_le (hrow i) measurable_const)
  · refine key {z | ∀ i, t ≤ row z i} ?_
    have h1 : {z : OMA.S_mo_290664.Edges n → ℝ | ∀ i, t ≤ row z i} = ⋂ i, {z | t ≤ row z i} := by
      ext z
      simp
    rw [h1]
    exact MeasurableSet.iInter (fun i => measurableSet_le measurable_const (hrow i))
