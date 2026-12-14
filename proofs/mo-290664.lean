import OMAStatements.S_mo_290664
import Mathlib

open MeasureTheory ProbabilityTheory Set

private lemma offMeas {n : ℕ} (i j : Fin n) :
    Measurable (fun z : OMA.S_mo_290664.Edges n → ℝ =>
      OMA.S_mo_290664.offDiag z i j) := by
  by_cases hij : i < j
  · simpa [OMA.S_mo_290664.offDiag, hij] using
      (measurable_pi_apply (⟨(i,j), hij⟩ : OMA.S_mo_290664.Edges n))
  · by_cases hji : j < i
    · simpa [OMA.S_mo_290664.offDiag, hij, hji] using
        (measurable_pi_apply (⟨(j,i), hji⟩ : OMA.S_mo_290664.Edges n))
    · simpa [OMA.S_mo_290664.offDiag, hij, hji] using
        (measurable_const : Measurable (fun _ : OMA.S_mo_290664.Edges n → ℝ => (0 : ℝ)))

theorem OMA.solution : type_of% @OMA.S_mo_290664.main := by
  intro Ω m P hp n X hX hInd hUniform t C row
  have hc : C = univ.pi (fun _ : OMA.S_mo_290664.Edges n => Icc (0 : ℝ) 1) := by
    ext z
    simp [C, Set.pi]
  have hd : P.map (fun ω e => X e ω) = volume.restrict C := by
    rw [hInd.map_fun_eq_pi_map (fun e => (hX e).aemeasurable), hc,
      volume_pi, Measure.restrict_pi_pi]
    simp only [hUniform]
  have hset (s : Set (OMA.S_mo_290664.Edges n → ℝ)) (hs : MeasurableSet s) :
      P ((fun ω e => X e ω) ⁻¹' s) = volume (s ∩ C) := by
    rw [← Measure.map_apply (measurable_pi_lambda _ hX) hs, hd,
      Measure.restrict_apply hs]
  have hr (i : Fin n) :
      Measurable (fun z => row z i) := by
    dsimp only [row]
    exact measurable_const.add
      (Finset.measurable_sum _ (fun j _ => offMeas i j))
  constructor
  · refine hset {z | ∀ i, row z i ≤ t} ?_
    simp only [setOf_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_le (hr i) measurable_const)
  · refine hset {z | ∀ i, t ≤ row z i} ?_
    simp only [setOf_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_le measurable_const (hr i))
