import OMAStatements.S_mo_500570
import Mathlib
open MeasureTheory OMA.S_mo_500570
theorem OMA.solution : type_of% @OMA.S_mo_500570.main := by
  intro Ω m P c W d
  let X : NNReal → Ω → ℝ := fun t _ => t
  have e (τ : Ω → NNReal) : Sol P X τ := Filter.Eventually.of_forall (fun _ _ => rfl)
  refine ⟨?_, X, e _, e _, ?_⟩
  · intro A B τ υ hA hB
    filter_upwards [hA, hB] with ω a b
    intro t
    let s := min t (min (τ ω) (υ ω))
    have p : s ≤ τ ω := le_trans (min_le_right ..) (min_le_left ..)
    have q : s ≤ υ ω := le_trans (min_le_right ..) (min_le_right ..)
    have x := a s
    have y := b s
    simp only [stopped, min_eq_left p] at x
    simp only [stopped, min_eq_left q] at y
    exact x.trans y.symm
  · let f (a : NNReal) : NNReal → ℝ := fun t => ((min t a : NNReal) : ℝ)
    change Measure.map (fun _ : Ω => f 1) P ≠ Measure.map (fun _ : Ω => f 2) P
    simp only [Measure.map_const, measure_univ, one_smul]
    intro h
    let S : Set (NNReal → ℝ) := {g | g 2 = 1}
    have r : Measurable (fun g : NNReal → ℝ => g 2) := measurable_pi_apply _
    have t : MeasurableSet S := r (measurableSet_singleton (1 : ℝ))
    have u := congrArg (fun μ : Measure (NNReal → ℝ) => μ S) h
    change Measure.dirac (f 1) S = Measure.dirac (f 2) S at u
    have v : f 1 ∈ S := by norm_num [S, f, min_def]
    have w : f 2 ∉ S := by norm_num [S, f, min_def]
    simp [Measure.dirac_apply' _ t, v, w] at u
