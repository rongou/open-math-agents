import OMAStatements.S_mo_264972
import Mathlib

/-!
Add the indicator of the event T = t: X t w = Y t w + (if T w = t then 1 else 0). Since T avoids
each fixed t almost surely, X t = Y t a.e., so the finite-dimensional laws agree. But along every
path, X - Y is the indicator of the point T w, which is not continuous.
-/

theorem OMA.solution : type_of% @OMA.S_mo_264972.main := by
  intro Ω _ μ _ T hT hd Y hm hc
  refine ⟨fun t w => Y t w + if T w = t then 1 else 0,
    fun t => (hm t).add (Measurable.ite (hT (measurableSet_singleton t)) measurable_const
      measurable_const), fun t => ?_, fun n s => ?_, ?_⟩
  · filter_upwards [hd t] with w hw
    simp [hw]
  · apply MeasureTheory.Measure.map_congr
    filter_upwards [MeasureTheory.ae_all_iff.2 fun i => hd (s i)] with w hw
    funext i
    simp [hw i]
  · filter_upwards [hc] with w hw hX
    have hg : Continuous (fun t => if T w = t then (1 : ℝ) else 0) := by
      convert hX.sub hw using 1
      funext t
      simp
    have ho : IsOpen ((fun t => if T w = t then (1 : ℝ) else 0) ⁻¹' Set.Ioi (1 / 2)) :=
      isOpen_Ioi.preimage hg
    have he : ((fun t => if T w = t then (1 : ℝ) else 0) ⁻¹' Set.Ioi (1 / 2)) = {T w} := by
      ext t
      by_cases h : T w = t
      · subst h
        exact iff_of_true (by norm_num) rfl
      · exact iff_of_false (by norm_num [h]) (fun h' => h h'.symm)
    exact not_isOpen_singleton (T w) (he ▸ ho)
