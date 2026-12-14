-- Upstream: statements/mo-415175.lean (declaration OMA.S_mo_415175.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_415175
import Mathlib

open scoped NNReal

open OMA.S_mo_415175 in
theorem OMA.solution : type_of% @OMA.S_mo_415175.main := by
  rintro ⟨θ, hθc, hθ0, hθ⟩
  have hd : Continuous density := by unfold density; fun_prop
  have hpos : ∀ u, 0 < density u := by
    intro u; unfold density; positivity
  have hmono : StrictMono Φ := by
    intro a b hab
    unfold Φ
    have := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (f := density) (a := (0:ℝ)) (b := a) (c := b)
      (hd.intervalIntegrable _ _) (hd.intervalIntegrable _ _)
    have hposi : 0 < ∫ u in a..b, density u :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hd.intervalIntegrable _ _) (fun u _ => hpos u) hab
    linarith
  have hgap : 0 < Φ 2 - Φ 1 := sub_pos.mpr (hmono (by norm_num))
  set δ := Φ 2 - Φ 1 with hδ
  have hlim : Filter.Tendsto (fun s : ℝ≥0 => (θ s : ℝ)) (nhds 0) (nhds 0) := by
    have : Filter.Tendsto θ (nhds 0) (nhds (θ 0)) := hθc.tendsto 0
    rw [hθ0] at this
    exact (NNReal.tendsto_coe.mpr this)
  have hev : ∀ᶠ s : ℝ≥0 in nhds 0, (θ s : ℝ) < δ := hlim.eventually (gt_mem_nhds hgap)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set s : ℝ≥0 := ⟨ε / 2, by positivity⟩ with hs
  have hspos : 0 < s := by
    show (0:ℝ) < ε / 2
    positivity
  have hθs : (θ s : ℝ) < δ := by
    apply hball
    simp only [NNReal.dist_eq, NNReal.coe_zero, sub_zero]
    have : (s : ℝ) = ε / 2 := rfl
    rw [this, abs_of_pos (by positivity)]
    linarith
  have hsq : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hspos)
  set x : ℝ := Real.sqrt (s : ℝ) - s with hx
  have hz : (x + s) / Real.sqrt s = 1 := by rw [hx]; field_simp; ring
  have hz2 : 2 * (x + s) / Real.sqrt s = 2 := by rw [hx]; field_simp; ring
  have h := hθ s hspos x
  rw [hz, hz2] at h
  have habs : |Φ 1 - Φ 2| = δ := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hmono (by norm_num)))]
  rw [habs] at h
  linarith
