import OMAStatements.S_mo_212159
import Mathlib

open MeasureTheory Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212159.main) := by
  intro h
  have H := h Bool (PMF.uniformOfFintype Bool).toMeasure (fun _ ω => if ω then 1 else 0)
    (fun _ => measurable_of_finite _) (fun _ => rfl) 0 (fun v => |v 0|) id
    (fun _ => abs_nonneg _) contDiff_id
  rw [Filter.Eventually, ae_eq_top.2 fun a => by simp] at H
  have h1 := tendsto_nhds_unique tendsto_const_nhds ((H true).congr' (f₂ := 1) (by
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [hn]))
  have h0 := H false
  simp at h0
  exact one_ne_zero (h1.trans h0.symm)
