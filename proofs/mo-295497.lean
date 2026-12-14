import OMAStatements.S_mo_295497
import Mathlib

open Filter Set Metric
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_295497.main := by
  intro X _ A hA f hf
  classical
  refine ⟨fun x => if hx : x ∈ A then f ⟨x,hx⟩ else (infDist x A)⁻¹, fun x r hr => ?_, fun a => by simp [a.2]⟩
  by_cases hx : x ∈ A
  · have hw := (eventually_nhds_subtype_iff A ⟨x,hx⟩ (fun y : X => ∀ hy : y ∈ A, r < f ⟨y,hy⟩)).mp
      ((hf ⟨x,hx⟩ r (hr.trans_eq (dif_pos hx))).mono fun y h _ => h)
    have hd : ∀ᶠ y in 𝓝 x, infDist y A < (max r 0 + 1)⁻¹ :=
      (continuous_infDist_pt A).continuousAt.eventually (eventually_lt_nhds
        (by rw [infDist_zero_of_mem hx]; positivity : infDist x A < (max r 0 + 1)⁻¹))
    filter_upwards [eventually_nhdsWithin_iff.mp hw, hd] with y hy hdy
    by_cases hyA : y ∈ A
    · simp only [hyA, ↓reduceDIte]; exact hy hyA hyA
    · have := (lt_inv_comm₀ ((hA.notMem_iff_infDist_pos ⟨x,hx⟩).mp hyA) (by positivity)).mp hdy
      simp only [hyA, ↓reduceDIte]
      linarith [le_max_left r 0]
  · filter_upwards [hA.isOpen_compl.mem_nhds hx, (continuousAt_inv_infDist_pt (by simpa [hA.closure_eq] using hx)).eventually
      (eventually_gt_nhds (hr.trans_eq (dif_neg hx)))] with y hy hi
    simp only [show y ∉ A from hy, ↓reduceDIte]; exact hi
