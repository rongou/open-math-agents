import OMAStatements.S_mo_368060
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_368060.main := by
  intro m c α ha hn ⟨i, hi⟩ h
  suffices ∀ (s : Finset (Fin m)) (c : Fin m → ℂ), Tendsto (fun n : ℕ => ∑ j ∈ s, c j * α j ^ n) atTop (𝓝 0) → ∀ i ∈ s, c i = 0 from hi (this _ c h i (Finset.mem_univ i))
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    intro c h
    have hc : ∀ j ∈ s, c j = 0 := fun j hj => (mul_eq_zero.1 (ih (fun j => c j * (α j - α a)) (by
      convert (h.comp (tendsto_add_atTop_nat 1)).sub (tendsto_const_nhds (x := α a) |>.mul h) using 1
      · ext n
        simp only [Function.comp, Pi.sub_apply]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert has]
        ring_nf
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp) j hj)).resolve_right (sub_ne_zero.2 (ha.ne (by rintro rfl; exact has hj)))
    have : Tendsto (fun _ : ℕ => ‖c a‖) atTop (𝓝 0) := by
      convert h.norm using 1
      · ext
        rw [Finset.sum_insert has, Finset.sum_eq_zero fun j hj => by rw [hc j hj, zero_mul]]
        simp [hn]
      simp
    exact fun i hi => (Finset.mem_insert.1 hi).elim (· ▸ norm_eq_zero.1 (tendsto_const_nhds_iff.1 this)) (hc i)
