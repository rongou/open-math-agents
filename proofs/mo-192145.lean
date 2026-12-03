import OMAStatements.S_mo_192145
import Mathlib
open OMA.S_mo_192145

theorem OMA.solution : type_of% @OMA.S_mo_192145.main := by
  intro k hk X hsa hnc hu
  have hn (x : E k) (hx : x ≠ 0) : ‖(‖x‖ ^ 2)⁻¹ • x‖ = ‖x‖⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp [norm_ne_zero_iff.mpr hx]
  constructor
  · rintro ⟨x, ⟨_, hx⟩, he⟩
    have hx' : x ≠ 0 := hx
    have hh := hn x hx'
    change (‖x‖ ^ 2)⁻¹ • x = 0 at he
    rw [he, norm_zero] at hh
    exact (inv_ne_zero (norm_ne_zero_iff.mpr hx')) hh.symm
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x, hx, hlarge⟩ := hu ε⁻¹
    have hp : 0 < ‖x‖ := lt_trans (inv_pos.mpr hε) hlarge
    have hx' := norm_pos_iff.mp hp
    refine ⟨_, ⟨x, ⟨hx, hx'⟩, rfl⟩, ?_⟩
    rw [dist_comm, dist_zero_right, hn x hx']
    simpa using (inv_lt_inv₀ hp (inv_pos.mpr hε)).2 hlarge
