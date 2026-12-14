-- Upstream: statements/mo-264486.lean (declaration OMA.S_mo_264486.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_264486
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_264486.main := by
  intro X _
  refine ⟨fun f _ hf => hf.is_zero_at_infty, ?_, ?_⟩
  · intro f hf ht
    have h1 : {x | ‖f x‖ < 1} ∈ cocompact X := by
      have := ht.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)
      filter_upwards [this] with x hx
      simpa using hx
    obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp h1
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max C 1, fun x => ?_⟩
    by_cases hx : x ∈ K
    · have := hC x hx
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · have := hKs hx
      have h2 : ‖f x‖ < 1 := this
      rw [Real.norm_eq_abs] at h2
      exact h2.le.trans (le_max_right _ _)
  · intro S
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact tendsto_const_nhds
    · intro f hf g hg
      have h := (hf : Tendsto f (cocompact X) (𝓝 0)).add (hg : Tendsto g (cocompact X) (𝓝 0))
      rw [add_zero] at h
      exact h
    · intro f hf g hg
      have h := (hf : Tendsto f (cocompact X) (𝓝 0)).mul (hg : Tendsto g (cocompact X) (𝓝 0))
      rw [mul_zero] at h
      exact h
    · intro c f hf
      have h := (hf : Tendsto f (cocompact X) (𝓝 0)).const_smul c
      rw [smul_zero] at h
      exact h
    · refine closure_subset_iff_isClosed.mp ?_
      intro f hf
      show Tendsto f (cocompact X) (𝓝 0)
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
      have hg' : Tendsto g (cocompact X) (𝓝 0) := hg
      have := (Metric.tendsto_nhds.mp hg') (ε / 2) (half_pos hε)
      filter_upwards [this] with x hx
      have h3 := BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) x
      have h6 : dist f g < ε / 2 := by linarith [dist_comm f g]
      rw [Real.dist_eq] at hx ⊢
      rw [Real.dist_eq] at h3
      rw [sub_zero] at hx ⊢
      have h4 : |f x| ≤ |f x - g x| + |g x| := by
        have := abs_sub_abs_le_abs_sub (f x) (g x)
        linarith [abs_nonneg (f x - g x), abs_sub_comm (f x) (g x), abs_add_le (f x - g x) (g x)]
      have h5 : |f x - g x| ≤ dist f g := h3
      linarith
