import OMAStatements.S_mo_265241

-- Problem: Isotropy symmetric holomorphic functions
-- Upstream: formal-conjectures statements/mo-265241.lean:0 (declaration OMA.S_mo_265241.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_265241.main := by
  intro n G z hG hconn hbdd hz hhom hrot f hf hinv
  have hbih : ∀ a : ℂ, ‖a‖ = 1 →
      OMA.S_mo_265241.IsBiholomorphism G (OMA.S_mo_265241.rotation z a) := by
    intro a ha
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    refine ⟨hrot a ha, ?_, OMA.S_mo_265241.rotation z a⁻¹,
      hrot a⁻¹ (by rw [norm_inv, ha, inv_one]), ?_, ?_, ?_⟩
    · show DifferentiableOn ℂ (fun x => z + a • (x - z)) G
      fun_prop
    · show DifferentiableOn ℂ (fun x => z + a⁻¹ • (x - z)) G
      fun_prop
    · intro x _
      simp [OMA.S_mo_265241.rotation, smul_smul, inv_mul_cancel₀ ha0]
    · intro x _
      simp [OMA.S_mo_265241.rotation, smul_smul, mul_inv_cancel₀ ha0]
  have hfix : ∀ a : ℂ, OMA.S_mo_265241.rotation z a z = z := by
    intro a
    simp [OMA.S_mo_265241.rotation]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG z hz
  have hloc : ∀ x ∈ ball z r, f x = f z := by
    intro x hx
    have hmem : ∀ t : ℂ, ‖t‖ ≤ 1 → z + t • (x - z) ∈ ball z r := by
      intro t ht
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      rw [mem_ball, dist_eq_norm] at hx
      calc ‖t‖ * ‖x - z‖ ≤ 1 * ‖x - z‖ := by gcongr
        _ < r := by rw [one_mul]; exact hx
    have hd : DiffContOnCl ℂ (fun t : ℂ => f (z + t • (x - z)) - f x) (ball (0:ℂ) 1) := by
      apply DifferentiableOn.diffContOnCl
      intro t ht
      rw [closure_ball (0:ℂ) one_ne_zero, mem_closedBall, dist_zero_right] at ht
      have h1 : DifferentiableAt ℂ f (z + t • (x - z)) :=
        (hf _ (hball (hmem t ht))).differentiableAt
      have h2 : DifferentiableAt ℂ (fun t : ℂ => z + t • (x - z)) t := by fun_prop
      exact ((h1.comp t h2).sub_const (f x)).differentiableWithinAt
    have hfr : ∀ t ∈ frontier (ball (0:ℂ) 1), ‖f (z + t • (x - z)) - f x‖ ≤ 0 := by
      intro t ht
      rw [frontier_ball (0:ℂ) one_ne_zero, mem_sphere, dist_zero_right] at ht
      have e := hinv _ (hbih t ht) (hfix t) x (hball hx)
      unfold OMA.S_mo_265241.rotation at e
      rw [e, sub_self, norm_zero]
    have key := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hfr
      (subset_closure (mem_ball_self one_pos))
    have e : f (z + (0:ℂ) • (x - z)) - f x = 0 := norm_le_zero_iff.mp key
    rw [zero_smul, add_zero] at e
    exact (sub_eq_zero.mp e).symm
  have heq : EqOn f (fun _ => f z) G :=
    hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconn hz
      (Filter.eventually_of_mem (ball_mem_nhds z hr) hloc)
  intro x hx
  exact heq hx
