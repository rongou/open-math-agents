import OMAStatements.S_mo_392986
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_392986.main := by
  refine ⟨⟨⟨isOpen_discrete _, continuous_of_discreteTopology⟩, fun h => ?_⟩, fun P hp => ?_, fun h => ?_⟩
  · obtain ⟨P, _, hP⟩ := h ⊥ Ideal.isPrime_bot
    have := Ideal.span_singleton_le_span_singleton.mp ((hP _ ⟨PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible, bot_le⟩).trans (hP _ ⟨PrincipalIdealRing.isMaximal_of_irreducible Int.prime_three.irreducible, bot_le⟩).symm).le
    norm_num at this
  · have hm : P.IsMaximal := Ideal.isMaximal_iff.2 ⟨(Ideal.ne_top_iff_one P).mp hp.ne_top, fun J x hPJ hxP hxJ => by
      simpa using J.add_mem (hPJ ((hp.mem_or_mem_of_mul_eq_zero (show x * (1 - x * x⁻¹) = 0 by ext i; by_cases hi : x i = 0 <;> simp [hi])).resolve_left hxP)) (J.mul_mem_right x⁻¹ hxJ)⟩
    exact ⟨P, ⟨hm, le_rfl⟩, fun M hM => (hm.eq_of_le hM.1.ne_top hM.2).symm⟩
  · have : Tendsto (fun n i : ℕ => if n = i then (0 : ℝ) else 1) atTop (𝓝 1) :=
      tendsto_pi_nhds.2 fun i => tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop i] with n h; simp [h.ne'])
    obtain ⟨n, hn⟩ := (this.eventually (h.1.mem_nhds isUnit_one)).exists
    simpa using hn.map (Pi.evalRingHom (fun _ : ℕ => ℝ) n)
