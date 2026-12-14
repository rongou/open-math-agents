import OMAStatements.S_mo_455279
import Mathlib

/-!
J is bounded (norm of J x at most the norm of x over the square root of E), hence continuous, so
the Rayleigh ratio is continuous at u, where it equals E. Every ratio is at least E. By density,
some x in a trial space has ratio below E + ε; trial spaces increase, so from then on the
infimum lies in [E, E + ε).
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_455279.main := by
  intro K V H _ _ _ _ _ J φ E u hE hJ hJu hu hD
  have hs : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  have hJb : ∀ x, ‖J x‖ ≤ (Real.sqrt E)⁻¹ * ‖x‖ := by
    intro x
    rw [inv_mul_eq_div, le_div_iff₀ hs]
    have h1 : (‖J x‖ * Real.sqrt E) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hE.le, mul_comm]
      exact hJ x
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg x) two_ne_zero).mp h1
  have hJc : Continuous J := AddMonoidHomClass.continuous_of_bound J _ hJb
  have hJu2 : ‖J u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hJu)
  have hr : ContinuousAt (fun x => ‖x‖ ^ 2 / ‖J x‖ ^ 2) u :=
    ((continuous_norm.pow 2).continuousAt).div ((continuous_norm.comp hJc).pow 2).continuousAt hJu2
  have hru : ‖u‖ ^ 2 / ‖J u‖ ^ 2 = E := by
    rw [hu, mul_div_assoc, div_self hJu2, mul_one]
  have hmono : ∀ {N n : ℕ}, N ≤ n →
      OMA.S_mo_455279.trial (K := K) φ N ≤ OMA.S_mo_455279.trial (K := K) φ n := by
    intro N n h
    exact Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h))
  have hlow : ∀ n, ∀ r ∈ {r : ℝ | ∃ x ∈ OMA.S_mo_455279.trial (K := K) φ n, J x ≠ 0 ∧
      r = ‖x‖ ^ 2 / ‖J x‖ ^ 2}, E ≤ r := by
    rintro n r ⟨x, -, hx, rfl⟩
    rw [le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)]
    exact hJ x
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ x in 𝓝 u, J x ≠ 0 ∧ ‖x‖ ^ 2 / ‖J x‖ ^ 2 < E + ε := by
    refine (hJc.continuousAt.eventually_ne hJu).and ?_
    exact hr.eventually (gt_mem_nhds (by show ‖u‖ ^ 2 / ‖J u‖ ^ 2 < E + ε; rw [hru]; linarith))
  obtain ⟨x, hxD, hxJ, hxr⟩ := hD.inter_nhds_nonempty hev
  obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hxD
  refine ⟨N, fun n hn => ?_⟩
  have hmem : ‖x‖ ^ 2 / ‖J x‖ ^ 2 ∈ {r : ℝ | ∃ x ∈ OMA.S_mo_455279.trial (K := K) φ n,
      J x ≠ 0 ∧ r = ‖x‖ ^ 2 / ‖J x‖ ^ 2} := ⟨x, hmono hn hN, hxJ, rfl⟩
  have h1 := csInf_le ⟨E, hlow n⟩ hmem
  have h2 := le_csInf ⟨_, hmem⟩ (hlow n)
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith
