import OMAStatements.S_mo_306382
import Mathlib

/-!
Part 1: by Cayley-Hamilton the Jacobian `T` satisfies `T ^ 2 = 0`, so the generalized eigenspace
of order 2 for the eigenvalue 0 is the kernel of the zero map, the whole plane.
Part 2: take `W = U`. Since `v` is `C^1`, Picard-Lindelof gives a local solution through any
point `x` of `U`; it is continuous at time 0, so it stays in `U` for small times.
-/

theorem OMA.solution : type_of% @OMA.S_mo_306382.main := by
  intro v hv _ U hU h0U hchar _
  refine ⟨?_, U, hU, h0U, subset_rfl, ?_⟩
  · have hT : (fderiv ℝ v 0).toLinearMap ^ 2 = 0 := by
      have h := LinearMap.aeval_self_charpoly (fderiv ℝ v 0).toLinearMap
      rw [hchar, map_pow, Polynomial.aeval_X] at h
      exact h
    have h2 : (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) := by norm_num
    rw [h2, Module.End.genEigenspace_nat, zero_smul, sub_zero, hT, LinearMap.ker_zero]
  · intro x hx
    obtain ⟨α, hα0, ε, hε, hα⟩ :=
      (hv.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
    refine ⟨α, hα0, ?_⟩
    have hmem : (0 : ℝ) ∈ Set.Ioo (0 - ε) (0 + ε) := by
      constructor <;> linarith
    have hc : ContinuousAt α 0 := (hα 0 hmem).continuousAt
    have hU' : U ∈ nhds (α 0) := by
      rw [hα0]
      exact hU.mem_nhds hx
    have e1 : ∀ᶠ t in nhds (0 : ℝ), α t ∈ U := hc.preimage_mem_nhds hU'
    have e2 : ∀ᶠ t in nhds (0 : ℝ), t ∈ Set.Ioo (0 - ε) (0 + ε) := Ioo_mem_nhds hmem.1 hmem.2
    filter_upwards [e1, e2] with t ht1 ht2
    exact ⟨ht1, hα t ht2⟩
