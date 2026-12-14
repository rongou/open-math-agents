import OMAStatements.S_mo_211449
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_211449.main := by
  intro F _ n C K _ _ _ _ _ _ dC dK _ _ D
  refine ⟨fun f => ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    constructor
    · intro h i
      have := congrFun h i
      exact sub_eq_zero.mp this
    · intro h
      funext i
      exact sub_eq_zero.mpr (h i)
  · have h := LinearMap.finrank_range_add_finrank_ker D
    have hdom : Module.finrank F (∀ i, C i →ₗ[F] K i) =
        ∑ i, Module.finrank F (C i) * Module.finrank F (K i) := by
      rw [Module.finrank_pi_fintype]
      simp [Module.finrank_linearMap]
    omega
