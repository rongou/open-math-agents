import OMAStatements.S_mo_439077
import Mathlib

open OMA.S_mo_439077

-- A nonzero v would make a ↦ a • v an injective ℂ-linear map from RatFunc ℂ into a
-- finite-dimensional space, so X would be algebraic over ℂ.
private theorem sub (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Module (RatFunc ℂ) V] [IsScalarTower ℂ (RatFunc ℂ) V] : Subsingleton V := by
  have hz (v : V) : v = 0 := by
    by_contra hv
    have := FiniteDimensional.of_injective ((LinearMap.id : RatFunc ℂ →ₗ[ℂ] _).smulRight v)
      (smul_left_injective _ hv)
    exact RatFunc.transcendental_X (IsIntegral.of_finite ℂ RatFunc.X).isAlgebraic
  exact subsingleton_of_forall_eq 0 hz

theorem OMA.solution : type_of% @OMA.S_mo_439077.main := by
  refine ⟨fun R S _ _ _ _ _ f h s => ?_, fun h => ?_, sub, fun V _ _ _ _ _ => ?_⟩
  · simpa using h (f.toLinearMap.range) (fun r _ ⟨t, e⟩ => e ▸ ⟨r * t, f.map_mul r t⟩) s 1
      ⟨1, f.map_one⟩
  · obtain ⟨a, ha⟩ := h (0, 1)
    simp [diagonal] at ha
    have h1 := ha.1
    subst h1
    simp at ha
  · let : Module (RatFunc ℂ) V := .compHom V diagonal.toRingHom
    exact @sub V _ _ _ _ (.of_algebraMap_smul fun c v =>
      show diagonal _ • v = c • v by rw [AlgHom.commutes, algebraMap_smul])
