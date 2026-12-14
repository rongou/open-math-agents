import OMAStatements.S_mo_494953
import Mathlib
open OMA.S_mo_494953 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_494953.main := by
  intro k q _ _ F i c u v
  dsimp only
  let B : Vec k q →ₗ[ℝ] Vec k q := (F 1).comp (LinearMap.inr ℝ _ _)
  let M := LinearMap.toMatrix' B
  let w := M.det⁻¹ • M.adjugate.mulVec (v - F 1 (u,0))
  change M.det ≠ 0 ∧ F 0 (u,w) = u ∧ F 1 (u,w) = v ∧ _
  have j : Function.Injective B := by
    apply (LinearMap.ker_eq_bot.mp _)
    exact LinearMap.ker_eq_bot'.mpr c
  have s := (LinearMap.injective_iff_surjective).mp j
  let e := LinearEquiv.ofBijective B ⟨j,s⟩
  have d : M.det ≠ 0 := by
    rw [LinearMap.det_toMatrix' B]
    have x := (LinearEquiv.isUnit_det e (Module.Basis.ofVectorSpace ℝ _) (Module.Basis.ofVectorSpace ℝ _)).ne_zero
    rw [LinearMap.det_toMatrix] at x
    exact x
  have p (a b : Vec k q) : F 1 (a,b) = F 1 (a,0) + B b := by
    change F 1 (a,b) = F 1 (a,0) + F 1 (0,b)
    rw [← map_add]
    simp
  have t : B w = v - F 1 (u,0) := by
    rw [← LinearMap.toMatrix'_mulVec]
    change M.mulVec (M.det⁻¹ • M.adjugate.mulVec _) = _
    rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, inv_mul_cancel₀ d,
      one_smul]
  refine ⟨d, i _ _, by rw [p,t]; abel, ?_⟩
  intro a b ha hb
  rw [i] at ha
  subst a
  refine ⟨rfl, j ?_⟩
  rw [p] at hb
  rw [t, ← hb]
  abel
