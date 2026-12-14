import OMAStatements.S_mo_363566

open OMA.S_mo_363566

namespace OMA.P_mo_363566

open scoped RealInnerProductSpace

lemma dual_closure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Set E) :
    (ProperCone.dual (innerₗ E).flip (closure s) : Set E) =
      (ProperCone.dual (innerₗ E).flip s : Set E) := by
  ext y
  simp only [SetLike.mem_coe, ProperCone.mem_dual]
  constructor
  · intro h x hx
    exact h (subset_closure hx)
  · intro h x hx
    have hc : IsClosed {x : E | 0 ≤ (innerₗ E).flip x y} := by
      simp only [LinearMap.flip_apply, innerₗ_apply_apply]
      exact isClosed_le continuous_const (by fun_prop)
    exact closure_minimal (fun z hz => h hz) hc hx

end OMA.P_mo_363566

open OMA.P_mo_363566 in
theorem OMA.solution : type_of% @OMA.S_mo_363566.main := by
  intro E _ _ _ A B
  rw [A.convex.convexHull_eq, B.convex.convexHull_eq]
  let Cb : ProperCone ℝ E := ⟨B.closure, isClosed_closure⟩
  have hCb : (Cb : Set E) = closure (B : Set E) := rfl
  have key : (ProperCone.dual (innerₗ E).flip (B : Set E) : Set E) =
      (ProperCone.dual (innerₗ E).flip (Cb : Set E) : Set E) := by
    rw [hCb, dual_closure]
  constructor
  · intro hA
    refine ⟨hA ▸ (ProperCone.dual (innerₗ E).flip (B : Set E)).isClosed, ?_⟩
    rw [hA, key, ← hCb]
    exact congrArg (fun C : ProperCone ℝ E => (C : Set E))
      (ProperCone.dual_dual_flip (innerₗ E) Cb) |>.symm
  · rintro ⟨hA, hB⟩
    let Ca : ProperCone ℝ E := ⟨A, hA⟩
    have hCa : (Ca : Set E) = (A : Set E) := rfl
    rw [key, hCb, hB, ← hCa]
    exact congrArg (fun C : ProperCone ℝ E => (C : Set E))
      (ProperCone.dual_flip_dual (innerₗ E) Ca) |>.symm
