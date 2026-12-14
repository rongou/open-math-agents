import OMAStatements.S_mo_469834

namespace OMA.S_mo_469834_helper

def splitMap : OMA.S_mo_469834.H Unit →ₗ[ℤ] OMA.S_mo_469834.H (Unit × Bool) where
  toFun x p := if p.2 then 0 else x p.1
  map_add' _ _ := by funext p; cases h : p.2 <;> simp [h]
  map_smul' _ _ := by funext p; cases h : p.2 <;> simp [h]

end OMA.S_mo_469834_helper

theorem OMA.solution : type_of% @OMA.S_mo_469834.main := by
  refine ⟨Unit, Bool, inferInstance, inferInstance, false, OMA.S_mo_469834_helper.splitMap, ?_, ?_⟩
  · ext x u
    rfl
  · intro hbij
    obtain ⟨t, ht⟩ := hbij.surjective (fun _ => 1)
    have h0 : ∀ z : TensorProduct ℤ (OMA.S_mo_469834.H Unit) (OMA.S_mo_469834.H Bool),
        OMA.S_mo_469834.leray OMA.S_mo_469834_helper.splitMap z ((), true) = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        erw [TensorProduct.lift.tmul]
        simp [OMA.S_mo_469834_helper.splitMap]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    have h1 := h0 t
    rw [ht] at h1
    norm_num at h1
