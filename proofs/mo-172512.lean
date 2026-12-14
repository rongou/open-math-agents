import OMAStatements.S_mo_172512

open OMA.S_mo_172512
open LinearMap
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_172512.main := by
  classical
  intro R _ _ m n hmn A U V f g B M N Q
  have hB : range B =
      range (TensorProduct.map (range f).subtype (LinearMap.id : V →ₗ[R] V)) ⊔
      range (TensorProduct.map (LinearMap.id : U →ₗ[R] U) (range g).subtype) := by
    change range ((f.rTensor V).coprod (g.lTensor U)) =
      range ((range f).subtype.rTensor V) ⊔ range ((range g).subtype.lTensor U)
    rw [range_coprod, LinearMap.rTensor_range V, LinearMap.lTensor_range U]
  let e : Q ≃ₗ[R] M ⊗[R] N :=
    (Submodule.quotEquivOfEq _ _ hB).trans
      (TensorProduct.quotientTensorQuotientEquiv (range f) (range g)).symm
  have hE : Module.annihilator R Q = Module.annihilator R (M ⊗[R] N) :=
    e.annihilator_eq
  have hM : Module.annihilator R M ≤ Module.annihilator R (M ⊗[R] N) := by
    intro r hr
    rw [Module.mem_annihilator] at hr ⊢
    intro z
    induction z with
    | zero => simp
    | tmul x y => rw [TensorProduct.smul_tmul', hr x, TensorProduct.zero_tmul]
    | add x y hx hy => simp [smul_add, hx, hy]
  have hN : Module.annihilator R N ≤ Module.annihilator R (M ⊗[R] N) := by
    intro r hr
    rw [Module.mem_annihilator] at hr ⊢
    intro z
    induction z with
    | zero => simp
    | tmul x y => rw [← TensorProduct.tmul_smul, hr y, TensorProduct.tmul_zero]
    | add x y hx hy => simp [smul_add, hx, hy]
  refine ⟨hE, hE.symm ▸ sup_le hM hN, ?_⟩
  rintro ⟨q, hq⟩
  rw [hE]
  apply le_antisymm _ hM
  exact (q.lTensor M).annihilator_le_of_surjective (LinearMap.lTensor_surjective M hq)
    |>.trans (TensorProduct.rid R M).annihilator_eq.le
