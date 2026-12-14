import OMAStatements.S_mo_278429

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_278429.main := by
  refine ⟨?_, ?_⟩
  · intro M N L _ _ _
    let toF : ((M ⊗[ℕ] N) →+ L) → (M →+ (N →+ L)) := fun f =>
      { toFun := fun m =>
          { toFun := fun n => f (m ⊗ₜ[ℕ] n)
            map_zero' := by simp
            map_add' := fun n₁ n₂ => by rw [TensorProduct.tmul_add, map_add] }
        map_zero' := by ext n; simp
        map_add' := fun m₁ m₂ => by ext n; simp [TensorProduct.add_tmul, map_add] }
    let invF : (M →+ (N →+ L)) → ((M ⊗[ℕ] N) →+ L) := fun g =>
      (TensorProduct.lift
        { toFun := fun m => (g m).toNatLinearMap
          map_add' := fun m₁ m₂ => by ext n; simp
          map_smul' := fun k m => by ext n; simp }).toAddMonoidHom
    refine ⟨⟨toF, invF, ?_, ?_⟩, fun _ _ _ => rfl⟩
    · intro f
      ext t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul m n => rfl
      | add x y hx hy => simp [map_add, hx, hy]
    · intro g
      ext m n
      rfl
  · intro M N _ _
    let fwdBilin : M →ₗ[ℕ] N →ₗ[ℕ] (M ⊗[ℤ] N) :=
      { toFun := fun m =>
          { toFun := fun n => m ⊗ₜ[ℤ] n
            map_add' := fun n₁ n₂ => TensorProduct.tmul_add m n₁ n₂
            map_smul' := fun k n => by
              change m ⊗ₜ[ℤ] (k • n) = k • (m ⊗ₜ[ℤ] n)
              rw [← natCast_zsmul n k, TensorProduct.tmul_smul, natCast_zsmul] }
        map_add' := fun m₁ m₂ => by ext n; exact TensorProduct.add_tmul m₁ m₂ n
        map_smul' := fun k m => by
          ext n
          change (k • m) ⊗ₜ[ℤ] n = k • (m ⊗ₜ[ℤ] n)
          rw [← natCast_zsmul m k, TensorProduct.smul_tmul', natCast_zsmul] }
    let fwd : (M ⊗[ℕ] N) →+ (M ⊗[ℤ] N) :=
      (TensorProduct.lift fwdBilin).toAddMonoidHom
    let negBilin : M →ₗ[ℕ] N →ₗ[ℕ] (M ⊗[ℕ] N) :=
      { toFun := fun m =>
          { toFun := fun n => (-m) ⊗ₜ[ℕ] n
            map_add' := fun n₁ n₂ => TensorProduct.tmul_add (-m) n₁ n₂
            map_smul' := fun k n => TensorProduct.tmul_smul k (-m) n }
        map_add' := fun m₁ m₂ => by
          ext n; simp [TensorProduct.add_tmul, add_comm]
        map_smul' := fun k m => by
          ext n; simp [TensorProduct.smul_tmul'] }
    let negMap : (M ⊗[ℕ] N) →+ (M ⊗[ℕ] N) :=
      (TensorProduct.lift negBilin).toAddMonoidHom
    have hneg_add : ∀ t : M ⊗[ℕ] N, negMap t + t = 0 := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul m n =>
        change (-m) ⊗ₜ[ℕ] n + m ⊗ₜ[ℕ] n = 0
        rw [← TensorProduct.add_tmul, neg_add_cancel, TensorProduct.zero_tmul]
      | add x y hx hy =>
        rw [map_add]
        calc negMap x + negMap y + (x + y)
            = (negMap x + x) + (negMap y + y) := add_add_add_comm _ _ _ _
          _ = 0 := by rw [hx, hy, add_zero]
    let instGrp : AddCommGroup (M ⊗[ℕ] N) :=
      { (inferInstance : AddCommMonoid (M ⊗[ℕ] N)) with
        neg := negMap
        sub := fun a b => a + negMap b
        sub_eq_add_neg := fun _ _ => rfl
        zsmul := fun k a => Int.rec (fun n => n • a) (fun n => negMap ((n + 1) • a)) k
        zsmul_zero' := fun a => zero_nsmul a
        zsmul_succ' := fun n a => by
          change (n + 1) • a = n • a + a
          rw [add_nsmul, one_nsmul]
        zsmul_neg' := fun _ _ => rfl
        neg_add_cancel := hneg_add }
    let bwdBilin : M →ₗ[ℤ] N →ₗ[ℤ] (M ⊗[ℕ] N) :=
      { toFun := fun m =>
          ({ toFun := fun n => m ⊗ₜ[ℕ] n
             map_zero' := TensorProduct.tmul_zero N m
             map_add' := fun n₁ n₂ => TensorProduct.tmul_add m n₁ n₂ } : N →+ (M ⊗[ℕ] N)).toIntLinearMap
        map_add' := fun m₁ m₂ => by ext n; exact TensorProduct.add_tmul m₁ m₂ n
        map_smul' := fun k m => by
          ext n
          change (k • m) ⊗ₜ[ℕ] n = k • (m ⊗ₜ[ℕ] n)
          let h : M →+ (M ⊗[ℕ] N) :=
            { toFun := fun x => x ⊗ₜ[ℕ] n
              map_zero' := TensorProduct.zero_tmul M n
              map_add' := fun x₁ x₂ => TensorProduct.add_tmul x₁ x₂ n }
          exact map_zsmul h k m }
    let bwd : (M ⊗[ℤ] N) →+ (M ⊗[ℕ] N) :=
      (TensorProduct.lift bwdBilin).toAddMonoidHom
    refine ⟨AddEquiv.mk' (Equiv.mk fwd bwd ?_ ?_) fwd.map_add, fun _ _ => rfl⟩
    · intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul m n => rfl
      | add x y hx hy => simp [map_add, hx, hy]
    · intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul m n => rfl
      | add x y hx hy => simp [map_add, hx, hy]
