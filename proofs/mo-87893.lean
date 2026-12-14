import OMAStatements.S_mo_87893

open OMA.S_mo_87893
open scoped TensorProduct

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_87893.main := by
  intro k H _ _ _ B X Y _ _ _ _ _ _ _ _
  have act_one : ∀ u : X ⊗[k] Y, actTensor (1 : H ⊗[k] H) u = u := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [Algebra.TensorProduct.one_def]
      simp only [actTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.map_tmul, one_smul]
    | add u v hu hv => simp only [map_add, hu, hv]
  have scalar_act (r : k) (u : X ⊗[k] Y) :
      actTensor (B.Δ (algebraMap k H r)) u = r • u := by
    rw [B.Δ.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      LinearMap.smul_apply, act_one]
  have pi_one : B.π 1 = 0 := by
    have h := B.leibniz 1 1
    have hΔ1 : B.Δ 1 = 1 := map_one B.Δ
    rw [mul_one, hΔ1, one_mul, mul_one] at h
    exact add_right_cancel (show B.π 1 + B.π 1 = 0 + B.π 1 by rw [zero_add]; exact h.symm)
  have pi_scalar (r : k) : B.π (algebraMap k H r) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, pi_one, smul_zero]
  have comm_act (p : H ⊗[k] H) (u : X ⊗[k] Y) :
      TensorProduct.comm k X Y (actTensor p u) =
        actTensor (TensorProduct.comm k H H p) (TensorProduct.comm k X Y u) := by
    induction p using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        simp only [actTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          TensorProduct.map_tmul, TensorProduct.comm_tmul]
      | add u v hu hv => simp only [map_add, hu, hv]
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · apply LinearMap.ext
    intro u
    change (⟨0, 0⟩ : DeformedTensor B X Y) = 0
    rfl
  · intro u v h
    have hh := congrArg DeformedTensor.snd h
    cases u; cases v
    exact congrArg UndefTensor.mk hh
  · intro u
    exact ⟨⟨u.val, 0⟩, rfl⟩
  · ext u
    change (∃ v : UndefTensor B X Y, deformedIncl B X Y v = u) ↔
      deformedProj B X Y u = 0
    constructor
    · rintro ⟨v, rfl⟩
      rfl
    · intro h
      have hh : u.fst = 0 := congrArg UndefTensor.val h
      exact ⟨⟨u.snd⟩, by cases u; simp_all [deformedIncl]⟩
  · refine ⟨{ toFun := fun u => ⟨u.val, 0⟩
              map_add' := ?_, map_smul' := ?_ }, fun u => rfl⟩
    · intro a b
      change (⟨a.val + b.val, 0⟩ : DeformedTensor B X Y) = ⟨a.val + b.val, 0 + 0⟩
      simp
    · intro r a
      change (⟨r • a.val, 0⟩ : DeformedTensor B X Y) = ⟨r • a.val, r • (0 : X ⊗[k] Y)⟩
      simp
  · constructor
    · rintro ⟨s, hs⟩
      have hf (u : X ⊗[k] Y) : (s ⟨u⟩).fst = u := congrArg UndefTensor.val (hs ⟨u⟩)
      refine ⟨{ toFun := fun u => -(s ⟨u⟩).snd, map_add' := ?_, map_smul' := ?_ }, ?_⟩
      · intro u v
        have h := congrArg DeformedTensor.snd (s.map_add ⟨u⟩ ⟨v⟩)
        change (s ⟨u+v⟩).snd = (s ⟨u⟩).snd + (s ⟨v⟩).snd at h
        rw [h, neg_add]
      · intro r u
        have h := congrArg DeformedTensor.snd (s.map_smul (algebraMap k H r) ⟨u⟩)
        change (s ⟨actTensor (B.Δ (algebraMap k H r)) u⟩).snd =
          actTensor (B.Δ (algebraMap k H r)) (s ⟨u⟩).snd +
          actTensor (B.π (algebraMap k H r)) (s ⟨u⟩).fst at h
        rw [scalar_act, scalar_act, pi_scalar, map_zero, LinearMap.zero_apply, add_zero] at h
        change -(s ⟨r • u⟩).snd = r • -(s ⟨u⟩).snd
        rw [h, smul_neg]
      · intro a u
        have h := congrArg DeformedTensor.snd (s.map_smul a ⟨u⟩)
        change (s ⟨actTensor (B.Δ a) u⟩).snd =
          actTensor (B.Δ a) (s ⟨u⟩).snd + actTensor (B.π a) (s ⟨u⟩).fst at h
        rw [hf] at h
        change actTensor (B.π a) u = actTensor (B.Δ a) (-(s ⟨u⟩).snd) - -(s ⟨actTensor (B.Δ a) u⟩).snd
        rw [map_neg, h]
        abel
    · rintro ⟨σ, hσ⟩
      refine ⟨{ toFun := fun u => ⟨u.val, -σ u.val⟩, map_add' := ?_, map_smul' := ?_ }, ?_⟩
      · intro u v
        change (⟨u.val + v.val, -σ (u.val + v.val)⟩ : DeformedTensor B X Y) =
          ⟨u.val + v.val, -σ u.val + -σ v.val⟩
        rw [map_add, neg_add]
      · intro a u
        change (⟨actTensor (B.Δ a) u.val, -σ (actTensor (B.Δ a) u.val)⟩ : DeformedTensor B X Y) =
          ⟨actTensor (B.Δ a) u.val, actTensor (B.Δ a) (-σ u.val) + actTensor (B.π a) u.val⟩
        rw [map_neg, hσ]
        congr 1
        abel
      · intro u
        rfl
  · let f : baerPullback B X Y →ₗ[H] UndefTensor B X Y :=
      (deformedProj B X Y).comp ((LinearMap.fst H (DeformedTensor B X Y) (DeformedTensor B Y X)).comp (baerPullback B X Y).subtype)
    have hf : baerAntiDiag B X Y ≤ LinearMap.ker f := by
      intro e he
      obtain ⟨w, hw⟩ := he
      change deformedProj B X Y e.1.1 = 0
      rw [congrArg Prod.fst hw]
      rfl
    let p := (baerAntiDiag B X Y).liftQ f hf
    let j (u : UndefTensor B X Y) : baerPullback B X Y :=
      ⟨(⟨u.val, 0⟩, ⟨TensorProduct.comm k X Y u.val, 0⟩), rfl⟩
    let s : UndefTensor B X Y →ₗ[H] BaerSum B X Y :=
      { toFun := fun u => Submodule.Quotient.mk (j u)
        map_add' := by
          intro u v
          change Submodule.Quotient.mk (j (u + v)) = Submodule.Quotient.mk (j u + j v)
          congr 1
          apply Subtype.ext
          change ((⟨u.val + v.val, 0⟩ : DeformedTensor B X Y),
              (⟨TensorProduct.comm k X Y (u.val + v.val), 0⟩ : DeformedTensor B Y X)) =
            (⟨u.val + v.val, 0 + 0⟩, ⟨TensorProduct.comm k X Y u.val + TensorProduct.comm k X Y v.val, 0 + 0⟩)
          simp
        map_smul' := by
          intro a u
          change Submodule.Quotient.mk (j (a • u)) = Submodule.Quotient.mk (a • j u)
          apply (Submodule.Quotient.eq _).mpr
          change ∃ w : UndefTensor B X Y, (j (a • u) - a • j u).1 =
            (deformedIncl B X Y w, -deformedIncl B Y X (braidingEquiv B X Y w))
          refine ⟨⟨-actTensor (B.π a) u.val⟩, ?_⟩
          change ((⟨actTensor (B.Δ a) u.val - actTensor (B.Δ a) u.val,
              0 - (actTensor (B.Δ a) 0 + actTensor (B.π a) u.val)⟩ : DeformedTensor B X Y),
            (⟨TensorProduct.comm k X Y (actTensor (B.Δ a) u.val) - actTensor (B.Δ a) (TensorProduct.comm k X Y u.val),
              0 - (actTensor (B.Δ a) 0 + actTensor (B.π a) (TensorProduct.comm k X Y u.val))⟩ : DeformedTensor B Y X)) =
            (⟨0, -actTensor (B.π a) u.val⟩, ⟨-0, -TensorProduct.comm k X Y (-actTensor (B.π a) u.val)⟩)
          simp only [comm_act, B.cocomm, B.skew, map_neg, LinearMap.neg_apply,
            sub_self, map_zero, zero_add, zero_sub, neg_zero, neg_neg] }
    exact ⟨p, s, fun e => rfl, fun u => rfl⟩
