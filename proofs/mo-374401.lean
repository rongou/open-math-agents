import OMAStatements.S_mo_374401

/-!
# Proof of MathOverflow 374401: Categorical Interpretation of the Comodulus of a Hopf Algebra
-/

namespace OMA.S_mo_374401.Proof

open OMA.S_mo_374401
open scoped TensorProduct

section GeneralTheory

variable {K H : Type} [CommRing K] [Ring H] [Algebra K H]

/-! ### Section 1: Elementary Tensor-Product and Antipode Properties -/

private theorem mulMap_tmul (x y : H) : mulMap K H (x ⊗ₜ[K] y) = x * y := rfl

private theorem tensorMul_tmul (a b c d : H) :
    tensorMul K H (a ⊗ₜ[K] b) (c ⊗ₜ[K] d) = (a * c) ⊗ₜ[K] (b * d) := rfl

private theorem tensorMul_one_left (t : TensorProduct K H H) :
    tensorMul K H ((1 : H) ⊗ₜ[K] (1 : H)) t = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c d => simp [tensorMul_tmul]
  | add x y hx hy => simp [hx, hy]

private theorem tensorMul_one_right (t : TensorProduct K H H) :
    tensorMul K H t ((1 : H) ⊗ₜ[K] (1 : H)) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tensorMul_tmul]
  | add x y hx hy => simp [hx, hy]

private theorem tensorMul_assoc (t₁ t₂ t₃ : TensorProduct K H H) :
    tensorMul K H (tensorMul K H t₁ t₂) t₃ = tensorMul K H t₁ (tensorMul K H t₂ t₃) := by
  induction t₁ using TensorProduct.induction_on with
  | zero => simp
  | tmul a₁ b₁ =>
    induction t₂ using TensorProduct.induction_on with
    | zero => simp
    | tmul a₂ b₂ =>
      induction t₃ using TensorProduct.induction_on with
      | zero => simp
      | tmul a₃ b₃ => simp [tensorMul_tmul, mul_assoc]
      | add x y hx hy => simp [hx, hy]
    | add x y hx hy => simp [hx, hy]
  | add x y hx hy => simp [hx, hy]

private def mulLeftL (x : H) : H →ₗ[K] H where
  toFun y := x * y
  map_add' y₁ y₂ := mul_add x y₁ y₂
  map_smul' r y := by simp [Algebra.mul_smul_comm]

private def mulRightL (x : H) : H →ₗ[K] H where
  toFun y := y * x
  map_add' y₁ y₂ := add_mul y₁ y₂ x
  map_smul' r y := by simp [Algebra.smul_mul_assoc]

private def swapT : TensorProduct K H H →ₗ[K] TensorProduct K H H :=
  (TensorProduct.comm K H H).toLinearMap

private theorem swapT_swapT (t : TensorProduct K H H) : swapT (swapT t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add x y hx hy => simp [hx, hy]

private theorem antipode_one (B : HopfAlgebraStruct K H) : B.antipode 1 = 1 := by
  have h := B.antipode_left 1
  rw [B.comul_one, B.counit_one] at h
  simpa [mulMap_tmul] using h

private theorem antipodeInv_one (B : HopfAlgebraStruct K H) : B.antipodeInv 1 = 1 := by
  calc B.antipodeInv 1 = B.antipodeInv (B.antipode 1) := by rw [antipode_one]
    _ = 1 := B.antipode_left_inv 1

private theorem counit_antipode (B : HopfAlgebraStruct K H) (x : H) :
    B.counit (B.antipode x) = B.counit x := by
  have haux : ∀ t : TensorProduct K H H,
      B.counit (mulMap K H ((B.antipode.rTensor H) t)) =
        B.counit (B.antipode ((TensorProduct.rid K H) ((B.counit.lTensor H) t))) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mulMap_tmul, B.counit_mul, mul_comm]
    | add u v hu hv => simp [hu, hv]
  have h1 := congrArg B.counit (B.antipode_left x)
  rw [haux, B.counit_right] at h1
  have h2 : B.counit (algebraMap K H (B.counit x)) = B.counit x := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, B.counit_one, smul_eq_mul, mul_one]
  exact h1.trans h2

/-- Bilinear map sending `(a ⊗ b, c ⊗ d) ↦ (a * c) * d`? No: helper for `antipode_mul`.
`P3(a ⊗ b, z) = (a * z) * S b`. -/
private def midMulS (B : HopfAlgebraStruct K H) :
    TensorProduct K H H →ₗ[K] H →ₗ[K] H :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b =>
            { toFun := fun z => (a * z) * B.antipode b
              map_add' := fun z₁ z₂ => by simp [mul_add, add_mul]
              map_smul' := fun r z => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
          map_add' := fun b₁ b₂ => by ext z; simp [mul_add]
          map_smul' := fun r b => by ext z; simp [Algebra.mul_smul_comm] }
      map_add' := fun a₁ a₂ => by ext b z; simp [add_mul]
      map_smul' := fun r a => by ext b z; simp [Algebra.smul_mul_assoc] }

/-- Anti-multiplicativity of the antipode: $S(xy) = S(y) S(x)$. -/
private theorem antipode_mul (B : HopfAlgebraStruct K H) (x y : H) :
    B.antipode (x * y) = B.antipode y * B.antipode x := by
  let evalL :
      TensorProduct K (TensorProduct K H H) H →ₗ[K]
        TensorProduct K (TensorProduct K H H) H →ₗ[K] H :=
    TensorProduct.lift
      { toFun := fun u12 =>
          { toFun := fun u3 =>
              TensorProduct.lift
                { toFun := fun v12 =>
                    { toFun := fun v3 =>
                        mulMap K H ((B.antipode.rTensor H) (tensorMul K H u12 v12)) *
                          (B.antipode v3 * B.antipode u3)
                      map_add' := fun a b => by simp [mul_add, add_mul]
                      map_smul' := fun r a => by
                        simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
                  map_add' := fun a b => by ext v3; simp [add_mul]
                  map_smul' := fun r a => by ext v3; simp [Algebra.smul_mul_assoc] }
            map_add' := fun a b => TensorProduct.ext' fun v12 v3 => by simp [mul_add]
            map_smul' := fun r a => TensorProduct.ext' fun v12 v3 => by
              simp [Algebra.mul_smul_comm] }
        map_add' := fun a b =>
          LinearMap.ext fun u3 => TensorProduct.ext' fun v12 v3 => by simp [add_mul]
        map_smul' := fun r a =>
          LinearMap.ext fun u3 => TensorProduct.ext' fun v12 v3 => by
            simp [Algebra.smul_mul_assoc] }
  let evalR :
      TensorProduct K H (TensorProduct K H H) →ₗ[K]
        TensorProduct K H (TensorProduct K H H) →ₗ[K] H :=
    TensorProduct.lift
      { toFun := fun u1 =>
          { toFun := fun u23 =>
              TensorProduct.lift
                { toFun := fun v1 =>
                    { toFun := fun v23 =>
                        B.antipode (u1 * v1) *
                          midMulS B u23 (mulMap K H ((B.antipode.lTensor H) v23))
                      map_add' := fun a b => by simp [mul_add]
                      map_smul' := fun r a => by simp [Algebra.mul_smul_comm] }
                  map_add' := fun a b => by ext v23; simp [mul_add, add_mul]
                  map_smul' := fun r a => by
                    ext v23; simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
            map_add' := fun a b => TensorProduct.ext' fun v1 v23 => by simp [mul_add]
            map_smul' := fun r a => TensorProduct.ext' fun v1 v23 => by
              simp [Algebra.mul_smul_comm] }
        map_add' := fun a b =>
          LinearMap.ext fun u23 => TensorProduct.ext' fun v1 v23 => by simp [add_mul]
        map_smul' := fun r a =>
          LinearMap.ext fun u23 => TensorProduct.ext' fun v1 v23 => by
            simp [Algebra.smul_mul_assoc] }
  have heq : ∀ (U V : TensorProduct K (TensorProduct K H H) H),
      evalL U V = evalR (TensorProduct.assoc K H H H U) (TensorProduct.assoc K H H H V) := by
    intro U V
    induction U using TensorProduct.induction_on with
    | zero => simp
    | tmul u12 u3 =>
      induction u12 using TensorProduct.induction_on with
      | zero => simp
      | tmul u1 u2 =>
        induction V using TensorProduct.induction_on with
        | zero => simp
        | tmul v12 v3 =>
          induction v12 using TensorProduct.induction_on with
          | zero => simp
          | tmul v1 v2 =>
            change (B.antipode (u1 * v1) * (u2 * v2)) * (B.antipode v3 * B.antipode u3) =
              B.antipode (u1 * v1) * ((u2 * (v2 * B.antipode v3)) * B.antipode u3)
            simp only [mul_assoc]
          | add a b ha hb => simp [TensorProduct.add_tmul, ha, hb]
        | add a b ha hb => simp [ha, hb]
      | add a b ha hb => simp [TensorProduct.add_tmul, ha, hb]
    | add a b ha hb => simp [ha, hb]
  have hL : evalL ((B.comul.rTensor H) (B.comul x)) ((B.comul.rTensor H) (B.comul y)) =
      B.antipode y * B.antipode x := by
    have hstep : ∀ (t₁ t₂ : TensorProduct K H H),
        evalL ((B.comul.rTensor H) t₁) ((B.comul.rTensor H) t₂) =
          B.antipode ((TensorProduct.lid K H) ((B.counit.rTensor H) t₂)) *
            B.antipode ((TensorProduct.lid K H) ((B.counit.rTensor H) t₁)) := by
      intro t₁ t₂
      induction t₁ using TensorProduct.induction_on with
      | zero => simp
      | tmul a₁ a₂ =>
        induction t₂ using TensorProduct.induction_on with
        | zero => simp
        | tmul b₁ b₂ =>
          change mulMap K H ((B.antipode.rTensor H) (tensorMul K H (B.comul a₁) (B.comul b₁))) *
              (B.antipode b₂ * B.antipode a₂) =
            B.antipode (B.counit b₁ • b₂) * B.antipode (B.counit a₁ • a₂)
          rw [← B.comul_mul, B.antipode_left, B.counit_mul]
          simp [Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            smul_smul]
        | add u v hu hv =>
          rw [map_add, map_add, hu, hv, map_add, map_add, map_add, add_mul]
      | add u v hu hv =>
        rw [map_add, map_add, LinearMap.add_apply, hu, hv, map_add, map_add, map_add, mul_add]
    rw [hstep, B.counit_left, B.counit_left]
  have hR : evalR ((B.comul.lTensor H) (B.comul x)) ((B.comul.lTensor H) (B.comul y)) =
      B.antipode (x * y) := by
    have hmid_smul : ∀ (a : H) (r : K),
        midMulS B (B.comul a) (algebraMap K H r) = algebraMap K H (r * B.counit a) := by
      intro a r
      have h1 : ∀ t : TensorProduct K H H,
          midMulS B t (algebraMap K H r) = r • mulMap K H ((B.antipode.lTensor H) t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul p q =>
          change (p * algebraMap K H r) * B.antipode q = r • (p * B.antipode q)
          rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one,
            Algebra.smul_mul_assoc]
        | add u v hu hv => simp [hu, hv]
      rw [h1, B.antipode_right, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        smul_smul]
    have hstep : ∀ (t₁ t₂ : TensorProduct K H H),
        evalR ((B.comul.lTensor H) t₁) ((B.comul.lTensor H) t₂) =
          B.antipode (((TensorProduct.rid K H) ((B.counit.lTensor H) t₁)) *
            ((TensorProduct.rid K H) ((B.counit.lTensor H) t₂))) := by
      intro t₁ t₂
      induction t₁ using TensorProduct.induction_on with
      | zero => simp
      | tmul a₁ a₂ =>
        induction t₂ using TensorProduct.induction_on with
        | zero => simp
        | tmul b₁ b₂ =>
          change B.antipode (a₁ * b₁) *
              midMulS B (B.comul a₂) (mulMap K H ((B.antipode.lTensor H) (B.comul b₂))) =
            B.antipode ((B.counit a₂ • a₁) * (B.counit b₂ • b₁))
          rw [B.antipode_right, hmid_smul]
          simp [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            smul_smul, mul_comm]
        | add u v hu hv =>
          rw [map_add, map_add, hu, hv, map_add, map_add, mul_add, map_add]
      | add u v hu hv =>
        rw [map_add, map_add, LinearMap.add_apply, hu, hv, map_add, map_add, add_mul, map_add]
    rw [hstep, B.counit_right, B.counit_right]
  have hmain := heq ((B.comul.rTensor H) (B.comul x)) ((B.comul.rTensor H) (B.comul y))
  rw [B.coassoc, B.coassoc, hL, hR] at hmain
  exact hmain.symm

private theorem antipodeInv_mul (B : HopfAlgebraStruct K H) (x y : H) :
    B.antipodeInv (x * y) = B.antipodeInv y * B.antipodeInv x := by
  have h : B.antipode (B.antipodeInv y * B.antipodeInv x) = x * y := by
    rw [antipode_mul, B.antipode_right_inv, B.antipode_right_inv]
  calc B.antipodeInv (x * y)
      = B.antipodeInv (B.antipode (B.antipodeInv y * B.antipodeInv x)) := by rw [h]
    _ = B.antipodeInv y * B.antipodeInv x := B.antipode_left_inv _

/-- Anti-comultiplicativity of the antipode: $\Delta(S x) = \mathrm{swap}((S \otimes S)(\Delta x))$. -/
private theorem comul_antipode (B : HopfAlgebraStruct K H) (x : H) :
    B.comul (B.antipode x) = swapT (TensorProduct.map B.antipode B.antipode (B.comul x)) := by
  let S2t : H →ₗ[K] TensorProduct K H H :=
    swapT.comp ((TensorProduct.map B.antipode B.antipode).comp B.comul)
  -- Step 1: (Δ(a₁) · S2t(a₂)) = ε(a) (1 ⊗ 1)
  have hright : ∀ a : H,
      (TensorProduct.lift (tensorMul K H)) ((TensorProduct.map B.comul S2t) (B.comul a)) =
        B.counit a • ((1 : H) ⊗ₜ[K] (1 : H)) := by
    intro a
    let C4 : TensorProduct K H (TensorProduct K (TensorProduct K H H) H) →ₗ[K]
        TensorProduct K H H :=
      TensorProduct.lift
        { toFun := fun u1 =>
            TensorProduct.lift
              { toFun := fun u23 =>
                  { toFun := fun u4 =>
                      (u1 * B.antipode u4) ⊗ₜ[K] (mulMap K H ((B.antipode.lTensor H) u23))
                    map_add' := fun b c => by simp [mul_add, TensorProduct.add_tmul]
                    map_smul' := fun r b => by
                      simp [Algebra.mul_smul_comm, TensorProduct.smul_tmul'] }
                map_add' := fun b c =>
                  LinearMap.ext fun u4 => by
                    change (u1 * B.antipode u4) ⊗ₜ[K] (mulMap K H ((B.antipode.lTensor H) (b + c))) =
                      (u1 * B.antipode u4) ⊗ₜ[K] (mulMap K H ((B.antipode.lTensor H) b)) +
                      (u1 * B.antipode u4) ⊗ₜ[K] (mulMap K H ((B.antipode.lTensor H) c))
                    simp [TensorProduct.tmul_add]
                map_smul' := fun r b =>
                  LinearMap.ext fun u4 => by
                    change (u1 * B.antipode u4) ⊗ₜ[K] (mulMap K H ((B.antipode.lTensor H) (r • b))) =
                      r • ((u1 * B.antipode u4) ⊗ₜ[K] (mulMap K H ((B.antipode.lTensor H) b)))
                    simp [TensorProduct.tmul_smul] }
          map_add' := fun b c =>
            TensorProduct.ext' fun u23 u4 => by
              change ((b + c) * B.antipode u4) ⊗ₜ[K] (mulMap K H ((B.antipode.lTensor H) u23)) =
                (b * B.antipode u4) ⊗ₜ[K] (mulMap K H ((B.antipode.lTensor H) u23)) +
                (c * B.antipode u4) ⊗ₜ[K] (mulMap K H ((B.antipode.lTensor H) u23))
              simp [add_mul, TensorProduct.add_tmul]
          map_smul' := fun r b =>
            TensorProduct.ext' fun u23 u4 => by
              change ((r • b) * B.antipode u4) ⊗ₜ[K] (mulMap K H ((B.antipode.lTensor H) u23)) =
                r • ((b * B.antipode u4) ⊗ₜ[K] (mulMap K H ((B.antipode.lTensor H) u23)))
              simp [Algebra.smul_mul_assoc, TensorProduct.smul_tmul'] }
    let P1 : TensorProduct K (TensorProduct K H H) (TensorProduct K H H) →ₗ[K]
        TensorProduct K H (TensorProduct K (TensorProduct K H H) H) :=
      (((TensorProduct.assoc K H H H).symm.toLinearMap).lTensor H).comp
        (TensorProduct.assoc K H H (TensorProduct K H H)).toLinearMap
    have hP1 : ∀ (u v : TensorProduct K H H),
        tensorMul K H u (swapT (TensorProduct.map B.antipode B.antipode v)) =
          C4 (P1 (u ⊗ₜ[K] v)) := by
      intro u v
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul u1 u2 =>
        induction v using TensorProduct.induction_on with
        | zero => simp
        | tmul v1 v2 => rfl
        | add p q hp hq => simp [TensorProduct.tmul_add, hp, hq]
      | add p q hp hq => simp [TensorProduct.add_tmul, hp, hq]
    have hLHS : (TensorProduct.lift (tensorMul K H))
        ((TensorProduct.map B.comul S2t) (B.comul a)) =
        C4 (P1 ((TensorProduct.map B.comul B.comul) (B.comul a))) := by
      have hgen : ∀ t : TensorProduct K H H,
          (TensorProduct.lift (tensorMul K H)) ((TensorProduct.map B.comul S2t) t) =
            C4 (P1 ((TensorProduct.map B.comul B.comul) t)) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul u v => exact hP1 (B.comul u) (B.comul v)
        | add p q hp hq => simp [hp, hq]
      exact hgen (B.comul a)
    have h4 : P1 ((TensorProduct.map B.comul B.comul) (B.comul a)) =
        ((B.comul.rTensor H).lTensor H) ((B.comul.lTensor H) (B.comul a)) := by
      have hcomp : TensorProduct.map B.comul B.comul =
          (B.comul.lTensor (TensorProduct K H H)).comp (B.comul.rTensor H) :=
        TensorProduct.ext' fun _ _ => rfl
      rw [hcomp]
      change P1 ((B.comul.lTensor (TensorProduct K H H)) ((B.comul.rTensor H) (B.comul a))) = _
      have hnat : ∀ t : TensorProduct K (TensorProduct K H H) H,
          P1 ((B.comul.lTensor (TensorProduct K H H)) t) =
            (((TensorProduct.assoc K H H H).symm.toLinearMap).lTensor H)
              (((B.comul.lTensor H).lTensor H) (TensorProduct.assoc K H H H t)) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul u c =>
          induction u using TensorProduct.induction_on with
          | zero => simp
          | tmul u1 u2 => rfl
          | add p q hp hq =>
            rw [TensorProduct.add_tmul, map_add, map_add, hp, hq, map_add, map_add, map_add]
        | add p q hp hq => simp [hp, hq]
      rw [hnat, B.coassoc]
      have hinner : ∀ t : TensorProduct K H H,
          (((TensorProduct.assoc K H H H).symm.toLinearMap).lTensor H)
            (((B.comul.lTensor H).lTensor H) ((B.comul.lTensor H) t)) =
            ((B.comul.rTensor H).lTensor H) ((B.comul.lTensor H) t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul u1 u2 =>
          change u1 ⊗ₜ[K] ((TensorProduct.assoc K H H H).symm ((B.comul.lTensor H) (B.comul u2))) =
            u1 ⊗ₜ[K] ((B.comul.rTensor H) (B.comul u2))
          rw [← B.coassoc, LinearEquiv.symm_apply_apply]
        | add p q hp hq => simp [hp, hq]
      exact hinner (B.comul a)
    have hC4 : ∀ t : TensorProduct K H H,
        C4 (((B.comul.rTensor H).lTensor H) ((B.comul.lTensor H) t)) =
          mulMap K H ((B.antipode.lTensor H) t) ⊗ₜ[K] (1 : H) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u1 u2 =>
        have hstep : ∀ s : TensorProduct K H H,
            C4 (u1 ⊗ₜ[K] ((B.comul.rTensor H) s)) =
              (u1 * B.antipode ((TensorProduct.lid K H) ((B.counit.rTensor H) s))) ⊗ₜ[K] (1 : H) := by
          intro s
          induction s using TensorProduct.induction_on with
          | zero => simp
          | tmul v1 v2 =>
            change (u1 * B.antipode v2) ⊗ₜ[K] (mulMap K H ((B.antipode.lTensor H) (B.comul v1))) =
              (u1 * B.antipode (B.counit v1 • v2)) ⊗ₜ[K] (1 : H)
            rw [B.antipode_right, Algebra.algebraMap_eq_smul_one, map_smul, Algebra.mul_smul_comm,
              TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          | add p q hp hq =>
            rw [map_add, TensorProduct.tmul_add, map_add, hp, hq, map_add, map_add, map_add,
              mul_add, TensorProduct.add_tmul]
        change C4 (u1 ⊗ₜ[K] ((B.comul.rTensor H) (B.comul u2))) =
          (u1 * B.antipode u2) ⊗ₜ[K] (1 : H)
        rw [hstep, B.counit_left]
      | add p q hp hq =>
        rw [map_add, map_add, map_add, hp, hq, map_add, map_add, TensorProduct.add_tmul]
    rw [hLHS, h4, hC4, B.antipode_right, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
  -- Step 2: Triple product in H ⊗ H: (Δ(S x₁) · Δ(x₂)) · S2t(x₃) = Δ(S x₁) · (Δ(x₂) · S2t(x₃))
  let tL : TensorProduct K (TensorProduct K H H) H →ₗ[K] TensorProduct K H H :=
    TensorProduct.lift
      { toFun := fun u12 =>
          { toFun := fun u3 =>
              tensorMul K H
                (TensorProduct.lift (tensorMul K H)
                  ((TensorProduct.map (B.comul.comp B.antipode) B.comul) u12))
                (S2t u3)
            map_add' := fun a b => by simp
            map_smul' := fun r a => by simp }
        map_add' := fun a b => LinearMap.ext fun u3 => by simp
        map_smul' := fun r a => LinearMap.ext fun u3 => by simp }
  let tR : TensorProduct K H (TensorProduct K H H) →ₗ[K] TensorProduct K H H :=
    TensorProduct.lift
      { toFun := fun u1 =>
          { toFun := fun u23 =>
              tensorMul K H (B.comul (B.antipode u1))
                (TensorProduct.lift (tensorMul K H) ((TensorProduct.map B.comul S2t) u23))
            map_add' := fun a b => by simp
            map_smul' := fun r a => by simp }
        map_add' := fun a b => LinearMap.ext fun u23 => by simp
        map_smul' := fun r a => LinearMap.ext fun u23 => by simp }
  have ht_eq : ∀ U : TensorProduct K (TensorProduct K H H) H,
      tL U = tR (TensorProduct.assoc K H H H U) := by
    intro U
    induction U using TensorProduct.induction_on with
    | zero => simp
    | tmul u12 u3 =>
      induction u12 using TensorProduct.induction_on with
      | zero => simp
      | tmul u1 u2 => exact tensorMul_assoc (B.comul (B.antipode u1)) (B.comul u2) (S2t u3)
      | add p q hp hq => simp [TensorProduct.add_tmul, hp, hq]
    | add p q hp hq => simp [hp, hq]
  have htL : tL ((B.comul.rTensor H) (B.comul x)) = S2t x := by
    have hstep : ∀ t : TensorProduct K H H,
        tL ((B.comul.rTensor H) t) =
          S2t ((TensorProduct.lid K H) ((B.counit.rTensor H) t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        have hmul : (TensorProduct.lift (tensorMul K H))
            ((TensorProduct.map (B.comul.comp B.antipode) B.comul) (B.comul a)) =
            B.comul (mulMap K H ((B.antipode.rTensor H) (B.comul a))) := by
          have hgen : ∀ s : TensorProduct K H H,
              (TensorProduct.lift (tensorMul K H))
                ((TensorProduct.map (B.comul.comp B.antipode) B.comul) s) =
                B.comul (mulMap K H ((B.antipode.rTensor H) s)) := by
            intro s
            induction s using TensorProduct.induction_on with
            | zero => simp
            | tmul p q => exact (B.comul_mul (B.antipode p) q).symm
            | add u v hu hv => simp [hu, hv]
          exact hgen (B.comul a)
        change tensorMul K H
            ((TensorProduct.lift (tensorMul K H))
              ((TensorProduct.map (B.comul.comp B.antipode) B.comul) (B.comul a)))
            (S2t b) = S2t (B.counit a • b)
        rw [hmul, B.antipode_left, Algebra.algebraMap_eq_smul_one, map_smul, B.comul_one,
          map_smul, LinearMap.smul_apply, tensorMul_one_left, map_smul]
      | add p q hp hq => simp [hp, hq]
    rw [hstep, B.counit_left]
  have htR : tR ((B.comul.lTensor H) (B.comul x)) = B.comul (B.antipode x) := by
    have hstep : ∀ t : TensorProduct K H H,
        tR ((B.comul.lTensor H) t) =
          B.comul (B.antipode ((TensorProduct.rid K H) ((B.counit.lTensor H) t))) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change tensorMul K H (B.comul (B.antipode a))
            ((TensorProduct.lift (tensorMul K H)) ((TensorProduct.map B.comul S2t) (B.comul b))) =
          B.comul (B.antipode (B.counit b • a))
        rw [hright, map_smul, tensorMul_one_right, map_smul, map_smul]
      | add p q hp hq => simp [hp, hq]
    rw [hstep, B.counit_right]
  have hmain := ht_eq ((B.comul.rTensor H) (B.comul x))
  rw [B.coassoc, htL, htR] at hmain
  exact hmain.symm

private theorem comul_antipodeInv (B : HopfAlgebraStruct K H) (x : H) :
    B.comul (B.antipodeInv x) =
      swapT (TensorProduct.map B.antipodeInv B.antipodeInv (B.comul x)) := by
  have h := comul_antipode B (B.antipodeInv x)
  rw [B.antipode_right_inv] at h
  have hmap : TensorProduct.map B.antipodeInv B.antipodeInv
      (swapT (TensorProduct.map B.antipode B.antipode (B.comul (B.antipodeInv x)))) =
      swapT (B.comul (B.antipodeInv x)) := by
    have hgen : ∀ t : TensorProduct K H H,
        TensorProduct.map B.antipodeInv B.antipodeInv
          (swapT (TensorProduct.map B.antipode B.antipode t)) = swapT t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change B.antipodeInv (B.antipode b) ⊗ₜ[K] B.antipodeInv (B.antipode a) = b ⊗ₜ[K] a
        rw [B.antipode_left_inv, B.antipode_left_inv]
      | add p q hp hq => simp [hp, hq]
    exact hgen (B.comul (B.antipodeInv x))
  have h2 := congrArg (swapT.comp (TensorProduct.map B.antipodeInv B.antipodeInv)) h
  simp only [LinearMap.comp_apply] at h2
  rw [hmap, swapT_swapT] at h2
  exact h2.symm

private theorem comul_antipode_sq (B : HopfAlgebraStruct K H) (x : H) :
    B.comul (B.antipode (B.antipode x)) =
      TensorProduct.map (B.antipode.comp B.antipode) (B.antipode.comp B.antipode) (B.comul x) := by
  rw [comul_antipode, comul_antipode]
  have hgen : ∀ t : TensorProduct K H H,
      swapT (TensorProduct.map B.antipode B.antipode
        (swapT (TensorProduct.map B.antipode B.antipode t))) =
        TensorProduct.map (B.antipode.comp B.antipode) (B.antipode.comp B.antipode) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add p q hp hq => simp [hp, hq]
  exact hgen (B.comul x)

private theorem antipode_sq_mul (B : HopfAlgebraStruct K H) (x y : H) :
    B.antipode (B.antipode (x * y)) =
      B.antipode (B.antipode x) * B.antipode (B.antipode y) := by
  rw [antipode_mul, antipode_mul]

/-! ### Section 2: Hit-Action Calculus and Character Properties -/

private theorem hitLeft_one (B : HopfAlgebraStruct K H) (f : H →ₗ[K] K) :
    hitLeft B f 1 = f 1 • (1 : H) := by
  change (TensorProduct.rid K H) ((f.lTensor H) (B.comul 1)) = f 1 • (1 : H)
  rw [B.comul_one]
  rfl

private theorem hitLeft_mul_of_alg (B : HopfAlgebraStruct K H) (f : H →ₗ[K] K)
    (hfm : ∀ x y : H, f (x * y) = f x * f y) (x y : H) :
    hitLeft B f (x * y) = hitLeft B f x * hitLeft B f y := by
  change (TensorProduct.rid K H) ((f.lTensor H) (B.comul (x * y))) =
    (TensorProduct.rid K H) ((f.lTensor H) (B.comul x)) *
      (TensorProduct.rid K H) ((f.lTensor H) (B.comul y))
  rw [B.comul_mul]
  have hgen : ∀ (t₁ t₂ : TensorProduct K H H),
      (TensorProduct.rid K H) ((f.lTensor H) (tensorMul K H t₁ t₂)) =
        (TensorProduct.rid K H) ((f.lTensor H) t₁) *
          (TensorProduct.rid K H) ((f.lTensor H) t₂) := by
    intro t₁ t₂
    induction t₁ using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ b₁ =>
      induction t₂ using TensorProduct.induction_on with
      | zero => simp
      | tmul a₂ b₂ =>
        change f (b₁ * b₂) • (a₁ * a₂) = (f b₁ • a₁) * (f b₂ • a₂)
        rw [hfm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      | add u v hu hv => simp [hu, hv, mul_add]
    | add u v hu hv => simp [hu, hv, add_mul]
  exact hgen (B.comul x) (B.comul y)

private theorem hitRight_mul_of_alg (B : HopfAlgebraStruct K H) (f : H →ₗ[K] K)
    (hfm : ∀ x y : H, f (x * y) = f x * f y) (x y : H) :
    hitRight B f (x * y) = hitRight B f x * hitRight B f y := by
  change (TensorProduct.lid K H) ((f.rTensor H) (B.comul (x * y))) =
    (TensorProduct.lid K H) ((f.rTensor H) (B.comul x)) *
      (TensorProduct.lid K H) ((f.rTensor H) (B.comul y))
  rw [B.comul_mul]
  have hgen : ∀ (t₁ t₂ : TensorProduct K H H),
      (TensorProduct.lid K H) ((f.rTensor H) (tensorMul K H t₁ t₂)) =
        (TensorProduct.lid K H) ((f.rTensor H) t₁) *
          (TensorProduct.lid K H) ((f.rTensor H) t₂) := by
    intro t₁ t₂
    induction t₁ using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ b₁ =>
      induction t₂ using TensorProduct.induction_on with
      | zero => simp
      | tmul a₂ b₂ =>
        change f (a₁ * a₂) • (b₁ * b₂) = (f a₁ • b₁) * (f a₂ • b₂)
        rw [hfm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      | add u v hu hv => simp [hu, hv, mul_add]
    | add u v hu hv => simp [hu, hv, add_mul]
  exact hgen (B.comul x) (B.comul y)

private theorem hitLeft_antipode_inv_cancel (B : HopfAlgebraStruct K H) (γ : H →ₗ[K] K)
    (hγ1 : γ 1 = 1) (hγm : ∀ x y : H, γ (x * y) = γ x * γ y) (x : H) :
    hitLeft B (γ.comp B.antipode) (hitLeft B γ x) = x := by
  let R : TensorProduct K H (TensorProduct K H H) →ₗ[K] H :=
    (TensorProduct.rid K H).toLinearMap.comp
      (((γ.comp ((mulMap K H).comp (B.antipode.rTensor H))).lTensor H))
  have hL_eval : ∀ t : TensorProduct K H H,
      (TensorProduct.rid K H) (((γ.comp B.antipode).lTensor H)
        (B.comul ((TensorProduct.rid K H) ((γ.lTensor H) t)))) =
      (TensorProduct.rid K H) (((γ.comp B.antipode).lTensor H)
        ((TensorProduct.rid K (TensorProduct K H H)) ((γ.lTensor (TensorProduct K H H))
          ((B.comul.rTensor H) t)))) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change (TensorProduct.rid K H) (((γ.comp B.antipode).lTensor H) (B.comul (γ b • a))) =
        (TensorProduct.rid K H) (((γ.comp B.antipode).lTensor H) (γ b • B.comul a))
      rw [map_smul]
    | add u v hu hv => simp [hu, hv]
  have hLR : ∀ U : TensorProduct K (TensorProduct K H H) H,
      (TensorProduct.rid K H) (((γ.comp B.antipode).lTensor H)
        ((TensorProduct.rid K (TensorProduct K H H)) ((γ.lTensor (TensorProduct K H H)) U))) =
      R (TensorProduct.assoc K H H H U) := by
    intro U
    induction U using TensorProduct.induction_on with
    | zero => simp
    | tmul u12 u3 =>
      induction u12 using TensorProduct.induction_on with
      | zero => simp
      | tmul u1 u2 =>
        change γ (B.antipode u2) • (γ u3 • u1) = γ (B.antipode u2 * u3) • u1
        rw [hγm, smul_smul]
      | add p q hp hq =>
          rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hp, hq, map_add, map_add]
    | add p q hp hq => simp [hp, hq]
  have hR_eval : ∀ t : TensorProduct K H H,
      R ((B.comul.lTensor H) t) = (TensorProduct.rid K H) ((B.counit.lTensor H) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change γ (mulMap K H ((B.antipode.rTensor H) (B.comul b))) • a = B.counit b • a
      rw [B.antipode_left, Algebra.algebraMap_eq_smul_one, map_smul, hγ1, smul_eq_mul, mul_one]
    | add p q hp hq => simp [hp, hq]
  change (TensorProduct.rid K H) (((γ.comp B.antipode).lTensor H)
    (B.comul ((TensorProduct.rid K H) ((γ.lTensor H) (B.comul x))))) = x
  rw [hL_eval, hLR, B.coassoc, hR_eval, B.counit_right]

private theorem hitRight_inv_cancel (B : HopfAlgebraStruct K H) (γ : H →ₗ[K] K)
    (hγ1 : γ 1 = 1) (hγm : ∀ x y : H, γ (x * y) = γ x * γ y) (x : H) :
    hitRight B γ (hitRight B (γ.comp B.antipode) x) = x := by
  let L : TensorProduct K (TensorProduct K H H) H →ₗ[K] H :=
    (TensorProduct.lid K H).toLinearMap.comp
      (((γ.comp ((mulMap K H).comp (B.antipode.rTensor H))).rTensor H))
  have hR_eval : ∀ t : TensorProduct K H H,
      (TensorProduct.lid K H) ((γ.rTensor H)
        (B.comul ((TensorProduct.lid K H) (((γ.comp B.antipode).rTensor H) t)))) =
      (TensorProduct.lid K H) ((γ.rTensor H)
        ((TensorProduct.lid K (TensorProduct K H H)) (((γ.comp B.antipode).rTensor (TensorProduct K H H))
          ((B.comul.lTensor H) t)))) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change (TensorProduct.lid K H) ((γ.rTensor H) (B.comul (γ (B.antipode a) • b))) =
        (TensorProduct.lid K H) ((γ.rTensor H) (γ (B.antipode a) • B.comul b))
      rw [map_smul]
    | add u v hu hv => simp [hu, hv]
  have hLR : ∀ U : TensorProduct K (TensorProduct K H H) H,
      L U =
      (TensorProduct.lid K H) ((γ.rTensor H)
        ((TensorProduct.lid K (TensorProduct K H H)) (((γ.comp B.antipode).rTensor (TensorProduct K H H))
          (TensorProduct.assoc K H H H U)))) := by
    intro U
    induction U using TensorProduct.induction_on with
    | zero => simp
    | tmul u12 u3 =>
      induction u12 using TensorProduct.induction_on with
      | zero => simp
      | tmul u1 u2 =>
        dsimp only [L]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
          LinearMap.rTensor_tmul, TensorProduct.lid_tmul, mulMap_tmul, map_smul, smul_smul,
          hγm, mul_comm]
      | add p q hp hq => simp [TensorProduct.add_tmul, hp, hq]
    | add p q hp hq => simp [hp, hq]
  have hL_eval : ∀ t : TensorProduct K H H,
      L ((B.comul.rTensor H) t) = (TensorProduct.lid K H) ((B.counit.rTensor H) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change γ (mulMap K H ((B.antipode.rTensor H) (B.comul a))) • b = B.counit a • b
      rw [B.antipode_left, Algebra.algebraMap_eq_smul_one, map_smul, hγ1, smul_eq_mul, mul_one]
    | add p q hp hq => simp [hp, hq]
  change (TensorProduct.lid K H) ((γ.rTensor H)
    (B.comul ((TensorProduct.lid K H) (((γ.comp B.antipode).rTensor H) (B.comul x))))) = x
  rw [hR_eval, ← B.coassoc, ← hLR, hL_eval, B.counit_left]

private theorem char_antipodeInv_eq (B : HopfAlgebraStruct K H) (γ : H →ₗ[K] K)
    (hγ1 : γ 1 = 1) (hγm : ∀ x y : H, γ (x * y) = γ x * γ y) (x : H) :
    γ (B.antipodeInv x) = γ (B.antipode x) := by
  let fL : TensorProduct K (TensorProduct K H H) H →ₗ[K] K :=
    TensorProduct.lift
      { toFun := fun u12 =>
          { toFun := fun u3 =>
              γ (mulMap K H ((B.antipodeInv.lTensor H) (swapT u12))) * γ (B.antipode u3)
            map_add' := fun a b => by simp [mul_add]
            map_smul' := fun r a => by simp [mul_comm, mul_assoc] }
        map_add' := fun a b => LinearMap.ext fun u3 => by simp [add_mul]
        map_smul' := fun r a => LinearMap.ext fun u3 => by simp [mul_assoc] }
  let fR : TensorProduct K H (TensorProduct K H H) →ₗ[K] K :=
    TensorProduct.lift
      { toFun := fun u1 =>
          { toFun := fun u23 =>
              γ (B.antipodeInv u1) * γ (mulMap K H ((B.antipode.lTensor H) u23))
            map_add' := fun a b => by simp [mul_add]
            map_smul' := fun r a => by simp only [map_smul, smul_eq_mul]; rw [mul_left_comm]; rfl }
        map_add' := fun a b => LinearMap.ext fun u23 => by simp [add_mul]
        map_smul' := fun r a => LinearMap.ext fun u23 => by simp [mul_assoc] }
  have heq : ∀ U : TensorProduct K (TensorProduct K H H) H,
      fL U = fR (TensorProduct.assoc K H H H U) := by
    intro U
    induction U using TensorProduct.induction_on with
    | zero => simp
    | tmul u12 u3 =>
      induction u12 using TensorProduct.induction_on with
      | zero => simp
      | tmul u1 u2 =>
        change γ (u2 * B.antipodeInv u1) * γ (B.antipode u3) =
          γ (B.antipodeInv u1) * γ (u2 * B.antipode u3)
        rw [hγm, hγm, mul_comm (γ u2), mul_assoc]
      | add p q hp hq => simp [TensorProduct.add_tmul, hp, hq]
    | add p q hp hq => simp [hp, hq]
  have hswapR : ∀ a : H,
      mulMap K H ((B.antipodeInv.lTensor H) (swapT (B.comul a))) =
        algebraMap K H (B.counit a) := by
    intro a
    have haux : ∀ t : TensorProduct K H H,
        B.antipodeInv (mulMap K H ((B.antipode.lTensor H) t)) =
          mulMap K H ((B.antipodeInv.lTensor H) (swapT t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        change B.antipodeInv (u * B.antipode v) = v * B.antipodeInv u
        rw [antipodeInv_mul, B.antipode_left_inv]
      | add p q hp hq => simp [hp, hq]
    have h := congrArg B.antipodeInv (B.antipode_right a)
    rw [haux, Algebra.algebraMap_eq_smul_one, map_smul, antipodeInv_one,
      ← Algebra.algebraMap_eq_smul_one] at h
    exact h
  have hfL : fL ((B.comul.rTensor H) (B.comul x)) = γ (B.antipode x) := by
    have hstep : ∀ t : TensorProduct K H H,
        fL ((B.comul.rTensor H) t) =
          γ (B.antipode ((TensorProduct.lid K H) ((B.counit.rTensor H) t))) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change γ (mulMap K H ((B.antipodeInv.lTensor H) (swapT (B.comul a)))) * γ (B.antipode b) =
          γ (B.antipode (B.counit a • b))
        rw [hswapR, Algebra.algebraMap_eq_smul_one, map_smul, hγ1, smul_eq_mul, mul_one,
          map_smul, map_smul, smul_eq_mul]
      | add p q hp hq => simp [hp, hq]
    rw [hstep, B.counit_left]
  have hfR : fR ((B.comul.lTensor H) (B.comul x)) = γ (B.antipodeInv x) := by
    have hstep : ∀ t : TensorProduct K H H,
        fR ((B.comul.lTensor H) t) =
          γ (B.antipodeInv ((TensorProduct.rid K H) ((B.counit.lTensor H) t))) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change γ (B.antipodeInv a) * γ (mulMap K H ((B.antipode.lTensor H) (B.comul b))) =
          γ (B.antipodeInv (B.counit b • a))
        rw [B.antipode_right, Algebra.algebraMap_eq_smul_one, map_smul, hγ1, smul_eq_mul, mul_one,
          map_smul, map_smul, smul_eq_mul, mul_comm]
      | add p q hp hq => simp [hp, hq]
    rw [hstep, B.counit_right]
  have hmain := heq ((B.comul.rTensor H) (B.comul x))
  rw [B.coassoc, hfL, hfR] at hmain
  exact hmain.symm

private theorem char_antipode_sq (B : HopfAlgebraStruct K H) (γ : H →ₗ[K] K)
    (hγ1 : γ 1 = 1) (hγm : ∀ x y : H, γ (x * y) = γ x * γ y) (x : H) :
    γ (B.antipode (B.antipode x)) = γ x := by
  have h := char_antipodeInv_eq B γ hγ1 hγm (B.antipode x)
  rw [B.antipode_left_inv] at h
  exact h.symm

private theorem antipodeInv_hitLeft (B : HopfAlgebraStruct K H) (γ : H →ₗ[K] K) (x : H) :
    B.antipodeInv (hitLeft B γ x) = hitRight B (γ.comp B.antipode) (B.antipodeInv x) := by
  change B.antipodeInv ((TensorProduct.rid K H) ((γ.lTensor H) (B.comul x))) =
    (TensorProduct.lid K H) (((γ.comp B.antipode).rTensor H) (B.comul (B.antipodeInv x)))
  rw [comul_antipodeInv]
  have hgen : ∀ t : TensorProduct K H H,
      B.antipodeInv ((TensorProduct.rid K H) ((γ.lTensor H) t)) =
        (TensorProduct.lid K H) (((γ.comp B.antipode).rTensor H)
          (swapT (TensorProduct.map B.antipodeInv B.antipodeInv t))) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change B.antipodeInv (γ b • a) = γ (B.antipode (B.antipodeInv b)) • B.antipodeInv a
      rw [map_smul, B.antipode_right_inv]
    | add p q hp hq => simp [hp, hq]
  exact hgen (B.comul x)

private theorem antipode_sq_hitLeft (B : HopfAlgebraStruct K H) (γ : H →ₗ[K] K)
    (hγ1 : γ 1 = 1) (hγm : ∀ x y : H, γ (x * y) = γ x * γ y) (x : H) :
    B.antipode (B.antipode (hitLeft B (γ.comp B.antipode) x)) =
      hitLeft B (γ.comp B.antipode) (B.antipode (B.antipode x)) := by
  change B.antipode (B.antipode ((TensorProduct.rid K H)
      (((γ.comp B.antipode).lTensor H) (B.comul x)))) =
    (TensorProduct.rid K H) (((γ.comp B.antipode).lTensor H)
      (B.comul (B.antipode (B.antipode x))))
  rw [comul_antipode_sq]
  have hgen : ∀ t : TensorProduct K H H,
      B.antipode (B.antipode ((TensorProduct.rid K H) (((γ.comp B.antipode).lTensor H) t))) =
        (TensorProduct.rid K H) (((γ.comp B.antipode).lTensor H)
          (TensorProduct.map (B.antipode.comp B.antipode) (B.antipode.comp B.antipode) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change B.antipode (B.antipode (γ (B.antipode b) • a)) =
        γ (B.antipode (B.antipode (B.antipode b))) • B.antipode (B.antipode a)
      rw [map_smul, map_smul, char_antipode_sq B γ hγ1 hγm (B.antipode b)]
    | add p q hp hq => simp [hp, hq]
  exact hgen (B.comul x)

private theorem lam_hitLeft (B : HopfAlgebraStruct K H) (I : IntegralData B)
    (f : H →ₗ[K] K) (x : H) :
    I.lam (hitLeft B f x) = f 1 * I.lam x := by
  have hgen : ∀ t : TensorProduct K H H,
      I.lam ((TensorProduct.rid K H) ((f.lTensor H) t)) =
        f ((TensorProduct.lid K H) ((I.lam.rTensor H) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change I.lam (f b • a) = f (I.lam a • b)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    | add p q hp hq => simp [hp, hq]
  change I.lam ((TensorProduct.rid K H) ((f.lTensor H) (B.comul x))) = f 1 * I.lam x
  rw [hgen]
  change f (hitRight B I.lam x) = f 1 * I.lam x
  rw [I.lam_right_coint, map_smul, smul_eq_mul, mul_comm]

private theorem lam_hitRight (B : HopfAlgebraStruct K H) (I : IntegralData B)
    (f : H →ₗ[K] K) (x : H) :
    I.lam (hitRight B f x) = f I.comod * I.lam x := by
  have hgen : ∀ t : TensorProduct K H H,
      I.lam ((TensorProduct.lid K H) ((f.rTensor H) t)) =
        f ((TensorProduct.rid K H) ((I.lam.lTensor H) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change I.lam (f a • b) = f (I.lam b • a)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    | add p q hp hq => simp [hp, hq]
  change I.lam ((TensorProduct.lid K H) ((f.rTensor H) (B.comul x))) = f I.comod * I.lam x
  rw [hgen]
  change f (hitLeft B I.lam x) = f I.comod * I.lam x
  rw [I.lam_comod, map_smul, smul_eq_mul, mul_comm]

/-! ### Section 3: Part 1 — Grouplikeness, Modulus Character, and Frobenius Pairing -/

theorem hitLeft_lam_leftInt (B : HopfAlgebraStruct K H) (I : IntegralData B) :
    hitLeft B I.lam I.leftInt = I.comod := by
  rw [I.lam_comod, I.lam_c_eq_one, one_smul]

theorem comod_grouplike (B : HopfAlgebraStruct K H) (I : IntegralData B) :
    isGrouplike B I.comod := by
  constructor
  · -- Δ(a) = a ⊗ a
    let ridHH := (TensorProduct.rid K (TensorProduct K H H)).toLinearMap
    have hL : ∀ t : TensorProduct K H H,
        ridHH ((I.lam.lTensor (TensorProduct K H H)) ((B.comul.rTensor H) t)) =
          B.comul ((TensorProduct.rid K H) ((I.lam.lTensor H) t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        change I.lam v • B.comul u = B.comul (I.lam v • u)
        rw [map_smul]
      | add p q hp hq => simp [hp, hq]
    have hassoc : ∀ U : TensorProduct K (TensorProduct K H H) H,
        ridHH ((I.lam.lTensor (TensorProduct K H H)) U) =
          (((TensorProduct.rid K H).toLinearMap.comp (I.lam.lTensor H)).lTensor H)
            (TensorProduct.assoc K H H H U) := by
      intro U
      induction U using TensorProduct.induction_on with
      | zero => simp
      | tmul u12 u3 =>
        induction u12 using TensorProduct.induction_on with
        | zero => simp
        | tmul u1 u2 =>
          change I.lam u3 • (u1 ⊗ₜ[K] u2) = u1 ⊗ₜ[K] (I.lam u3 • u2)
          rw [TensorProduct.tmul_smul]
        | add p q hp hq =>
            rw [TensorProduct.add_tmul, map_add, map_add, hp, hq, map_add, map_add]
      | add p q hp hq => simp [hp, hq]
    have hR : ∀ t : TensorProduct K H H,
        (((TensorProduct.rid K H).toLinearMap.comp (I.lam.lTensor H)).lTensor H)
          ((B.comul.lTensor H) t) =
          ((TensorProduct.rid K H) ((I.lam.lTensor H) t)) ⊗ₜ[K] I.comod := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        change u ⊗ₜ[K] (hitLeft B I.lam v) = (I.lam v • u) ⊗ₜ[K] I.comod
        rw [I.lam_comod, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      | add p q hp hq => simp [TensorProduct.add_tmul, hp, hq]
    have h1 := hassoc ((B.comul.rTensor H) (B.comul I.leftInt))
    rw [hL, B.coassoc, hR] at h1
    change B.comul (hitLeft B I.lam I.leftInt) =
      (hitLeft B I.lam I.leftInt) ⊗ₜ[K] I.comod at h1
    rwa [hitLeft_lam_leftInt] at h1
  · -- ε(a) = 1
    have haux : ∀ t : TensorProduct K H H,
        B.counit ((TensorProduct.rid K H) ((I.lam.lTensor H) t)) =
          I.lam ((TensorProduct.lid K H) ((B.counit.rTensor H) t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        change B.counit (I.lam v • u) = I.lam (B.counit u • v)
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      | add p q hp hq => simp [hp, hq]
    have h1 := haux (B.comul I.leftInt)
    change B.counit (hitLeft B I.lam I.leftInt) =
      I.lam ((TensorProduct.lid K H) ((B.counit.rTensor H) (B.comul I.leftInt))) at h1
    rw [hitLeft_lam_leftInt, B.counit_left, I.lam_c_eq_one] at h1
    exact h1

theorem grouplike_antipode_left (B : HopfAlgebraStruct K H) {g : H}
    (hg : isGrouplike B g) : B.antipode g * g = 1 := by
  have h := B.antipode_left g
  rw [hg.1, hg.2] at h
  simpa [mulMap_tmul] using h

theorem grouplike_antipode_right (B : HopfAlgebraStruct K H) {g : H}
    (hg : isGrouplike B g) : g * B.antipode g = 1 := by
  have h := B.antipode_right g
  rw [hg.1, hg.2] at h
  simpa [mulMap_tmul] using h

private theorem grouplike_antipode_grouplike (B : HopfAlgebraStruct K H) {g : H}
    (hg : isGrouplike B g) : isGrouplike B (B.antipode g) := by
  constructor
  · rw [comul_antipode, hg.1]; rfl
  · rw [counit_antipode, hg.2]

theorem grouplike_antipode_sq (B : HopfAlgebraStruct K H) {g : H}
    (hg : isGrouplike B g) : B.antipode (B.antipode g) = g := by
  have h1 : B.antipode g * B.antipode (B.antipode g) = 1 :=
    grouplike_antipode_right B (grouplike_antipode_grouplike B hg)
  calc B.antipode (B.antipode g)
      = 1 * B.antipode (B.antipode g) := (one_mul _).symm
    _ = (g * B.antipode g) * B.antipode (B.antipode g) := by rw [grouplike_antipode_right B hg]
    _ = g * (B.antipode g * B.antipode (B.antipode g)) := mul_assoc _ _ _
    _ = g := by rw [h1, mul_one]

private theorem grouplike_antipodeInv (B : HopfAlgebraStruct K H) {g : H}
    (hg : isGrouplike B g) : B.antipodeInv g = B.antipode g := by
  calc B.antipodeInv g
      = B.antipodeInv (B.antipode (B.antipode g)) := by rw [grouplike_antipode_sq B hg]
    _ = B.antipode g := B.antipode_left_inv _

theorem modChar_one (B : HopfAlgebraStruct K H) (I : IntegralData B) :
    I.modChar 1 = 1 := by
  have h := congrArg I.lam (I.c_mod 1)
  rw [mul_one, map_smul, I.lam_c_eq_one, smul_eq_mul, mul_one] at h
  exact h.symm

theorem modChar_mul (B : HopfAlgebraStruct K H) (I : IntegralData B) (x y : H) :
    I.modChar (x * y) = I.modChar x * I.modChar y := by
  have h1 : I.leftInt * (x * y) = (I.modChar x * I.modChar y) • I.leftInt := by
    rw [← mul_assoc, I.c_mod x, Algebra.smul_mul_assoc, I.c_mod y, smul_smul, mul_comm]
  rw [I.c_mod (x * y)] at h1
  have h2 := congrArg I.lam h1
  rw [map_smul, map_smul, I.lam_c_eq_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h2
  exact h2

/-- Key integral identity `(C1)`: $c_{(1)} \otimes x c_{(2)} = S(x) c_{(1)} \otimes c_{(2)}$. -/
private theorem c1_identity (B : HopfAlgebraStruct K H) (I : IntegralData B) (x : H) :
    ((mulLeftL x).lTensor H) (B.comul I.leftInt) =
      ((mulLeftL (B.antipode x)).rTensor H) (B.comul I.leftInt) := by
  let F : TensorProduct K H H →ₗ[K] TensorProduct K H H :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b =>
              tensorMul K H (B.antipode a ⊗ₜ[K] (1 : H)) (B.comul (b * I.leftInt))
            map_add' := fun b₁ b₂ => by simp [add_mul]
            map_smul' := fun r b => by simp [Algebra.smul_mul_assoc] }
        map_add' := fun a₁ a₂ =>
          LinearMap.ext fun b => by simp [TensorProduct.add_tmul]
        map_smul' := fun r a =>
          LinearMap.ext fun b => by
            change tensorMul K H (B.antipode (r • a) ⊗ₜ[K] (1 : H)) (B.comul (b * I.leftInt)) =
              r • tensorMul K H (B.antipode a ⊗ₜ[K] (1 : H)) (B.comul (b * I.leftInt))
            rw [map_smul, ← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply] }
  -- Evaluate F (Δ x) using b * c = ε(b) • c
  have hRHS : F (B.comul x) = ((mulLeftL (B.antipode x)).rTensor H) (B.comul I.leftInt) := by
    have hstep : ∀ t : TensorProduct K H H,
        F t = tensorMul K H
          (B.antipode ((TensorProduct.rid K H) ((B.counit.lTensor H) t)) ⊗ₜ[K] (1 : H))
          (B.comul I.leftInt) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change tensorMul K H (B.antipode a ⊗ₜ[K] (1 : H)) (B.comul (b * I.leftInt)) =
          tensorMul K H (B.antipode (B.counit b • a) ⊗ₜ[K] (1 : H)) (B.comul I.leftInt)
        rw [I.c_left_int b, map_smul, map_smul, map_smul, ← TensorProduct.smul_tmul',
          map_smul, LinearMap.smul_apply]
      | add p q hp hq =>
        simp [hp, hq, TensorProduct.add_tmul]
    rw [hstep, B.counit_right]
    have hmul : ∀ s : TensorProduct K H H,
        tensorMul K H (B.antipode x ⊗ₜ[K] (1 : H)) s =
          ((mulLeftL (B.antipode x)).rTensor H) s := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        change (B.antipode x * u) ⊗ₜ[K] ((1 : H) * v) = (B.antipode x * u) ⊗ₜ[K] v
        rw [one_mul]
      | add p q hp hq => simp [hp, hq]
    exact hmul (B.comul I.leftInt)
  -- Evaluate F (Δ x) using Δ(b * c) = Δ(b) · Δ(c) and coassociativity
  have hLHS : F (B.comul x) = ((mulLeftL x).lTensor H) (B.comul I.leftInt) := by
    let GL : TensorProduct K (TensorProduct K H H) H →ₗ[K] TensorProduct K H H :=
      TensorProduct.lift
        { toFun := fun u12 =>
            { toFun := fun u3 =>
                tensorMul K H (mulMap K H ((B.antipode.rTensor H) u12) ⊗ₜ[K] u3)
                  (B.comul I.leftInt)
              map_add' := fun a b => by simp [TensorProduct.tmul_add]
              map_smul' := fun r a => by simp [TensorProduct.tmul_smul] }
          map_add' := fun a b =>
            LinearMap.ext fun u3 => by simp [TensorProduct.add_tmul]
          map_smul' := fun r a =>
            LinearMap.ext fun u3 => by
              change tensorMul K H (mulMap K H ((B.antipode.rTensor H) (r • a)) ⊗ₜ[K] u3) (B.comul I.leftInt) =
                r • tensorMul K H (mulMap K H ((B.antipode.rTensor H) a) ⊗ₜ[K] u3) (B.comul I.leftInt)
              rw [map_smul, map_smul, ← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply] }
    let GR : TensorProduct K H (TensorProduct K H H) →ₗ[K] TensorProduct K H H :=
      TensorProduct.lift
        { toFun := fun u1 =>
            { toFun := fun u23 =>
                tensorMul K H (tensorMul K H (B.antipode u1 ⊗ₜ[K] (1 : H)) u23)
                  (B.comul I.leftInt)
              map_add' := fun a b => by simp
              map_smul' := fun r a => by simp }
          map_add' := fun a b =>
            LinearMap.ext fun u23 => by simp [TensorProduct.add_tmul]
          map_smul' := fun r a =>
            LinearMap.ext fun u23 => by
              change tensorMul K H (tensorMul K H (B.antipode (r • a) ⊗ₜ[K] (1 : H)) u23) (B.comul I.leftInt) =
                r • tensorMul K H (tensorMul K H (B.antipode a ⊗ₜ[K] (1 : H)) u23) (B.comul I.leftInt)
              rw [map_smul, ← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply] }
    have hGLR : ∀ U : TensorProduct K (TensorProduct K H H) H,
        GL U = GR (TensorProduct.assoc K H H H U) := by
      intro U
      induction U using TensorProduct.induction_on with
      | zero => simp
      | tmul u12 u3 =>
        induction u12 using TensorProduct.induction_on with
        | zero => simp
        | tmul u1 u2 =>
          change tensorMul K H ((B.antipode u1 * u2) ⊗ₜ[K] u3) (B.comul I.leftInt) =
            tensorMul K H ((B.antipode u1 * u2) ⊗ₜ[K] ((1 : H) * u3)) (B.comul I.leftInt)
          rw [one_mul]
        | add p q hp hq => simp [TensorProduct.add_tmul, hp, hq]
      | add p q hp hq => simp [hp, hq]
    have hF_GR : ∀ t : TensorProduct K H H, F t = GR ((B.comul.lTensor H) t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change tensorMul K H (B.antipode a ⊗ₜ[K] (1 : H)) (B.comul (b * I.leftInt)) =
          tensorMul K H (tensorMul K H (B.antipode a ⊗ₜ[K] (1 : H)) (B.comul b)) (B.comul I.leftInt)
        rw [B.comul_mul, tensorMul_assoc]
      | add p q hp hq => simp [hp, hq]
    have hGL_eval : ∀ t : TensorProduct K H H,
        GL ((B.comul.rTensor H) t) =
          tensorMul K H ((1 : H) ⊗ₜ[K] ((TensorProduct.lid K H) ((B.counit.rTensor H) t)))
            (B.comul I.leftInt) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change tensorMul K H (mulMap K H ((B.antipode.rTensor H) (B.comul a)) ⊗ₜ[K] b)
            (B.comul I.leftInt) =
          tensorMul K H ((1 : H) ⊗ₜ[K] (B.counit a • b)) (B.comul I.leftInt)
        rw [B.antipode_left, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
          ← TensorProduct.tmul_smul]
      | add p q hp hq => simp [hp, hq, TensorProduct.tmul_add]
    rw [hF_GR, ← B.coassoc, ← hGLR, hGL_eval, B.counit_left]
    have hmul : ∀ s : TensorProduct K H H,
        tensorMul K H ((1 : H) ⊗ₜ[K] x) s = ((mulLeftL x).lTensor H) s := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        change ((1 : H) * u) ⊗ₜ[K] (x * v) = u ⊗ₜ[K] (x * v)
        rw [one_mul]
      | add p q hp hq => simp [hp, hq]
    exact hmul (B.comul I.leftInt)
  exact hLHS.symm.trans hRHS

private theorem frob_dual_basis (B : HopfAlgebraStruct K H) (I : IntegralData B) (x : H) :
    hitRight B (I.lam.comp (mulLeftL (B.antipode x))) I.leftInt = x := by
  have h1 := congrArg (fun t => (TensorProduct.lid K H) ((I.lam.rTensor H) t))
    (c1_identity B I x)
  have hLHS : ∀ t : TensorProduct K H H,
      (TensorProduct.lid K H) ((I.lam.rTensor H) (((mulLeftL x).lTensor H) t)) =
        x * (TensorProduct.lid K H) ((I.lam.rTensor H) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      change I.lam u • (x * v) = x * (I.lam u • v)
      rw [Algebra.mul_smul_comm]
    | add p q hp hq => simp [hp, hq, mul_add]
  have hRHS : ∀ t : TensorProduct K H H,
      (TensorProduct.lid K H) ((I.lam.rTensor H) (((mulLeftL (B.antipode x)).rTensor H) t)) =
        (TensorProduct.lid K H) (((I.lam.comp (mulLeftL (B.antipode x))).rTensor H) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => rfl
    | add p q hp hq => simp [hp, hq]
  rw [hLHS, hRHS] at h1
  change x * hitRight B I.lam I.leftInt =
    hitRight B (I.lam.comp (mulLeftL (B.antipode x))) I.leftInt at h1
  rw [I.lam_right_coint, I.lam_c_eq_one, one_smul, mul_one] at h1
  exact h1.symm

theorem frobContraction_eq (B : HopfAlgebraStruct K H) (I : IntegralData B) (x : H) :
    frobContraction B I x = B.antipode x * I.comod := by
  have h1 := congrArg (fun t => (TensorProduct.rid K H) ((I.lam.lTensor H) t))
    (c1_identity B I x)
  have hLHS : ∀ t : TensorProduct K H H,
      (TensorProduct.rid K H) ((I.lam.lTensor H) (((mulLeftL x).lTensor H) t)) =
        (TensorProduct.rid K H) (((I.lam.comp (mulLeftL x)).lTensor H) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => rfl
    | add p q hp hq => simp [hp, hq]
  have hRHS : ∀ t : TensorProduct K H H,
      (TensorProduct.rid K H) ((I.lam.lTensor H) (((mulLeftL (B.antipode x)).rTensor H) t)) =
        B.antipode x * (TensorProduct.rid K H) ((I.lam.lTensor H) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      change I.lam v • (B.antipode x * u) = B.antipode x * (I.lam v • u)
      rw [Algebra.mul_smul_comm]
    | add p q hp hq => simp [hp, hq, mul_add]
  rw [hLHS, hRHS] at h1
  change frobContraction B I x = B.antipode x * hitLeft B I.lam I.leftInt at h1
  rw [hitLeft_lam_leftInt] at h1
  exact h1

theorem lam_nondeg_left (B : HopfAlgebraStruct K H) (I : IntegralData B) (x : H)
    (hx : ∀ y : H, I.lam (x * y) = 0) : x = 0 := by
  have hzero : I.lam.comp (mulLeftL (B.antipode (B.antipodeInv x))) = 0 := by
    ext y
    change I.lam (B.antipode (B.antipodeInv x) * y) = 0
    rw [B.antipode_right_inv]
    exact hx y
  have h := frob_dual_basis B I (B.antipodeInv x)
  rw [hzero] at h
  have hinv : B.antipodeInv x = 0 := by
    rw [← h]
    change (TensorProduct.lid K H) (((0 : H →ₗ[K] K).rTensor H) (B.comul I.leftInt)) = 0
    simp
  calc x = B.antipode (B.antipodeInv x) := (B.antipode_right_inv x).symm
    _ = B.antipode 0 := by rw [hinv]
    _ = 0 := map_zero _

/-- Key cointegral identity `(I2)`: $y_{(1)} \lambda(x y_{(2)}) = S(x_{(1)}) \lambda(x_{(2)} y) a$. -/
private theorem coint_I2 (B : HopfAlgebraStruct K H) (I : IntegralData B) (x y : H) :
    hitLeft B (I.lam.comp (mulLeftL x)) y =
      B.antipode (hitLeft B (I.lam.comp (mulRightL y)) x) * I.comod := by
  let F : TensorProduct K H H →ₗ[K] H :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b => B.antipode a * hitLeft B I.lam (b * y)
            map_add' := fun b₁ b₂ => by simp [add_mul, mul_add]
            map_smul' := fun r b => by simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm] }
        map_add' := fun a₁ a₂ => LinearMap.ext fun b => by simp [add_mul]
        map_smul' := fun r a => LinearMap.ext fun b => by simp [Algebra.smul_mul_assoc] }
  -- Evaluate F (Δ x) via lam_comod: hitLeft B I.lam (b * y) = I.lam (b * y) • a
  have hRHS : F (B.comul x) = B.antipode (hitLeft B (I.lam.comp (mulRightL y)) x) * I.comod := by
    have hstep : ∀ t : TensorProduct K H H,
        F t = B.antipode ((TensorProduct.rid K H) (((I.lam.comp (mulRightL y)).lTensor H) t)) *
          I.comod := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change B.antipode a * hitLeft B I.lam (b * y) =
          B.antipode (I.lam (b * y) • a) * I.comod
        rw [I.lam_comod, map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      | add p q hp hq => simp [hp, hq, add_mul]
    exact hstep (B.comul x)
  -- Evaluate F (Δ x) via Δ(b * y) = Δ(b) · Δ(y) and coassociativity
  have hLHS : F (B.comul x) = hitLeft B (I.lam.comp (mulLeftL x)) y := by
    let GL : TensorProduct K (TensorProduct K H H) H →ₗ[K] H :=
      TensorProduct.lift
        { toFun := fun u12 =>
            { toFun := fun u3 =>
                mulMap K H ((B.antipode.rTensor H) u12) * hitLeft B (I.lam.comp (mulLeftL u3)) y
              map_add' := fun a b => by
                have hadd : mulLeftL (K := K) (a + b) = mulLeftL (K := K) a + mulLeftL (K := K) b := by
                  ext z; exact add_mul a b z
                change mulMap K H ((B.antipode.rTensor H) u12) *
                    (TensorProduct.rid K H) (((I.lam.comp (mulLeftL (K := K) (a + b))).lTensor H) (B.comul y)) =
                  mulMap K H ((B.antipode.rTensor H) u12) *
                    (TensorProduct.rid K H) (((I.lam.comp (mulLeftL (K := K) a)).lTensor H) (B.comul y)) +
                  mulMap K H ((B.antipode.rTensor H) u12) *
                    (TensorProduct.rid K H) (((I.lam.comp (mulLeftL (K := K) b)).lTensor H) (B.comul y))
                rw [hadd, LinearMap.comp_add, LinearMap.lTensor_add, LinearMap.add_apply, map_add, mul_add]
              map_smul' := fun r a => by
                have hsmul : mulLeftL (K := K) (r • a) = r • mulLeftL (K := K) a := by
                  ext z; exact Algebra.smul_mul_assoc r a z
                change mulMap K H ((B.antipode.rTensor H) u12) *
                    (TensorProduct.rid K H) (((I.lam.comp (mulLeftL (K := K) (r • a))).lTensor H) (B.comul y)) =
                  r • (mulMap K H ((B.antipode.rTensor H) u12) *
                    (TensorProduct.rid K H) (((I.lam.comp (mulLeftL (K := K) a)).lTensor H) (B.comul y)))
                rw [hsmul, LinearMap.comp_smul, LinearMap.lTensor_smul, LinearMap.smul_apply,
                  map_smul, Algebra.mul_smul_comm] }
          map_add' := fun a b => LinearMap.ext fun u3 => by simp [add_mul]
          map_smul' := fun r a => LinearMap.ext fun u3 => by simp [Algebra.smul_mul_assoc] }
    let GR : TensorProduct K H (TensorProduct K H H) →ₗ[K] H :=
      TensorProduct.lift
        { toFun := fun u1 =>
            { toFun := fun u23 =>
                B.antipode u1 *
                  (TensorProduct.rid K H) ((I.lam.lTensor H) (tensorMul K H u23 (B.comul y)))
              map_add' := fun a b => by simp [mul_add]
              map_smul' := fun r a => by simp [Algebra.mul_smul_comm] }
          map_add' := fun a b => LinearMap.ext fun u23 => by simp [add_mul]
          map_smul' := fun r a => LinearMap.ext fun u23 => by simp [Algebra.smul_mul_assoc] }
    have hGLR : ∀ U : TensorProduct K (TensorProduct K H H) H,
        GL U = GR (TensorProduct.assoc K H H H U) := by
      intro U
      induction U using TensorProduct.induction_on with
      | zero => simp
      | tmul u12 u3 =>
        induction u12 using TensorProduct.induction_on with
        | zero => simp
        | tmul u1 u2 =>
          have hinner : ∀ s : TensorProduct K H H,
              (B.antipode u1 * u2) *
                (TensorProduct.rid K H) (((I.lam.comp (mulLeftL u3)).lTensor H) s) =
              B.antipode u1 *
                (TensorProduct.rid K H) ((I.lam.lTensor H) (tensorMul K H (u2 ⊗ₜ[K] u3) s)) := by
            intro s
            induction s using TensorProduct.induction_on with
            | zero => simp
            | tmul y1 y2 =>
              change (B.antipode u1 * u2) * (I.lam (u3 * y2) • y1) =
                B.antipode u1 * (I.lam (u3 * y2) • (u2 * y1))
              rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm, mul_assoc]
            | add p q hp hq => simp [hp, hq, mul_add]
          exact hinner (B.comul y)
        | add p q hp hq => simp [TensorProduct.add_tmul, hp, hq]
      | add p q hp hq => simp [hp, hq]
    have hF_GR : ∀ t : TensorProduct K H H, F t = GR ((B.comul.lTensor H) t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change B.antipode a * (TensorProduct.rid K H) ((I.lam.lTensor H) (B.comul (b * y))) =
          B.antipode a * (TensorProduct.rid K H) ((I.lam.lTensor H)
            (tensorMul K H (B.comul b) (B.comul y)))
        rw [B.comul_mul]
      | add p q hp hq => simp [hp, hq]
    have hGL_eval : ∀ t : TensorProduct K H H,
        GL ((B.comul.rTensor H) t) =
          hitLeft B (I.lam.comp (mulLeftL ((TensorProduct.lid K H) ((B.counit.rTensor H) t)))) y := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero =>
        have hz : mulLeftL (K := K) (0 : H) = 0 := by ext z; exact zero_mul z
        simp [hz, hitLeft]
      | tmul a b =>
        change mulMap K H ((B.antipode.rTensor H) (B.comul a)) *
            hitLeft B (I.lam.comp (mulLeftL b)) y =
          hitLeft B (I.lam.comp (mulLeftL (B.counit a • b))) y
        rw [B.antipode_left, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul]
        have hsmul : mulLeftL (K := K) (B.counit a • b) = B.counit a • mulLeftL (K := K) b := by
          ext z; exact Algebra.smul_mul_assoc (B.counit a) b z
        change B.counit a • hitLeft B (I.lam.comp (mulLeftL (K := K) b)) y =
          (TensorProduct.rid K H) (((I.lam.comp (mulLeftL (K := K) (B.counit a • b))).lTensor H) (B.comul y))
        rw [hsmul, LinearMap.comp_smul, LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul]
        rfl
      | add p q hp hq =>
        have hadd : ∀ u v : H,
            hitLeft B (I.lam.comp (mulLeftL (u + v))) y =
              hitLeft B (I.lam.comp (mulLeftL u)) y + hitLeft B (I.lam.comp (mulLeftL v)) y := by
          intro u v
          have hml : mulLeftL (K := K) (u + v) = mulLeftL (K := K) u + mulLeftL (K := K) v := by
            ext z; exact add_mul u v z
          change (TensorProduct.rid K H) (((I.lam.comp (mulLeftL (K := K) (u + v))).lTensor H) (B.comul y)) = _
          rw [hml, LinearMap.comp_add, LinearMap.lTensor_add, LinearMap.add_apply, map_add]
          rfl
        rw [map_add, map_add, hp, hq, map_add, map_add, hadd]
    rw [hF_GR, ← B.coassoc, ← hGLR, hGL_eval, B.counit_left]
  exact hLHS.symm.trans hRHS

private theorem c_hitLeft_mulRight (B : HopfAlgebraStruct K H) (I : IntegralData B) (y : H) :
    hitLeft B (I.lam.comp (mulRightL y)) I.leftInt =
      I.comod * B.antipodeInv (hitLeft B I.modChar y) := by
  have h1 := coint_I2 B I I.leftInt y
  have hmod : I.lam.comp (mulLeftL I.leftInt) = I.modChar := by
    ext z
    change I.lam (I.leftInt * z) = I.modChar z
    rw [I.c_mod, map_smul, I.lam_c_eq_one, smul_eq_mul, mul_one]
  rw [hmod] at h1
  have h2 := congrArg (fun z => B.antipodeInv (z * B.antipode I.comod)) h1
  have hga := comod_grouplike B I
  rw [mul_assoc, grouplike_antipode_right B hga, mul_one, B.antipode_left_inv] at h2
  rw [antipodeInv_mul, B.antipode_left_inv] at h2
  exact h2.symm

private theorem lam_mul_twist (B : HopfAlgebraStruct K H) (I : IntegralData B) (x y : H) :
    I.lam (x * y) =
      I.lam (B.antipode x * I.comod * B.antipodeInv (hitLeft B I.modChar y)) := by
  have haux : ∀ t : TensorProduct K H H,
      I.lam ((TensorProduct.lid K H) (((I.lam.comp (mulLeftL (B.antipode x))).rTensor H) t) * y) =
        I.lam (B.antipode x *
          (TensorProduct.rid K H) (((I.lam.comp (mulRightL y)).lTensor H) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      change I.lam ((I.lam (B.antipode x * u) • v) * y) =
        I.lam (B.antipode x * (I.lam (v * y) • u))
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, mul_comm]
    | add p q hp hq => simp [hp, hq, add_mul, mul_add]
  have h1 := haux (B.comul I.leftInt)
  change I.lam (hitRight B (I.lam.comp (mulLeftL (B.antipode x))) I.leftInt * y) =
    I.lam (B.antipode x * hitLeft B (I.lam.comp (mulRightL y)) I.leftInt) at h1
  rw [frob_dual_basis, c_hitLeft_mulRight, ← mul_assoc] at h1
  exact h1

private theorem lam_antipode_comod (B : HopfAlgebraStruct K H) (I : IntegralData B) (x : H) :
    I.lam x = I.lam (B.antipode x * I.comod) := by
  have h := lam_mul_twist B I x 1
  rw [mul_one, hitLeft_one, modChar_one B I, one_smul, antipodeInv_one, mul_one] at h
  exact h

theorem lam_nondeg_right (B : HopfAlgebraStruct K H) (I : IntegralData B) (x : H)
    (hx : ∀ y : H, I.lam (y * x) = 0) : x = 0 := by
  have hga := comod_grouplike B I
  have hS : ∀ u : H, I.lam (B.antipode x * u) = 0 := by
    intro u
    let y : H := B.antipodeInv (u * B.antipode I.comod)
    have h1 := lam_antipode_comod B I (y * x)
    rw [hx y, antipode_mul, mul_assoc] at h1
    have hy : B.antipode y * I.comod = u := by
      dsimp only [y]
      rw [B.antipode_right_inv, mul_assoc, grouplike_antipode_left B hga, mul_one]
    rw [hy] at h1
    exact h1.symm
  have hSx : B.antipode x = 0 := lam_nondeg_left B I (B.antipode x) hS
  calc x = B.antipodeInv (B.antipode x) := (B.antipode_left_inv x).symm
    _ = B.antipodeInv 0 := by rw [hSx]
    _ = 0 := map_zero _

/-! ### Section 4: Part 2 — Nakayama Formulas, Radford's $S^4$, and ENO Intertwining -/

theorem nakayama_two (B : HopfAlgebraStruct K H) (I : IntegralData B) (u v : H) :
    I.lam (u * v) =
      I.lam (v * (B.antipode I.comod *
        B.antipode (B.antipode (hitLeft B (I.modChar.comp B.antipode) u)) * I.comod)) := by
  have hγ1 := modChar_one B I
  have hγm := modChar_mul B I
  have hga := comod_grouplike B I
  have hgsa := grouplike_antipode_grouplike B hga
  let γinv : H →ₗ[K] K := I.modChar.comp B.antipode
  have hγinv1 : γinv 1 = 1 := by
    change I.modChar (B.antipode 1) = 1
    rw [antipode_one, hγ1]
  have hγinvm : ∀ a b : H, γinv (a * b) = γinv a * γinv b := by
    intro a b
    change I.modChar (B.antipode (a * b)) = I.modChar (B.antipode a) * I.modChar (B.antipode b)
    rw [antipode_mul, hγm, mul_comm]
  have h1 : I.lam (u * v) =
      I.lam (hitLeft B I.modChar v * (B.antipode I.comod * B.antipode (B.antipode u) * I.comod)) := by
    rw [lam_mul_twist B I u v, lam_antipode_comod B I]
    congr 1
    rw [antipode_mul, antipode_mul, B.antipode_right_inv]
    simp only [mul_assoc]
  have h2 : I.lam (hitLeft B I.modChar v * (B.antipode I.comod * B.antipode (B.antipode u) * I.comod)) =
      I.lam (hitLeft B γinv
        (hitLeft B I.modChar v * (B.antipode I.comod * B.antipode (B.antipode u) * I.comod))) := by
    rw [lam_hitLeft, hγinv1, one_mul]
  rw [h1, h2]
  rw [hitLeft_mul_of_alg B γinv hγinvm, hitLeft_mul_of_alg B γinv hγinvm,
    hitLeft_mul_of_alg B γinv hγinvm]
  rw [hitLeft_antipode_inv_cancel B I.modChar hγ1 hγm v]
  rw [← antipode_sq_hitLeft B I.modChar hγ1 hγm u]
  have hSa : hitLeft B γinv (B.antipode I.comod) = γinv (B.antipode I.comod) • B.antipode I.comod := by
    change (TensorProduct.rid K H) ((γinv.lTensor H) (B.comul (B.antipode I.comod))) = _
    rw [hgsa.1]; rfl
  have ha : hitLeft B γinv I.comod = γinv I.comod • I.comod := by
    change (TensorProduct.rid K H) ((γinv.lTensor H) (B.comul I.comod)) = _
    rw [hga.1]; rfl
  rw [hSa, ha]
  have hscal : γinv (B.antipode I.comod) * γinv I.comod = 1 := by
    rw [← hγinvm, grouplike_antipode_left B hga, hγinv1]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm (γinv I.comod),
    hscal, one_smul]

theorem nakayama_one (B : HopfAlgebraStruct K H) (I : IntegralData B) (u v : H) :
    I.lam (u * v) =
      I.lam (v * B.antipodeInv (B.antipodeInv
        (hitRight B (I.modChar.comp B.antipode) u))) := by
  have hγ1 := modChar_one B I
  have hγm := modChar_mul B I
  have hga := comod_grouplike B I
  have hstep : ∀ z : H, I.lam (hitRight B I.modChar (B.antipode (B.antipode z)) * v) = I.lam (v * z) := by
    intro z
    have h1 : I.lam (v * z) = I.lam (B.antipode z * (B.antipode v * I.comod)) := by
      rw [lam_antipode_comod B I (v * z), antipode_mul, mul_assoc]
    have h2 : I.lam (B.antipode z * (B.antipode v * I.comod)) =
        I.modChar I.comod * I.lam (B.antipode (B.antipode z) *
          hitRight B (I.modChar.comp B.antipode) v) := by
      rw [lam_mul_twist B I (B.antipode z) (B.antipode v * I.comod)]
      rw [hitLeft_mul_of_alg B I.modChar hγm]
      have ha : hitLeft B I.modChar I.comod = I.modChar I.comod • I.comod := by
        change (TensorProduct.rid K H) ((I.modChar.lTensor H) (B.comul I.comod)) = _
        rw [hga.1]; rfl
      rw [ha, Algebra.mul_smul_comm, map_smul, antipodeInv_mul,
        grouplike_antipodeInv B hga, antipodeInv_hitLeft B I.modChar (B.antipode v),
        B.antipode_left_inv]
      rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
      congr 2
      rw [mul_assoc, ← mul_assoc I.comod (B.antipode I.comod),
        grouplike_antipode_right B hga, one_mul]
    have h3 : I.lam (hitRight B I.modChar (B.antipode (B.antipode z) *
          hitRight B (I.modChar.comp B.antipode) v)) =
        I.modChar I.comod * I.lam (B.antipode (B.antipode z) *
          hitRight B (I.modChar.comp B.antipode) v) :=
      lam_hitRight B I I.modChar _
    rw [hitRight_mul_of_alg B I.modChar hγm,
      hitRight_inv_cancel B I.modChar hγ1 hγm v] at h3
    rw [h3, ← h2, ← h1]
  let z : H := B.antipodeInv (B.antipodeInv (hitRight B (I.modChar.comp B.antipode) u))
  have hz := hstep z
  dsimp only [z] at hz
  rw [B.antipode_right_inv, B.antipode_right_inv,
    hitRight_inv_cancel B I.modChar hγ1 hγm u] at hz
  exact hz

private theorem enoTwist_eq (B : HopfAlgebraStruct K H) (I : IntegralData B) (h : H) :
    enoTwist B I.modChar h =
      B.antipode I.comod * B.antipode (B.antipode h) * I.comod := by
  have hγ1 := modChar_one B I
  have hγm := modChar_mul B I
  have hdiff : ∀ u : H,
      B.antipodeInv (B.antipodeInv (hitRight B (I.modChar.comp B.antipode) u)) =
        B.antipode I.comod * B.antipode (B.antipode (hitLeft B (I.modChar.comp B.antipode) u)) *
          I.comod := by
    intro u
    apply sub_eq_zero.mp
    apply lam_nondeg_right B I
    intro v
    rw [mul_sub, map_sub, ← nakayama_one B I u v, ← nakayama_two B I u v, sub_self]
  have h1 := hdiff (hitLeft B I.modChar h)
  rw [hitLeft_antipode_inv_cancel B I.modChar hγ1 hγm h] at h1
  exact h1

theorem eno_intertwine (B : HopfAlgebraStruct K H) (I : IntegralData B) (h : H) :
    B.antipode I.comod * B.antipode (B.antipode h) =
      enoTwist B I.modChar h * B.antipode I.comod := by
  have hga := comod_grouplike B I
  rw [enoTwist_eq B I h, mul_assoc, grouplike_antipode_right B hga, mul_one]

theorem radford_S4 (B : HopfAlgebraStruct K H) (I : IntegralData B) (h : H) :
    B.antipode (B.antipode (B.antipode (B.antipode h))) =
      I.comod * hitRight B (I.modChar.comp B.antipode) (hitLeft B I.modChar h) *
        B.antipode I.comod := by
  have hga := comod_grouplike B I
  have hgsa := grouplike_antipode_grouplike B hga

  have hLHS : B.antipode (B.antipode (enoTwist B I.modChar h)) =
      hitRight B (I.modChar.comp B.antipode) (hitLeft B I.modChar h) := by
    change B.antipode (B.antipode (B.antipodeInv (B.antipodeInv
      (hitRight B (I.modChar.comp B.antipode) (hitLeft B I.modChar h))))) = _
    rw [B.antipode_right_inv, B.antipode_right_inv]
  have h2 := congrArg (fun x => B.antipode (B.antipode x)) (enoTwist_eq B I h)
  rw [hLHS, antipode_sq_mul, antipode_sq_mul,
    grouplike_antipode_sq B hgsa, grouplike_antipode_sq B hga] at h2
  calc B.antipode (B.antipode (B.antipode (B.antipode h)))
      = (I.comod * B.antipode I.comod) * B.antipode (B.antipode (B.antipode (B.antipode h))) *
          (I.comod * B.antipode I.comod) := by
        rw [grouplike_antipode_right B hga, one_mul, mul_one]
    _ = I.comod * (B.antipode I.comod * B.antipode (B.antipode (B.antipode (B.antipode h))) *
          I.comod) * B.antipode I.comod := by simp only [mul_assoc]
    _ = I.comod * hitRight B (I.modChar.comp B.antipode) (hitLeft B I.modChar h) *
          B.antipode I.comod := by rw [← h2]

/-! ### Section 5: Part 3 — Categorical Interpretation in $H$-mod -/

def canonicalMonoidalNatTrans (B : HopfAlgebraStruct K H) (I : IntegralData B) :
    MonoidalNatTrans B I.modChar where
  comp M := M.act (B.antipode I.comod)
  intertwine M h v := by
    rw [← M.act_mul, ← M.act_mul, eno_intertwine B I h]
  natural M N φ hφ v := (hφ (B.antipode I.comod) v).symm
  monoidal_tensor M N v w := by
    have hgsa := grouplike_antipode_grouplike B (comod_grouplike B I)
    change tensorAct B M N (B.comul (B.antipode I.comod)) (v ⊗ₜ[K] w) = _
    rw [hgsa.1]
    rfl
  monoidal_unit := by
    have hgsa := grouplike_antipode_grouplike B (comod_grouplike B I)
    change B.counit (B.antipode I.comod) • (1 : K) = (1 : K)
    rw [hgsa.2, one_smul]

private theorem grouplike_mul (B : HopfAlgebraStruct K H) {g₁ g₂ : H}
    (h₁ : isGrouplike B g₁) (h₂ : isGrouplike B g₂) : isGrouplike B (g₁ * g₂) := by
  constructor
  · rw [B.comul_mul, h₁.1, h₂.1]; rfl
  · rw [B.counit_mul, h₁.2, h₂.2, mul_one]

theorem classifyMonoidalNatTrans (B : HopfAlgebraStruct K H) (I : IntegralData B)
    (ψ : MonoidalNatTrans B I.modChar) :
    let g : H := ψ.comp (regMod B) (1 : H)
    (∀ (M : HMod B) (v : M.V), ψ.comp M v = M.act g v) ∧
    isGrouplike B g ∧
    (∀ h : H, g * B.antipode (B.antipode h) = enoTwist B I.modChar h * g) ∧
    (∃ z : H, isGrouplike B z ∧ (∀ h : H, z * h = h * z) ∧ g = z * B.antipode I.comod) := by
  intro g
  have hact : ∀ (M : HMod B) (v : M.V), ψ.comp M v = M.act g v := by
    intro M v
    let φ : (regMod B).V →ₗ[K] M.V :=
      { toFun := fun (h : H) => M.act h v
        map_add' := fun (h₁ h₂ : H) => by
          change M.act (h₁ + h₂) v = M.act h₁ v + M.act h₂ v
          rw [map_add, LinearMap.add_apply]
        map_smul' := fun r (h : H) => by
          change M.act (r • h) v = r • M.act h v
          rw [map_smul, LinearMap.smul_apply] }
    have hφ : ∀ h x, φ ((regMod B).act h x) = M.act h (φ x) := fun h x => M.act_mul h x v
    have hnat := ψ.natural (regMod B) M φ hφ (1 : H)
    change ψ.comp M (M.act 1 v) = M.act g v at hnat
    rwa [M.act_one] at hnat
  have hg_gl : isGrouplike B g := by
    constructor
    · let oneR : (regMod B).V := (1 : H)
      have hten := hact (tensorMod B (regMod B) (regMod B)) (oneR ⊗ₜ[K] oneR)
      rw [ψ.monoidal_tensor] at hten
      have hreg : ∀ t : TensorProduct K H H,
          tensorAct B (regMod B) (regMod B) t ((1 : H) ⊗ₜ[K] (1 : H)) = t := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp only [map_zero, LinearMap.zero_apply]; rfl
        | tmul a b =>
          change (a * 1) ⊗ₜ[K] (b * 1) = a ⊗ₜ[K] b
          rw [mul_one, mul_one]
        | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq]; rfl
      change g ⊗ₜ[K] g = tensorAct B (regMod B) (regMod B) (B.comul g) ((1 : H) ⊗ₜ[K] (1 : H))
        at hten
      rw [hreg] at hten
      exact hten.symm
    · have hu := hact (unitMod B) (1 : K)
      rw [ψ.monoidal_unit] at hu
      change (1 : K) = B.counit g • (1 : K) at hu
      rw [smul_eq_mul, mul_one] at hu
      exact hu.symm
  have hinter : ∀ h : H, g * B.antipode (B.antipode h) = enoTwist B I.modChar h * g := by
    intro h
    let oneR : (regMod B).V := (1 : H)
    have hi := ψ.intertwine (regMod B) h oneR
    rw [hact (regMod B) _] at hi
    change g * (B.antipode (B.antipode h) * 1) = enoTwist B I.modChar h * g at hi
    simpa only [mul_one] using hi
  have hga := comod_grouplike B I
  refine ⟨hact, hg_gl, hinter, g * I.comod, grouplike_mul B hg_gl hga, ?_, ?_⟩
  · intro h

    have h3 := hinter (B.antipodeInv (B.antipodeInv (I.comod * h * B.antipode I.comod)))
    rw [enoTwist_eq B I, B.antipode_right_inv, B.antipode_right_inv] at h3
    have h4 : B.antipode I.comod * (I.comod * h * B.antipode I.comod) * I.comod = h := by
      calc B.antipode I.comod * (I.comod * h * B.antipode I.comod) * I.comod
          = (B.antipode I.comod * I.comod) * h * (B.antipode I.comod * I.comod) := by
              simp only [mul_assoc]
        _ = h := by rw [grouplike_antipode_left B hga, one_mul, mul_one]
    rw [h4] at h3
    calc (g * I.comod) * h
        = (g * (I.comod * h * B.antipode I.comod)) * I.comod := by
            simp only [mul_assoc, grouplike_antipode_left B hga, mul_one]
      _ = (h * g) * I.comod := by rw [h3]
      _ = h * (g * I.comod) := mul_assoc _ _ _
  · rw [mul_assoc, grouplike_antipode_right B hga, mul_one]

end GeneralTheory

/-! ### Section 6: Part 4 — Sharpness Witness $\mathbb{Z}[\mathbb{Z}/2\mathbb{Z}]$ -/

section Z2Witness

private structure Z2Alg where
  c0 : ℤ
  c1 : ℤ

private theorem Z2Alg.ext {x y : Z2Alg} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) : x = y := by
  cases x; cases y; dsimp only at h0 h1; subst h0; subst h1; rfl

private def Z2e0 : Z2Alg := ⟨1, 0⟩
private def Z2e1 : Z2Alg := ⟨0, 1⟩

private instance : Ring Z2Alg where
  add x y := ⟨x.c0 + y.c0, x.c1 + y.c1⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.c0, -x.c1⟩
  sub x y := ⟨x.c0 - y.c0, x.c1 - y.c1⟩
  nsmul n x := ⟨(n : ℤ) * x.c0, (n : ℤ) * x.c1⟩
  zsmul n x := ⟨n * x.c0, n * x.c1⟩
  mul x y := ⟨x.c0 * y.c0 + x.c1 * y.c1, x.c0 * y.c1 + x.c1 * y.c0⟩
  one := ⟨1, 0⟩
  natCast n := ⟨(n : ℤ), 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc a b c := by
    apply Z2Alg.ext
    · exact add_assoc a.c0 b.c0 c.c0
    · exact add_assoc a.c1 b.c1 c.c1
  zero_add a := by
    apply Z2Alg.ext
    · exact zero_add a.c0
    · exact zero_add a.c1
  add_zero a := by
    apply Z2Alg.ext
    · exact add_zero a.c0
    · exact add_zero a.c1
  nsmul_zero x := by
    apply Z2Alg.ext
    · change ((0 : ℕ) : ℤ) * x.c0 = 0; simp
    · change ((0 : ℕ) : ℤ) * x.c1 = 0; simp
  nsmul_succ n x := by
    apply Z2Alg.ext
    · change ((n + 1 : ℕ) : ℤ) * x.c0 = (n : ℤ) * x.c0 + x.c0
      push_cast; rw [add_mul, one_mul]
    · change ((n + 1 : ℕ) : ℤ) * x.c1 = (n : ℤ) * x.c1 + x.c1
      push_cast; rw [add_mul, one_mul]
  zsmul_zero' x := by
    apply Z2Alg.ext
    · change (0 : ℤ) * x.c0 = 0; simp
    · change (0 : ℤ) * x.c1 = 0; simp
  zsmul_succ' n x := by
    apply Z2Alg.ext
    · change ((n.succ : ℕ) : ℤ) * x.c0 = (n : ℤ) * x.c0 + x.c0
      push_cast; rw [add_mul, one_mul]
    · change ((n.succ : ℕ) : ℤ) * x.c1 = (n : ℤ) * x.c1 + x.c1
      push_cast; rw [add_mul, one_mul]
  zsmul_neg' n x := by
    apply Z2Alg.ext
    · change (Int.negSucc n) * x.c0 = -(((n.succ : ℕ) : ℤ) * x.c0)
      rw [Int.negSucc_eq, neg_mul]; rfl
    · change (Int.negSucc n) * x.c1 = -(((n.succ : ℕ) : ℤ) * x.c1)
      rw [Int.negSucc_eq, neg_mul]; rfl
  neg_add_cancel a := by
    apply Z2Alg.ext
    · exact neg_add_cancel a.c0
    · exact neg_add_cancel a.c1
  add_comm a b := by
    apply Z2Alg.ext
    · exact add_comm a.c0 b.c0
    · exact add_comm a.c1 b.c1
  sub_eq_add_neg a b := by
    apply Z2Alg.ext
    · exact sub_eq_add_neg a.c0 b.c0
    · exact sub_eq_add_neg a.c1 b.c1
  left_distrib a b c := by
    apply Z2Alg.ext
    · change a.c0 * (b.c0 + c.c0) + a.c1 * (b.c1 + c.c1) =
        (a.c0 * b.c0 + a.c1 * b.c1) + (a.c0 * c.c0 + a.c1 * c.c1)
      simp only [mul_add, add_assoc, add_left_comm]
    · change a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) =
        (a.c0 * b.c1 + a.c1 * b.c0) + (a.c0 * c.c1 + a.c1 * c.c0)
      simp only [mul_add, add_assoc, add_left_comm]
  right_distrib a b c := by
    apply Z2Alg.ext
    · change (a.c0 + b.c0) * c.c0 + (a.c1 + b.c1) * c.c1 =
        (a.c0 * c.c0 + a.c1 * c.c1) + (b.c0 * c.c0 + b.c1 * c.c1)
      simp only [add_mul, add_assoc, add_left_comm]
    · change (a.c0 + b.c0) * c.c1 + (a.c1 + b.c1) * c.c0 =
        (a.c0 * c.c1 + a.c1 * c.c0) + (b.c0 * c.c1 + b.c1 * c.c0)
      simp only [add_mul, add_assoc, add_left_comm]
  zero_mul a := by
    apply Z2Alg.ext
    · change 0 * a.c0 + 0 * a.c1 = 0; simp
    · change 0 * a.c1 + 0 * a.c0 = 0; simp
  mul_zero a := by
    apply Z2Alg.ext
    · change a.c0 * 0 + a.c1 * 0 = 0; simp
    · change a.c0 * 0 + a.c1 * 0 = 0; simp
  mul_assoc a b c := by
    apply Z2Alg.ext
    · change (a.c0 * b.c0 + a.c1 * b.c1) * c.c0 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c1 =
        a.c0 * (b.c0 * c.c0 + b.c1 * c.c1) + a.c1 * (b.c0 * c.c1 + b.c1 * c.c0)
      simp only [mul_add, add_mul, mul_assoc]; omega
    · change (a.c0 * b.c0 + a.c1 * b.c1) * c.c1 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c1 * (b.c0 * c.c0 + b.c1 * c.c1)
      simp only [mul_add, add_mul, mul_assoc]; omega
  one_mul a := by
    apply Z2Alg.ext
    · change 1 * a.c0 + 0 * a.c1 = a.c0; simp
    · change 1 * a.c1 + 0 * a.c0 = a.c1; simp
  mul_one a := by
    apply Z2Alg.ext
    · change a.c0 * 1 + a.c1 * 0 = a.c0; simp
    · change a.c0 * 0 + a.c1 * 1 = a.c1; simp
  natCast_zero := by apply Z2Alg.ext <;> rfl
  natCast_succ n := by
    apply Z2Alg.ext
    · change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; push_cast; rfl
    · change (0 : ℤ) = 0 + 0; rfl
  intCast_ofNat n := by apply Z2Alg.ext <;> rfl
  intCast_negSucc n := by apply Z2Alg.ext <;> rfl

private theorem Z2_decomp (x : Z2Alg) : x = x.c0 • Z2e0 + x.c1 • Z2e1 := by
  apply Z2Alg.ext
  · change x.c0 = x.c0 * 1 + x.c1 * 0; simp
  · change x.c1 = x.c0 * 0 + x.c1 * 1; simp

private def Z2Comul : Z2Alg →ₗ[ℤ] TensorProduct ℤ Z2Alg Z2Alg where
  toFun x := x.c0 • (Z2e0 ⊗ₜ[ℤ] Z2e0) + x.c1 • (Z2e1 ⊗ₜ[ℤ] Z2e1)
  map_add' x y := by
    change (x.c0 + y.c0) • (Z2e0 ⊗ₜ[ℤ] Z2e0) + (x.c1 + y.c1) • (Z2e1 ⊗ₜ[ℤ] Z2e1) = _
    simp only [add_smul, add_assoc, add_left_comm]
  map_smul' r x := by
    change (r * x.c0) • (Z2e0 ⊗ₜ[ℤ] Z2e0) + (r * x.c1) • (Z2e1 ⊗ₜ[ℤ] Z2e1) =
      r • (x.c0 • (Z2e0 ⊗ₜ[ℤ] Z2e0) + x.c1 • (Z2e1 ⊗ₜ[ℤ] Z2e1))
    simp only [smul_add, smul_smul]

private def Z2Counit : Z2Alg →ₗ[ℤ] ℤ where
  toFun x := x.c0 + x.c1
  map_add' x y := by
    change (x.c0 + y.c0) + (x.c1 + y.c1) = (x.c0 + x.c1) + (y.c0 + y.c1)
    simp only [add_assoc, add_left_comm]
  map_smul' r x := by
    change r * x.c0 + r * x.c1 = r * (x.c0 + x.c1)
    exact (mul_add r x.c0 x.c1).symm

private def Z2Hopf : HopfAlgebraStruct ℤ Z2Alg where
  comul := Z2Comul
  counit := Z2Counit
  antipode := LinearMap.id
  antipodeInv := LinearMap.id
  coassoc x := by
    change (TensorProduct.assoc ℤ Z2Alg Z2Alg Z2Alg)
        ((Z2Comul.rTensor Z2Alg) (x.c0 • (Z2e0 ⊗ₜ[ℤ] Z2e0) + x.c1 • (Z2e1 ⊗ₜ[ℤ] Z2e1))) =
      (Z2Comul.lTensor Z2Alg) (x.c0 • (Z2e0 ⊗ₜ[ℤ] Z2e0) + x.c1 • (Z2e1 ⊗ₜ[ℤ] Z2e1))
    have h0 : Z2Comul Z2e0 = Z2e0 ⊗ₜ[ℤ] Z2e0 := by
      change (1 : ℤ) • (Z2e0 ⊗ₜ[ℤ] Z2e0) + (0 : ℤ) • (Z2e1 ⊗ₜ[ℤ] Z2e1) = _; simp
    have h1 : Z2Comul Z2e1 = Z2e1 ⊗ₜ[ℤ] Z2e1 := by
      change (0 : ℤ) • (Z2e0 ⊗ₜ[ℤ] Z2e0) + (1 : ℤ) • (Z2e1 ⊗ₜ[ℤ] Z2e1) = _; simp
    simp only [map_add, map_zsmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, h0, h1]
    erw [map_add, map_zsmul, map_zsmul]
    rfl
  counit_left x := by
    change (TensorProduct.lid ℤ Z2Alg)
      ((Z2Counit.rTensor Z2Alg) (x.c0 • (Z2e0 ⊗ₜ[ℤ] Z2e0) + x.c1 • (Z2e1 ⊗ₜ[ℤ] Z2e1))) = x
    have h0 : Z2Counit Z2e0 = 1 := rfl
    have h1 : Z2Counit Z2e1 = 1 := rfl
    simp only [map_add, map_zsmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, h0, h1, one_smul]
    exact (Z2_decomp x).symm
  counit_right x := by
    change (TensorProduct.rid ℤ Z2Alg)
      ((Z2Counit.lTensor Z2Alg) (x.c0 • (Z2e0 ⊗ₜ[ℤ] Z2e0) + x.c1 • (Z2e1 ⊗ₜ[ℤ] Z2e1))) = x
    have h0 : Z2Counit Z2e0 = 1 := rfl
    have h1 : Z2Counit Z2e1 = 1 := rfl
    simp only [map_add, map_zsmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, h0, h1, one_smul]
    exact (Z2_decomp x).symm
  comul_one := by
    change (1 : ℤ) • (Z2e0 ⊗ₜ[ℤ] Z2e0) + (0 : ℤ) • (Z2e1 ⊗ₜ[ℤ] Z2e1) = (1 : Z2Alg) ⊗ₜ[ℤ] (1 : Z2Alg)
    simp [Z2e0]; rfl
  comul_mul x y := by
    change (x.c0 * y.c0 + x.c1 * y.c1) • (Z2e0 ⊗ₜ[ℤ] Z2e0) +
        (x.c0 * y.c1 + x.c1 * y.c0) • (Z2e1 ⊗ₜ[ℤ] Z2e1) =
      tensorMul ℤ Z2Alg
        (x.c0 • (Z2e0 ⊗ₜ[ℤ] Z2e0) + x.c1 • (Z2e1 ⊗ₜ[ℤ] Z2e1))
        (y.c0 • (Z2e0 ⊗ₜ[ℤ] Z2e0) + y.c1 • (Z2e1 ⊗ₜ[ℤ] Z2e1))
    have hm00 : Z2e0 * Z2e0 = Z2e0 := rfl
    have hm01 : Z2e0 * Z2e1 = Z2e1 := rfl
    have hm10 : Z2e1 * Z2e0 = Z2e1 := rfl
    have hm11 : Z2e1 * Z2e1 = Z2e0 := rfl
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, tensorMul_tmul,
      hm00, hm01, hm10, hm11, smul_add, smul_smul, add_smul, mul_comm y.c0, mul_comm y.c1,
      add_assoc]
    congr 1
    rw [add_comm ((x.c1 * y.c1) • _), add_assoc, add_left_comm]
  counit_one := rfl
  counit_mul x y := by
    change (x.c0 * y.c0 + x.c1 * y.c1) + (x.c0 * y.c1 + x.c1 * y.c0) =
      (x.c0 + x.c1) * (y.c0 + y.c1)
    simp only [mul_add, add_mul, add_assoc, add_left_comm]
    rw [add_comm (x.c1 * y.c1)]
  antipode_left x := by
    change mulMap ℤ Z2Alg
      ((LinearMap.id.rTensor Z2Alg) (x.c0 • (Z2e0 ⊗ₜ[ℤ] Z2e0) + x.c1 • (Z2e1 ⊗ₜ[ℤ] Z2e1))) =
      ⟨x.c0 + x.c1, 0⟩
    have hm00 : Z2e0 * Z2e0 = Z2e0 := rfl
    have hm11 : Z2e1 * Z2e1 = Z2e0 := rfl
    simp only [map_add, map_zsmul, LinearMap.rTensor_tmul, LinearMap.id_apply, mulMap_tmul,
      hm00, hm11]
    apply Z2Alg.ext
    · change x.c0 * 1 + x.c1 * 1 = x.c0 + x.c1; simp
    · change x.c0 * 0 + x.c1 * 0 = 0; simp
  antipode_right x := by
    change mulMap ℤ Z2Alg
      ((LinearMap.id.lTensor Z2Alg) (x.c0 • (Z2e0 ⊗ₜ[ℤ] Z2e0) + x.c1 • (Z2e1 ⊗ₜ[ℤ] Z2e1))) =
      ⟨x.c0 + x.c1, 0⟩
    have hm00 : Z2e0 * Z2e0 = Z2e0 := rfl
    have hm11 : Z2e1 * Z2e1 = Z2e0 := rfl
    simp only [map_add, map_zsmul, LinearMap.lTensor_tmul, LinearMap.id_apply, mulMap_tmul,
      hm00, hm11]
    apply Z2Alg.ext
    · change x.c0 * 1 + x.c1 * 1 = x.c0 + x.c1; simp
    · change x.c0 * 0 + x.c1 * 0 = 0; simp
  antipode_left_inv _ := rfl
  antipode_right_inv _ := rfl

private def Z2Lam : Z2Alg →ₗ[ℤ] ℤ where
  toFun x := x.c0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def Z2Int : IntegralData Z2Hopf where
  lam := Z2Lam
  comod := 1
  leftInt := ⟨1, 1⟩
  modChar := Z2Counit
  lam_right_coint h := by
    change (TensorProduct.lid ℤ Z2Alg)
      ((Z2Lam.rTensor Z2Alg) (h.c0 • (Z2e0 ⊗ₜ[ℤ] Z2e0) + h.c1 • (Z2e1 ⊗ₜ[ℤ] Z2e1))) =
      h.c0 • (1 : Z2Alg)
    have h0 : Z2Lam Z2e0 = 1 := rfl
    have h1 : Z2Lam Z2e1 = 0 := rfl
    simp only [map_add, map_zsmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, h0, h1,
      one_smul, zero_smul, smul_zero, add_zero]
    rfl
  lam_comod h := by
    change (TensorProduct.rid ℤ Z2Alg)
      ((Z2Lam.lTensor Z2Alg) (h.c0 • (Z2e0 ⊗ₜ[ℤ] Z2e0) + h.c1 • (Z2e1 ⊗ₜ[ℤ] Z2e1))) =
      h.c0 • (1 : Z2Alg)
    have h0 : Z2Lam Z2e0 = 1 := rfl
    have h1 : Z2Lam Z2e1 = 0 := rfl
    simp only [map_add, map_zsmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, h0, h1,
      one_smul, zero_smul, smul_zero, add_zero]
    rfl
  c_left_int h := by
    apply Z2Alg.ext
    · change h.c0 * 1 + h.c1 * 1 = (h.c0 + h.c1) * 1; simp
    · change h.c0 * 1 + h.c1 * 1 = (h.c0 + h.c1) * 1; simp
  c_mod h := by
    apply Z2Alg.ext
    · change 1 * h.c0 + 1 * h.c1 = (h.c0 + h.c1) * 1; simp
    · change 1 * h.c1 + 1 * h.c0 = (h.c0 + h.c1) * 1; simp [add_comm]
  lam_c_eq_one := rfl

private def Z2Psi' : MonoidalNatTrans Z2Hopf Z2Int.modChar where
  comp M := M.act Z2e1
  intertwine M h v := by
    have heno : enoTwist Z2Hopf Z2Int.modChar h = h := by
      change hitRight Z2Hopf Z2Counit (hitLeft Z2Hopf Z2Counit h) = h
      have hL : hitLeft Z2Hopf Z2Counit h = h := Z2Hopf.counit_right h
      have hR : hitRight Z2Hopf Z2Counit h = h := Z2Hopf.counit_left h
      rw [hL, hR]
    rw [heno]
    change M.act Z2e1 (M.act h v) = M.act h (M.act Z2e1 v)
    rw [← M.act_mul, ← M.act_mul]
    have hcomm : Z2e1 * h = h * Z2e1 := by
      apply Z2Alg.ext
      · change 0 * h.c0 + 1 * h.c1 = h.c0 * 0 + h.c1 * 1; simp
      · change 0 * h.c1 + 1 * h.c0 = h.c0 * 1 + h.c1 * 0; simp
    rw [hcomm]
  natural M N φ hφ v := (hφ Z2e1 v).symm
  monoidal_tensor M N v w := by
    have h1 : Z2Hopf.comul Z2e1 = Z2e1 ⊗ₜ[ℤ] Z2e1 := by
      change (0 : ℤ) • (Z2e0 ⊗ₜ[ℤ] Z2e0) + (1 : ℤ) • (Z2e1 ⊗ₜ[ℤ] Z2e1) = _; simp
    exact congrArg (fun t => tensorAct Z2Hopf M N t _) h1
  monoidal_unit := by
    change (Z2Counit Z2e1) • (1 : ℤ) = (1 : ℤ)
    rfl

theorem part4_witness :
    ∃ (H : Type) (_ : Ring H) (_ : Algebra ℤ H)
      (B : HopfAlgebraStruct ℤ H) (I : IntegralData B)
      (ψ' : MonoidalNatTrans B I.modChar),
      I.comod = 1 ∧
      ψ'.comp (regMod B) (1 : H) ≠ B.antipode I.comod ∧
      ∃ h : H, hitLeft B I.lam h ≠ I.lam h • B.antipode (ψ'.comp (regMod B) (1 : H)) := by
  refine ⟨Z2Alg, inferInstance, inferInstance, Z2Hopf, Z2Int, Z2Psi', rfl, ?_, Z2e0, ?_⟩
  · intro heq
    have hc := congrArg Z2Alg.c1 heq
    exact absurd hc (by decide)
  · intro heq
    rw [Z2Int.lam_comod] at heq
    have hc := congrArg Z2Alg.c1 heq
    exact absurd hc (by decide)

end Z2Witness

/-! ### Section 7: Part 5 — Sweedler's 4-Dimensional Hopf Algebra $H_4$ over $\mathbb{Z}$ -/

section SweedlerWitness

private structure SweedlerAlg where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ

private theorem SweedlerAlg.ext {x y : SweedlerAlg}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; dsimp only at h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; rfl

private def Sb0 : SweedlerAlg := ⟨1, 0, 0, 0⟩
private def Sb1 : SweedlerAlg := ⟨0, 1, 0, 0⟩
private def Sb2 : SweedlerAlg := ⟨0, 0, 1, 0⟩
private def Sb3 : SweedlerAlg := ⟨0, 0, 0, 1⟩

private instance : Ring SweedlerAlg where
  add x y := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
  zero := ⟨0, 0, 0, 0⟩
  neg x := ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩
  sub x y := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩
  nsmul n x := ⟨(n : ℤ) * x.c0, (n : ℤ) * x.c1, (n : ℤ) * x.c2, (n : ℤ) * x.c3⟩
  zsmul n x := ⟨n * x.c0, n * x.c1, n * x.c2, n * x.c3⟩
  mul x y :=
    ⟨x.c0 * y.c0 + x.c1 * y.c1,
     x.c0 * y.c1 + x.c1 * y.c0,
     x.c0 * y.c2 + x.c1 * y.c3 + x.c2 * y.c0 - x.c3 * y.c1,
     x.c0 * y.c3 + x.c1 * y.c2 - x.c2 * y.c1 + x.c3 * y.c0⟩
  one := ⟨1, 0, 0, 0⟩
  natCast n := ⟨(n : ℤ), 0, 0, 0⟩
  intCast n := ⟨n, 0, 0, 0⟩
  add_assoc a b c := by
    apply SweedlerAlg.ext
    · exact add_assoc a.c0 b.c0 c.c0
    · exact add_assoc a.c1 b.c1 c.c1
    · exact add_assoc a.c2 b.c2 c.c2
    · exact add_assoc a.c3 b.c3 c.c3
  zero_add a := by
    apply SweedlerAlg.ext
    · exact zero_add a.c0
    · exact zero_add a.c1
    · exact zero_add a.c2
    · exact zero_add a.c3
  add_zero a := by
    apply SweedlerAlg.ext
    · exact add_zero a.c0
    · exact add_zero a.c1
    · exact add_zero a.c2
    · exact add_zero a.c3
  nsmul_zero x := by
    apply SweedlerAlg.ext
    · change ((0 : ℕ) : ℤ) * x.c0 = 0; simp
    · change ((0 : ℕ) : ℤ) * x.c1 = 0; simp
    · change ((0 : ℕ) : ℤ) * x.c2 = 0; simp
    · change ((0 : ℕ) : ℤ) * x.c3 = 0; simp
  nsmul_succ n x := by
    apply SweedlerAlg.ext
    · change ((n + 1 : ℕ) : ℤ) * x.c0 = (n : ℤ) * x.c0 + x.c0; push_cast; rw [add_mul, one_mul]
    · change ((n + 1 : ℕ) : ℤ) * x.c1 = (n : ℤ) * x.c1 + x.c1; push_cast; rw [add_mul, one_mul]
    · change ((n + 1 : ℕ) : ℤ) * x.c2 = (n : ℤ) * x.c2 + x.c2; push_cast; rw [add_mul, one_mul]
    · change ((n + 1 : ℕ) : ℤ) * x.c3 = (n : ℤ) * x.c3 + x.c3; push_cast; rw [add_mul, one_mul]
  zsmul_zero' x := by
    apply SweedlerAlg.ext
    · change (0 : ℤ) * x.c0 = 0; simp
    · change (0 : ℤ) * x.c1 = 0; simp
    · change (0 : ℤ) * x.c2 = 0; simp
    · change (0 : ℤ) * x.c3 = 0; simp
  zsmul_succ' n x := by
    apply SweedlerAlg.ext
    · change ((n.succ : ℕ) : ℤ) * x.c0 = (n : ℤ) * x.c0 + x.c0; push_cast; rw [add_mul, one_mul]
    · change ((n.succ : ℕ) : ℤ) * x.c1 = (n : ℤ) * x.c1 + x.c1; push_cast; rw [add_mul, one_mul]
    · change ((n.succ : ℕ) : ℤ) * x.c2 = (n : ℤ) * x.c2 + x.c2; push_cast; rw [add_mul, one_mul]
    · change ((n.succ : ℕ) : ℤ) * x.c3 = (n : ℤ) * x.c3 + x.c3; push_cast; rw [add_mul, one_mul]
  zsmul_neg' n x := by
    apply SweedlerAlg.ext
    · change (Int.negSucc n) * x.c0 = -(((n.succ : ℕ) : ℤ) * x.c0); rw [Int.negSucc_eq, neg_mul]; rfl
    · change (Int.negSucc n) * x.c1 = -(((n.succ : ℕ) : ℤ) * x.c1); rw [Int.negSucc_eq, neg_mul]; rfl
    · change (Int.negSucc n) * x.c2 = -(((n.succ : ℕ) : ℤ) * x.c2); rw [Int.negSucc_eq, neg_mul]; rfl
    · change (Int.negSucc n) * x.c3 = -(((n.succ : ℕ) : ℤ) * x.c3); rw [Int.negSucc_eq, neg_mul]; rfl
  neg_add_cancel a := by
    apply SweedlerAlg.ext
    · exact neg_add_cancel a.c0
    · exact neg_add_cancel a.c1
    · exact neg_add_cancel a.c2
    · exact neg_add_cancel a.c3
  add_comm a b := by
    apply SweedlerAlg.ext
    · exact add_comm a.c0 b.c0
    · exact add_comm a.c1 b.c1
    · exact add_comm a.c2 b.c2
    · exact add_comm a.c3 b.c3
  sub_eq_add_neg a b := by
    apply SweedlerAlg.ext
    · exact sub_eq_add_neg a.c0 b.c0
    · exact sub_eq_add_neg a.c1 b.c1
    · exact sub_eq_add_neg a.c2 b.c2
    · exact sub_eq_add_neg a.c3 b.c3
  left_distrib a b c := by
    apply SweedlerAlg.ext
    · change a.c0 * (b.c0 + c.c0) + a.c1 * (b.c1 + c.c1) =
        (a.c0 * b.c0 + a.c1 * b.c1) + (a.c0 * c.c0 + a.c1 * c.c1)
      simp only [mul_add, add_assoc, add_left_comm]
    · change a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) =
        (a.c0 * b.c1 + a.c1 * b.c0) + (a.c0 * c.c1 + a.c1 * c.c0)
      simp only [mul_add, add_assoc, add_left_comm]
    · change a.c0 * (b.c2 + c.c2) + a.c1 * (b.c3 + c.c3) + a.c2 * (b.c0 + c.c0) - a.c3 * (b.c1 + c.c1) =
        (a.c0 * b.c2 + a.c1 * b.c3 + a.c2 * b.c0 - a.c3 * b.c1) +
        (a.c0 * c.c2 + a.c1 * c.c3 + a.c2 * c.c0 - a.c3 * c.c1)
      simp only [mul_add, sub_eq_add_neg, neg_add, add_assoc, add_left_comm]
    · change a.c0 * (b.c3 + c.c3) + a.c1 * (b.c2 + c.c2) - a.c2 * (b.c1 + c.c1) + a.c3 * (b.c0 + c.c0) =
        (a.c0 * b.c3 + a.c1 * b.c2 - a.c2 * b.c1 + a.c3 * b.c0) +
        (a.c0 * c.c3 + a.c1 * c.c2 - a.c2 * c.c1 + a.c3 * c.c0)
      simp only [mul_add, sub_eq_add_neg, neg_add, add_assoc, add_left_comm]
  right_distrib a b c := by
    apply SweedlerAlg.ext
    · change (a.c0 + b.c0) * c.c0 + (a.c1 + b.c1) * c.c1 =
        (a.c0 * c.c0 + a.c1 * c.c1) + (b.c0 * c.c0 + b.c1 * c.c1)
      simp only [add_mul, add_assoc, add_left_comm]
    · change (a.c0 + b.c0) * c.c1 + (a.c1 + b.c1) * c.c0 =
        (a.c0 * c.c1 + a.c1 * c.c0) + (b.c0 * c.c1 + b.c1 * c.c0)
      simp only [add_mul, add_assoc, add_left_comm]
    · change (a.c0 + b.c0) * c.c2 + (a.c1 + b.c1) * c.c3 + (a.c2 + b.c2) * c.c0 - (a.c3 + b.c3) * c.c1 =
        (a.c0 * c.c2 + a.c1 * c.c3 + a.c2 * c.c0 - a.c3 * c.c1) +
        (b.c0 * c.c2 + b.c1 * c.c3 + b.c2 * c.c0 - b.c3 * c.c1)
      simp only [add_mul, sub_eq_add_neg, neg_add, add_assoc, add_left_comm]
    · change (a.c0 + b.c0) * c.c3 + (a.c1 + b.c1) * c.c2 - (a.c2 + b.c2) * c.c1 + (a.c3 + b.c3) * c.c0 =
        (a.c0 * c.c3 + a.c1 * c.c2 - a.c2 * c.c1 + a.c3 * c.c0) +
        (b.c0 * c.c3 + b.c1 * c.c2 - b.c2 * c.c1 + b.c3 * c.c0)
      simp only [add_mul, sub_eq_add_neg, neg_add, add_assoc, add_left_comm]
  zero_mul a := by
    apply SweedlerAlg.ext
    · change 0 * a.c0 + 0 * a.c1 = 0; simp
    · change 0 * a.c1 + 0 * a.c0 = 0; simp
    · change 0 * a.c2 + 0 * a.c3 + 0 * a.c0 - 0 * a.c1 = 0; simp
    · change 0 * a.c3 + 0 * a.c2 - 0 * a.c1 + 0 * a.c0 = 0; simp
  mul_zero a := by
    apply SweedlerAlg.ext
    · change a.c0 * 0 + a.c1 * 0 = 0; simp
    · change a.c0 * 0 + a.c1 * 0 = 0; simp
    · change a.c0 * 0 + a.c1 * 0 + a.c2 * 0 - a.c3 * 0 = 0; simp
    · change a.c0 * 0 + a.c1 * 0 - a.c2 * 0 + a.c3 * 0 = 0; simp
  mul_assoc a b c := by
    apply SweedlerAlg.ext
    · change (a.c0 * b.c0 + a.c1 * b.c1) * c.c0 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c1 =
        a.c0 * (b.c0 * c.c0 + b.c1 * c.c1) + a.c1 * (b.c0 * c.c1 + b.c1 * c.c0)
      simp only [mul_add, add_mul, mul_assoc]; omega
    · change (a.c0 * b.c0 + a.c1 * b.c1) * c.c1 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c1 * (b.c0 * c.c0 + b.c1 * c.c1)
      simp only [mul_add, add_mul, mul_assoc]; omega
    · change (a.c0 * b.c0 + a.c1 * b.c1) * c.c2 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c3 +
        (a.c0 * b.c2 + a.c1 * b.c3 + a.c2 * b.c0 - a.c3 * b.c1) * c.c0 -
        (a.c0 * b.c3 + a.c1 * b.c2 - a.c2 * b.c1 + a.c3 * b.c0) * c.c1 =
        a.c0 * (b.c0 * c.c2 + b.c1 * c.c3 + b.c2 * c.c0 - b.c3 * c.c1) +
        a.c1 * (b.c0 * c.c3 + b.c1 * c.c2 - b.c2 * c.c1 + b.c3 * c.c0) +
        a.c2 * (b.c0 * c.c0 + b.c1 * c.c1) -
        a.c3 * (b.c0 * c.c1 + b.c1 * c.c0)
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]; omega
    · change (a.c0 * b.c0 + a.c1 * b.c1) * c.c3 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c2 -
        (a.c0 * b.c2 + a.c1 * b.c3 + a.c2 * b.c0 - a.c3 * b.c1) * c.c1 +
        (a.c0 * b.c3 + a.c1 * b.c2 - a.c2 * b.c1 + a.c3 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c3 + b.c1 * c.c2 - b.c2 * c.c1 + b.c3 * c.c0) +
        a.c1 * (b.c0 * c.c2 + b.c1 * c.c3 + b.c2 * c.c0 - b.c3 * c.c1) -
        a.c2 * (b.c0 * c.c1 + b.c1 * c.c0) +
        a.c3 * (b.c0 * c.c0 + b.c1 * c.c1)
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]; omega
  one_mul a := by
    apply SweedlerAlg.ext
    · change 1 * a.c0 + 0 * a.c1 = a.c0; simp
    · change 1 * a.c1 + 0 * a.c0 = a.c1; simp
    · change 1 * a.c2 + 0 * a.c3 + 0 * a.c0 - 0 * a.c1 = a.c2; simp
    · change 1 * a.c3 + 0 * a.c2 - 0 * a.c1 + 0 * a.c0 = a.c3; simp
  mul_one a := by
    apply SweedlerAlg.ext
    · change a.c0 * 1 + a.c1 * 0 = a.c0; simp
    · change a.c0 * 0 + a.c1 * 1 = a.c1; simp
    · change a.c0 * 0 + a.c1 * 0 + a.c2 * 1 - a.c3 * 0 = a.c2; simp
    · change a.c0 * 0 + a.c1 * 0 - a.c2 * 0 + a.c3 * 1 = a.c3; simp
  natCast_zero := by apply SweedlerAlg.ext <;> rfl
  natCast_succ n := by
    apply SweedlerAlg.ext
    · change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; push_cast; rfl
    · change (0 : ℤ) = 0 + 0; rfl
    · change (0 : ℤ) = 0 + 0; rfl
    · change (0 : ℤ) = 0 + 0; rfl
  intCast_ofNat n := by apply SweedlerAlg.ext <;> rfl
  intCast_negSucc n := by apply SweedlerAlg.ext <;> rfl

private theorem Sw_decomp (x : SweedlerAlg) :
    x = x.c0 • Sb0 + x.c1 • Sb1 + x.c2 • Sb2 + x.c3 • Sb3 := by
  apply SweedlerAlg.ext
  · change x.c0 = x.c0 * 1 + x.c1 * 0 + x.c2 * 0 + x.c3 * 0; simp
  · change x.c1 = x.c0 * 0 + x.c1 * 1 + x.c2 * 0 + x.c3 * 0; simp
  · change x.c2 = x.c0 * 0 + x.c1 * 0 + x.c2 * 1 + x.c3 * 0; simp
  · change x.c3 = x.c0 * 0 + x.c1 * 0 + x.c2 * 0 + x.c3 * 1; simp

private def SwComul : SweedlerAlg →ₗ[ℤ] TensorProduct ℤ SweedlerAlg SweedlerAlg where
  toFun x :=
    x.c0 • (Sb0 ⊗ₜ[ℤ] Sb0) +
    x.c1 • (Sb1 ⊗ₜ[ℤ] Sb1) +
    x.c2 • (Sb2 ⊗ₜ[ℤ] Sb0 + Sb1 ⊗ₜ[ℤ] Sb2) +
    x.c3 • (Sb3 ⊗ₜ[ℤ] Sb1 + Sb0 ⊗ₜ[ℤ] Sb3)
  map_add' x y := by
    change (x.c0 + y.c0) • (Sb0 ⊗ₜ[ℤ] Sb0) + (x.c1 + y.c1) • (Sb1 ⊗ₜ[ℤ] Sb1) +
        (x.c2 + y.c2) • (Sb2 ⊗ₜ[ℤ] Sb0 + Sb1 ⊗ₜ[ℤ] Sb2) +
        (x.c3 + y.c3) • (Sb3 ⊗ₜ[ℤ] Sb1 + Sb0 ⊗ₜ[ℤ] Sb3) = _
    simp only [add_smul, add_assoc, add_left_comm]
  map_smul' r x := by
    change (r * x.c0) • (Sb0 ⊗ₜ[ℤ] Sb0) + (r * x.c1) • (Sb1 ⊗ₜ[ℤ] Sb1) +
        (r * x.c2) • (Sb2 ⊗ₜ[ℤ] Sb0 + Sb1 ⊗ₜ[ℤ] Sb2) +
        (r * x.c3) • (Sb3 ⊗ₜ[ℤ] Sb1 + Sb0 ⊗ₜ[ℤ] Sb3) =
      r • (x.c0 • (Sb0 ⊗ₜ[ℤ] Sb0) + x.c1 • (Sb1 ⊗ₜ[ℤ] Sb1) +
        x.c2 • (Sb2 ⊗ₜ[ℤ] Sb0 + Sb1 ⊗ₜ[ℤ] Sb2) + x.c3 • (Sb3 ⊗ₜ[ℤ] Sb1 + Sb0 ⊗ₜ[ℤ] Sb3))
    simp only [smul_add, smul_smul]

private theorem SwComul_b0 : SwComul Sb0 = Sb0 ⊗ₜ[ℤ] Sb0 := by
  change (1 : ℤ) • (Sb0 ⊗ₜ[ℤ] Sb0) + (0 : ℤ) • (Sb1 ⊗ₜ[ℤ] Sb1) +
    (0 : ℤ) • (Sb2 ⊗ₜ[ℤ] Sb0 + Sb1 ⊗ₜ[ℤ] Sb2) +
    (0 : ℤ) • (Sb3 ⊗ₜ[ℤ] Sb1 + Sb0 ⊗ₜ[ℤ] Sb3) = _
  simp

private theorem SwComul_b1 : SwComul Sb1 = Sb1 ⊗ₜ[ℤ] Sb1 := by
  change (0 : ℤ) • (Sb0 ⊗ₜ[ℤ] Sb0) + (1 : ℤ) • (Sb1 ⊗ₜ[ℤ] Sb1) +
    (0 : ℤ) • (Sb2 ⊗ₜ[ℤ] Sb0 + Sb1 ⊗ₜ[ℤ] Sb2) +
    (0 : ℤ) • (Sb3 ⊗ₜ[ℤ] Sb1 + Sb0 ⊗ₜ[ℤ] Sb3) = _
  simp

private theorem SwComul_b2 : SwComul Sb2 = Sb2 ⊗ₜ[ℤ] Sb0 + Sb1 ⊗ₜ[ℤ] Sb2 := by
  change (0 : ℤ) • (Sb0 ⊗ₜ[ℤ] Sb0) + (0 : ℤ) • (Sb1 ⊗ₜ[ℤ] Sb1) +
    (1 : ℤ) • (Sb2 ⊗ₜ[ℤ] Sb0 + Sb1 ⊗ₜ[ℤ] Sb2) +
    (0 : ℤ) • (Sb3 ⊗ₜ[ℤ] Sb1 + Sb0 ⊗ₜ[ℤ] Sb3) = _
  simp

private theorem SwComul_b3 : SwComul Sb3 = Sb3 ⊗ₜ[ℤ] Sb1 + Sb0 ⊗ₜ[ℤ] Sb3 := by
  change (0 : ℤ) • (Sb0 ⊗ₜ[ℤ] Sb0) + (0 : ℤ) • (Sb1 ⊗ₜ[ℤ] Sb1) +
    (0 : ℤ) • (Sb2 ⊗ₜ[ℤ] Sb0 + Sb1 ⊗ₜ[ℤ] Sb2) +
    (1 : ℤ) • (Sb3 ⊗ₜ[ℤ] Sb1 + Sb0 ⊗ₜ[ℤ] Sb3) = _
  simp

private def SwCounit : SweedlerAlg →ₗ[ℤ] ℤ where
  toFun x := x.c0 + x.c1
  map_add' x y := by
    change (x.c0 + y.c0) + (x.c1 + y.c1) = (x.c0 + x.c1) + (y.c0 + y.c1)
    simp only [add_assoc, add_left_comm]
  map_smul' r x := by
    change r * x.c0 + r * x.c1 = r * (x.c0 + x.c1)
    exact (mul_add r x.c0 x.c1).symm

private def SwAntipode : SweedlerAlg →ₗ[ℤ] SweedlerAlg where
  toFun x := ⟨x.c0, x.c1, x.c3, -x.c2⟩
  map_add' x y := by
    apply SweedlerAlg.ext
    · rfl
    · rfl
    · rfl
    · change -(x.c2 + y.c2) = -x.c2 + -y.c2; exact neg_add x.c2 y.c2
  map_smul' r x := by
    apply SweedlerAlg.ext
    · rfl
    · rfl
    · rfl
    · change -(r * x.c2) = r * (-x.c2); exact (mul_neg r x.c2).symm

private def SwAntipodeInv : SweedlerAlg →ₗ[ℤ] SweedlerAlg where
  toFun x := ⟨x.c0, x.c1, -x.c3, x.c2⟩
  map_add' x y := by
    apply SweedlerAlg.ext
    · rfl
    · rfl
    · change -(x.c3 + y.c3) = -x.c3 + -y.c3; exact neg_add x.c3 y.c3
    · rfl
  map_smul' r x := by
    apply SweedlerAlg.ext
    · rfl
    · rfl
    · change -(r * x.c3) = r * (-x.c3); exact (mul_neg r x.c3).symm
    · rfl

private theorem Sw_mul_basis :
    (Sb0 * Sb0 = Sb0) ∧ (Sb0 * Sb1 = Sb1) ∧ (Sb0 * Sb2 = Sb2) ∧ (Sb0 * Sb3 = Sb3) ∧
    (Sb1 * Sb0 = Sb1) ∧ (Sb1 * Sb1 = Sb0) ∧ (Sb1 * Sb2 = Sb3) ∧ (Sb1 * Sb3 = Sb2) ∧
    (Sb2 * Sb0 = Sb2) ∧ (Sb2 * Sb1 = -Sb3) ∧ (Sb2 * Sb2 = 0) ∧ (Sb2 * Sb3 = 0) ∧
    (Sb3 * Sb0 = Sb3) ∧ (Sb3 * Sb1 = -Sb2) ∧ (Sb3 * Sb2 = 0) ∧ (Sb3 * Sb3 = 0) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def SwHopf : HopfAlgebraStruct ℤ SweedlerAlg where
  comul := SwComul
  counit := SwCounit
  antipode := SwAntipode
  antipodeInv := SwAntipodeInv
  coassoc x := by
    have hc0 : (TensorProduct.assoc ℤ SweedlerAlg SweedlerAlg SweedlerAlg)
        ((SwComul.rTensor SweedlerAlg) (SwComul Sb0)) =
        (SwComul.lTensor SweedlerAlg) (SwComul Sb0) := by
      simp only [SwComul_b0, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]; rfl
    have hc1 : (TensorProduct.assoc ℤ SweedlerAlg SweedlerAlg SweedlerAlg)
        ((SwComul.rTensor SweedlerAlg) (SwComul Sb1)) =
        (SwComul.lTensor SweedlerAlg) (SwComul Sb1) := by
      simp only [SwComul_b1, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]; rfl
    have hc2 : (TensorProduct.assoc ℤ SweedlerAlg SweedlerAlg SweedlerAlg)
        ((SwComul.rTensor SweedlerAlg) (SwComul Sb2)) =
        (SwComul.lTensor SweedlerAlg) (SwComul Sb2) := by
      simp only [SwComul_b2, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        SwComul_b0, SwComul_b1, TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]
      erw [map_add, map_add]; rfl
    have hc3 : (TensorProduct.assoc ℤ SweedlerAlg SweedlerAlg SweedlerAlg)
        ((SwComul.rTensor SweedlerAlg) (SwComul Sb3)) =
        (SwComul.lTensor SweedlerAlg) (SwComul Sb3) := by
      simp only [SwComul_b3, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        SwComul_b0, SwComul_b1, TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]
      erw [map_add, map_add]; rfl
    let F : SweedlerAlg →ₗ[ℤ] TensorProduct ℤ SweedlerAlg (TensorProduct ℤ SweedlerAlg SweedlerAlg) :=
      (TensorProduct.assoc ℤ SweedlerAlg SweedlerAlg SweedlerAlg).toLinearMap.comp
        ((SwComul.rTensor SweedlerAlg).comp SwComul)
    let G : SweedlerAlg →ₗ[ℤ] TensorProduct ℤ SweedlerAlg (TensorProduct ℤ SweedlerAlg SweedlerAlg) :=
      (SwComul.lTensor SweedlerAlg).comp SwComul
    change F x = G x
    rw [Sw_decomp x, map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    have h0 : F Sb0 = G Sb0 := hc0
    have h1 : F Sb1 = G Sb1 := hc1
    have h2 : F Sb2 = G Sb2 := hc2
    have h3 : F Sb3 = G Sb3 := hc3
    rw [h0, h1, h2, h3]
  counit_left x := by
    have h0 : SwCounit Sb0 = 1 := rfl
    have h1 : SwCounit Sb1 = 1 := rfl
    have h2 : SwCounit Sb2 = 0 := rfl
    have h3 : SwCounit Sb3 = 0 := rfl
    change (TensorProduct.lid ℤ SweedlerAlg) ((SwCounit.rTensor SweedlerAlg) (SwComul x)) = x
    conv_lhs => rw [Sw_decomp x]
    simp only [map_add, map_zsmul, SwComul_b0, SwComul_b1, SwComul_b2, SwComul_b3,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, h0, h1, h2, h3,
      one_smul, zero_smul, zero_add]
    exact (Sw_decomp x).symm
  counit_right x := by
    have h0 : SwCounit Sb0 = 1 := rfl
    have h1 : SwCounit Sb1 = 1 := rfl
    have h2 : SwCounit Sb2 = 0 := rfl
    have h3 : SwCounit Sb3 = 0 := rfl
    change (TensorProduct.rid ℤ SweedlerAlg) ((SwCounit.lTensor SweedlerAlg) (SwComul x)) = x
    conv_lhs => rw [Sw_decomp x]
    simp only [map_add, map_zsmul, SwComul_b0, SwComul_b1, SwComul_b2, SwComul_b3,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, h0, h1, h2, h3,
      one_smul, zero_smul, add_zero]
    exact (Sw_decomp x).symm
  comul_one := SwComul_b0
  comul_mul x y := by
    have hbasis : ∀ a b : SweedlerAlg,
        (a = Sb0 ∨ a = Sb1 ∨ a = Sb2 ∨ a = Sb3) →
        (b = Sb0 ∨ b = Sb1 ∨ b = Sb2 ∨ b = Sb3) →
        SwComul (a * b) = tensorMul ℤ SweedlerAlg (SwComul a) (SwComul b) := by
      intro a b ha hb
      rcases Sw_mul_basis with ⟨m00, m01, m02, m03, m10, m11, m12, m13,
        m20, m21, m22, m23, m30, m31, m32, m33⟩
      rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [SwComul_b0, SwComul_b1, SwComul_b2, SwComul_b3,
        map_add, map_neg, map_zero, LinearMap.add_apply, tensorMul_tmul,
        m00, m01, m02, m03, m10, m11, m12, m13, m20, m21, m22, m23, m30, m31, m32, m33,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg, add_zero, zero_add, neg_add, add_neg_cancel, neg_add_cancel]
    have hlin : ∀ u v : SweedlerAlg,
        SwComul (u * v) = tensorMul ℤ SweedlerAlg (SwComul u) (SwComul v) := by
      intro u v
      rw [Sw_decomp u, Sw_decomp v]
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
        hbasis Sb0 Sb0 (Or.inl rfl) (Or.inl rfl),
        hbasis Sb0 Sb1 (Or.inl rfl) (Or.inr (Or.inl rfl)),
        hbasis Sb0 Sb2 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))),
        hbasis Sb0 Sb3 (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))),
        hbasis Sb1 Sb0 (Or.inr (Or.inl rfl)) (Or.inl rfl),
        hbasis Sb1 Sb1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)),
        hbasis Sb1 Sb2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))),
        hbasis Sb1 Sb3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))),
        hbasis Sb2 Sb0 (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl),
        hbasis Sb2 Sb1 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)),
        hbasis Sb2 Sb2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl))),
        hbasis Sb2 Sb3 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))),
        hbasis Sb3 Sb0 (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl),
        hbasis Sb3 Sb1 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)),
        hbasis Sb3 Sb2 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))),
        hbasis Sb3 Sb3 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl)))]
    exact hlin x y
  counit_one := rfl
  counit_mul x y := by
    change (x.c0 * y.c0 + x.c1 * y.c1) + (x.c0 * y.c1 + x.c1 * y.c0) =
      (x.c0 + x.c1) * (y.c0 + y.c1)
    simp only [mul_add, add_mul, add_assoc, add_left_comm]
    rw [add_comm (x.c1 * y.c1)]
  antipode_left x := by
    rcases Sw_mul_basis with ⟨m00, _, _, m03, _, m11, m12, _, _, m21, _, _, m30, _, _, _⟩
    have s0 : SwAntipode Sb0 = Sb0 := rfl
    have s1 : SwAntipode Sb1 = Sb1 := rfl
    have s2 : SwAntipode Sb2 = -Sb3 := rfl
    have s3 : SwAntipode Sb3 = Sb2 := rfl
    change mulMap ℤ SweedlerAlg ((SwAntipode.rTensor SweedlerAlg) (SwComul x)) =
      ⟨x.c0 + x.c1, 0, 0, 0⟩
    conv_lhs => rw [Sw_decomp x]
    simp only [map_add, map_zsmul, SwComul_b0, SwComul_b1, SwComul_b2, SwComul_b3,
      LinearMap.rTensor_tmul, mulMap_tmul, s0, s1, s2, s3, neg_mul,
      m00, m03, m11, m12, m21, m30, neg_add_cancel, smul_zero, add_zero]
    apply SweedlerAlg.ext
    · change x.c0 * 1 + x.c1 * 1 = x.c0 + x.c1; simp
    · change x.c0 * 0 + x.c1 * 0 = 0; simp
    · change x.c0 * 0 + x.c1 * 0 = 0; simp
    · change x.c0 * 0 + x.c1 * 0 = 0; simp
  antipode_right x := by
    rcases Sw_mul_basis with ⟨m00, _, m02, _, _, m11, _, m13, m20, _, _, _, _, m31, _, _⟩
    have s0 : SwAntipode Sb0 = Sb0 := rfl
    have s1 : SwAntipode Sb1 = Sb1 := rfl
    have s2 : SwAntipode Sb2 = -Sb3 := rfl
    have s3 : SwAntipode Sb3 = Sb2 := rfl
    change mulMap ℤ SweedlerAlg ((SwAntipode.lTensor SweedlerAlg) (SwComul x)) =
      ⟨x.c0 + x.c1, 0, 0, 0⟩
    conv_lhs => rw [Sw_decomp x]
    simp only [map_add, map_zsmul, SwComul_b0, SwComul_b1, SwComul_b2, SwComul_b3,
      LinearMap.lTensor_tmul, mulMap_tmul, s0, s1, s2, s3, mul_neg,
      m00, m02, m11, m13, m20, m31, add_neg_cancel, neg_add_cancel, smul_zero, add_zero]
    apply SweedlerAlg.ext
    · change x.c0 * 1 + x.c1 * 1 = x.c0 + x.c1; simp
    · change x.c0 * 0 + x.c1 * 0 = 0; simp
    · change x.c0 * 0 + x.c1 * 0 = 0; simp
    · change x.c0 * 0 + x.c1 * 0 = 0; simp
  antipode_left_inv x := by
    apply SweedlerAlg.ext
    · rfl
    · rfl
    · change -(-x.c2) = x.c2; exact neg_neg x.c2
    · rfl
  antipode_right_inv x := by
    apply SweedlerAlg.ext
    · rfl
    · rfl
    · rfl
    · change -(-x.c3) = x.c3; exact neg_neg x.c3

private def SwLam : SweedlerAlg →ₗ[ℤ] ℤ where
  toFun x := x.c2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def SwModChar : SweedlerAlg →ₗ[ℤ] ℤ where
  toFun x := x.c0 - x.c1
  map_add' x y := by
    change (x.c0 + y.c0) - (x.c1 + y.c1) = (x.c0 - x.c1) + (y.c0 - y.c1)
    simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm]
  map_smul' r x := by
    change r * x.c0 - r * x.c1 = r * (x.c0 - x.c1)
    exact (mul_sub r x.c0 x.c1).symm

private def SwInt : IntegralData SwHopf where
  lam := SwLam
  comod := Sb1
  leftInt := ⟨0, 0, 1, 1⟩
  modChar := SwModChar
  lam_right_coint h := by
    have l0 : SwLam Sb0 = 0 := rfl
    have l1 : SwLam Sb1 = 0 := rfl
    have l2 : SwLam Sb2 = 1 := rfl
    have l3 : SwLam Sb3 = 0 := rfl
    change (TensorProduct.lid ℤ SweedlerAlg) ((SwLam.rTensor SweedlerAlg) (SwComul h)) =
      h.c2 • (1 : SweedlerAlg)
    conv_lhs => rw [Sw_decomp h]
    simp only [map_add, map_zsmul, SwComul_b0, SwComul_b1, SwComul_b2, SwComul_b3,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, l0, l1, l2, l3,
      one_smul, zero_smul, smul_zero, add_zero, zero_add]
    rfl
  lam_comod h := by
    have l0 : SwLam Sb0 = 0 := rfl
    have l1 : SwLam Sb1 = 0 := rfl
    have l2 : SwLam Sb2 = 1 := rfl
    have l3 : SwLam Sb3 = 0 := rfl
    change (TensorProduct.rid ℤ SweedlerAlg) ((SwLam.lTensor SweedlerAlg) (SwComul h)) =
      h.c2 • Sb1
    conv_lhs => rw [Sw_decomp h]
    simp only [map_add, map_zsmul, SwComul_b0, SwComul_b1, SwComul_b2, SwComul_b3,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, l0, l1, l2, l3,
      one_smul, zero_smul, smul_zero, add_zero, zero_add]
  c_left_int h := by
    apply SweedlerAlg.ext
    · change h.c0 * 0 + h.c1 * 0 = (h.c0 + h.c1) * 0; simp
    · change h.c0 * 0 + h.c1 * 0 = (h.c0 + h.c1) * 0; simp
    · change h.c0 * 1 + h.c1 * 1 + h.c2 * 0 - h.c3 * 0 = (h.c0 + h.c1) * 1; simp
    · change h.c0 * 1 + h.c1 * 1 - h.c2 * 0 + h.c3 * 0 = (h.c0 + h.c1) * 1; simp
  c_mod h := by
    apply SweedlerAlg.ext
    · change 0 * h.c0 + 0 * h.c1 = (h.c0 - h.c1) * 0; simp
    · change 0 * h.c1 + 0 * h.c0 = (h.c0 - h.c1) * 0; simp
    · change 0 * h.c2 + 0 * h.c3 + 1 * h.c0 - 1 * h.c1 = (h.c0 - h.c1) * 1; simp
    · change 0 * h.c3 + 0 * h.c2 - 1 * h.c1 + 1 * h.c0 = (h.c0 - h.c1) * 1
      simp [sub_eq_add_neg, add_comm]
  lam_c_eq_one := rfl

theorem part5_witness :
    ∃ (H : Type) (_ : Ring H) (_ : Algebra ℤ H)
      (B : HopfAlgebraStruct ℤ H) (I : IntegralData B),
      I.comod ≠ 1 ∧
      (∃ h : H, I.modChar h ≠ B.counit h) ∧
      (∃ h : H, B.antipode (B.antipode h) ≠ h) ∧
      (∃ h : H, I.comod * h ≠ h * I.comod) := by
  refine ⟨SweedlerAlg, inferInstance, inferInstance, SwHopf, SwInt, ?_, ⟨Sb1, ?_⟩, ⟨Sb2, ?_⟩, ⟨Sb2, ?_⟩⟩
  · intro heq; exact absurd (congrArg SweedlerAlg.c1 heq) (by decide)
  · intro heq; exact absurd heq (by decide)
  · intro heq; exact absurd (congrArg SweedlerAlg.c2 heq) (by decide)
  · intro heq; exact absurd (congrArg SweedlerAlg.c3 heq) (by decide)

end SweedlerWitness

end OMA.S_mo_374401.Proof

/-! ### Section 8: Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_374401.main := by
  refine ⟨?_, OMA.S_mo_374401.Proof.part4_witness, OMA.S_mo_374401.Proof.part5_witness⟩
  intro K H _ _ _ B I
  have hga := OMA.S_mo_374401.Proof.comod_grouplike B I
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨hga, OMA.S_mo_374401.Proof.grouplike_antipode_left B hga,
      OMA.S_mo_374401.Proof.grouplike_antipode_right B hga,
      OMA.S_mo_374401.Proof.modChar_one B I,
      OMA.S_mo_374401.Proof.modChar_mul B I,
      OMA.S_mo_374401.Proof.lam_nondeg_right B I,
      OMA.S_mo_374401.Proof.lam_nondeg_left B I⟩
  · exact ⟨OMA.S_mo_374401.Proof.nakayama_one B I,
      OMA.S_mo_374401.Proof.nakayama_two B I,
      OMA.S_mo_374401.Proof.radford_S4 B I,
      OMA.S_mo_374401.Proof.eno_intertwine B I⟩
  · refine ⟨?_, OMA.S_mo_374401.Proof.classifyMonoidalNatTrans B I, ?_⟩
    · refine ⟨OMA.S_mo_374401.Proof.canonicalMonoidalNatTrans B I, fun _ _ => rfl,
        by change B.antipode I.comod * 1 = B.antipode I.comod; exact mul_one _, ?_⟩
      change B.antipode (B.antipode I.comod * 1) = I.comod
      rw [mul_one, OMA.S_mo_374401.Proof.grouplike_antipode_sq B hga]
    · refine ⟨OMA.S_mo_374401.Proof.hitLeft_lam_leftInt B I, ?_,
        OMA.S_mo_374401.Proof.frobContraction_eq B I⟩
      intro x hx
      have h1 := hx I.leftInt
      rw [OMA.S_mo_374401.Proof.hitLeft_lam_leftInt, I.lam_c_eq_one, one_smul] at h1
      exact h1.symm
