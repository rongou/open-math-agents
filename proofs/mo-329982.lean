import OMAStatements.S_mo_329982
import Mathlib

open OMA.S_mo_329982
open scoped TensorProduct
open TensorProduct

namespace OMA.P_mo_329982

theorem one : part1_pid_fg_projective_tensor_free := by
  classical
  intro R P _ _ _ _ _ _ _ _
  letI : Module.Flat R P := inferInstance
  letI : Module.IsTorsionFree R P := inferInstance
  letI : Module.Free R P := inferInstance
  exact ⟨R, inferInstance, inferInstance, Module.finrank R P,
    inferInstance, inferInstance, Module.finrank_pos,
    ⟨(TensorProduct.rid R P).trans (Module.finBasis R P).equivFun⟩⟩

theorem two : part2_tensor_rank_one_fg_projective := by
  classical
  intro R P Q _ _ _ _ _ ⟨ee⟩
  let e := ee.trans (LinearEquiv.funUnique (Fin 1) R R)
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (e.symm 1)
  let f : P →ₗ[R] (s → R) := LinearMap.pi fun i =>
    e.toLinearMap.comp ((TensorProduct.mk R P Q).flip i.val.2)
  let g : (s → R) →ₗ[R] P := Fintype.linearCombination R (fun i : s => i.val.1)
  let E : P ≃ₗ[R] P := (TensorProduct.rid R P).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl R P) e.symm ≪≫ₗ
    TensorProduct.leftComm R P P Q ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl R P) e ≪≫ₗ TensorProduct.rid R P
  have he (p : P) : g (f p) = E p := by
    simp only [E, LinearEquiv.trans_apply, TensorProduct.rid_symm_apply,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, hs, TensorProduct.tmul_sum,
      map_sum, TensorProduct.leftComm_tmul, TensorProduct.rid_tmul,
      g, Fintype.linearCombination_apply, f, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    exact Finset.sum_attach s (fun x : P × Q => e (p ⊗ₜ[R] x.2) • x.1)
  let g' := E.symm.toLinearMap.comp g
  have h : g'.comp f = LinearMap.id := by
    ext p
    simp [g', he]
  exact ⟨Module.Finite.of_surjective g' (fun p => ⟨f p, DFunLike.congr_fun h p⟩),
    Module.Projective.of_split f g' h⟩

theorem three : part3_domain_rank_divisibility := by
  classical
  intro R P Q _ _ _ _ _ _ d hd ⟨e⟩
  let K := FractionRing R
  have h := (AlgebraTensorModule.distribBaseChange R K P Q).symm.trans (e.baseChange R K _ _)
  have hh := h.finrank_eq
  have hr : Module.finrank K (K ⊗[R] (Fin d → R)) = d := by
    rw [Module.finrank_baseChange, Module.finrank_pi, Fintype.card_fin]
  rw [Module.finrank_tensorProduct, hr] at hh
  exact hh

theorem four : part4_higher_rank_comaximal_invertible := by
  classical
  intro R _ I J a h hmul ha
  have hc := Ideal.isCoprime_iff_sup_eq.mpr h
  obtain ⟨i, hi, j, hj, hij⟩ := Ideal.isCoprime_iff_exists.mp hc
  let A := I ⊓ J
  have hA : A = Ideal.span {a} := (Ideal.mul_eq_inf_of_isCoprime hc).symm.trans hmul
  let m : R →ₗ[R] A :=
    { toFun := fun r => ⟨r * a, by rw [hA]; exact Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (add_mul x y a)
      map_smul' := fun r x => Subtype.ext (mul_assoc r x a) }
  have mb : Function.Bijective m := by
    constructor
    · intro x y he
      have hh : (x-y)*a = 0 := by
        rw [sub_mul, sub_eq_zero]; exact congrArg Subtype.val he
      exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp ha _ hh)
    · intro x
      have hx : (x : R) ∈ Ideal.span {a} := hA ▸ x.property
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx
      exact ⟨r, Subtype.ext hr⟩
  let b := LinearEquiv.ofBijective m mb
  let f : I × J →ₗ[R] R × A :=
    { toFun := fun x => (x.1.val + x.2.val,
        ⟨j*x.1.val-i*x.2.val,
          ⟨I.sub_mem (I.mul_mem_left _ x.1.property) (I.mul_mem_right _ hi),
            J.sub_mem (J.mul_mem_right _ hj) (J.mul_mem_left _ x.2.property)⟩⟩)
      map_add' := by
        intro x y
        apply Prod.ext
        · change x.1.val+y.1.val+(x.2.val+y.2.val) = x.1.val+x.2.val+(y.1.val+y.2.val)
          ring
        · apply Subtype.ext
          simp
          ring
      map_smul' := by
        intro r x
        apply Prod.ext
        · change r*x.1.val+r*x.2.val = r*(x.1.val+x.2.val)
          ring
        · apply Subtype.ext
          simp
          ring }
  let g : R × A →ₗ[R] I × J :=
    { toFun := fun x => (⟨i*x.1+x.2.val, I.add_mem (I.mul_mem_right _ hi) x.2.property.1⟩,
        ⟨j*x.1-x.2.val, J.sub_mem (J.mul_mem_right _ hj) x.2.property.2⟩)
      map_add' := by intro x y; apply Prod.ext <;> apply Subtype.ext <;> simp <;> ring
      map_smul' := by intro r x; apply Prod.ext <;> apply Subtype.ext <;> simp <;> ring }
  let c : (I × J) ≃ₗ[R] (R × A) := LinearEquiv.ofLinearMap f g
    (by
      apply LinearMap.ext
      intro x
      apply Prod.ext
      · change i*x.1+x.2.val+(j*x.1-x.2.val) = x.1
        linear_combination x.1 * hij
      · apply Subtype.ext
        change j*(i*x.1+x.2.val)-i*(j*x.1-x.2.val) = x.2.val
        linear_combination x.2.val * hij)
    (by
      apply LinearMap.ext
      intro x
      apply Prod.ext
      · apply Subtype.ext
        change i*(x.1.val+x.2.val)+(j*x.1.val-i*x.2.val) = x.1.val
        linear_combination x.1.val * hij
      · apply Subtype.ext
        change j*(x.1.val+x.2.val)-(j*x.1.val-i*x.2.val) = x.2.val
        linear_combination x.2.val * hij)
  let u : I →ₗ[R] J →ₗ[R] A :=
    { toFun := fun x =>
        { toFun := fun y => ⟨x.val*y.val, ⟨I.mul_mem_right _ x.property, J.mul_mem_left _ y.property⟩⟩
          map_add' := by intro y z; apply Subtype.ext; simp [mul_add]
          map_smul' := by intro r y; apply Subtype.ext; simp; ring }
      map_add' := by intro x y; ext z; simp [add_mul]
      map_smul' := by intro r x; ext y; simp; ring }
  let pI : A →ₗ[R] I := Submodule.inclusion inf_le_left
  let pJ : A →ₗ[R] J := Submodule.inclusion inf_le_right
  let v : A →ₗ[R] I ⊗[R] J :=
    ((TensorProduct.mk R I J) ⟨i,hi⟩).comp pJ +
      ((TensorProduct.mk R I J).flip ⟨j,hj⟩).comp pI
  let t : I ⊗[R] J ≃ₗ[R] A := LinearEquiv.ofLinearMap (TensorProduct.lift u) v
    (by ext z; simp [u,v,pI,pJ]; change i*z.val+z.val*j = z.val; linear_combination z.val * hij)
    (by
      apply TensorProduct.ext'
      intro x y
      simp [u,v,pI,pJ]
      change (⟨i,hi⟩ : I) ⊗ₜ[R] (⟨x.val*y.val,_⟩ : J) +
        (⟨x.val*y.val,_⟩ : I) ⊗ₜ[R] (⟨j,hj⟩ : J) = _
      have h1 : (⟨x.val*y.val, J.mul_mem_left _ y.property⟩ : J) = x.val • y := rfl
      have h2 : (⟨x.val*y.val, I.mul_mem_right _ x.property⟩ : I) = y.val • x := Subtype.ext (mul_comm _ _)
      rw [h1, h2, ← smul_tmul x.val (⟨i,hi⟩ : I) y, smul_tmul y.val x (⟨j,hj⟩ : J)]
      have h3 : x.val • (⟨i,hi⟩ : I) = i • x := Subtype.ext (mul_comm _ _)
      have h4 : y.val • (⟨j,hj⟩ : J) = j • y := Subtype.ext (mul_comm _ _)
      rw [h3,h4, ← smul_tmul', tmul_smul, ← add_smul, hij, one_smul])
  let e := TensorProduct.prodLeft R R R I (R × J) ≪≫ₗ
    (TensorProduct.prodRight R R R R J).prodCongr (TensorProduct.prodRight R R I R J) ≪≫ₗ
    ((TensorProduct.lid R R).prodCongr (TensorProduct.lid R J)).prodCongr
      ((TensorProduct.rid R I).prodCongr t)
  let d1 := LinearEquiv.prodAssoc R R J (I × A)
  let d2 := (LinearEquiv.refl R R).prodCongr (LinearEquiv.prodAssoc R J I A).symm
  let d3 : (J × I) ≃ₗ[R] (R × A) := LinearEquiv.prodComm R J I ≪≫ₗ c
  let d4 := (LinearEquiv.refl R R).prodCongr (d3.prodCongr (LinearEquiv.refl R A))
  let d5 := (LinearEquiv.refl R R).prodCongr (LinearEquiv.prodAssoc R R A A)
  let d6 := (LinearEquiv.prodAssoc R R R (A × A)).symm
  let d7 := (LinearEquiv.refl R (R × R)).prodCongr (b.symm.prodCongr b.symm)
  let d8 := ((LinearEquiv.finTwoArrow R R).symm.prodCongr (LinearEquiv.finTwoArrow R R).symm)
  let d9 := (LinearEquiv.sumArrowLequivProdArrow (Fin 2) (Fin 2) R R).symm
  let d10 : (Fin 2 ⊕ Fin 2 → R) ≃ₗ[R] (Fin 4 → R) :=
    LinearEquiv.piCongrLeft R (fun _ : Fin 4 => R) finSumFinEquiv
  exact ⟨e ≪≫ₗ d1 ≪≫ₗ d2 ≪≫ₗ d4 ≪≫ₗ d5 ≪≫ₗ d6 ≪≫ₗ d7 ≪≫ₗ d8 ≪≫ₗ d9 ≪≫ₗ d10⟩

end OMA.P_mo_329982

theorem OMA.solution : type_of% @OMA.S_mo_329982.main :=
  ⟨OMA.P_mo_329982.one, OMA.P_mo_329982.two, OMA.P_mo_329982.three, OMA.P_mo_329982.four⟩
