import OMAStatements.S_mo_397431

open scoped TensorProduct

namespace OMA.S_mo_397431

universe u

section BasicHelpers

variable {k A M N P : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]

lemma LeftDModule.ext {d₁ d₂ : LeftDModule k A M}
    (h : ∀ D m, d₁.act D m = d₂.act D m) : d₁ = d₂ := by
  cases d₁
  cases d₂
  congr
  funext D m
  exact h D m

lemma LeftDModule.act_zero_right (dM : LeftDModule k A M) (D : Derivation k A A) :
    dM.act D 0 = 0 := by
  have h := dM.act_add_right D 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma LeftDModule.act_sub_right (dM : LeftDModule k A M) (D : Derivation k A A) (m₁ m₂ : M) :
    dM.act D (m₁ - m₂) = dM.act D m₁ - dM.act D m₂ := by
  have h := dM.act_add_right D (m₁ - m₂) m₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma DModuleHom.ext {dM : LeftDModule k A M} {dN : LeftDModule k A N}
    {f g : DModuleHom dM dN} (h : ∀ m, f.toLinearMap m = g.toLinearMap m) : f = g := by
  cases f
  cases g
  congr
  ext m
  exact h m

def DModuleHom.id (dM : LeftDModule k A M) : DModuleHom dM dM where
  toLinearMap := LinearMap.id
  map_act _ _ := rfl

def DModuleIso.symm {dM : LeftDModule k A M} {dN : LeftDModule k A N}
    (e : DModuleIso dM dN) : DModuleIso dN dM where
  toLinearEquiv := e.toLinearEquiv.symm
  map_act D n := by
    apply e.toLinearEquiv.injective
    rw [e.toLinearEquiv.apply_symm_apply, e.map_act, e.toLinearEquiv.apply_symm_apply]

def DModuleIso.trans {dM : LeftDModule k A M} {dN : LeftDModule k A N} {dP : LeftDModule k A P}
    (e₁ : DModuleIso dM dN) (e₂ : DModuleIso dN dP) : DModuleIso dM dP where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_act D m := by
    change e₂.toLinearEquiv (e₁.toLinearEquiv (dM.act D m)) =
      dP.act D (e₂.toLinearEquiv (e₁.toLinearEquiv m))
    rw [e₁.map_act, e₂.map_act]

end BasicHelpers

section Part1TensorAndInternalHom

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- Construct the Leibniz derivation action on `M ⊗[A] N` as an `AddMonoidHom`. -/
def tensorAct {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (dM : LeftDModule k A M) (dN : LeftDModule k A N) (D : Derivation k A A) :
    M ⊗[A] N →+ M ⊗[A] N :=
  TensorProduct.liftAddHom
    { toFun := fun m =>
        { toFun := fun n => dM.act D m ⊗ₜ[A] n + m ⊗ₜ[A] dN.act D n
          map_zero' := by simp [dN.act_zero_right]
          map_add' := fun n₁ n₂ => by
            simp only [dN.act_add_right, TensorProduct.tmul_add]
            abel }
      map_zero' := by
        ext n
        simp [dM.act_zero_right]
      map_add' := fun m₁ m₂ => by
        ext n
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply,
          dM.act_add_right, TensorProduct.add_tmul]
        abel }
    (fun a m n => by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, dM.leibniz, dN.leibniz,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul]
      abel)

lemma tensorAct_tmul {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (dM : LeftDModule k A M) (dN : LeftDModule k A N) (D : Derivation k A A) (m : M) (n : N) :
    tensorAct dM dN D (m ⊗ₜ[A] n) = dM.act D m ⊗ₜ[A] n + m ⊗ₜ[A] dN.act D n :=
  rfl

lemma existsUnique_leibnizTensor {M N : Type u}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (dM : LeftDModule k A M) (dN : LeftDModule k A N) :
    ∃! dT : LeftDModule k A (M ⊗[A] N), IsLeibnizTensor dM dN dT := by
  let dT : LeftDModule k A (M ⊗[A] N) :=
    { act := fun D x => tensorAct dM dN D x
      act_add_left := fun D₁ D₂ x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul m n =>
          simp only [tensorAct_tmul, dM.act_add_left, dN.act_add_left,
            TensorProduct.add_tmul, TensorProduct.tmul_add]
          abel
        | add x y ihx ihy =>
          simp only [map_add, ihx, ihy]
          abel
      act_smul_left := fun a D x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul m n =>
          simp only [tensorAct_tmul, dM.act_smul_left, dN.act_smul_left,
            TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
        | add x y ihx ihy =>
          simp only [map_add, ihx, ihy, smul_add]
      act_add_right := fun D x y => (tensorAct dM dN D).map_add x y
      leibniz := fun D a x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul m n =>
          rw [TensorProduct.smul_tmul', tensorAct_tmul, dM.leibniz,
            TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
            ← TensorProduct.smul_tmul', tensorAct_tmul, smul_add]
          abel
        | add x y ihx ihy =>
          simp only [smul_add, map_add, ihx, ihy]
          abel
      flat := fun D₁ D₂ x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul m n =>
          simp only [tensorAct_tmul, map_add, dM.flat, dN.flat,
            TensorProduct.sub_tmul, TensorProduct.tmul_sub]
          abel
        | add x y ihx ihy =>
          simp only [map_add, ihx, ihy]
          abel }
  refine ⟨dT, fun D m n => tensorAct_tmul dM dN D m n, fun dT' hdT' => ?_⟩
  apply LeftDModule.ext
  intro D x
  induction x using TensorProduct.induction_on with
  | zero => rw [dT'.act_zero_right, dT.act_zero_right]
  | tmul m n => exact hdT' D m n
  | add x y ihx ihy => rw [dT'.act_add_right, dT.act_add_right, ihx, ihy]

/-- Construct the commutator/adjoint derivation action on `N →ₗ[A] P`. -/
def internalHomAct {N P : Type u} [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
    (dN : LeftDModule k A N) (dP : LeftDModule k A P) (D : Derivation k A A) (f : N →ₗ[A] P) :
    N →ₗ[A] P where
  toFun n := dP.act D (f n) - f (dN.act D n)
  map_add' n₁ n₂ := by
    simp only [map_add, dP.act_add_right, dN.act_add_right]
    abel
  map_smul' a n := by
    simp only [map_smul, dP.leibniz, dN.leibniz, map_add, RingHom.id_apply, smul_sub]
    abel

lemma existsUnique_internalHom {N P : Type u}
    [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
    (dN : LeftDModule k A N) (dP : LeftDModule k A P) :
    ∃! dH : LeftDModule k A (N →ₗ[A] P), IsInternalHom dN dP dH := by
  let dH : LeftDModule k A (N →ₗ[A] P) :=
    { act := internalHomAct dN dP
      act_add_left := fun D₁ D₂ f => by
        ext n
        simp only [internalHomAct, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          dP.act_add_left, dN.act_add_left, map_add]
        abel
      act_smul_left := fun a D f => by
        ext n
        simp only [internalHomAct, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          dP.act_smul_left, dN.act_smul_left, map_smul, smul_sub]
      act_add_right := fun D f₁ f₂ => by
        ext n
        simp only [internalHomAct, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          dP.act_add_right]
        abel
      leibniz := fun D a f => by
        ext n
        simp only [internalHomAct, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          LinearMap.smul_apply, dP.leibniz, smul_sub]
        abel
      flat := fun D₁ D₂ f => by
        ext n
        simp only [internalHomAct, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
          dP.flat, dN.flat, dP.act_sub_right, map_sub]
        abel }
  refine ⟨dH, fun D f n => rfl, fun dH' hdH' => ?_⟩
  apply LeftDModule.ext
  intro D f
  ext n
  exact hdH' D f n

end Part1TensorAndInternalHom

section Part2Adjunction

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

lemma curry_iff_dModuleHom {M N P : Type u}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
    (dM : LeftDModule k A M) (dN : LeftDModule k A N) (dP : LeftDModule k A P)
    (dT : LeftDModule k A (M ⊗[A] N)) (dH : LeftDModule k A (N →ₗ[A] P))
    (hT : IsLeibnizTensor dM dN dT) (hH : IsInternalHom dN dP dH)
    (α : M ⊗[A] N →ₗ[A] P) :
    (∀ D x, α (dT.act D x) = dP.act D (α x)) ↔
    (∀ D m, TensorProduct.curry α (dM.act D m) = dH.act D (TensorProduct.curry α m)) := by
  constructor
  · intro hα D m
    ext n
    rw [TensorProduct.curry_apply, hH, TensorProduct.curry_apply, TensorProduct.curry_apply]
    have h := hα D (m ⊗ₜ[A] n)
    rw [hT, map_add] at h
    exact eq_sub_of_add_eq h
  · intro hcurry D x
    induction x using TensorProduct.induction_on with
    | zero => simp [dT.act_zero_right, dP.act_zero_right]
    | tmul m n =>
      rw [hT, map_add]
      have h := congrArg (fun g => g n) (hcurry D m)
      rw [TensorProduct.curry_apply, hH, TensorProduct.curry_apply, TensorProduct.curry_apply] at h
      rw [h, sub_add_cancel]
    | add x y ihx ihy =>
      rw [dT.act_add_right, map_add, map_add, dP.act_add_right, ihx, ihy]

def tensorHomEquiv {M N P : Type u}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
    (dM : LeftDModule k A M) (dN : LeftDModule k A N) (dP : LeftDModule k A P)
    (dT : LeftDModule k A (M ⊗[A] N)) (dH : LeftDModule k A (N →ₗ[A] P))
    (hT : IsLeibnizTensor dM dN dT) (hH : IsInternalHom dN dP dH) :
    DModuleHom dT dP ≃ DModuleHom dM dH where
  toFun α :=
    { toLinearMap := TensorProduct.curry α.toLinearMap
      map_act := (curry_iff_dModuleHom dM dN dP dT dH hT hH α.toLinearMap).mp α.map_act }
  invFun β :=
    { toLinearMap := TensorProduct.lift β.toLinearMap
      map_act := by
        refine (curry_iff_dModuleHom dM dN dP dT dH hT hH (TensorProduct.lift β.toLinearMap)).mpr ?_
        intro D m
        have hEq : TensorProduct.curry (TensorProduct.lift β.toLinearMap) = β.toLinearMap := by
          ext m' n'
          rfl
        rw [hEq]
        exact β.map_act D m }
  left_inv α := by
    apply DModuleHom.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => rfl
    | add x y ihx ihy => simp [map_add, ihx, ihy]
  right_inv β := by
    apply DModuleHom.ext
    intro m
    ext n
    rfl

end Part2Adjunction

section Part3UnitAndSections

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

lemma existsUnique_unitDModule :
    ∃! dO : LeftDModule k A A, IsUnitDModule dO := by
  let dO : LeftDModule k A A :=
    { act := fun D a => D a
      act_add_left := fun _ _ _ => rfl
      act_smul_left := fun _ _ _ => rfl
      act_add_right := fun D a b => D.map_add a b
      leibniz := fun D a b => by
        simp only [smul_eq_mul, D.leibniz]
        ring
      flat := fun D₁ D₂ a => Derivation.commutator_apply a }
  refine ⟨dO, fun _ _ => rfl, fun dO' hdO' => ?_⟩
  apply LeftDModule.ext
  intro D a
  exact hdO' D a

lemma horizontal_sections_equiv {N P : Type u}
    [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
    (dO : LeftDModule k A A) (dN : LeftDModule k A N) (dP : LeftDModule k A P)
    (dH : LeftDModule k A (N →ₗ[A] P))
    (hO : IsUnitDModule dO) (hH : IsInternalHom dN dP dH) :
    Nonempty (DModuleHom dO dH ≃ DModuleHom dN dP) := by
  refine ⟨{
    toFun := fun φ =>
      { toLinearMap := φ.toLinearMap 1
        map_act := fun D n => by
          have h1 := φ.map_act D 1
          rw [hO D 1, Derivation.map_one_eq_zero, map_zero] at h1
          have h2 := congrArg (fun g => g n) h1.symm
          rw [hH, LinearMap.zero_apply] at h2
          exact (sub_eq_zero.mp h2).symm }
    invFun := fun ψ =>
      { toLinearMap := LinearMap.toSpanSingleton A (N →ₗ[A] P) ψ.toLinearMap
        map_act := fun D a => by
          ext n
          rw [hO, hH]
          simp only [LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, dP.leibniz, ψ.map_act]
          abel }
    left_inv := fun φ => by
      apply DModuleHom.ext
      intro a
      simp only [LinearMap.toSpanSingleton_apply]
      rw [← map_smul, smul_eq_mul, mul_one]
    right_inv := fun ψ => by
      apply DModuleHom.ext
      intro n
      simp }⟩

def internalHomUnitIso {P : Type u} [AddCommGroup P] [Module A P]
    (dO : LeftDModule k A A) (dP : LeftDModule k A P)
    (dH : LeftDModule k A (A →ₗ[A] P))
    (hO : IsUnitDModule dO) (hH : IsInternalHom dO dP dH) :
    DModuleIso dH dP where
  toLinearEquiv := LinearMap.ringLmapEquivSelf A A P
  map_act D f := by
    change (dH.act D f) 1 = dP.act D (f 1)
    rw [hH, hO, Derivation.map_one_eq_zero, map_zero, sub_zero]

end Part3UnitAndSections

section Part4UniquenessAndTwistRefutation

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

lemma right_adjoint_unique {N P H' : Type u}
    [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
    [AddCommGroup H'] [Module A H']
    (dN : LeftDModule k A N) (dP : LeftDModule k A P)
    (dH : LeftDModule k A (N →ₗ[A] P)) (dH' : LeftDModule k A H')
    (hH : IsInternalHom dN dP dH)
    (hΦ_ex : ∃ Φ : ∀ (M : Type u) [AddCommGroup M] [Module A M]
          (dM : LeftDModule k A M) (dT : LeftDModule k A (M ⊗[A] N)),
          IsLeibnizTensor dM dN dT → (DModuleHom dT dP ≃ DModuleHom dM dH'),
      ∀ (M₁ M₂ : Type u) [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
          (dM₁ : LeftDModule k A M₁) (dM₂ : LeftDModule k A M₂)
          (dT₁ : LeftDModule k A (M₁ ⊗[A] N)) (dT₂ : LeftDModule k A (M₂ ⊗[A] N))
          (hT₁ : IsLeibnizTensor dM₁ dN dT₁) (hT₂ : IsLeibnizTensor dM₂ dN dT₂)
          (f : DModuleHom dM₁ dM₂) (α₁ : DModuleHom dT₁ dP) (α₂ : DModuleHom dT₂ dP),
          (∀ m₁ n, α₁.toLinearMap (m₁ ⊗ₜ[A] n) = α₂.toLinearMap (f.toLinearMap m₁ ⊗ₜ[A] n)) →
          ∀ m₁, (Φ M₁ dM₁ dT₁ hT₁ α₁).toLinearMap m₁ =
            (Φ M₂ dM₂ dT₂ hT₂ α₂).toLinearMap (f.toLinearMap m₁)) :
    Nonempty (DModuleIso dH' dH) := by
  obtain ⟨Φ, hΦ⟩ := hΦ_ex
  obtain ⟨dT_H, hT_H, -⟩ := existsUnique_leibnizTensor dH dN
  obtain ⟨dT_H', hT_H', -⟩ := existsUnique_leibnizTensor dH' dN
  let Ψ_H := tensorHomEquiv dH dN dP dT_H dH hT_H hH
  let Ψ_H' := tensorHomEquiv dH' dN dP dT_H' dH hT_H' hH
  let ε' : DModuleHom dT_H' dP := (Φ H' dH' dT_H' hT_H').symm (DModuleHom.id dH')
  let u : DModuleHom dH' dH := Ψ_H' ε'
  let ε : DModuleHom dT_H dP := Ψ_H.symm (DModuleHom.id dH)
  let v : DModuleHom dH dH' := Φ (N →ₗ[A] P) dH dT_H hT_H ε
  have hvu : ∀ h' : H', v.toLinearMap (u.toLinearMap h') = h' := by
    intro h'
    have hcomp : ∀ (x : H') (n : N),
        ε'.toLinearMap (x ⊗ₜ[A] n) = ε.toLinearMap (u.toLinearMap x ⊗ₜ[A] n) := by
      intro x n
      rfl
    have hnat := hΦ H' (N →ₗ[A] P) dH' dH dT_H' dT_H hT_H' hT_H u ε' ε hcomp h'
    have hleft : (Φ H' dH' dT_H' hT_H' ε').toLinearMap h' = h' := by
      change ((Φ H' dH' dT_H' hT_H') ((Φ H' dH' dT_H' hT_H').symm (DModuleHom.id dH'))).toLinearMap h' = h'
      rw [Equiv.apply_symm_apply]
      rfl
    exact hnat.symm.trans hleft
  let β : DModuleHom dT_H dP :=
    { toLinearMap := ε'.toLinearMap.comp (LinearMap.rTensor N v.toLinearMap)
      map_act := fun D x => by
        induction x using TensorProduct.induction_on with
        | zero => simp [dT_H.act_zero_right, dP.act_zero_right]
        | tmul h n =>
          rw [LinearMap.comp_apply, LinearMap.comp_apply, hT_H D h n, map_add,
            LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, v.map_act,
            ← hT_H' D (v.toLinearMap h) n, ε'.map_act, LinearMap.rTensor_tmul]
        | add x y ihx ihy =>
          simp only [dT_H.act_add_right, map_add, dP.act_add_right, ihx, ihy] }
  have hβ_eq : β = ε := by
    apply (Φ (N →ₗ[A] P) dH dT_H hT_H).injective
    apply DModuleHom.ext
    intro h
    have hcomp : ∀ (x : N →ₗ[A] P) (n : N),
        β.toLinearMap (x ⊗ₜ[A] n) = ε'.toLinearMap (v.toLinearMap x ⊗ₜ[A] n) := by
      intro x n
      rfl
    have hnat := hΦ (N →ₗ[A] P) H' dH dH' dT_H dT_H' hT_H hT_H' v β ε' hcomp h
    have hright : (Φ H' dH' dT_H' hT_H' ε').toLinearMap (v.toLinearMap h) = v.toLinearMap h := by
      change ((Φ H' dH' dT_H' hT_H') ((Φ H' dH' dT_H' hT_H').symm (DModuleHom.id dH'))).toLinearMap
        (v.toLinearMap h) = v.toLinearMap h
      rw [Equiv.apply_symm_apply]
      rfl
    exact hnat.trans hright
  have huv : ∀ h : N →ₗ[A] P, u.toLinearMap (v.toLinearMap h) = h := by
    intro h
    ext n
    change ε'.toLinearMap (v.toLinearMap h ⊗ₜ[A] n) = h n
    change β.toLinearMap (h ⊗ₜ[A] n) = h n
    rw [hβ_eq]
    rfl
  exact ⟨{
    toLinearEquiv := LinearEquiv.ofLinearMap u.toLinearMap v.toLinearMap
      (by ext h n; exact congrArg (fun f => f n) (huv h)) (by ext h'; exact hvu h')
    map_act := u.map_act }⟩

lemma twisted_internalHom_not_iso {L : Type u} [AddCommGroup L] [Module A L]
    (dO : LeftDModule k A A) (dL : LeftDModule k A L)
    (dH : LeftDModule k A (A →ₗ[A] A))
    (dLH : LeftDModule k A (L ⊗[A] (A →ₗ[A] A)))
    (hO : IsUnitDModule dO) (hH : IsInternalHom dO dO dH) (hLH : IsLeibnizTensor dL dH dLH)
    (hnot : IsEmpty (DModuleIso dL dO)) :
    IsEmpty (DModuleIso dLH dH) := by
  refine ⟨fun e => hnot.false ?_⟩
  let eHO : DModuleIso dH dO := internalHomUnitIso dO dO dH hO hH
  let eOH : DModuleIso dO dH := eHO.symm
  let eL_LH : DModuleIso dL dLH :=
    { toLinearEquiv := (TensorProduct.rid A L).symm.trans
        (TensorProduct.congr (LinearEquiv.refl A L) eOH.toLinearEquiv)
      map_act := fun D l => by
        change dL.act D l ⊗ₜ[A] eOH.toLinearEquiv 1 =
          dLH.act D (l ⊗ₜ[A] eOH.toLinearEquiv 1)
        rw [hLH]
        have h1 : dH.act D (eOH.toLinearEquiv 1) = 0 := by
          rw [← eOH.map_act, hO, Derivation.map_one_eq_zero, map_zero]
        rw [h1, TensorProduct.tmul_zero, add_zero] }
  exact (eL_LH.trans e).trans eHO

end Part4UniquenessAndTwistRefutation

end OMA.S_mo_397431

theorem OMA.solution : type_of% @OMA.S_mo_397431.main :=
  fun _ _ _ _ _ =>
    ⟨fun _ _ _ _ _ _ dM dN => OMA.S_mo_397431.existsUnique_leibnizTensor dM dN,
     fun _ _ _ _ _ _ dN dP => OMA.S_mo_397431.existsUnique_internalHom dN dP,
     fun _ _ _ _ _ _ _ _ _ dM dN dP dT dH hT hH α =>
       OMA.S_mo_397431.curry_iff_dModuleHom dM dN dP dT dH hT hH α,
     OMA.S_mo_397431.existsUnique_unitDModule,
     fun _ _ _ _ _ _ dO dN dP dH hO hH =>
       OMA.S_mo_397431.horizontal_sections_equiv dO dN dP dH hO hH,
     fun _ _ _ dO dP dH hO hH =>
       ⟨OMA.S_mo_397431.internalHomUnitIso dO dP dH hO hH⟩,
     fun _ _ _ _ _ _ _ _ _ dN dP dH dH' hH hΦ =>
       OMA.S_mo_397431.right_adjoint_unique dN dP dH dH' hH hΦ,
     fun _ _ _ dO dL dH dLH hO hH hLH hnot =>
       OMA.S_mo_397431.twisted_internalHom_not_iso dO dL dH dLH hO hH hLH hnot⟩
