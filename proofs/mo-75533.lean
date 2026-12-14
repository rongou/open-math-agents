import OMAStatements.S_mo_75533
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

namespace OMA.P_mo_75533

open OMA.S_mo_75533
open scoped TensorProduct

section SymAlt2Proof

variable {V V' W W' : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']
  [AddCommGroup W] [Module ℚ W] [AddCommGroup W'] [Module ℚ W']

private lemma sym2Proj_add_alt2Proj (V : Type) [AddCommGroup V] [Module ℚ V] :
    sym2Proj V + alt2Proj V = LinearMap.id := by
  apply TensorProduct.ext'
  intro u v
  simp only [sym2Proj, alt2Proj, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]
  module

private lemma sym2Proj_idem (V : Type) [AddCommGroup V] [Module ℚ V] :
    (sym2Proj V).comp (sym2Proj V) = sym2Proj V := by
  apply TensorProduct.ext'
  intro u v
  simp only [sym2Proj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, map_smul, map_add]
  module

private lemma alt2Proj_idem (V : Type) [AddCommGroup V] [Module ℚ V] :
    (alt2Proj V).comp (alt2Proj V) = alt2Proj V := by
  apply TensorProduct.ext'
  intro u v
  simp only [alt2Proj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, map_smul, map_sub]
  module

private lemma sym2Proj_comp_alt2Proj (V : Type) [AddCommGroup V] [Module ℚ V] :
    (sym2Proj V).comp (alt2Proj V) = 0 := by
  apply TensorProduct.ext'
  intro u v
  simp only [sym2Proj, alt2Proj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.comm_tmul, map_smul, map_sub]
  module

private lemma alt2Proj_comp_sym2Proj (V : Type) [AddCommGroup V] [Module ℚ V] :
    (alt2Proj V).comp (sym2Proj V) = 0 := by
  apply TensorProduct.ext'
  intro u v
  simp only [sym2Proj, alt2Proj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.comm_tmul, map_smul, map_add]
  module

private lemma sym2Proj_on_mem (x : Sym2Sub V) : sym2Proj V x.1 = x.1 := by
  rcases x.2 with ⟨t, ht⟩
  rw [← ht]
  exact LinearMap.congr_fun (sym2Proj_idem V) t

private lemma alt2Proj_on_mem (x : Alt2Sub V) : alt2Proj V x.1 = x.1 := by
  rcases x.2 with ⟨t, ht⟩
  rw [← ht]
  exact LinearMap.congr_fun (alt2Proj_idem V) t

private lemma sym2Proj_on_alt2 (x : Alt2Sub V) : sym2Proj V x.1 = 0 := by
  rcases x.2 with ⟨t, ht⟩
  rw [← ht]
  exact LinearMap.congr_fun (sym2Proj_comp_alt2Proj V) t

private lemma alt2Proj_on_sym2 (x : Sym2Sub V) : alt2Proj V x.1 = 0 := by
  rcases x.2 with ⟨t, ht⟩
  rw [← ht]
  exact LinearMap.congr_fun (alt2Proj_comp_sym2Proj V) t

private noncomputable def toSym2 (V : Type) [AddCommGroup V] [Module ℚ V] :
    V ⊗[ℚ] V →ₗ[ℚ] Sym2Sub V :=
  LinearMap.codRestrict (Sym2Sub V) (sym2Proj V) fun t => ⟨t, rfl⟩

private noncomputable def toAlt2 (V : Type) [AddCommGroup V] [Module ℚ V] :
    V ⊗[ℚ] V →ₗ[ℚ] Alt2Sub V :=
  LinearMap.codRestrict (Alt2Sub V) (alt2Proj V) fun t => ⟨t, rfl⟩

private lemma toSym2_comp_subtype (V : Type) [AddCommGroup V] [Module ℚ V] :
    (toSym2 V).comp (Sym2Sub V).subtype = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact sym2Proj_on_mem x

private lemma toAlt2_comp_subtype (V : Type) [AddCommGroup V] [Module ℚ V] :
    (toAlt2 V).comp (Alt2Sub V).subtype = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact alt2Proj_on_mem x

private lemma toSym2_comp_alt2Subtype (V : Type) [AddCommGroup V] [Module ℚ V] :
    (toSym2 V).comp (Alt2Sub V).subtype = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact sym2Proj_on_alt2 x

private lemma toAlt2_comp_sym2Subtype (V : Type) [AddCommGroup V] [Module ℚ V] :
    (toAlt2 V).comp (Sym2Sub V).subtype = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact alt2Proj_on_sym2 x

private lemma toSym2_natural (f : V →ₗ[ℚ] V') :
    (toSym2 V').comp (TensorProduct.map f f) = (sym2Map f).comp (toSym2 V) := by
  apply TensorProduct.ext'
  intro u v
  apply Subtype.ext
  simp only [toSym2, sym2Map, sym2Proj, LinearMap.comp_apply, LinearMap.codRestrict_apply,
    Submodule.subtype_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, TensorProduct.map_tmul, map_smul, map_add]

private lemma toAlt2_natural (f : V →ₗ[ℚ] V') :
    (toAlt2 V').comp (TensorProduct.map f f) = (alt2Map f).comp (toAlt2 V) := by
  apply TensorProduct.ext'
  intro u v
  apply Subtype.ext
  simp only [toAlt2, alt2Map, alt2Proj, LinearMap.comp_apply, LinearMap.codRestrict_apply,
    Submodule.subtype_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, TensorProduct.map_tmul, map_smul, map_sub]

private noncomputable def phi1 (V : Type) [AddCommGroup V] [Module ℚ V] :
    V ⊗[ℚ] V ≃ₗ[ℚ] Sym2Sub V × Alt2Sub V where
  toFun t := (toSym2 V t, toAlt2 V t)
  map_add' t₁ t₂ := by
    apply Prod.ext <;> simp only [map_add, Prod.fst_add, Prod.snd_add]
  map_smul' c t := by
    apply Prod.ext <;> simp only [map_smul, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]
  invFun p := p.1.1 + p.2.1
  left_inv t := by
    change sym2Proj V t + alt2Proj V t = t
    exact LinearMap.congr_fun (sym2Proj_add_alt2Proj V) t
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change sym2Proj V (p.1.1 + p.2.1) = p.1.1
      rw [map_add, sym2Proj_on_mem, sym2Proj_on_alt2, add_zero]
    · apply Subtype.ext
      change alt2Proj V (p.1.1 + p.2.1) = p.2.1
      rw [map_add, alt2Proj_on_sym2, alt2Proj_on_mem, zero_add]

private lemma phi1_natural (f : V →ₗ[ℚ] V') (t : V ⊗[ℚ] V) :
    phi1 V' (TensorProduct.map f f t) = (sym2Map f (phi1 V t).1, alt2Map f (phi1 V t).2) := by
  apply Prod.ext
  · exact LinearMap.congr_fun (toSym2_natural f) t
  · exact LinearMap.congr_fun (toAlt2_natural f) t

private lemma shuffle_alt2Proj (V W : Type) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] :
    (TensorProduct.tensorTensorTensorComm ℚ V W V W).toLinearMap.comp (alt2Proj (V ⊗[ℚ] W)) =
      (TensorProduct.map (sym2Proj V) (alt2Proj W) +
        TensorProduct.map (alt2Proj V) (sym2Proj W)).comp
        (TensorProduct.tensorTensorTensorComm ℚ V W V W).toLinearMap := by
  apply TensorProduct.ext'
  intro x y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [TensorProduct.add_tmul, map_add, hx₁, hx₂]
  | tmul v₁ w₁ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp [TensorProduct.tmul_add, map_add, hy₁, hy₂]
    | tmul v₂ w₂ =>
      simp only [LinearMap.comp_apply, LinearMap.add_apply, alt2Proj, sym2Proj,
        LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.comm_tmul, TensorProduct.tensorTensorTensorComm_tmul,
        TensorProduct.map_tmul, map_smul, map_sub,
        TensorProduct.smul_tmul, TensorProduct.tmul_smul,
        TensorProduct.add_tmul, TensorProduct.sub_tmul,
        TensorProduct.tmul_add, TensorProduct.tmul_sub, smul_add, smul_sub, smul_smul]
      module

private lemma shuffle_natural (f : V →ₗ[ℚ] V') (g : W →ₗ[ℚ] W') :
    (TensorProduct.tensorTensorTensorComm ℚ V' W' V' W').toLinearMap.comp
      (TensorProduct.map (TensorProduct.map f g) (TensorProduct.map f g)) =
      (TensorProduct.map (TensorProduct.map f f) (TensorProduct.map g g)).comp
        (TensorProduct.tensorTensorTensorComm ℚ V W V W).toLinearMap := by
  apply TensorProduct.ext'
  intro x y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [TensorProduct.add_tmul, map_add, hx₁, hx₂]
  | tmul v₁ w₁ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp [TensorProduct.tmul_add, map_add, hy₁, hy₂]
    | tmul v₂ w₂ =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.map_tmul, TensorProduct.tensorTensorTensorComm_tmul]

private noncomputable def phi2ToFun (V W : Type) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] :
    Alt2Sub (V ⊗[ℚ] W) →ₗ[ℚ] (Sym2Sub V ⊗[ℚ] Alt2Sub W) × (Alt2Sub V ⊗[ℚ] Sym2Sub W) :=
  ((TensorProduct.map (toSym2 V) (toAlt2 W)).prod
    (TensorProduct.map (toAlt2 V) (toSym2 W))).comp
    ((TensorProduct.tensorTensorTensorComm ℚ V W V W).toLinearMap.comp
      (Alt2Sub (V ⊗[ℚ] W)).subtype)

private noncomputable def phi2InvRaw (V W : Type) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] :
    (Sym2Sub V ⊗[ℚ] Alt2Sub W) × (Alt2Sub V ⊗[ℚ] Sym2Sub W) →ₗ[ℚ]
      (V ⊗[ℚ] W) ⊗[ℚ] (V ⊗[ℚ] W) :=
  (TensorProduct.tensorTensorTensorComm ℚ V W V W).symm.toLinearMap.comp
    ((TensorProduct.map (Sym2Sub V).subtype (Alt2Sub W).subtype).coprod
      (TensorProduct.map (Alt2Sub V).subtype (Sym2Sub W).subtype))

private lemma phi2InvRaw_mem (V W : Type) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    (p : (Sym2Sub V ⊗[ℚ] Alt2Sub W) × (Alt2Sub V ⊗[ℚ] Sym2Sub W)) :
    phi2InvRaw V W p ∈ Alt2Sub (V ⊗[ℚ] W) := by
  refine ⟨phi2InvRaw V W p, ?_⟩
  let sh := TensorProduct.tensorTensorTensorComm ℚ V W V W
  apply sh.injective
  have h1 := LinearMap.congr_fun (shuffle_alt2Proj V W) (phi2InvRaw V W p)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
  rw [h1]
  simp only [phi2InvRaw, sh, LinearMap.comp_apply, LinearMap.coprod_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  have hs1 : (sym2Proj V).comp (Sym2Sub V).subtype = (Sym2Sub V).subtype := by
    apply LinearMap.ext; intro x; exact sym2Proj_on_mem x
  have ha1 : (alt2Proj W).comp (Alt2Sub W).subtype = (Alt2Sub W).subtype := by
    apply LinearMap.ext; intro x; exact alt2Proj_on_mem x
  have ha2 : (alt2Proj V).comp (Alt2Sub V).subtype = (Alt2Sub V).subtype := by
    apply LinearMap.ext; intro x; exact alt2Proj_on_mem x
  have hs2 : (sym2Proj W).comp (Sym2Sub W).subtype = (Sym2Sub W).subtype := by
    apply LinearMap.ext; intro x; exact sym2Proj_on_mem x
  have hzero1 : (sym2Proj V).comp (Alt2Sub V).subtype = 0 := by
    apply LinearMap.ext; intro x; exact sym2Proj_on_alt2 x
  have hzero2 : (alt2Proj V).comp (Sym2Sub V).subtype = 0 := by
    apply LinearMap.ext; intro x; exact alt2Proj_on_sym2 x
  simp only [map_add, ← LinearMap.comp_apply, LinearMap.add_comp,
    ← TensorProduct.map_comp, hs1, ha1, ha2, hs2, hzero1, hzero2,
    TensorProduct.map_zero_left, add_zero, zero_add]

private noncomputable def phi2InvFun (V W : Type) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] :
    (Sym2Sub V ⊗[ℚ] Alt2Sub W) × (Alt2Sub V ⊗[ℚ] Sym2Sub W) →ₗ[ℚ] Alt2Sub (V ⊗[ℚ] W) :=
  LinearMap.codRestrict (Alt2Sub (V ⊗[ℚ] W)) (phi2InvRaw V W) (phi2InvRaw_mem V W)

private noncomputable def phi2 (V W : Type) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] :
    Alt2Sub (V ⊗[ℚ] W) ≃ₗ[ℚ] (Sym2Sub V ⊗[ℚ] Alt2Sub W) × (Alt2Sub V ⊗[ℚ] Sym2Sub W) :=
  { toLinearMap := phi2ToFun V W
    invFun := phi2InvFun V W
    left_inv := fun x => by
      apply Subtype.ext
      let sh := TensorProduct.tensorTensorTensorComm ℚ V W V W
      change sh.symm
        (TensorProduct.map (Sym2Sub V).subtype (Alt2Sub W).subtype
            (TensorProduct.map (toSym2 V) (toAlt2 W) (sh x.1)) +
          TensorProduct.map (Alt2Sub V).subtype (Sym2Sub W).subtype
            (TensorProduct.map (toAlt2 V) (toSym2 W) (sh x.1))) = x.1
      have h1 : (Sym2Sub V).subtype.comp (toSym2 V) = sym2Proj V := rfl
      have h2 : (Alt2Sub W).subtype.comp (toAlt2 W) = alt2Proj W := rfl
      have h3 : (Alt2Sub V).subtype.comp (toAlt2 V) = alt2Proj V := rfl
      have h4 : (Sym2Sub W).subtype.comp (toSym2 W) = sym2Proj W := rfl
      simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp, h1, h2, h3, h4]
      have hsh := LinearMap.congr_fun (shuffle_alt2Proj V W) x.1
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_toLinearMap] at hsh
      rw [← hsh, alt2Proj_on_mem x, sh.symm_apply_apply]
    right_inv := fun p => by
      apply Prod.ext
      · change TensorProduct.map (toSym2 V) (toAlt2 W)
            ((TensorProduct.tensorTensorTensorComm ℚ V W V W)
              ((TensorProduct.tensorTensorTensorComm ℚ V W V W).symm
                (TensorProduct.map (Sym2Sub V).subtype (Alt2Sub W).subtype p.1 +
                  TensorProduct.map (Alt2Sub V).subtype (Sym2Sub W).subtype p.2))) = p.1
        rw [(TensorProduct.tensorTensorTensorComm ℚ V W V W).apply_symm_apply]
        simp only [map_add, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
          toSym2_comp_subtype, toAlt2_comp_subtype, toSym2_comp_alt2Subtype,
          TensorProduct.map_id, TensorProduct.map_zero_left, LinearMap.id_apply,
          LinearMap.zero_apply, add_zero]
      · change TensorProduct.map (toAlt2 V) (toSym2 W)
            ((TensorProduct.tensorTensorTensorComm ℚ V W V W)
              ((TensorProduct.tensorTensorTensorComm ℚ V W V W).symm
                (TensorProduct.map (Sym2Sub V).subtype (Alt2Sub W).subtype p.1 +
                  TensorProduct.map (Alt2Sub V).subtype (Sym2Sub W).subtype p.2))) = p.2
        rw [(TensorProduct.tensorTensorTensorComm ℚ V W V W).apply_symm_apply]
        simp only [map_add, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
          toAlt2_comp_subtype, toSym2_comp_subtype, toAlt2_comp_sym2Subtype,
          TensorProduct.map_id, TensorProduct.map_zero_left, LinearMap.id_apply,
          LinearMap.zero_apply, zero_add] }

private lemma phi2_natural (f : V →ₗ[ℚ] V') (g : W →ₗ[ℚ] W') (x : Alt2Sub (V ⊗[ℚ] W)) :
    phi2 V' W' (alt2Map (TensorProduct.map f g) x) =
      (TensorProduct.map (sym2Map f) (alt2Map g) (phi2 V W x).1,
        TensorProduct.map (alt2Map f) (sym2Map g) (phi2 V W x).2) := by
  have hsh := LinearMap.congr_fun (shuffle_natural f g) x.1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hsh
  apply Prod.ext
  · change TensorProduct.map (toSym2 V') (toAlt2 W')
        (TensorProduct.tensorTensorTensorComm ℚ V' W' V' W'
          (TensorProduct.map (TensorProduct.map f g) (TensorProduct.map f g) x.1)) =
      TensorProduct.map (sym2Map f) (alt2Map g)
        (TensorProduct.map (toSym2 V) (toAlt2 W)
          (TensorProduct.tensorTensorTensorComm ℚ V W V W x.1))
    rw [hsh]
    simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp, toSym2_natural, toAlt2_natural]
  · change TensorProduct.map (toAlt2 V') (toSym2 W')
        (TensorProduct.tensorTensorTensorComm ℚ V' W' V' W'
          (TensorProduct.map (TensorProduct.map f g) (TensorProduct.map f g) x.1)) =
      TensorProduct.map (alt2Map f) (sym2Map g)
        (TensorProduct.map (toAlt2 V) (toSym2 W)
          (TensorProduct.tensorTensorTensorComm ℚ V W V W x.1))
    rw [hsh]
    simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp, toAlt2_natural, toSym2_natural]

private noncomputable def leftTensorSplit (V W : Type) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] :
    ((Sym2Sub V ⊗[ℚ] Alt2Sub W) × (Alt2Sub V ⊗[ℚ] Alt2Sub W)) ≃ₗ[ℚ]
      ((V ⊗[ℚ] V) ⊗[ℚ] Alt2Sub W) where
  toFun p :=
    TensorProduct.map (Sym2Sub V).subtype LinearMap.id p.1 +
      TensorProduct.map (Alt2Sub V).subtype LinearMap.id p.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]
  invFun z :=
    (TensorProduct.map (toSym2 V) LinearMap.id z,
      TensorProduct.map (toAlt2 V) LinearMap.id z)
  left_inv p := by
    apply Prod.ext
    · simp only [map_add, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
        toSym2_comp_subtype, toSym2_comp_alt2Subtype, LinearMap.comp_id,
        TensorProduct.map_id, TensorProduct.map_zero_left, LinearMap.id_apply,
        LinearMap.zero_apply, add_zero]
    · simp only [map_add, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
        toAlt2_comp_subtype, toAlt2_comp_sym2Subtype, LinearMap.comp_id,
        TensorProduct.map_id, TensorProduct.map_zero_left, LinearMap.id_apply,
        LinearMap.zero_apply, zero_add]
  right_inv z := by
    simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have h1 : (Sym2Sub V).subtype.comp (toSym2 V) = sym2Proj V := rfl
    have h2 : (Alt2Sub V).subtype.comp (toAlt2 V) = alt2Proj V := rfl
    rw [h1, h2, ← LinearMap.add_apply,
      ← TensorProduct.map_add_left, sym2Proj_add_alt2Proj, LinearMap.comp_id, TensorProduct.map_id,
      LinearMap.id_apply]

private noncomputable def rightTensorSplit (V W : Type) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] :
    ((Alt2Sub V ⊗[ℚ] Sym2Sub W) × (Alt2Sub V ⊗[ℚ] Alt2Sub W)) ≃ₗ[ℚ]
      (Alt2Sub V ⊗[ℚ] (W ⊗[ℚ] W)) where
  toFun p :=
    TensorProduct.map LinearMap.id (Sym2Sub W).subtype p.1 +
      TensorProduct.map LinearMap.id (Alt2Sub W).subtype p.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]
  invFun z :=
    (TensorProduct.map LinearMap.id (toSym2 W) z,
      TensorProduct.map LinearMap.id (toAlt2 W) z)
  left_inv p := by
    apply Prod.ext
    · simp only [map_add, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
        toSym2_comp_subtype, toSym2_comp_alt2Subtype, LinearMap.comp_id,
        TensorProduct.map_id, TensorProduct.map_zero_right, LinearMap.id_apply,
        LinearMap.zero_apply, add_zero]
    · simp only [map_add, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
        toAlt2_comp_subtype, toAlt2_comp_sym2Subtype, LinearMap.comp_id,
        TensorProduct.map_id, TensorProduct.map_zero_right, LinearMap.id_apply,
        LinearMap.zero_apply, zero_add]
  right_inv z := by
    simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have h1 : (Sym2Sub W).subtype.comp (toSym2 W) = sym2Proj W := rfl
    have h2 : (Alt2Sub W).subtype.comp (toAlt2 W) = alt2Proj W := rfl
    rw [h1, h2, ← LinearMap.add_apply,
      ← TensorProduct.map_add_right, sym2Proj_add_alt2Proj, LinearMap.comp_id, TensorProduct.map_id,
      LinearMap.id_apply]

private noncomputable def rearrangeEquiv
    (A B C D : Type) [AddCommMonoid A] [Module ℚ A] [AddCommMonoid B] [Module ℚ B]
    [AddCommMonoid C] [Module ℚ C] [AddCommMonoid D] [Module ℚ D] :
    ((A × B) × (C × D)) ≃ₗ[ℚ] ((A × C) × (B × D)) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def psiStab (V W : Type) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] :
    (Alt2Sub (V ⊗[ℚ] W) × ((Alt2Sub V ⊗[ℚ] Alt2Sub W) × (Alt2Sub V ⊗[ℚ] Alt2Sub W))) ≃ₗ[ℚ]
      (((V ⊗[ℚ] V) ⊗[ℚ] Alt2Sub W) × (Alt2Sub V ⊗[ℚ] (W ⊗[ℚ] W))) :=
  ((phi2 V W).prodCongr (LinearEquiv.refl ℚ _)).trans
    ((rearrangeEquiv _ _ _ _).trans
      ((leftTensorSplit V W).prodCongr (rightTensorSplit V W)))

private lemma psiStab_natural (f : V →ₗ[ℚ] V') (g : W →ₗ[ℚ] W')
    (x : Alt2Sub (V ⊗[ℚ] W) × ((Alt2Sub V ⊗[ℚ] Alt2Sub W) × (Alt2Sub V ⊗[ℚ] Alt2Sub W))) :
    psiStab V' W' (alt2Map (TensorProduct.map f g) x.1,
        TensorProduct.map (alt2Map f) (alt2Map g) x.2.1,
        TensorProduct.map (alt2Map f) (alt2Map g) x.2.2) =
      (TensorProduct.map (TensorProduct.map f f) (alt2Map g) (psiStab V W x).1,
        TensorProduct.map (alt2Map f) (TensorProduct.map g g) (psiStab V W x).2) := by
  have hp := phi2_natural f g x.1
  have hsV : (Sym2Sub V').subtype.comp (sym2Map f) = (TensorProduct.map f f).comp (Sym2Sub V).subtype := rfl
  have haV : (Alt2Sub V').subtype.comp (alt2Map f) = (TensorProduct.map f f).comp (Alt2Sub V).subtype := rfl
  have hsW : (Sym2Sub W').subtype.comp (sym2Map g) = (TensorProduct.map g g).comp (Sym2Sub W).subtype := rfl
  have haW : (Alt2Sub W').subtype.comp (alt2Map g) = (TensorProduct.map g g).comp (Alt2Sub W).subtype := rfl
  apply Prod.ext
  · change TensorProduct.map (Sym2Sub V').subtype LinearMap.id (phi2 V' W' (alt2Map (TensorProduct.map f g) x.1)).1 +
        TensorProduct.map (Alt2Sub V').subtype LinearMap.id (TensorProduct.map (alt2Map f) (alt2Map g) x.2.1) =
      TensorProduct.map (TensorProduct.map f f) (alt2Map g)
        (TensorProduct.map (Sym2Sub V).subtype LinearMap.id (phi2 V W x.1).1 +
          TensorProduct.map (Alt2Sub V).subtype LinearMap.id x.2.1)
    rw [hp, map_add]
    simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp, hsV, haV,
      LinearMap.id_comp, LinearMap.comp_id]
  · change TensorProduct.map LinearMap.id (Sym2Sub W').subtype (phi2 V' W' (alt2Map (TensorProduct.map f g) x.1)).2 +
        TensorProduct.map LinearMap.id (Alt2Sub W').subtype (TensorProduct.map (alt2Map f) (alt2Map g) x.2.2) =
      TensorProduct.map (alt2Map f) (TensorProduct.map g g)
        (TensorProduct.map LinearMap.id (Sym2Sub W).subtype (phi2 V W x.1).2 +
          TensorProduct.map LinearMap.id (Alt2Sub W).subtype x.2.2)
    rw [hp, map_add]
    simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp, hsW, haW,
      LinearMap.id_comp, LinearMap.comp_id]

end SymAlt2Proof

section SchurWeyl4Proof

variable {V V' : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']

private lemma permAction4_one (V : Type) [AddCommGroup V] [Module ℚ V] :
    permAction4 V 1 = LinearMap.id := by
  apply PiTensorProduct.ext
  ext v
  simp only [LinearMap.compMultilinearMap_apply, permAction4, LinearEquiv.coe_toLinearMap,
    PiTensorProduct.reindex_tprod, LinearMap.id_apply]
  rfl

private lemma permAction4_comp (V : Type) [AddCommGroup V] [Module ℚ V]
    (σ τ : Equiv.Perm (Fin 4)) :
    (permAction4 V σ).comp (permAction4 V τ) = permAction4 V (σ * τ) := by
  apply PiTensorProduct.ext
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, permAction4,
    LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod]
  rfl

private lemma tensor4Map_comp_permAction4 (f : V →ₗ[ℚ] V') (σ : Equiv.Perm (Fin 4)) :
    (tensor4Map f).comp (permAction4 V σ) = (permAction4 V' σ).comp (tensor4Map f) := by
  apply PiTensorProduct.ext
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, tensor4Map, permAction4,
    LinearEquiv.coe_toLinearMap, PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]

private noncomputable def evalS4 (V : Type) [AddCommGroup V] [Module ℚ V]
    (c : Equiv.Perm (Fin 4) → ℚ) :
    (⨂[ℚ] _ : Fin 4, V) →ₗ[ℚ] (⨂[ℚ] _ : Fin 4, V) :=
  ∑ σ : Equiv.Perm (Fin 4), c σ • permAction4 V σ

private def convS4 (c₁ c₂ : Equiv.Perm (Fin 4) → ℚ) (π : Equiv.Perm (Fin 4)) : ℚ :=
  ∑ σ : Equiv.Perm (Fin 4), c₁ σ * c₂ (σ⁻¹ * π)

private lemma evalS4_comp (V : Type) [AddCommGroup V] [Module ℚ V]
    (c₁ c₂ : Equiv.Perm (Fin 4) → ℚ) :
    (evalS4 V c₁).comp (evalS4 V c₂) = evalS4 V (convS4 c₁ c₂) := by
  apply LinearMap.ext
  intro t
  simp only [evalS4, convS4, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  have hcomp : ∀ σ τ : Equiv.Perm (Fin 4),
      permAction4 V σ (permAction4 V τ t) = permAction4 V (σ * τ) t := fun σ τ =>
    LinearMap.congr_fun (permAction4_comp V σ τ) t
  simp_rw [hcomp]
  rw [Finset.sum_comm]
  have h1 : ∀ σ : Equiv.Perm (Fin 4),
      ∑ τ : Equiv.Perm (Fin 4), (c₂ τ * c₁ σ) • permAction4 V (σ * τ) t =
        ∑ π : Equiv.Perm (Fin 4), (c₁ σ * c₂ (σ⁻¹ * π)) • permAction4 V π t := fun σ => by
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
    change (c₂ τ * c₁ σ) • permAction4 V (σ * τ) t =
      (c₁ σ * c₂ (σ⁻¹ * (σ * τ))) • permAction4 V (σ * τ) t
    rw [inv_mul_cancel_left, mul_comm]
  rw [Finset.sum_congr rfl fun σ _ => h1 σ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_smul]

private def cAlt4 (σ : Equiv.Perm (Fin 4)) : ℚ :=
  (1 / 24 : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ)

private def cVAlt3 (σ : Equiv.Perm (Fin 4)) : ℚ :=
  if σ 0 = 0 then (1 / 6 : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) else 0

private def s01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
private def s23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
private def s0213 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

private def s12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
private def s13 : Equiv.Perm (Fin 4) := Equiv.swap 1 3
private def c123 : Equiv.Perm (Fin 4) := s12 * s23
private def c132 : Equiv.Perm (Fin 4) := s23 * s12

private def tuple4 (σ : Equiv.Perm (Fin 4)) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (σ 0, σ 1, σ 2, σ 3)

private lemma tuple4_eq_iff (σ τ : Equiv.Perm (Fin 4)) :
    σ = τ ↔ tuple4 σ = tuple4 τ := by
  constructor
  · intro h; rw [h]
  · intro h
    simp only [tuple4, Prod.mk.injEq] at h
    rcases h with ⟨h0, h1, h2, h3⟩
    apply Equiv.ext
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;> assumption

private def zSign (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  let (a, b, c, d) := t
  (if b < a then -1 else 1) * (if c < a then -1 else 1) * (if d < a then -1 else 1) *
  (if c < b then -1 else 1) * (if d < b then -1 else 1) * (if d < c then -1 else 1)

private def zVAlt3 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  (if t = (0, 1, 2, 3) then 1 else 0) -
  (if t = (0, 2, 1, 3) then 1 else 0) -
  (if t = (0, 3, 2, 1) then 1 else 0) -
  (if t = (0, 1, 3, 2) then 1 else 0) +
  (if t = (0, 2, 3, 1) then 1 else 0) +
  (if t = (0, 3, 1, 2) then 1 else 0)

private def zAlt2Alt2 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  (if t = (0, 1, 2, 3) then 1 else 0) -
  (if t = (1, 0, 2, 3) then 1 else 0) -
  (if t = (0, 1, 3, 2) then 1 else 0) +
  (if t = (1, 0, 3, 2) then 1 else 0) -
  (if t = (2, 3, 0, 1) then 1 else 0) +
  (if t = (3, 2, 0, 1) then 1 else 0) +
  (if t = (2, 3, 1, 0) then 1 else 0) -
  (if t = (3, 2, 1, 0) then 1 else 0)

private def cVAlt3Fast (σ : Equiv.Perm (Fin 4)) : ℚ :=
  (1 / 6 : ℚ) *
    ((if σ = 1 then 1 else 0) -
     (if σ = s12 then 1 else 0) -
     (if σ = s13 then 1 else 0) -
     (if σ = s23 then 1 else 0) +
     (if σ = c123 then 1 else 0) +
     (if σ = c132 then 1 else 0))

private def cAlt2Alt2 (σ : Equiv.Perm (Fin 4)) : ℚ :=
  (1 / 8 : ℚ) *
    ((if σ = 1 then 1 else 0) -
     (if σ = s01 then 1 else 0) -
     (if σ = s23 then 1 else 0) +
     (if σ = s01 * s23 then 1 else 0) -
     (if σ = s0213 then 1 else 0) +
     (if σ = s01 * s0213 then 1 else 0) +
     (if σ = s23 * s0213 then 1 else 0) -
     (if σ = s01 * (s23 * s0213) then 1 else 0))

private def permOf (a : Fin 4) (b : Fin 3) (c : Bool) : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 a * Equiv.swap 1 b.succ * (if c then Equiv.swap 2 3 else 1)

private lemma permOf_surj (π : Equiv.Perm (Fin 4)) :
    ∃ (a : Fin 4) (b : Fin 3) (c : Bool), permOf a b c = π := by
  let a : Fin 4 := π 0
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 a * π
  have hτ0 : τ 0 = 0 := by
    simp only [τ, Equiv.Perm.mul_apply, a, Equiv.swap_apply_right]
  have hτ1_ne : τ 1 ≠ 0 := by
    intro h
    have : (1 : Fin 4) = 0 := τ.injective (h.trans hτ0.symm)
    exact absurd this (by decide)
  obtain ⟨b, hb⟩ : ∃ b : Fin 3, b.succ = τ 1 := by
    rcases Fin.eq_zero_or_eq_succ (τ 1) with h0 | ⟨b, hb⟩
    · exact absurd h0 hτ1_ne
    · exact ⟨b, hb.symm⟩
  let ρ : Equiv.Perm (Fin 4) := Equiv.swap 1 b.succ * τ
  have hρ0 : ρ 0 = 0 := by
    have hb0 : b.succ ≠ 0 := Fin.succ_ne_zero b
    simp only [ρ, Equiv.Perm.mul_apply, hτ0]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hb0.symm]
  have hρ1 : ρ 1 = 1 := by
    simp only [ρ, Equiv.Perm.mul_apply, ← hb, Equiv.swap_apply_right]
  have hρ2_ne0 : ρ 2 ≠ 0 := fun h => absurd (ρ.injective (h.trans hρ0.symm)) (by decide)
  have hρ2_ne1 : ρ 2 ≠ 1 := fun h => absurd (ρ.injective (h.trans hρ1.symm)) (by decide)
  have hρ3_ne0 : ρ 3 ≠ 0 := fun h => absurd (ρ.injective (h.trans hρ0.symm)) (by decide)
  have hρ3_ne1 : ρ 3 ≠ 1 := fun h => absurd (ρ.injective (h.trans hρ1.symm)) (by decide)
  have hρ23 : ρ 2 ≠ ρ 3 := fun h => absurd (ρ.injective h) (by decide)
  have hρ_cases : ρ = 1 ∨ ρ = Equiv.swap 2 3 := by
    have h2 : ρ 2 = 2 ∨ ρ 2 = 3 := by
      have : ρ 2 = 0 ∨ ρ 2 = 1 ∨ ρ 2 = 2 ∨ ρ 2 = 3 := by omega
      tauto
    have h3 : ρ 3 = 2 ∨ ρ 3 = 3 := by
      have : ρ 3 = 0 ∨ ρ 3 = 1 ∨ ρ 3 = 2 ∨ ρ 3 = 3 := by omega
      tauto
    rcases h2 with h2 | h2
    · left
      apply Equiv.ext
      intro i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi with rfl | rfl | rfl | rfl
      · exact hρ0
      · exact hρ1
      · exact h2
      · rcases h3 with h3 | h3
        · exact absurd (h2.trans h3.symm) hρ23
        · exact h3
    · right
      apply Equiv.ext
      intro i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi with rfl | rfl | rfl | rfl
      · simpa [Equiv.swap_apply_of_ne_of_ne] using hρ0
      · simpa [Equiv.swap_apply_of_ne_of_ne] using hρ1
      · simpa using h2
      · rcases h3 with h3 | h3
        · simpa using h3
        · exact absurd (h2.trans h3.symm) hρ23
  have hrecon : Equiv.swap 0 a * Equiv.swap 1 b.succ * ρ = π := by
    simp only [ρ, τ, ← mul_assoc]
    rw [mul_assoc (Equiv.swap 0 a) (Equiv.swap 1 b.succ) (Equiv.swap 1 b.succ),
      Equiv.swap_mul_self, mul_one, Equiv.swap_mul_self, one_mul]
  rcases hρ_cases with hρ | hρ
  · exact ⟨a, b, false, by simpa [permOf, hρ] using hrecon⟩
  · exact ⟨a, b, true, by simpa [permOf, hρ] using hrecon⟩

private lemma sign_eq_zSign (σ : Equiv.Perm (Fin 4)) :
    (Equiv.Perm.sign σ : ℤ) = zSign (tuple4 σ) := by
  rcases permOf_surj σ with ⟨a, b, c, rfl⟩
  have h1 : (Equiv.Perm.sign (permOf a b c) : ℤ) =
      (if a = 0 then (1 : ℤ) else -1) *
      (if b = 0 then (1 : ℤ) else -1) *
      (if c then (-1 : ℤ) else 1) := by
    unfold permOf
    rw [map_mul, map_mul]
    have ha : (Equiv.Perm.sign (Equiv.swap (0 : Fin 4) a) : ℤ) = if a = 0 then 1 else -1 := by
      by_cases h : a = 0
      · subst h; simp
      · rw [Equiv.Perm.sign_swap (Ne.symm h)]; simp [h]
    have hb : (Equiv.Perm.sign (Equiv.swap (1 : Fin 4) b.succ) : ℤ) = if b = 0 then 1 else -1 := by
      by_cases h : b = 0
      · subst h; simp
      · have hne : (1 : Fin 4) ≠ b.succ := by
          intro heq
          apply h
          have : (0 : Fin 3).succ = b.succ := heq
          exact (Fin.succ_injective _ this).symm
        rw [Equiv.Perm.sign_swap hne]; simp [h]
    have hc : (Equiv.Perm.sign (if c then Equiv.swap (2 : Fin 4) 3 else 1) : ℤ) =
        if c then -1 else 1 := by
      cases c <;> simp
    simp only [Units.val_mul, ha, hb, hc]
  rw [h1]
  revert a b c
  decide

private lemma cVAlt3Fast_eq_z (σ : Equiv.Perm (Fin 4)) :
    cVAlt3Fast σ = (1 / 6 : ℚ) * (zVAlt3 (tuple4 σ) : ℚ) := by
  unfold cVAlt3Fast zVAlt3
  simp only [tuple4_eq_iff]
  have h1 : tuple4 (1 : Equiv.Perm (Fin 4)) = (0, 1, 2, 3) := by decide
  have h2 : tuple4 s12 = (0, 2, 1, 3) := by decide
  have h3 : tuple4 s13 = (0, 3, 2, 1) := by decide
  have h4 : tuple4 s23 = (0, 1, 3, 2) := by decide
  have h5 : tuple4 c123 = (0, 2, 3, 1) := by decide
  have h6 : tuple4 c132 = (0, 3, 1, 2) := by decide
  rw [h1, h2, h3, h4, h5, h6]
  push_cast
  rfl

private lemma cAlt2Alt2_eq_z (σ : Equiv.Perm (Fin 4)) :
    cAlt2Alt2 σ = (1 / 8 : ℚ) * (zAlt2Alt2 (tuple4 σ) : ℚ) := by
  unfold cAlt2Alt2 zAlt2Alt2
  simp only [tuple4_eq_iff]
  have h1 : tuple4 (1 : Equiv.Perm (Fin 4)) = (0, 1, 2, 3) := by decide
  have h2 : tuple4 s01 = (1, 0, 2, 3) := by decide
  have h3 : tuple4 s23 = (0, 1, 3, 2) := by decide
  have h4 : tuple4 (s01 * s23) = (1, 0, 3, 2) := by decide
  have h5 : tuple4 s0213 = (2, 3, 0, 1) := by decide
  have h6 : tuple4 (s01 * s0213) = (2, 3, 1, 0) := by decide
  have h7 : tuple4 (s23 * s0213) = (3, 2, 0, 1) := by decide
  have h8 : tuple4 (s01 * (s23 * s0213)) = (3, 2, 1, 0) := by decide
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  push_cast
  ring

private lemma cVAlt3_eq_fast : cVAlt3 = cVAlt3Fast := by
  funext σ
  rw [cVAlt3Fast_eq_z]
  unfold cVAlt3
  rw [sign_eq_zSign]
  rcases permOf_surj σ with ⟨a, b, c, rfl⟩
  have hz : (if permOf a b c 0 = 0 then zSign (tuple4 (permOf a b c)) else 0) =
      zVAlt3 (tuple4 (permOf a b c)) := by
    revert a b c; decide
  by_cases h : permOf a b c 0 = 0
  · simp only [h, ↓reduceIte] at hz ⊢
    rw [hz]
  · simp only [h, ↓reduceIte] at hz ⊢
    rw [← hz]
    simp

private def zConvVAlt3 (f : Equiv.Perm (Fin 4) → ℤ) (π : Equiv.Perm (Fin 4)) : ℤ :=
  f π - f (s12⁻¹ * π) - f (s13⁻¹ * π) - f (s23⁻¹ * π) + f (c123⁻¹ * π) + f (c132⁻¹ * π)

private def zConvAlt2Alt2 (f : Equiv.Perm (Fin 4) → ℤ) (π : Equiv.Perm (Fin 4)) : ℤ :=
  f π - f (s01⁻¹ * π) - f (s23⁻¹ * π) + f ((s01 * s23)⁻¹ * π) - f (s0213⁻¹ * π) +
    f ((s01 * s0213)⁻¹ * π) + f ((s23 * s0213)⁻¹ * π) - f ((s01 * (s23 * s0213))⁻¹ * π)

private lemma convS4_cVAlt3_scale (k : ℚ) (f : Equiv.Perm (Fin 4) → ℤ) :
    convS4 cVAlt3 (fun σ => k * (f σ : ℚ)) =
      fun π => ((1 / 6 : ℚ) * k) * (zConvVAlt3 f π : ℚ) := by
  funext π
  rw [cVAlt3_eq_fast]
  unfold convS4 cVAlt3Fast zConvVAlt3
  simp only [mul_assoc, ← Finset.mul_sum]
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    inv_one, one_mul]
  push_cast
  ring

private lemma convS4_cAlt2Alt2_scale (k : ℚ) (f : Equiv.Perm (Fin 4) → ℤ) :
    convS4 cAlt2Alt2 (fun σ => k * (f σ : ℚ)) =
      fun π => ((1 / 8 : ℚ) * k) * (zConvAlt2Alt2 f π : ℚ) := by
  funext π
  unfold convS4 cAlt2Alt2 zConvAlt2Alt2
  simp only [mul_assoc, ← Finset.mul_sum]
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    inv_one, one_mul]
  push_cast
  ring

private lemma projAlt4_eq_evalS4 (V : Type) [AddCommGroup V] [Module ℚ V] :
    projAlt4 V = evalS4 V cAlt4 := by
  simp only [projAlt4, evalS4, cAlt4, Finset.smul_sum, smul_smul]

private lemma projVAlt3_eq_evalS4 (V : Type) [AddCommGroup V] [Module ℚ V] :
    projVAlt3 V = evalS4 V cVAlt3 := by
  simp only [projVAlt3, evalS4, cVAlt3, Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp [smul_smul]

private lemma projAlt2Alt2_eq_evalS4 (V : Type) [AddCommGroup V] [Module ℚ V] :
    projAlt2Alt2 V = evalS4 V cAlt2Alt2 := by
  have hexp :
      ((LinearMap.id - permAction4 V s01).comp
        ((LinearMap.id - permAction4 V s23).comp
          (LinearMap.id - permAction4 V s0213))) =
        permAction4 V 1 - permAction4 V s01 - permAction4 V s23 + permAction4 V (s01 * s23) -
        permAction4 V s0213 + permAction4 V (s01 * s0213) + permAction4 V (s23 * s0213) -
        permAction4 V (s01 * (s23 * s0213)) := by
    simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp, LinearMap.comp_id,
      permAction4_comp, permAction4_one]
    abel
  have hterm : ∀ τ : Equiv.Perm (Fin 4),
      (∑ σ : Equiv.Perm (Fin 4), (if σ = τ then (1 : ℚ) else 0) • permAction4 V σ) =
        permAction4 V τ := fun τ => by
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold projAlt2Alt2
  change (1 / 8 : ℚ) • ((LinearMap.id - permAction4 V s01).comp
    ((LinearMap.id - permAction4 V s23).comp (LinearMap.id - permAction4 V s0213))) =
    evalS4 V cAlt2Alt2
  rw [hexp]
  unfold evalS4 cAlt2Alt2
  simp only [← smul_smul, ← Finset.smul_sum]
  congr 1
  simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hterm]

private lemma cAlt4_idem : convS4 cAlt4 cAlt4 = cAlt4 := by
  funext π
  unfold convS4 cAlt4
  have hsign : ∀ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign (σ⁻¹ * π) : ℤ) : ℚ) =
        ((Equiv.Perm.sign π : ℤ) : ℚ) := fun σ => by
    rw [map_mul, map_inv]
    have hsq : ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hinv : (((Equiv.Perm.sign σ)⁻¹ : ℤˣ) : ℤ) = (Equiv.Perm.sign σ : ℤ) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp only [Units.val_mul, Int.cast_mul, hinv]
    rw [← mul_assoc, hsq, one_mul]
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      (1 / 24 : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) *
        ((1 / 24 : ℚ) * ((Equiv.Perm.sign (σ⁻¹ * π) : ℤ) : ℚ)) =
      (1 / 576 : ℚ) * ((Equiv.Perm.sign π : ℤ) : ℚ) := fun σ => by
    rw [show (1 / 24 : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) *
        ((1 / 24 : ℚ) * ((Equiv.Perm.sign (σ⁻¹ * π) : ℤ) : ℚ)) =
        (1 / 576 : ℚ) * (((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign (σ⁻¹ * π) : ℤ) : ℚ)) by ring]
    rw [hsign σ]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]
  ring

private lemma cVAlt3_eq_scale : cVAlt3 = fun σ => (1 / 6 : ℚ) * (zVAlt3 (tuple4 σ) : ℚ) := by
  funext σ; rw [cVAlt3_eq_fast, cVAlt3Fast_eq_z]

private lemma cAlt2Alt2_eq_scale : cAlt2Alt2 = fun σ => (1 / 8 : ℚ) * (zAlt2Alt2 (tuple4 σ) : ℚ) := by
  funext σ; exact cAlt2Alt2_eq_z σ

private lemma cAlt4_eq_scale : cAlt4 = fun σ => (1 / 24 : ℚ) * (zSign (tuple4 σ) : ℚ) := by
  funext σ; unfold cAlt4; rw [sign_eq_zSign]

private lemma cVAlt3_idem : convS4 cVAlt3 cVAlt3 = cVAlt3 := by
  conv_lhs => arg 2; rw [cVAlt3_eq_scale]
  rw [convS4_cVAlt3_scale, cVAlt3_eq_scale]
  funext π
  rcases permOf_surj π with ⟨a, b, c, rfl⟩
  have hz : zConvVAlt3 (fun σ => zVAlt3 (tuple4 σ)) (permOf a b c) =
      6 * zVAlt3 (tuple4 (permOf a b c)) := by
    revert a b c; decide
  rw [hz]
  push_cast
  ring

private lemma cAlt2Alt2_idem : convS4 cAlt2Alt2 cAlt2Alt2 = cAlt2Alt2 := by
  conv_lhs => arg 2; rw [cAlt2Alt2_eq_scale]
  rw [convS4_cAlt2Alt2_scale, cAlt2Alt2_eq_scale]
  funext π
  rcases permOf_surj π with ⟨a, b, c, rfl⟩
  have hz : zConvAlt2Alt2 (fun σ => zAlt2Alt2 (tuple4 σ)) (permOf a b c) =
      8 * zAlt2Alt2 (tuple4 (permOf a b c)) := by
    revert a b c; decide
  rw [hz]
  push_cast
  ring

private lemma cVAlt3_cAlt4 : convS4 cVAlt3 cAlt4 = cAlt4 := by
  rw [cAlt4_eq_scale, convS4_cVAlt3_scale]
  funext π
  rcases permOf_surj π with ⟨a, b, c, rfl⟩
  have hz : zConvVAlt3 (fun σ => zSign (tuple4 σ)) (permOf a b c) =
      6 * zSign (tuple4 (permOf a b c)) := by
    revert a b c; decide
  rw [hz]
  push_cast
  ring

private lemma cAlt4_cVAlt3 : convS4 cAlt4 cVAlt3 = cAlt4 := by
  funext π
  unfold convS4 cAlt4
  rw [cVAlt3_eq_fast]
  have h1 : ∀ τ : Equiv.Perm (Fin 4),
      ∑ σ : Equiv.Perm (Fin 4),
        (1 / 24 : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) * (if σ⁻¹ * π = τ then (1 : ℚ) else 0) =
      (1 / 24 : ℚ) * ((Equiv.Perm.sign (π * τ⁻¹) : ℤ) : ℚ) := fun τ => by
    have heq : ∀ σ : Equiv.Perm (Fin 4), (σ⁻¹ * π = τ) ↔ (σ = π * τ⁻¹) := fun σ => by
      constructor <;> intro h
      · rw [← h, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      · rw [h, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    simp_rw [heq]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold cVAlt3Fast
  have hpull : ∀ f : Equiv.Perm (Fin 4) → ℚ,
      ∑ σ : Equiv.Perm (Fin 4), (1 / 24 : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((1 / 6 : ℚ) * f σ) =
        (1 / 6 : ℚ) * ∑ σ : Equiv.Perm (Fin 4), (1 / 24 : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) * f σ := by
    intro f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  simp only [hpull, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1]
  have hmul : ∀ τ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign (π * τ⁻¹) : ℤ) : ℚ) =
        ((Equiv.Perm.sign π : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ) := fun τ => by
    rw [map_mul, map_inv]
    have hinv : (((Equiv.Perm.sign τ)⁻¹ : ℤˣ) : ℤ) = (Equiv.Perm.sign τ : ℤ) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    simp only [Units.val_mul, Int.cast_mul, hinv]
  simp_rw [hmul, sign_eq_zSign]
  have hs1 : zSign (tuple4 (1 : Equiv.Perm (Fin 4))) = 1 := by decide
  have hs12 : zSign (tuple4 s12) = -1 := by decide
  have hs13 : zSign (tuple4 s13) = -1 := by decide
  have hs23 : zSign (tuple4 s23) = -1 := by decide
  have hc123 : zSign (tuple4 c123) = 1 := by decide
  have hc132 : zSign (tuple4 c132) = 1 := by decide
  rw [hs1, hs12, hs13, hs23, hc123, hc132]
  push_cast
  ring

private lemma cAlt2Alt2_cAlt4 : convS4 cAlt2Alt2 cAlt4 = 0 := by
  rw [cAlt4_eq_scale, convS4_cAlt2Alt2_scale]
  funext π
  rcases permOf_surj π with ⟨a, b, c, rfl⟩
  have hz : zConvAlt2Alt2 (fun σ => zSign (tuple4 σ)) (permOf a b c) = 0 := by
    revert a b c; decide
  rw [hz]
  simp

private lemma cAlt4_cAlt2Alt2 : convS4 cAlt4 cAlt2Alt2 = 0 := by
  funext π
  unfold convS4 cAlt4 cAlt2Alt2
  have h1 : ∀ τ : Equiv.Perm (Fin 4),
      ∑ σ : Equiv.Perm (Fin 4),
        (1 / 24 : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) * (if σ⁻¹ * π = τ then (1 : ℚ) else 0) =
      (1 / 24 : ℚ) * ((Equiv.Perm.sign (π * τ⁻¹) : ℤ) : ℚ) := fun τ => by
    have heq : ∀ σ : Equiv.Perm (Fin 4), (σ⁻¹ * π = τ) ↔ (σ = π * τ⁻¹) := fun σ => by
      constructor <;> intro h
      · rw [← h, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      · rw [h, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    simp_rw [heq]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpull : ∀ f : Equiv.Perm (Fin 4) → ℚ,
      ∑ σ : Equiv.Perm (Fin 4), (1 / 24 : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((1 / 8 : ℚ) * f σ) =
        (1 / 8 : ℚ) * ∑ σ : Equiv.Perm (Fin 4), (1 / 24 : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) * f σ := by
    intro f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  simp only [hpull, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1]
  have hmul : ∀ τ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign (π * τ⁻¹) : ℤ) : ℚ) =
        ((Equiv.Perm.sign π : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ) := fun τ => by
    rw [map_mul, map_inv]
    have hinv : (((Equiv.Perm.sign τ)⁻¹ : ℤˣ) : ℤ) = (Equiv.Perm.sign τ : ℤ) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    simp only [Units.val_mul, Int.cast_mul, hinv]
  simp_rw [hmul, sign_eq_zSign]
  have hs1 : zSign (tuple4 (1 : Equiv.Perm (Fin 4))) = 1 := by decide
  have hs01 : zSign (tuple4 s01) = -1 := by decide
  have hs23 : zSign (tuple4 s23) = -1 := by decide
  have hs0123 : zSign (tuple4 (s01 * s23)) = 1 := by decide
  have hs0213 : zSign (tuple4 s0213) = 1 := by decide
  have ha : zSign (tuple4 (s01 * s0213)) = -1 := by decide
  have hb : zSign (tuple4 (s23 * s0213)) = -1 := by decide
  have hc : zSign (tuple4 (s01 * (s23 * s0213))) = 1 := by decide
  rw [hs1, hs01, hs23, hs0123, hs0213, ha, hb, hc]
  simp only [Pi.zero_apply]
  push_cast
  ring

private lemma cAlt2Alt2_cVAlt3_cAlt2Alt2 :
    convS4 cAlt2Alt2 (convS4 cVAlt3 cAlt2Alt2) = fun π => (1 / 3 : ℚ) * cAlt2Alt2 π := by
  conv_lhs => arg 2; arg 2; rw [cAlt2Alt2_eq_scale]
  rw [convS4_cVAlt3_scale, convS4_cAlt2Alt2_scale, cAlt2Alt2_eq_scale]
  funext π
  rcases permOf_surj π with ⟨a, b, c, rfl⟩
  have hz : zConvAlt2Alt2 (zConvVAlt3 (fun σ => zAlt2Alt2 (tuple4 σ))) (permOf a b c) =
      16 * zAlt2Alt2 (tuple4 (permOf a b c)) := by
    revert a b c; decide
  rw [hz]
  push_cast
  ring

private lemma cVAlt3_cAlt2Alt2_cVAlt3 :
    convS4 cVAlt3 (convS4 cAlt2Alt2 cVAlt3) = fun π => (1 / 3 : ℚ) * (cVAlt3 π - cAlt4 π) := by
  conv_lhs => arg 2; arg 2; rw [cVAlt3_eq_scale]
  rw [convS4_cAlt2Alt2_scale, convS4_cVAlt3_scale, cVAlt3_eq_scale, cAlt4_eq_scale]
  funext π
  rcases permOf_surj π with ⟨a, b, c, rfl⟩
  have hz : zConvVAlt3 (zConvAlt2Alt2 (fun σ => zVAlt3 (tuple4 σ))) (permOf a b c) =
      16 * zVAlt3 (tuple4 (permOf a b c)) - 4 * zSign (tuple4 (permOf a b c)) := by
    revert a b c; decide
  rw [hz]
  push_cast
  ring

private lemma proj4_identities (V : Type) [AddCommGroup V] [Module ℚ V] :
    (projAlt4 V).comp (projAlt4 V) = projAlt4 V ∧
    (projVAlt3 V).comp (projVAlt3 V) = projVAlt3 V ∧
    (projAlt2Alt2 V).comp (projAlt2Alt2 V) = projAlt2Alt2 V ∧
    (projVAlt3 V).comp (projAlt4 V) = projAlt4 V ∧
    (projAlt4 V).comp (projVAlt3 V) = projAlt4 V ∧
    (projAlt2Alt2 V).comp (projAlt4 V) = 0 ∧
    (projAlt4 V).comp (projAlt2Alt2 V) = 0 ∧
    (projAlt2Alt2 V).comp ((projVAlt3 V).comp (projAlt2Alt2 V)) = (1 / 3 : ℚ) • projAlt2Alt2 V ∧
    (projVAlt3 V).comp ((projAlt2Alt2 V).comp (projVAlt3 V)) =
      (1 / 3 : ℚ) • (projVAlt3 V - projAlt4 V) := by
  rw [projAlt4_eq_evalS4, projVAlt3_eq_evalS4, projAlt2Alt2_eq_evalS4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [evalS4_comp, cAlt4_idem]
  · rw [evalS4_comp, cVAlt3_idem]
  · rw [evalS4_comp, cAlt2Alt2_idem]
  · rw [evalS4_comp, cVAlt3_cAlt4]
  · rw [evalS4_comp, cAlt4_cVAlt3]
  · rw [evalS4_comp, cAlt2Alt2_cAlt4]
    simp [evalS4]
  · rw [evalS4_comp, cAlt4_cAlt2Alt2]
    simp [evalS4]
  · rw [evalS4_comp, evalS4_comp, cAlt2Alt2_cVAlt3_cAlt2Alt2]
    simp only [evalS4, Finset.smul_sum, smul_smul]
  · rw [evalS4_comp, evalS4_comp, cVAlt3_cAlt2Alt2_cVAlt3]
    apply LinearMap.ext
    intro t
    simp only [evalS4, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      mul_sub, sub_smul, Finset.sum_sub_distrib, smul_sub, Finset.smul_sum, smul_smul]

private lemma projAlt4_on_mem (x : Alt4Sub V) : projAlt4 V x.1 = x.1 := by
  rcases x.2 with ⟨t, ht⟩
  rw [← ht]
  exact LinearMap.congr_fun (proj4_identities V).1 t

private noncomputable def theta (V : Type) [AddCommGroup V] [Module ℚ V] :
    VAlt3Sub V ≃ₗ[ℚ] Alt4Sub V × Alt2Alt2Sub V where
  toFun x :=
    (⟨projAlt4 V x.1, ⟨x.1, rfl⟩⟩,
      ⟨(3 : ℚ) • projAlt2Alt2 V x.1, ⟨(3 : ℚ) • x.1, by simp [map_smul]⟩⟩)
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [map_add, smul_add]
  map_smul' c x := by
    apply Prod.ext
    · apply Subtype.ext
      exact map_smul (projAlt4 V) c x.1
    · apply Subtype.ext
      change (3 : ℚ) • projAlt2Alt2 V (c • x.1) = c • ((3 : ℚ) • projAlt2Alt2 V x.1)
      rw [map_smul, smul_comm]
  invFun p :=
    ⟨p.1.1 + projVAlt3 V p.2.1, by
      refine ⟨p.1.1 + p.2.1, ?_⟩
      have h := (proj4_identities V).2.2.2.1
      rcases p.1.2 with ⟨t, ht⟩
      have h1 : projVAlt3 V p.1.1 = p.1.1 := by
        rw [← ht]
        exact LinearMap.congr_fun h t
      rw [map_add, h1]⟩
  left_inv x := by
    have hid := proj4_identities V
    apply Subtype.ext
    change projAlt4 V x.1 + projVAlt3 V ((3 : ℚ) • projAlt2Alt2 V x.1) = x.1
    rw [map_smul]
    rcases x.2 with ⟨t, ht⟩
    have h3223 := LinearMap.congr_fun hid.2.2.2.2.2.2.2.2 t
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply] at h3223
    rw [← ht, h3223, smul_smul]
    norm_num
    have h43 := LinearMap.congr_fun hid.2.2.2.2.1 t
    simp only [LinearMap.comp_apply] at h43
    rw [h43]
    abel
  right_inv p := by
    have hid := proj4_identities V
    apply Prod.ext
    · apply Subtype.ext
      change projAlt4 V (p.1.1 + projVAlt3 V p.2.1) = p.1.1
      rw [map_add, projAlt4_on_mem p.1]
      have h43 := LinearMap.congr_fun hid.2.2.2.2.1 p.2.1
      simp only [LinearMap.comp_apply] at h43
      rw [h43]
      rcases p.2.2 with ⟨t, ht⟩
      rw [← ht]
      have h422 := LinearMap.congr_fun hid.2.2.2.2.2.2.1 t
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h422
      rw [h422, add_zero]
    · apply Subtype.ext
      change (3 : ℚ) • projAlt2Alt2 V (p.1.1 + projVAlt3 V p.2.1) = p.2.1
      rw [map_add]
      rcases p.1.2 with ⟨t₁, ht₁⟩
      have h224 := LinearMap.congr_fun hid.2.2.2.2.2.1 t₁
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h224
      rw [← ht₁, h224, zero_add]
      rcases p.2.2 with ⟨t₂, ht₂⟩
      have h22322 := LinearMap.congr_fun hid.2.2.2.2.2.2.2.1 t₂
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h22322
      rw [← ht₂, h22322, smul_smul]
      norm_num

private lemma tensor4Map_comp_evalS4 (f : V →ₗ[ℚ] V') (c : Equiv.Perm (Fin 4) → ℚ) :
    (tensor4Map f).comp (evalS4 V c) = (evalS4 V' c).comp (tensor4Map f) := by
  apply LinearMap.ext
  intro t
  simp only [evalS4, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := LinearMap.congr_fun (tensor4Map_comp_permAction4 f σ) t
  simp only [LinearMap.comp_apply] at h
  rw [h]

private lemma theta_natural (f : V →ₗ[ℚ] V') (x : VAlt3Sub V) :
    theta V' (vAlt3Map f x) = (alt4Map f (theta V x).1, alt2Alt2Map f (theta V x).2) := by
  have h4 := LinearMap.congr_fun (tensor4Map_comp_evalS4 f cAlt4) x.1
  have h22 := LinearMap.congr_fun (tensor4Map_comp_evalS4 f cAlt2Alt2) x.1
  rw [← projAlt4_eq_evalS4, ← projAlt4_eq_evalS4] at h4
  rw [← projAlt2Alt2_eq_evalS4, ← projAlt2Alt2_eq_evalS4] at h22
  simp only [LinearMap.comp_apply] at h4 h22
  apply Prod.ext
  · apply Subtype.ext
    change projAlt4 V' (tensor4Map f x.1) = tensor4Map f (projAlt4 V x.1)
    exact h4.symm
  · apply Subtype.ext
    change (3 : ℚ) • projAlt2Alt2 V' (tensor4Map f x.1) =
      tensor4Map f ((3 : ℚ) • projAlt2Alt2 V x.1)
    rw [map_smul, h22]

end SchurWeyl4Proof

section SpecialLambdaRingProof

private lemma adams2_add {R : Type} [CommRing R] (lam : ℕ → R → R)
    (hpre : IsPreLambdaRing R lam) (x y : R) :
    adams2 lam (x + y) = adams2 lam x + adams2 lam y := by
  rcases hpre with ⟨h0, h1, hadd⟩
  have h2 := hadd 2 x y
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, h0, h1] at h2
  unfold adams2
  rw [h2]
  ring

private lemma adams2_mul {R : Type} [CommRing R] (lam : ℕ → R → R)
    (hpre : IsPreLambdaRing R lam)
    (hP2 : ∀ x y : R, lam 2 (x * y) = P2 (lam 1 x) (lam 2 x) (lam 1 y) (lam 2 y))
    (x y : R) :
    adams2 lam (x * y) = adams2 lam x * adams2 lam y := by
  rcases hpre with ⟨_, h1, _⟩
  unfold adams2 P2 at *
  rw [hP2 x y, h1 x, h1 y]
  ring

private lemma adams2_adams2 {R : Type} [CommRing R] (lam : ℕ → R → R)
    (hpre : IsPreLambdaRing R lam)
    (hP2 : ∀ x y : R, lam 2 (x * y) = P2 (lam 1 x) (lam 2 x) (lam 1 y) (lam 2 y))
    (hP22 : ∀ x : R, lam 2 (lam 2 x) = P22 (lam 1 x) (lam 3 x) (lam 4 x))
    (x : R) :
    adams2 lam (adams2 lam x) = adams4 lam x := by
  have hadd := adams2_add lam hpre
  have hmul := adams2_mul lam hpre hP2
  have hzero : adams2 lam 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    have h' : adams2 lam 0 + adams2 lam 0 - adams2 lam 0 = adams2 lam 0 - adams2 lam 0 := by
      rw [← h]
    simpa using h'
  have hneg : ∀ a : R, adams2 lam (-a) = -adams2 lam a := fun a => by
    have h := hadd a (-a)
    rw [add_neg_cancel, hzero] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hsub : ∀ a b : R, adams2 lam (a - b) = adams2 lam a - adams2 lam b := fun a b => by
    rw [sub_eq_add_neg, hadd, hneg, ← sub_eq_add_neg]
  have htwo : ∀ a : R, adams2 lam (2 * a) = 2 * adams2 lam a := fun a => by
    rw [two_mul, hadd, ← two_mul]
  have hsq : adams2 lam (x ^ 2) = (adams2 lam x) ^ 2 := by
    rw [sq, sq, hmul]
  have hlam2 : adams2 lam (lam 2 x) = (lam 2 x) ^ 2 - 2 * (x * lam 3 x - lam 4 x) := by
    unfold adams2
    rw [hP22 x, P22, hpre.2.1 x]
  change adams2 lam (x ^ 2 - 2 * lam 2 x) = adams4 lam x
  rw [hsub, htwo, hsq, hlam2]
  unfold adams2 adams4
  ring

private lemma binomLam_zero (x : ℚ) : binomLam 0 x = 1 := by
  simp [binomLam]

private lemma binomLam_one (x : ℚ) : binomLam 1 x = x := by
  simp [binomLam]

private lemma binomLam_succ (n : ℕ) (x : ℚ) :
    ((n + 1 : ℕ) : ℚ) * binomLam (n + 1) x = binomLam n x * (x - (n : ℚ)) := by
  unfold binomLam
  rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
  have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hf : (Nat.factorial n : ℚ) ≠ 0 := by positivity
  field_simp

private lemma binomLam_add (n : ℕ) (x y : ℚ) :
    binomLam n (x + y) = ∑ i ∈ Finset.range (n + 1), binomLam i x * binomLam (n - i) y := by
  induction n with
  | zero =>
    simp [binomLam_zero]
  | succ n ih =>
    have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    rw [binomLam_succ, ih, Finset.sum_mul]
    have hsplit :
        (∑ i ∈ Finset.range (n + 1),
          binomLam i x * binomLam (n - i) y * (x + y - (n : ℚ))) =
        (∑ i ∈ Finset.range (n + 1),
          ((i + 1 : ℕ) : ℚ) * binomLam (i + 1) x * binomLam (n - i) y) +
        (∑ i ∈ Finset.range (n + 1),
          binomLam i x * (((n - i + 1 : ℕ) : ℚ) * binomLam (n - i + 1) y)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcast : ((n - i : ℕ) : ℚ) + (i : ℚ) = (n : ℚ) := by
        exact_mod_cast Nat.sub_add_cancel hle
      rw [binomLam_succ i x, binomLam_succ (n - i) y, ← hcast]
      ring
    rw [hsplit]
    have hsum1 :
        (∑ i ∈ Finset.range (n + 1),
          ((i + 1 : ℕ) : ℚ) * binomLam (i + 1) x * binomLam (n - i) y) =
        ∑ j ∈ Finset.range (n + 2),
          (j : ℚ) * binomLam j x * binomLam (n + 1 - j) y := by
      symm
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.succ_sub_succ_eq_sub]
    have hsum2 :
        (∑ i ∈ Finset.range (n + 1),
          binomLam i x * (((n - i + 1 : ℕ) : ℚ) * binomLam (n - i + 1) y)) =
        ∑ j ∈ Finset.range (n + 2),
          ((n + 1 - j : ℕ) : ℚ) * (binomLam j x * binomLam (n + 1 - j) y) := by
      symm
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : n - i + 1 = n + 1 - i := by omega
      rw [hsub]
      ring
    rw [hsum1, hsum2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hle : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast : (j : ℚ) + ((n + 1 - j : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_sub_of_le hle
    rw [← hcast]
    ring

private lemma binomLam_2 (x : ℚ) : binomLam 2 x = x * (x - 1) / 2 := by
  unfold binomLam
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
    Nat.cast_zero, sub_zero, Nat.cast_one, Nat.factorial]
  norm_num

private lemma binomLam_3 (x : ℚ) : binomLam 3 x = x * (x - 1) * (x - 2) / 6 := by
  unfold binomLam
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
    Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat, Nat.factorial]
  norm_num

private lemma binomLam_4 (x : ℚ) :
    binomLam 4 x = x * (x - 1) * (x - 2) * (x - 3) / 24 := by
  unfold binomLam
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
    Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat, Nat.factorial]
  norm_num

private lemma binomLam_P2 (x y : ℚ) :
    binomLam 2 (x * y) = P2 (binomLam 1 x) (binomLam 2 x) (binomLam 1 y) (binomLam 2 y) := by
  unfold P2
  rw [binomLam_one, binomLam_one, binomLam_2, binomLam_2, binomLam_2]
  ring

private lemma binomLam_P22 (x : ℚ) :
    binomLam 2 (binomLam 2 x) = P22 (binomLam 1 x) (binomLam 3 x) (binomLam 4 x) := by
  unfold P22
  rw [binomLam_one, binomLam_2, binomLam_2, binomLam_3, binomLam_4]
  ring

private lemma binomLam_adams2 (x : ℚ) : adams2 binomLam x = x := by
  unfold adams2
  rw [binomLam_2]
  ring

private lemma binomLam_adams4 (x : ℚ) : adams4 binomLam x = x := by
  unfold adams4
  rw [binomLam_2, binomLam_3, binomLam_4]
  ring

end SpecialLambdaRingProof

theorem main_proof : type_of% @OMA.S_mo_75533.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun V _ _ => phi1 V, fun V V' _ _ _ _ f t => phi1_natural f t⟩
  · exact ⟨fun V W _ _ _ _ => phi2 V W, fun V V' W W' _ _ _ _ _ _ _ _ f g x => phi2_natural f g x⟩
  · exact ⟨fun V W _ _ _ _ => psiStab V W,
      fun V V' W W' _ _ _ _ _ _ _ _ f g x => psiStab_natural f g x⟩
  · intro V _ _
    exact proj4_identities V
  · exact ⟨fun V _ _ => theta V, fun V V' _ _ _ _ f x => theta_natural f x⟩
  · intro R _ lam hpre
    exact ⟨adams2_add lam hpre, adams2_mul lam hpre, adams2_adams2 lam hpre⟩
  · exact ⟨⟨binomLam_zero, binomLam_one, binomLam_add⟩,
      binomLam_P2, binomLam_P22, binomLam_adams2, binomLam_adams4⟩

end OMA.P_mo_75533

theorem OMA.solution : type_of% @OMA.S_mo_75533.main :=
  OMA.P_mo_75533.main_proof
