import OMAStatements.S_mo_238636

/-
Crux. For every complex Lie algebra G, complex vector space F, and complex
G-module N, put U = UniversalEnvelopingAlgebra ℂ G and let
ρ : U →ₐ[ℂ] Module.End ℂ N extend the action of G on N. For every
H : U ⊗[ℂ] F →ₗ⁅ℂ,G⁆ N, with G acting on U ⊗[ℂ] F by left multiplication,
and every a b : U and v : F, H ((a * b) ⊗ₜ[ℂ] v) = ρ a (H (b ⊗ₜ[ℂ] v)).
-/

namespace OMA.S_mo_238636

open scoped TensorProduct
open UniversalEnvelopingAlgebra (ι mkAlgHom)
open LieSubmodule.Quotient (mk' mk_eq_zero surjective_mk')

variable {G : Type*} [LieRing G] [LieAlgebra ℂ G]
variable {F : Type*} [AddCommGroup F] [Module ℂ F]
variable {N : Type*} [AddCommGroup N] [Module ℂ N]
  [LieRingModule G N] [LieModule ℂ G N]

private abbrev U (G : Type*) [LieRing G] [LieAlgebra ℂ G] :=
  UniversalEnvelopingAlgebra ℂ G

private def envelopingAction : U G →ₐ[ℂ] Module.End ℂ N :=
  UniversalEnvelopingAlgebra.lift ℂ (LieModule.toEnd ℂ G N)

private theorem envelopingAction_ι (x : G) (n : N) :
    envelopingAction (ι ℂ x) n = ⁅x, n⁆ :=
  LinearMap.congr_fun
    (UniversalEnvelopingAlgebra.lift_ι_apply ℂ (LieModule.toEnd ℂ G N) x) n

private theorem lie_tmul_eq (x : G) (a : U G) (v : F) :
    ⁅x, a ⊗ₜ[ℂ] v⁆ = (ι ℂ x * a) ⊗ₜ[ℂ] v :=
  rfl

private theorem tensorHom_mul (H : U G ⊗[ℂ] F →ₗ⁅ℂ,G⁆ N)
    (a b : U G) (v : F) :
    H ((a * b) ⊗ₜ[ℂ] v) = envelopingAction a (H (b ⊗ₜ[ℂ] v)) := by
  obtain ⟨t, rfl⟩ := (show Function.Surjective (mkAlgHom ℂ G) from
    RingCon.mkₐ_surjective (UniversalEnvelopingAlgebra.ringCon ℂ G)) a
  induction t using TensorAlgebra.induction generalizing b with
  | algebraMap c =>
      rw [AlgHom.commutes, ← Algebra.smul_def, ← TensorProduct.smul_tmul', map_smul,
        AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      rfl
  | ι x =>
      change H ((ι ℂ x * b) ⊗ₜ[ℂ] v) = envelopingAction (ι ℂ x) (H (b ⊗ₜ[ℂ] v))
      rw [← lie_tmul_eq, LieModuleHom.map_lie, envelopingAction_ι]
  | mul t s ht hs =>
      rw [map_mul, mul_assoc, ht, hs, map_mul, Module.End.mul_apply]
  | add t s ht hs =>
      rw [map_add, add_mul, TensorProduct.add_tmul, map_add, ht, hs, map_add]
      rfl

private def extendTensor (f : F →ₗ[ℂ] N) :
    U G ⊗[ℂ] F →ₗ⁅ℂ,G⁆ N where
  __ := TensorProduct.lift (envelopingAction.toLinearMap.compl₂ f)
  map_lie' {x t} := by
    change TensorProduct.lift _ ⁅x, t⁆ = ⁅x, TensorProduct.lift _ t⁆
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
        rw [lie_tmul_eq, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
        change envelopingAction (ι ℂ x * a) (f v) = ⁅x, envelopingAction a (f v)⁆
        rw [map_mul, Module.End.mul_apply, envelopingAction_ι]
    | add t s ht hs => simp only [lie_add, map_add, ht, hs]

private theorem extendTensor_tmul (f : F →ₗ[ℂ] N) (a : U G) (v : F) :
    extendTensor f (a ⊗ₜ[ℂ] v) = envelopingAction a (f v) :=
  TensorProduct.lift.tmul a v

private theorem tensorHom_ext {H K : U G ⊗[ℂ] F →ₗ⁅ℂ,G⁆ N}
    (h : ∀ v : F, H (1 ⊗ₜ[ℂ] v) = K (1 ⊗ₜ[ℂ] v)) : H = K := by
  have he : H.toLinearMap = K.toLinearMap := by
    apply TensorProduct.ext'
    intro a v
    change H (a ⊗ₜ[ℂ] v) = K (a ⊗ₜ[ℂ] v)
    rw [← mul_one a, tensorHom_mul, tensorHom_mul, h]
  exact LieModuleHom.ext (LinearMap.congr_fun he)

variable (d : ParabolicData G) [LieRingModule d.levi F]

private def vermaGenerator : F →ₗ[ℂ] GeneralizedVerma d F :=
  (mk' (vermaRelations d F)).toLinearMap.comp (TensorProduct.mk ℂ (U G) F 1)

private theorem lie_vermaGenerator (x : d.levi) (v : F) :
    ⁅((x : d.p) : G), vermaGenerator d v⁆ = vermaGenerator d ⁅x, v⁆ := by
  let q := mk' (vermaRelations d F)
  have h : q (ι ℂ ((x : d.p) : G) ⊗ₜ[ℂ] v - 1 ⊗ₜ[ℂ] ⁅x, v⁆) = 0 :=
    (mk_eq_zero _).2 (LieSubmodule.subset_lieSpan (Set.mem_union_left _ ⟨(x, v), rfl⟩))
  rw [map_sub, sub_eq_zero] at h
  change ⁅((x : d.p) : G), q (1 ⊗ₜ[ℂ] v)⁆ = q (1 ⊗ₜ[ℂ] ⁅x, v⁆)
  rw [← LieModuleHom.map_lie, lie_tmul_eq, mul_one]
  exact h

private theorem lie_vermaGenerator_nilradical (y : d.nilradical) (v : F) :
    ⁅((y : d.p) : G), vermaGenerator d v⁆ = 0 := by
  change ⁅((y : d.p) : G), mk' (vermaRelations d F) (1 ⊗ₜ[ℂ] v)⁆ = 0
  rw [← LieModuleHom.map_lie, lie_tmul_eq, mul_one, mk_eq_zero]
  exact LieSubmodule.subset_lieSpan (Set.mem_union_right _ ⟨(y, v), rfl⟩)

private def restrictVerma (g : GeneralizedVerma d F →ₗ⁅ℂ,G⁆ N) :
    F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N where
  __ := LinearMap.codRestrict (zeroCohomology d N).toSubmodule
    (g.toLinearMap.comp (vermaGenerator d)) (by
      intro v y
      change ⁅((y : d.p) : G), g (vermaGenerator d v)⁆ = 0
      rw [← g.map_lie, lie_vermaGenerator_nilradical d, map_zero])
  map_lie' {x v} := by
    apply Subtype.ext
    change g (vermaGenerator d ⁅x, v⁆) = ⁅((x : d.p) : G), g (vermaGenerator d v)⁆
    rw [← g.map_lie, lie_vermaGenerator d]

private def extendVerma (f : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) :
    GeneralizedVerma d F →ₗ⁅ℂ,G⁆ N := by
  let H := extendTensor (G := G) ((zeroCohomology d N).incl.comp f).toLinearMap
  let S := vermaRelations d F
  have h : S ≤ H.ker := by
    apply LieSubmodule.lieSpan_le.mpr
    rintro a (⟨⟨x, v⟩, rfl⟩ | ⟨⟨y, v⟩, rfl⟩)
    · change H (ι ℂ ((x : d.p) : G) ⊗ₜ[ℂ] v - 1 ⊗ₜ[ℂ] ⁅x, v⁆) = 0
      dsimp only [H]
      rw [map_sub, extendTensor_tmul, extendTensor_tmul,
        envelopingAction_ι, map_one]
      change ⁅((x : d.p) : G), (f v : N)⁆ - (f ⁅x, v⁆ : N) = 0
      rw [f.map_lie]
      exact sub_self _
    · change H (ι ℂ ((y : d.p) : G) ⊗ₜ[ℂ] v) = 0
      dsimp only [H]
      rw [extendTensor_tmul, envelopingAction_ι]
      exact (f v).property y
  exact
    { S.toSubmodule.liftQ H.toLinearMap h with
      map_lie' := fun {x t} => by
        obtain ⟨z, rfl⟩ := surjective_mk' S t
        rw [← LieModuleHom.map_lie (mk' S)]
        exact H.map_lie x z }

private theorem extendVerma_generator (f : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) (v : F) :
    extendVerma d f (vermaGenerator d v) = (f v : N) := by
  change extendTensor (G := G) ((zeroCohomology d N).incl.comp f).toLinearMap (1 ⊗ₜ[ℂ] v) = _
  rw [extendTensor_tmul, map_one]
  rfl

private def vermaHomEquiv :
    (GeneralizedVerma d F →ₗ⁅ℂ,G⁆ N) ≃ₗ[ℂ] (F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) where
  toFun := restrictVerma d
  invFun := extendVerma d
  left_inv g := by
    let q := mk' (vermaRelations d F)
    have h : (extendVerma d (restrictVerma d g)).comp q = g.comp q := by
      apply tensorHom_ext
      intro v
      exact extendVerma_generator d (restrictVerma d g) v
    apply LieModuleHom.ext
    intro t
    obtain ⟨z, rfl⟩ := surjective_mk' _ t
    exact LieModuleHom.congr_fun h z
  right_inv f := LieModuleHom.ext fun v => Subtype.ext (extendVerma_generator d f v)
  map_add' g h := LieModuleHom.ext fun v => Subtype.ext rfl
  map_smul' c g := LieModuleHom.ext fun v => Subtype.ext rfl

end OMA.S_mo_238636

theorem OMA.solution : type_of% @OMA.S_mo_238636.main := by
  intro G _ _ _ _ d μ F _ _ _ _ _ _ _ N _ _ _ _ _
  exact ⟨OMA.S_mo_238636.vermaHomEquiv d⟩
