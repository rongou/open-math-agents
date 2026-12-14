import OMAStatements.S_mo_334769
import Mathlib.Data.ZMod.Basic

/-!
# Proof of mo-334769: Comodules do not form an exact category

We construct an explicit counterexample over `R = ZMod 4` with coalgebra
`C = ZMod 4 × ZMod 2`, where `R` acts on `ZMod 2` via reduction mod 2.
-/

namespace OMA.P334769

open scoped TensorProduct
open OMA.S_mo_334769

abbrev R : Type := ZMod 4

def cast2 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

local instance instModZ2 : Module R (ZMod 2) := Module.compHom (ZMod 2) cast2

abbrev C : Type := ZMod 4 × ZMod 2

def e0 : C := (1, 0)

def e1 : C := (0, 1)

lemma smul_prod_z2 (c : R) (m : ZMod 2) : c • ((0 : ZMod 4), m) = (0, cast2 c * m) := by
  ext
  · change c * (0 : ZMod 4) = 0
    ring
  · rfl

lemma two_smul_e1 : (2 : R) • e1 = 0 := by
  ext
  · change (2 : R) * 0 = 0
    ring
  · change cast2 2 * 1 = 0
    decide

def counitMap : C →ₗ[R] R where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def comulMap : C →ₗ[R] C ⊗[R] C where
  toFun x := x.1 • (e0 ⊗ₜ[R] e0) + ((0 : ZMod 4), x.2) ⊗ₜ[R] e0 + e0 ⊗ₜ[R] ((0 : ZMod 4), x.2)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    have hfst : ((0 : ZMod 4), x.2 + y.2) = ((0 : ZMod 4), x.2) + ((0 : ZMod 4), y.2) := by
      ext <;> simp
    rw [hfst, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  map_smul' c x := by
    have h1 : (c • x).1 = c * x.1 := rfl
    have h2 : ((0 : ZMod 4), (c • x).2) = c • ((0 : ZMod 4), x.2) := smul_prod_z2 c x.2
    rw [h1, h2, mul_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_add]
    rfl

lemma counit_e0 : counitMap e0 = 1 := rfl

lemma counit_snd (m : ZMod 2) : counitMap ((0 : ZMod 4), m) = 0 := rfl

lemma comul_e0 : comulMap e0 = e0 ⊗ₜ[R] e0 := by
  simp only [comulMap, e0, LinearMap.coe_mk, AddHom.coe_mk, one_smul]
  rw [show ((0 : ZMod 4), (0 : ZMod 2)) = (0 : C) from rfl,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, add_zero]

lemma comul_snd (m : ZMod 2) :
    comulMap ((0 : ZMod 4), m) = ((0 : ZMod 4), m) ⊗ₜ[R] e0 + e0 ⊗ₜ[R] ((0 : ZMod 4), m) := by
  simp [comulMap]

instance instCoalgebraC : Coalgebra R C where
  comul := comulMap
  counit := counitMap
  coassoc := by
    refine LinearMap.ext fun x => ?_
    change TensorProduct.assoc R C C C
        (comulMap.rTensor C (x.1 • (e0 ⊗ₜ[R] e0) + ((0 : ZMod 4), x.2) ⊗ₜ[R] e0 +
          e0 ⊗ₜ[R] ((0 : ZMod 4), x.2))) =
      comulMap.lTensor C (x.1 • (e0 ⊗ₜ[R] e0) + ((0 : ZMod 4), x.2) ⊗ₜ[R] e0 +
        e0 ⊗ₜ[R] ((0 : ZMod 4), x.2))
    simp only [map_add, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      comul_e0, comul_snd, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.assoc_tmul]
    abel
  rTensor_counit_comp_comul := by
    refine LinearMap.ext fun x => ?_
    change counitMap.rTensor C (x.1 • (e0 ⊗ₜ[R] e0) + ((0 : ZMod 4), x.2) ⊗ₜ[R] e0 +
        e0 ⊗ₜ[R] ((0 : ZMod 4), x.2)) = 1 ⊗ₜ[R] x
    simp only [map_add, map_smul, LinearMap.rTensor_tmul, counit_e0, counit_snd,
      TensorProduct.zero_tmul, add_zero]
    have hx : x.1 • e0 + ((0 : ZMod 4), x.2) = x := by
      ext
      · change x.1 * 1 + 0 = x.1
        ring
      · change cast2 x.1 * 0 + x.2 = x.2
        ring
    rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_add, hx]
  lTensor_counit_comp_comul := by
    refine LinearMap.ext fun x => ?_
    change counitMap.lTensor C (x.1 • (e0 ⊗ₜ[R] e0) + ((0 : ZMod 4), x.2) ⊗ₜ[R] e0 +
        e0 ⊗ₜ[R] ((0 : ZMod 4), x.2)) = x ⊗ₜ[R] 1
    simp only [map_add, map_smul, LinearMap.lTensor_tmul, counit_e0, counit_snd,
      TensorProduct.tmul_zero, add_zero]
    have hx : x.1 • e0 + ((0 : ZMod 4), x.2) = x := by
      ext
      · change x.1 * 1 + 0 = x.1
        ring
      · change cast2 x.1 * 0 + x.2 = x.2
        ring
    rw [TensorProduct.smul_tmul', ← TensorProduct.add_tmul, hx]

def trivComodule (M : Type) [AddCommGroup M] [Module R M] : RightComodule R C M where
  coaction := (TensorProduct.mk R M C).flip e0
  coassoc := by
    refine LinearMap.ext fun m => ?_
    simp [Coalgebra.comul, comul_e0]
  counit := by
    refine LinearMap.ext fun m => ?_
    simp [Coalgebra.counit, counit_e0]

def trivComoduleHom {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : ComoduleHom (trivComodule M) (trivComodule N) where
  toLinearMap := f
  map_coaction := by
    refine LinearMap.ext fun m => ?_
    simp [trivComodule]

def iFun (x : ZMod 2) : ZMod 4 := 2 * (x.val : ZMod 4)

def iLin : ZMod 2 →ₗ[R] ZMod 4 where
  toFun := iFun
  map_add' x y := by revert x y; decide
  map_smul' c x := by
    change iFun (cast2 c * x) = c * iFun x
    revert c x
    decide

def pLin : ZMod 4 →ₗ[R] ZMod 2 where
  toFun := cast2
  map_add' x y := map_add cast2 x y
  map_smul' c x := by
    change cast2 (c * x) = cast2 c * cast2 x
    exact map_mul cast2 c x

def coactionT : C →ₗ[R] C ⊗[R] C where
  toFun x := x ⊗ₜ[R] e0 + ((0 : ZMod 4), cast2 x.1) ⊗ₜ[R] e1
  map_add' x y := by
    have hfst : ((0 : ZMod 4), cast2 (x + y).1) =
        ((0 : ZMod 4), cast2 x.1) + ((0 : ZMod 4), cast2 y.1) := by
      ext
      · rfl
      · exact map_add cast2 x.1 y.1
    rw [hfst, TensorProduct.add_tmul, TensorProduct.add_tmul]
    abel
  map_smul' c x := by
    have h1 : ((0 : ZMod 4), cast2 (c • x).1) = c • ((0 : ZMod 4), cast2 x.1) := by
      rw [smul_prod_z2]
      ext
      · rfl
      · exact map_mul cast2 c x.1
    change (c • x) ⊗ₜ[R] e0 + ((0 : ZMod 4), cast2 (c • x).1) ⊗ₜ[R] e1 =
      c • (x ⊗ₜ[R] e0 + ((0 : ZMod 4), cast2 x.1) ⊗ₜ[R] e1)
    rw [h1, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', smul_add]

lemma coactionT_snd (m : ZMod 2) : coactionT ((0 : ZMod 4), m) = ((0 : ZMod 4), m) ⊗ₜ[R] e0 := by
  simp only [coactionT, LinearMap.coe_mk, AddHom.coe_mk, map_zero]
  rw [show ((0 : ZMod 4), (0 : ZMod 2)) = (0 : C) from rfl, TensorProduct.zero_tmul, add_zero]

def mT : RightComodule R C C where
  coaction := coactionT
  coassoc := by
    refine LinearMap.ext fun x => ?_
    change TensorProduct.assoc R C C C
        (coactionT.rTensor C (x ⊗ₜ[R] e0 + ((0 : ZMod 4), cast2 x.1) ⊗ₜ[R] e1)) =
      comulMap.lTensor C (x ⊗ₜ[R] e0 + ((0 : ZMod 4), cast2 x.1) ⊗ₜ[R] e1)
    simp only [map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, coactionT_snd,
      comul_e0, comul_snd, e1]
    change TensorProduct.assoc R C C C
        (((x ⊗ₜ[R] e0 + ((0 : ZMod 4), cast2 x.1) ⊗ₜ[R] (0, 1)) ⊗ₜ[R] e0) +
          (((0 : ZMod 4), cast2 x.1) ⊗ₜ[R] e0) ⊗ₜ[R] (0, 1)) =
      x ⊗ₜ[R] (e0 ⊗ₜ[R] e0) +
        ((0 : ZMod 4), cast2 x.1) ⊗ₜ[R] (((0 : ZMod 4), (1 : ZMod 2)) ⊗ₜ[R] e0 +
          e0 ⊗ₜ[R] ((0 : ZMod 4), (1 : ZMod 2)))
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  counit := by
    refine LinearMap.ext fun x => ?_
    change counitMap.lTensor C (x ⊗ₜ[R] e0 + ((0 : ZMod 4), cast2 x.1) ⊗ₜ[R] e1) = x ⊗ₜ[R] 1
    simp [counit_e0, counit_snd, e1]

def hFun (x : C) : ZMod 4 := 2 * x.1 + 2 * (x.2.val : ZMod 4)

def hLin : C →ₗ[R] ZMod 4 where
  toFun := hFun
  map_add' x y := by
    rcases x with ⟨a₁, b₁⟩
    rcases y with ⟨a₂, b₂⟩
    change hFun (a₁ + a₂, b₁ + b₂) = hFun (a₁, b₁) + hFun (a₂, b₂)
    revert a₁ a₂ b₁ b₂
    decide
  map_smul' c x := by
    rcases x with ⟨a, b⟩
    change hFun (c * a, cast2 c * b) = c * hFun (a, b)
    revert c a b
    decide

lemma hFun_snd_tmul_e1 (m : ZMod 2) : hLin ((0 : ZMod 4), m) ⊗ₜ[R] e1 = 0 := by
  have hm : hLin ((0 : ZMod 4), m) = (2 : R) • (m.val : ZMod 4) := by
    change 2 * (0 : ZMod 4) + 2 * (m.val : ZMod 4) = 2 * (m.val : ZMod 4)
    ring
  rw [hm, TensorProduct.smul_tmul, two_smul_e1, TensorProduct.tmul_zero]

def hHom : ComoduleHom mT (trivComodule (ZMod 4)) where
  toLinearMap := hLin
  map_coaction := by
    refine LinearMap.ext fun x => ?_
    change (hLin x) ⊗ₜ[R] e0 =
      hLin.rTensor C (x ⊗ₜ[R] e0 + ((0 : ZMod 4), cast2 x.1) ⊗ₜ[R] e1)
    simp only [map_add, LinearMap.rTensor_tmul, hFun_snd_tmul_e1, add_zero]

def testBilin : ZMod 2 →ₗ[R] C →ₗ[R] ZMod 2 where
  toFun k :=
    { toFun := fun c => k * c.2
      map_add' := fun c₁ c₂ => by simp [mul_add]
      map_smul' := fun r c => by
        change k * (cast2 r * c.2) = cast2 r * (k * c.2)
        ring }
  map_add' k₁ k₂ := by
    refine LinearMap.ext fun c => ?_
    simp [add_mul]
  map_smul' r k := by
    refine LinearMap.ext fun c => ?_
    change (cast2 r * k) * c.2 = cast2 r * (k * c.2)
    ring

end OMA.P334769

-- same proof as the merged one, with the restated lemma replaced by the statement itself
open scoped TensorProduct in
open OMA.P334769 OMA.S_mo_334769 in
theorem OMA.solution : type_of% @OMA.S_mo_334769.main := by
  letI := instModZ2
  refine ⟨R, C, inferInstance, inferInstance, inferInstance, instCoalgebraC,
    ZMod 2, ZMod 4, ZMod 2, inferInstance, instModZ2, inferInstance, inferInstance,
    inferInstance, instModZ2, trivComodule (ZMod 2), trivComodule (ZMod 4),
    trivComodule (ZMod 2), trivComoduleHom iLin, trivComoduleHom pLin, ?_, ?_, ?_,
    C, inferInstance, inferInstance, mT, hHom, ?_, ?_⟩
  · intro x y hxy
    change iFun x = iFun y at hxy
    revert x y hxy
    decide
  · intro y
    have hex : ∀ y : ZMod 2, ∃ x : ZMod 4, cast2 x = y := by decide
    exact hex y
  · ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker, trivComoduleHom]
    change (∃ y : ZMod 2, iFun y = x) ↔ cast2 x = 0
    revert x
    decide
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, trivComoduleHom, hHom]
    rcases x with ⟨a, b⟩
    change cast2 (hFun (a, b)) = 0
    revert a b
    decide
  · rintro ⟨g, hg⟩
    have hg10 : g.toLinearMap ((1 : ZMod 4), (0 : ZMod 2)) = 1 := by
      have heq := LinearMap.congr_fun hg ((1 : ZMod 4), (0 : ZMod 2))
      change iFun (g.toLinearMap (1, 0)) = hFun (1, 0) at heq
      generalize g.toLinearMap (1, 0) = v at heq
      revert v heq
      decide
    have hg01 : g.toLinearMap ((0 : ZMod 4), (1 : ZMod 2)) = 1 := by
      have heq := LinearMap.congr_fun hg ((0 : ZMod 4), (1 : ZMod 2))
      change iFun (g.toLinearMap (0, 1)) = hFun (0, 1) at heq
      generalize g.toLinearMap (0, 1) = v at heq
      revert v heq
      decide
    have hcomp := LinearMap.congr_fun g.map_coaction ((1 : ZMod 4), (0 : ZMod 2))
    change g.toLinearMap ((1 : ZMod 4), (0 : ZMod 2)) ⊗ₜ[R] e0 =
      g.toLinearMap.rTensor C
        (((1 : ZMod 4), (0 : ZMod 2)) ⊗ₜ[R] e0 + ((0 : ZMod 4), cast2 1) ⊗ₜ[R] e1) at hcomp
    have hcast1 : cast2 (1 : ZMod 4) = 1 := by decide
    rw [map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hg10, hcast1, hg01] at hcomp
    have hzero : (1 : ZMod 2) ⊗ₜ[R] e1 = 0 := by
      have := congrArg (fun t => t - (1 : ZMod 2) ⊗ₜ[R] e0) hcomp
      simpa using this.symm
    have hlifted := congrArg (TensorProduct.lift testBilin) hzero
    simp only [TensorProduct.lift.tmul, map_zero, testBilin, LinearMap.coe_mk,
      AddHom.coe_mk, e1, mul_one] at hlifted
    exact absurd hlifted (by decide)
