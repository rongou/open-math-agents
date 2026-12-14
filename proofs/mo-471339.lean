import OMAStatements.S_mo_471339
import Mathlib

open HopfAlgebra Bialgebra TensorProduct Algebra.TensorProduct
open OMA.S_mo_471339
namespace Counter
abbrev G := Equiv.Perm (Fin 3)
abbrev A := MonoidAlgebra ℂ G
noncomputable def b (g : G) : A := MonoidAlgebra.single g 1
lemma bm (g h : G) : b g * b h = b (g*h) := by simp [b, MonoidAlgebra.single_mul_single]
lemma b1 : b 1 = 1 := rfl
lemma bc (g : G) : comulAlgHom ℂ A (b g) = b g ⊗ₜ[ℂ] b g := by simp [b]
lemma be (g : G) : counitAlgHom ℂ A (b g) = 1 := by simp [b]
lemma bs (g : G) : antipode ℂ (b g) = b g⁻¹ := by simp [b, MonoidAlgebra.antipode_single]
noncomputable def T (g : G) : A ⊗[ℂ] A := (1/2 : ℂ) • ((1:A) ⊗ₜ[ℂ] (1:A) + b g ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] b g - b g ⊗ₜ[ℂ] b g)
lemma sq (g : G) (h : g*g=1) : T g * T g = 1 := by
  simp [T, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, tmul_mul_tmul, bm, h, b1, Algebra.TensorProduct.one_def]
  module
noncomputable def U (g : G) (h : g*g=1) : (A ⊗[ℂ] A)ˣ := ⟨T g,T g,sq g h,sq g h⟩
lemma ccb (g : G) : Coalgebra.comul (R := ℂ) (b g) = b g ⊗ₜ[ℂ] b g := bc g
lemma ceb (g : G) : Coalgebra.counit (R := ℂ) (b g) = 1 := be g
lemma qt (g : G) (h : g*g=1) : IsQuasitriangular (T g) := by
  constructor <;> simp [comulLeft, comulRight, r13, r12, r23, T, TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, tmul_mul_tmul, ccb, bm, h, b1, Algebra.TensorProduct.one_def] <;> try module
lemma tw (g : G) (h : g*g=1) : IsDrinfeldTwist (T g) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [comulLeft, comulRight, r12, r23, T, TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, tmul_mul_tmul, ccb, ceb, bm, h, b1, Algebra.TensorProduct.one_def] <;> try module
lemma dT (g : G) (h : g*g=1) (i : g⁻¹=g) : drinfeldElement (T g) = b g := by
  simp [drinfeldElement, OMA.S_mo_471339.flip, T, bs, i, bm, h, b1]
  module
end Counter
open Counter
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471339.main) := by
  intro H
  let g : G := Equiv.swap 0 1
  let k : G := Equiv.swap 1 2
  have hg : g*g=1 := by decide
  have hk : k*k=1 := by decide
  let v : Aˣ := ⟨b k,b k,by rw [bm,hk,b1],by rw [bm,hk,b1]⟩
  have hv : twistElement (U k hk).val = v.val := dT k hk (by decide)
  have hw : IsUnit (twistElement (U k hk).val) := hv ▸ v.isUnit
  have E := H A (U g hg) (U k hk) (qt g hg) (tw k hk) hw
  have V : hw.unit = v := Units.ext (hw.unit_spec.trans hv)
  rw [twistedDrinfeldElement,V,show (U g hg).val = T g from rfl,dT g hg (by decide)] at E
  have Q := congrArg (fun x : A => x.coeff g) E
  simp [twistedR, twistedAntipode, U, T, v, OMA.S_mo_471339.flip, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, tmul_mul_tmul, bm, bs] at Q
  dsimp [g, k] at Q
  simp (disch := decide) [b, Finsupp.single_apply] at Q
  have hp1 : ((Equiv.swap 1 2 : G) * ((Equiv.swap 0 1 : G) * Equiv.swap 1 2) * Equiv.swap 1 2 *
      (Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2) = Equiv.swap 0 1) := by decide
  have hp2 : ((Equiv.swap 1 2 : G) * Equiv.swap 0 1 * Equiv.swap 1 2 *
      (Equiv.swap 0 1 * Equiv.swap 1 2) = Equiv.swap 0 1) := by decide
  simp only [if_pos hp1, if_pos hp2] at Q
  norm_num at Q
