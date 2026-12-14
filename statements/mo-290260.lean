import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Algebra.DirectSum.Module

/-!
# Hopf-Galois extensions where the "extension" is a module?

Source: https://mathoverflow.net/questions/290260
Credit: @yhay81

The question recalls the definition of an `H`-Hopf-Galois extension `A → B`
for a Hopf algebra `H`: `H` coacts on `B`, the coinvariants `B^{co H}`
(the equalizer of the coaction and `b ↦ b ⊗ 1`) recover `A`, and the
canonical Galois map `B ⊗_A B → B ⊗ H` is an isomorphism.
We formalize this classical characterization for the group-algebra Hopf
algebra `H = R[G]` (for any group `G` written additively, modeled as `G →₀ R`)
coacting on a commutative `G`-graded `R`-algebra `B = ⨁_{g : G} 𝒜 g`:
1. The coinvariants `{b : B | coact b = b ⊗ 1}` coincide with the degree-0
   subalgebra `𝒜 0`.
2. When `B` is strongly `G`-graded (`∀ g : G`, `1` is a finite sum of products
   `u * v` with `u ∈ 𝒜 (-g)` and `v ∈ 𝒜 g`), the canonical Galois map
   `B ⊗_{𝒜 0} B → B ⊗_R R[G]` is bijective.
-/

open scoped TensorProduct DirectSum

namespace OMA.S_mo_290260

section GradedHopfGalois

variable {R : Type} [CommRing R] {G : Type} [AddGroup G] [DecidableEq G]
  {B : Type} [CommRing B] [Algebra R B]
  (𝒜 : G → Submodule R B) [GradedRing 𝒜]

/-- The degree-0 subalgebra `B₀ = 𝒜 0` of a `G`-graded `R`-algebra `B`. -/
def degZeroSubalgebra : Subalgebra R B where
  carrier := (𝒜 0 : Set B)
  mul_mem' ha hb := by simpa using SetLike.GradedMul.mul_mem ha hb
  one_mem' := SetLike.GradedOne.one_mem
  add_mem' ha hb := (𝒜 0).add_mem ha hb
  zero_mem' := (𝒜 0).zero_mem
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (𝒜 0).smul_mem r SetLike.GradedOne.one_mem

/-- The `R[G]`-coaction `B →ₗ[R] B ⊗[R] (G →₀ R)` sending `b_g ↦ b_g ⊗ g`. -/
noncomputable def coact : B →ₗ[R] (B ⊗[R] (G →₀ R)) :=
  (DirectSum.toModule R G (B ⊗[R] (G →₀ R)) fun g =>
    ((TensorProduct.mk R B (G →₀ R)).flip (Finsupp.single g (1 : R))).comp (𝒜 g).subtype).comp
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

/-- Auxiliary `R`-linear multiplication on the left tensor factor. -/
noncomputable def mulLeftTensor (a : B) : (B ⊗[R] (G →₀ R)) →ₗ[R] (B ⊗[R] (G →₀ R)) :=
  (LinearMap.mulLeft R a).rTensor (G →₀ R)

/-- Auxiliary `B₀`-bilinear map defining the canonical Galois map. -/
noncomputable def galoisBilin :
    B →ₗ[degZeroSubalgebra 𝒜] B →ₗ[degZeroSubalgebra 𝒜] (B ⊗[R] (G →₀ R)) where
  toFun a :=
    { toFun := fun b => mulLeftTensor a (coact 𝒜 b)
      map_add' := fun b₁ b₂ => by simp
      map_smul' := fun c b => by
        change mulLeftTensor a (coact 𝒜 ((c : B) * b)) =
          c • mulLeftTensor a (coact 𝒜 b)
        have hcoact : coact 𝒜 ((c : B) * b) =
            mulLeftTensor (c : B) (coact 𝒜 b) := by
          induction b using DirectSum.Decomposition.inductionOn 𝒜 with
          | zero => simp
          | @homogeneous g x =>
            have hc : (c : B) ∈ 𝒜 0 := c.2
            have hcx : (c : B) * (x : B) ∈ 𝒜 g := by
              simpa using SetLike.GradedMul.mul_mem hc x.2
            simp only [coact, mulLeftTensor, LinearMap.comp_apply, LinearEquiv.coe_coe,
              DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ x.2,
              DirectSum.decompose_of_mem _ hcx]
            change (DirectSum.toModule R G (B ⊗[R] (G →₀ R)) _)
                (DirectSum.lof R G (fun i => 𝒜 i) g ⟨(c : B) * (x : B), hcx⟩) =
              ((LinearMap.mulLeft R (c : B)).rTensor (G →₀ R))
                ((DirectSum.toModule R G (B ⊗[R] (G →₀ R)) _)
                  (DirectSum.lof R G (fun i => 𝒜 i) g x))
            simp [DirectSum.toModule_lof]
          | add x y hx hy => simp [mul_add, map_add, hx, hy]
        rw [hcoact]
        induction coact 𝒜 b using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
          simp only [mulLeftTensor, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply]
          change (a * ((c : B) * x)) ⊗ₜ[R] y = ((c : B) * (a * x)) ⊗ₜ[R] y
          rw [mul_left_comm]
        | add x y hx hy => simp [map_add, smul_add, hx, hy] }
  map_add' a₁ a₂ := by
    ext b
    change mulLeftTensor (a₁ + a₂) (coact 𝒜 b) =
      mulLeftTensor a₁ (coact 𝒜 b) + mulLeftTensor a₂ (coact 𝒜 b)
    induction coact 𝒜 b using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp [mulLeftTensor, add_mul, TensorProduct.add_tmul]
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      exact add_add_add_comm _ _ _ _
  map_smul' c a := by
    ext b
    change mulLeftTensor ((c : B) * a) (coact 𝒜 b) =
      c • mulLeftTensor a (coact 𝒜 b)
    induction coact 𝒜 b using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [mulLeftTensor, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply]
      change ((c : B) * a * x) ⊗ₜ[R] y = ((c : B) * (a * x)) ⊗ₜ[R] y
      rw [mul_assoc]
    | add x y hx hy => simp [map_add, smul_add, hx, hy]

/-- The canonical Galois map `B ⊗_{B₀} B → B ⊗_R R[G]` sending `a ⊗ b ↦ ∑_g (a * b_g) ⊗ g`. -/
noncomputable def galoisMap :
    (B ⊗[degZeroSubalgebra 𝒜] B) →ₗ[degZeroSubalgebra 𝒜] (B ⊗[R] (G →₀ R)) :=
  TensorProduct.lift (galoisBilin 𝒜)

end GradedHopfGalois

theorem main :
    ∀ (R : Type) [CommRing R] (G : Type) [AddGroup G] [DecidableEq G]
      (B : Type) [CommRing B] [Algebra R B]
      (𝒜 : G → Submodule R B) [GradedRing 𝒜],
      (∀ b : B, coact 𝒜 b = b ⊗ₜ[R] Finsupp.single (0 : G) (1 : R) ↔ b ∈ 𝒜 0) ∧
      ((∀ g : G, ∃ s : Finset (B × B),
          (∀ p ∈ s, p.1 ∈ 𝒜 (-g) ∧ p.2 ∈ 𝒜 g) ∧ ∑ p ∈ s, p.1 * p.2 = 1) →
        Function.Bijective (galoisMap 𝒜)) := by
  sorry

end OMA.S_mo_290260
