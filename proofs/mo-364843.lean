import OMAStatements.S_mo_364843
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_364843.main := by
  intro F K L _ _ _ _ _ _ _ _
  classical
  let φF : (L ⊗[F] K) →ₐ[F] ((K →ₐ[F] L) → L) :=
    AlgHom.pi fun σ : K →ₐ[F] L =>
      Algebra.TensorProduct.lift (AlgHom.id F L) σ fun _ _ => mul_comm _ _
  let φ : (L ⊗[F] K) →ₐ[L] ((K →ₐ[F] L) → L) :=
    { φF with
      commutes' := fun l => by
        ext σ
        change (Algebra.TensorProduct.lift (AlgHom.id F L) σ (fun _ _ => mul_comm _ _)) (l ⊗ₜ[F] (1 : K)) = l
        erw [Algebra.TensorProduct.lift_tmul]
        simp }
  have hfin_hom : Finite (K →ₐ[F] L) :=
    Finite.of_fintype (K →ₐ[F] L)
  have hcard : Fintype.card (K →ₐ[F] L) = Module.finrank F K := AlgHom.card F K L
  let B : Module.Basis (Fin (Module.finrank F K)) F K := Module.finBasis F K
  let BL : Module.Basis (Fin (Module.finrank F K)) L (L ⊗[F] K) := B.baseChange L
  have hfd_dom : FiniteDimensional L (L ⊗[F] K) := Module.Finite.of_basis BL
  have hfinrank_dom : Module.finrank L (L ⊗[F] K) = Module.finrank F K := by
    rw [Module.finrank_eq_card_basis BL, Fintype.card_fin]
  have hfinrank_cod : Module.finrank L ((K →ₐ[F] L) → L) = Module.finrank F K := by
    rw [Module.finrank_pi, hcard]
  have hsurj : Function.Surjective φ.toLinearMap := by
    rw [← LinearMap.dualMap_injective_iff]
    rw [injective_iff_map_eq_zero]
    intro w hw
    let c : (K →ₐ[F] L) → L := fun σ => w (Pi.single σ 1)
    have hcomb : ∑ σ : K →ₐ[F] L, c σ • (σ.toLinearMap : K →ₗ[F] L) = 0 := by
      ext k
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        AlgHom.coe_toLinearMap, LinearMap.zero_apply, smul_eq_mul]
      have hwk : w (φ ((1 : L) ⊗ₜ[F] k)) = 0 := by
        have := LinearMap.congr_fun hw ((1 : L) ⊗ₜ[F] k)
        simpa [LinearMap.dualMap_apply] using this
      have hdecomp : φ ((1 : L) ⊗ₜ[F] k) = ∑ σ : K →ₐ[F] L, σ k • Pi.single σ (1 : L) := by
        ext τ
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        change (Algebra.TensorProduct.lift (AlgHom.id F L) τ (fun _ _ => mul_comm _ _)) ((1 : L) ⊗ₜ[F] k) = τ k
        erw [Algebra.TensorProduct.lift_tmul]
        simp
      rw [hdecomp, map_sum] at hwk
      simp only [map_smul, smul_eq_mul] at hwk
      simpa [c, mul_comm] using hwk
    have hli : LinearIndependent L (fun σ : K →ₐ[F] L => (σ.toLinearMap : K →ₗ[F] L)) := by
      apply LinearIndependent.of_comp (LinearMap.ltoFun F K L L)
      exact (linearIndependent_monoidHom K L).comp
        (fun σ : K →ₐ[F] L => σ.toRingHom.toMonoidHom)
        (fun _ _ h => AlgHom.ext fun x => DFunLike.congr_fun h x)
    have hc0 : ∀ σ : K →ₐ[F] L, c σ = 0 :=
      Fintype.linearIndependent_iff.mp hli c hcomb
    apply LinearMap.ext
    intro f
    have hf : f = ∑ σ : K →ₐ[F] L, f σ • Pi.single σ (1 : L) := by
      ext τ
      simp [Pi.single_apply]
    rw [hf, map_sum]
    simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun σ _ => by rw [show w (Pi.single σ 1) = c σ from rfl, hc0 σ, mul_zero]
  have hinj : Function.Injective φ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfinrank_dom.trans hfinrank_cod.symm)).mpr hsurj
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩
