import OMAStatements.S_mo_38034
import Mathlib

-- Problem: mo-38034
-- Upstream: https://mathoverflow.net/questions/38034
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux38034

open Polynomial TensorProduct

theorem nonsq : ∀ b : RatFunc (ZMod 2), b ^ 2 ≠ RatFunc.X := by
  intro b hb
  by_cases h0 : b = 0
  · subst h0
    have := congrArg RatFunc.intDegree hb
    simp at this
  · have := congrArg RatFunc.intDegree hb
    rw [pow_two, RatFunc.intDegree_mul h0 h0, RatFunc.intDegree_X] at this
    omega

theorem notReduced (K : Type) [Field K] [CharP K 2] (t : K) :
    ¬ IsReduced (AdjoinRoot (X ^ 2 - C t : K[X]) ⊗[K] AdjoinRoot (X ^ 2 - C t : K[X])) := by
  intro hred
  set P : K[X] := X ^ 2 - C t with hP
  have hmonic : P.Monic := monic_X_pow_sub_C t (by norm_num)
  have hdeg : P.natDegree = 2 := natDegree_X_pow_sub_C
  let pb := AdjoinRoot.powerBasis' hmonic
  have hdim : pb.dim = 2 := hdeg
  have h1 : 1 < pb.dim := by omega
  have h0 : 0 < pb.dim := by omega
  let φ : AdjoinRoot P →ₗ[K] K := pb.basis.coord ⟨1, h1⟩
  have hgen : pb.gen = AdjoinRoot.root P := rfl
  have hφα : φ (AdjoinRoot.root P) = 1 := by
    have : pb.basis ⟨1, h1⟩ = AdjoinRoot.root P := by
      rw [PowerBasis.coe_basis]; simp [hgen]
    rw [← this]
    show (pb.basis.repr (pb.basis ⟨1, h1⟩)) ⟨1, h1⟩ = 1
    rw [Module.Basis.repr_self]
    simp
  have hφ1 : φ 1 = 0 := by
    have : pb.basis ⟨0, h0⟩ = 1 := by
      rw [PowerBasis.coe_basis]; simp
    rw [← this]
    show (pb.basis.repr (pb.basis ⟨0, h0⟩)) ⟨1, h1⟩ = 0
    rw [Module.Basis.repr_self]
    simp
  set α := AdjoinRoot.root P with hα
  have hα2 : α ^ 2 = algebraMap K (AdjoinRoot P) t := by
    have h := AdjoinRoot.eval₂_root P
    rw [hP] at h
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
    rw [← hP] at h
    exact sub_eq_zero.1 h
  let u : AdjoinRoot P ⊗[K] AdjoinRoot P := α ⊗ₜ 1 + 1 ⊗ₜ α
  have h2 : (2 : AdjoinRoot P ⊗[K] AdjoinRoot P) = 0 := by
    have : (2 : K) = 0 := CharP.ofNat_eq_zero K 2
    rw [← map_ofNat (algebraMap K (AdjoinRoot P ⊗[K] AdjoinRoot P)) 2, this, map_zero]
  have hu2 : u ^ 2 = 0 := by
    have e1 : u ^ 2 = (α ^ 2) ⊗ₜ[K] (1 : AdjoinRoot P) + (1 : AdjoinRoot P) ⊗ₜ[K] (α ^ 2)
        + 2 * (α ⊗ₜ[K] α) := by
      simp only [u, pow_two, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul]
      ring
    rw [e1, h2, zero_mul, add_zero, hα2, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
      ← two_smul (AdjoinRoot P ⊗[K] AdjoinRoot P)]
    rw [show (2 : AdjoinRoot P ⊗[K] AdjoinRoot P) = 0 from h2] 
    simp
  have hu0 : u = 0 := by
    have := hred.eq_zero u ⟨2, hu2⟩
    exact this
  have h := congrArg (fun v => TensorProduct.lid K (AdjoinRoot P) (LinearMap.rTensor (AdjoinRoot P) φ v)) hu0
  simp [u, hφα, hφ1] at h
  have hz : α = 0 := by rw [← mul_one α, h, mul_zero]
  rw [hz, map_zero] at hφα
  exact zero_ne_one hφα

end OMA.Aux38034

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_38034.main := by
  let K := RatFunc (ZMod 2)
  have hirr : Irreducible (X ^ 2 - C (RatFunc.X : K) : K[X]) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two OMA.Aux38034.nonsq
  have : Fact (Irreducible (X ^ 2 - C (RatFunc.X : K) : K[X])) := ⟨hirr⟩
  let L := AdjoinRoot (X ^ 2 - C (RatFunc.X : K) : K[X])
  have hmonic : (X ^ 2 - C (RatFunc.X : K) : K[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
  have hfin : Module.Finite K L := hmonic.finite_adjoinRoot
  let φ : CommRingCat.of K ⟶ CommRingCat.of L := CommRingCat.ofHom (algebraMap K L)
  have hF : IsFinite (Spec.map φ) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 hfin
  have hFl : Flat (Spec.map φ) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.2 inferInstance
  refine ⟨K, inferInstance, Spec (CommRingCat.of K), Spec (CommRingCat.of L),
    Spec (CommRingCat.of L), Spec.map φ, Spec.map φ, 𝟙 _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · infer_instance
  · infer_instance
  · infer_instance
  · infer_instance
  · infer_instance
  · constructor
    intro y
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of L)) :=
      inferInstanceAs (Nonempty (PrimeSpectrum L))
    have : Subsingleton (Spec (CommRingCat.of K)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum K))
    exact ⟨x, Subsingleton.elim _ _⟩
  · have : Subsingleton (Spec (CommRingCat.of K)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum K))
    infer_instance
  · exact hFl
  · intro hred
    have h2 : IsReduced (Spec (CommRingCat.of (L ⊗[K] L))) :=
      isReduced_of_isOpenImmersion (pullbackSpecIso K L L).inv
    rw [affine_isReduced_iff] at h2
    have : CharP K 2 := inferInstance
    exact OMA.Aux38034.notReduced K RatFunc.X h2
