import OMAStatements.S_mo_313633
import Mathlib

-- Problem: mo-313633
-- Upstream: https://mathoverflow.net/questions/313633
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct
open Algebra.TensorProduct
universe u


namespace OMA.Aux_mo_313633

open OMA.S_mo_313633

universe v

private theorem trivializes_of_lift {S A H B T : Type v}
    [CommRing S] [CommRing A] [CommRing H] [CommRing B] [CommRing T]
    [Algebra S A] [Algebra S H] [Algebra S T]
    (r : T →+* B) (c : A →+* B)
    (e : (A ⊗[S] A) ≃ₐ[A] (A ⊗[S] H))
    (p : A →ₐ[S] T) (hp : ∀ a, r (p a) = c a) : Trivializes r c e := by
  let : Algebra A T := p.toRingHom.toAlgebra
  let : IsScalarTower S A T := IsScalarTower.of_algebraMap_eq fun s => (p.commutes s).symm
  let dA := cancelBaseChange S A T T A
  let dH := cancelBaseChange S A T T H
  let eT := Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) e
  have hd (z : A ⊗[S] H) :
      dH (1 ⊗ₜ[A] z) = Algebra.TensorProduct.map p (AlgHom.id S H) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a h =>
      rw [cancelBaseChange_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.smul_def, mul_one]
      rfl
    | add z w hz hw => simp [TensorProduct.tmul_add, hz, hw]
  refine ⟨p, dA.symm.trans (eT.trans dH), hp, fun a => ?_⟩
  change dH (eT (dA.symm (1 ⊗ₜ[S] a))) = _
  rw [cancelBaseChange_symm_tmul]
  change dH (1 ⊗ₜ[A] e (1 ⊗ₜ[S] a)) = _
  exact hd _

end OMA.Aux_mo_313633

theorem OMA.solution : type_of% @OMA.S_mo_313633.main := by
  intro R A H _ _ _ _ _ _ _ e
  let S := PowerSeries R
  let : Algebra S R := OMA.S_mo_313633.centerAlgebra R
  let B := OMA.S_mo_313633.CentralFiber R A
  let T := PowerSeries B
  let : Algebra S T := OMA.S_mo_313633.discAlgebra R B
  let c : A →ₐ[S] B := includeRight
  let r : T →ₐ[S] B :=
    { PowerSeries.constantCoeff with
      commutes' := fun s => by
        change algebraMap R B (algebraMap S R s) = algebraMap S B s
        exact IsScalarTower.algebraMap_apply S R B s |>.symm }
  have hr : Function.Surjective r := PowerSeries.constantCoeff_surj
  let q := Ideal.quotientKerAlgEquivOfSurjective hr
  have hk : RingHom.ker r = Ideal.span ({PowerSeries.X} : Set T) := by
    ext x
    exact PowerSeries.X_dvd_iff.symm.trans Ideal.mem_span_singleton.symm
  let : IsAdicComplete (RingHom.ker r) T := hk ▸ inferInstanceAs
    (IsAdicComplete (Ideal.span ({PowerSeries.X} : Set T)) T)
  obtain ⟨p, hp⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (q.symm.toAlgHom.comp c)
  refine ⟨inferInstance, OMA.Aux_mo_313633.trivializes_of_lift r.toRingHom c.toRingHom e p ?_⟩
  intro a
  have h := congrArg (fun f : A →ₐ[S] T ⧸ RingHom.ker r => q (f a)) hp
  simpa [q] using h
