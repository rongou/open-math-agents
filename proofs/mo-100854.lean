import OMAStatements.S_mo_100854
import Mathlib
open OMA.S_mo_100854
theorem OMA.solution : type_of% @OMA.S_mo_100854.main := by
  classical
  intro R B _ _ _ n C _ _ f hu hm
  let L : W B n →ₗ[R] C := ∑ i, (f i).comp (LinearMap.proj i)
  let F := SymmetricAlgebra.lift L
  have hf (i) (a : B) : F (inc R B n i a) = f i a := by
    simp [F, inc, L, LinearMap.sum_apply, LinearMap.proj, Pi.single_apply, apply_ite]
  have hk : rel R B n ≤ RingHom.ker F.toRingHom := by
    apply Ideal.span_le.mpr
    rintro z (⟨i,rfl⟩ | hz)
    · by_cases hi : i = 0 <;> simp [RingHom.mem_ker, hf, hu, hi]
    · obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.mp hz
      change F (defect R B n i t) = 0
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp [defect, LinearMap.sum_apply, hf, hm, conv, apply_ite]
        apply sub_eq_zero.mpr
        apply Finset.sum_congr rfl
        intro p hp
        by_cases h : p ≤ i <;> simp [h, hf]
      | add x y hx hy => simp [hx, hy]
  let G := Ideal.Quotient.liftₐ (rel R B n) F (fun x hx => hk hx)
  have hg (i a) : G (coeff R B n i a) = f i a := hf i a
  refine ⟨G, hg, ?_⟩
  intro g eg
  let q := Ideal.Quotient.mkₐ R (rel R B n)
  have eq : g.comp q = G.comp q := by
    apply SymmetricAlgebra.algHom_ext
    ext i a
    exact (eg i a).trans (hg i a).symm
  ext x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun eq y
