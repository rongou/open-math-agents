import OMAStatements.S_mo_488217
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_488217.main := by
  intro A _ t
  have key : (Polynomial.aeval (R := A) (IsLocalization.Away.invSelf t : Localization.Away t))
      = ((Localization.awayEquivAdjoin t).symm.toAlgHom).comp
          (AdjoinRoot.mkₐ (C t * X - 1)) := by
    apply Polynomial.algHom_ext
    rw [aeval_X, AlgHom.comp_apply]
    show IsLocalization.Away.invSelf t =
      (Localization.awayEquivAdjoin t).symm (AdjoinRoot.mk (C t * X - 1) X)
    rw [AlgEquiv.eq_symm_apply, AdjoinRoot.mk_X]
    set e := Localization.awayEquivAdjoin t
    have h1 : e (algebraMap A (Localization.Away t) t) = AdjoinRoot.of _ t := e.commutes t
    have h2 : algebraMap A (Localization.Away t) t * IsLocalization.Away.invSelf t = 1 :=
      IsLocalization.Away.mul_invSelf t
    have h3 : e (IsLocalization.Away.invSelf t) * AdjoinRoot.of _ t = 1 := by
      rw [← h1, ← map_mul, mul_comm (IsLocalization.Away.invSelf t), h2, map_one]
    have h4 := AdjoinRoot.root_isInv t
    calc e (IsLocalization.Away.invSelf t)
        = e (IsLocalization.Away.invSelf t) * (AdjoinRoot.of _ t * AdjoinRoot.root (C t * X - 1)) := by
          rw [h4, mul_one]
      _ = AdjoinRoot.root (C t * X - 1) := by rw [← mul_assoc, h3, one_mul]
  rw [key]
  refine ⟨?_, ?_⟩
  · exact (Localization.awayEquivAdjoin t).symm.surjective.comp (AdjoinRoot.mk_surjective)
  · ext p
    simp [RingHom.mem_ker, AdjoinRoot.mk_eq_zero, Ideal.mem_span_singleton]
