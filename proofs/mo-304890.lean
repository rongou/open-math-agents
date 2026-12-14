import OMAStatements.S_mo_304890
import Mathlib

open OMA.S_mo_304890
open MvPolynomial

namespace OMA.P_mo_304890

variable {k : Type*} [Field k] [CharZero k]

lemma cover_finite (f : Fin 2 → MvPolynomial (Fin 2) k)
    (h : ∀ i : Fin 2, (aeval (R := k) f).toRingHom.IsIntegralElem (X i)) :
    Function.Injective (aeval (R := k) f) ∧
    @Module.Finite _ _ _ _ (aeval (R := k) f).toRingHom.toAlgebra.toModule := by
  classical
  let R := MvPolynomial (Fin 2) k
  let F : R →ₐ[k] R := aeval f
  have hr : Algebra.IsIntegral F.range R := by
    rw [← integralClosure_eq_top_iff]
    apply top_unique
    have he : (integralClosure F.range R).restrictScalars k = ⊤ := by
      apply top_unique
      rw [← adjoin_range_X (R := k)]
      apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      obtain ⟨p, hp, hz⟩ := h i
      refine ⟨p.map F.rangeRestrict.toRingHom, hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hz
    intro x hx
    change x ∈ (integralClosure F.range R).restrictScalars k
    rw [he]
    trivial
  have hinj : Function.Injective (aeval (R := k) f) := by
    haveI : Algebra.IsIntegral (Algebra.adjoin k (Set.range f)) R := by
      rw [← aeval_range]
      exact hr
    haveI : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range f)) R := inferInstance
    exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k f (by simp)).1
  refine ⟨hinj, ?_⟩
  haveI : Algebra.FiniteType F.range R := Algebra.FiniteType.of_restrictScalars_finiteType k F.range R
  have hf : (F.range.val).Finite := hr.finite
  have hfin := hf.comp (AlgHom.Finite.of_surjective F.rangeRestrict F.rangeRestrict_surjective)
  rw [F.val_comp_rangeRestrict] at hfin
  exact hfin

lemma sq_finite : Function.Injective (sqCoverHom (k := k)) ∧
    @Module.Finite _ _ _ _ (sqCoverHom (k := k)).toRingHom.toAlgebra.toModule := by
  apply cover_finite
  intro i
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (X i), Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
  fin_cases i <;> simp [sqAffineMap]

lemma vieta_finite : Function.Injective (vietaCoverHom (k := k)) ∧
    @Module.Finite _ _ _ _ (vietaCoverHom (k := k)).toRingHom.toAlgebra.toModule := by
  apply cover_finite
  intro i
  refine ⟨Polynomial.X ^ 3 + (Polynomial.C (X 0) * Polynomial.X - Polynomial.C (X 1)), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (by simp [Polynomial.degree_C_mul_X, X_ne_zero])
  · fin_cases i <;> simp [vietaAffineMap] <;> ring

set_option maxHeartbeats 2000000 in
lemma cusp_irred : Irreducible (cuspBranchPoly (k := k)) := by
  let e := (renameEquiv k (Equiv.swap (0 : Fin 2) 1)).trans (finSuccEquiv k 1)
  apply (MulEquiv.irreducible_iff e).mp
  let A := MvPolynomial (Fin 1) k
  let a : A := C (4 / 27 : k) * X 0 ^ 3
  have he : e (cuspBranchPoly (k := k)) = Polynomial.C (C (27 : k)) * (Polynomial.X ^ 2 + Polynomial.C a) := by
    have e0 : e (X 0) = Polynomial.C (X 0) := by
      simp only [e, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.swap_apply_left]
      exact finSuccEquiv_X_succ (j := 0)
    have e1 : e (X 1) = Polynomial.X := by
      simp only [e, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.swap_apply_right]
      exact finSuccEquiv_X_zero
    have hc : (27 : A) * a = (4 : A) * X 0 ^ 3 := by
      dsimp [a]
      have h27 : C (27 : k) = (27 : A) := map_ofNat _ _
      rw [← h27, ← mul_assoc, ← map_mul, show (27 : k) * (4 / 27) = 4 by ring, map_ofNat]
    simp only [cuspBranchPoly, map_add, map_mul, map_pow, map_ofNat, e0, e1]
    have hc' := congrArg Polynomial.C hc
    simp only [map_mul, map_pow, map_ofNat] at hc'
    rw [mul_add, hc']
    ring
  rw [he, irreducible_isUnit_mul (Polynomial.isUnit_C.mpr ((isUnit_iff_ne_zero.mpr (by norm_num : (27 : k) ≠ 0)).map C))]
  have hm := Polynomial.monic_X_pow_add_C a (n := 2) (by decide)
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by simp) (by simp)]
  apply Multiset.eq_zero_of_forall_notMem
  intro r hr
  have hz := (Polynomial.mem_roots hm.ne_zero).mp hr
  simp [Polynomial.IsRoot] at hz
  have ha : a ≠ 0 := by dsimp [a]; exact mul_ne_zero (by simp) (pow_ne_zero _ (X_ne_zero _))
  have h : r ^ 2 = -a := eq_neg_of_add_eq_zero_left hz
  have hd := congrArg (degreeOf 0) h
  rw [degreeOf_pow_eq _ _ _ (by aesop), degreeOf_neg] at hd
  have ha3 : degreeOf 0 a = 3 := by
    dsimp [a]
    rw [degreeOf_C_mul _ _ (by rw [mem_nonZeroDivisors_iff_ne_zero]; norm_num)]
    simp
  rw [ha3] at hd
  omega

lemma deriv_last (g : MvPolynomial (Fin 2) k) :
    pderiv 2 (rename Fin.castSucc g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [pderiv_mul, hp, pderiv_X]

lemma double_smooth (g : MvPolynomial (Fin 2) k) (a b : k) :
    isSmoothSurfaceAt (doubleCoverPoly g) ![a,b,0] ↔ isSmoothCurveAt g ![a,b] := by
  have h0 := pderiv_rename (R := k) (Fin.castSucc_injective 2) (0 : Fin 2) g
  have h1 := pderiv_rename (R := k) (Fin.castSucc_injective 2) (1 : Fin 2) g
  change pderiv 0 (rename Fin.castSucc g) = _ at h0
  change pderiv 1 (rename Fin.castSucc g) = _ at h1
  have hcomp : (![a,b,0] : Fin 3 → k) ∘ Fin.castSucc = ![a,b] := by ext i; fin_cases i <;> rfl
  simp [isSmoothSurfaceAt, isSmoothCurveAt, doubleCoverPoly, pderiv_X,
    h0, h1, deriv_last, eval_rename, hcomp]

end OMA.P_mo_304890

open OMA.P_mo_304890

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_304890.main := by
  refine ⟨?_, ?_⟩
  · intro k _ _
    have hs := sq_finite (k := k)
    have hv := vieta_finite (k := k)
    refine ⟨⟨?_, ?_, hs.1, hs.2, ?_, ?_, ?_, ?_⟩, ⟨?_, hv.1, hv.2, ?_, ?_, cusp_irred, ?_, ?_⟩, double_smooth⟩
    · intro x hx
      funext i
      have hi := congrFun hx i
      simpa [sqProjMap] using hi
    · intro c x
      ext i
      simp [sqProjMap, mul_pow]
    · simp [Matrix.det_fin_two, jacobianMatrix, sqAffineMap, pderiv_X]
      ring
    · intro p
      simp [Matrix.det_fin_two, jacobianMatrix, sqAffineMap, sqBranchPoly, pderiv_X,
        mul_eq_zero, pow_eq_zero_iff, show (2 : k) ≠ 0 by norm_num]
    · simp [isSingularCurveAt, sqBranchPoly, pderiv_X]
    · simp [Matrix.det_fin_two, hessianMatrix, sqBranchPoly, pderiv_X]
    · intro x hx σ
      have h : x 2 = -(x 0 + x 1) := by linear_combination hx
      have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      generalize σ 0 = j at *
      generalize σ 1 = l at *
      funext i
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp_all [vietaAffineMap] <;> ring
    · simp [Matrix.det_fin_two, jacobianMatrix, vietaAffineMap, pderiv_X]
      ring
    · unfold vietaCoverHom cuspBranchPoly
      simp only [map_add, map_mul, map_pow, map_ofNat, aeval_X]
      simp [Matrix.det_fin_two, jacobianMatrix, vietaAffineMap, pderiv_X]
      ring
    · simp [isSingularCurveAt, cuspBranchPoly, pderiv_X]
    · simp [Matrix.det_fin_two, hessianMatrix, cuspBranchPoly, pderiv_X]
  · have h2 : (![0,0,1] : Fin 3 → ZMod 2) 2 = 1 := rfl
    refine ⟨⟨?_, Or.inl ?_⟩, ?_⟩
    · simp [delPezzoChar2Poly, h2]
    · simp [delPezzoChar2Poly, pderiv_X, h2]
    · simp [isSingularCurveAt, sqBranchPoly, pderiv_X]
