-- Upstream: statements/mo-374723.lean (declaration OMA.S_mo_374723.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_374723
import Mathlib

open OMA.S_mo_374723

namespace SB374723

lemma mulRe (a b : H) : (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK :=
  Quaternion.re_mul a b
lemma mulI (a b : H) : (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ :=
  Quaternion.imI_mul a b
lemma mulJ (a b : H) : (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI :=
  Quaternion.imJ_mul a b
lemma mulK (a b : H) : (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re :=
  Quaternion.imK_mul a b

lemma vecImag (v : D) : vec (imag v) = v := by
  funext i; fin_cases i <;> rfl

lemma imagVec (z : H) (hz : z.re = 0) : imag (vec z) = z := by
  ext <;> simp [imag, vec, hz]

lemma reConj (q w : H) (hw : w.re = 0) : (star q * w * q).re = 0 := by
  simp [mulRe, mulI, mulJ, mulK, hw]; ring

lemma rotInv (q : U) (v : D) : rot q (vec (star q.val * imag v * q.val)) = v := by
  unfold rot
  rw [imagVec _ (reConj _ _ (by simp [imag]))]
  rw [show q.val * (star q.val * imag v * q.val) * star q.val =
      (q.val * star q.val) * imag v * (q.val * star q.val) by simp only [mul_assoc], q.2.2]
  simp [vecImag]

def Cst : H ≃ₗ[ℝ] H where
  toFun := star
  invFun := star
  map_add' := star_add
  map_smul' := fun c a => by simp
  left_inv := star_star
  right_inv := star_star

@[simp] lemma rhoRe (r s t : ℝ) : (rho r s t).re = 0 := rfl
@[simp] lemma rhoI (r s t : ℝ) : (rho r s t).imI = r := rfl
@[simp] lemma rhoJ (r s t : ℝ) : (rho r s t).imJ = s := rfl
@[simp] lemma rhoK (r s t : ℝ) : (rho r s t).imK = t := rfl
@[simp] lemma imagRe (v : D) : (imag v).re = 0 := rfl
@[simp] lemma imagI (v : D) : (imag v).imI = v 0 := rfl
@[simp] lemma imagJ (v : D) : (imag v).imJ = v 1 := rfl
@[simp] lemma imagK (v : D) : (imag v).imK = v 2 := rfl

@[simp] lemma IRe : I.re = 0 := rfl
@[simp] lemma II : I.imI = 1 := rfl
@[simp] lemma IJ : I.imJ = 0 := rfl
@[simp] lemma IK : I.imK = 0 := rfl
@[simp] lemma JRe : J.re = 0 := rfl
@[simp] lemma JI : J.imI = 0 := rfl
@[simp] lemma JJ : J.imJ = 1 := rfl
@[simp] lemma JK : J.imK = 0 := rfl
@[simp] lemma KRe : K.re = 0 := rfl
@[simp] lemma KI : K.imI = 0 := rfl
@[simp] lemma KJ : K.imJ = 0 := rfl
@[simp] lemma KK : K.imK = 1 := rfl

lemma spinEq (r s t : ℝ) (a : H) : spin (omega r s t) a = rho r s t * a := by
  ext <;> simp [spin, omega, mulRe, mulI, mulJ, mulK] <;> ring

lemma leftEq (r s t : ℝ) (a d : H) : leftForm r s t a d = d + rho r s t * a := by
  ext <;> simp [leftForm, mulRe, mulI, mulJ, mulK] <;> ring

lemma rightEq (r s t : ℝ) (a d : H) : rightForm r s t a d = d - a * rho r s t := by
  ext <;> simp [rightForm, mulRe, mulI, mulJ, mulK] <;> ring

lemma starRho (r s t : ℝ) : star (rho r s t) = - rho r s t := by
  ext <;> simp

end SB374723

open SB374723 in
theorem OMA.solution : type_of% @OMA.S_mo_374723.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro P V _ _ act E hE
    refine ⟨fun p q x => ?_, fun p => rfl, ?_⟩
    · rw [LinearEquiv.symm_apply_eq, hE, rotInv]
      simp
    · refine ⟨Quot.congr ⟨fun z => (z.1, star z.2), fun z => (z.1, star z.2),
        fun z => by simp, fun z => by simp⟩ ?_, fun p a => rfl⟩
      rintro ⟨p, a⟩ ⟨p', b⟩
      simp only [frameRel, coRel, Equiv.coe_fn_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨q, h1, h2⟩
        exact ⟨q, h1, by rw [h2, star_mul, star_star]⟩
      · rintro ⟨q, h1, h2⟩
        refine ⟨q, h1, ?_⟩
        rw [← star_star b, h2, star_mul, star_star]
  · refine ⟨Cst, fun a => rfl, ?_, fun a d => ?_, fun q a => star_mul _ _⟩
    · exact (LinearEquiv.toContinuousLinearEquiv Cst).contDiff
    · have h := (LinearMap.toContinuousLinearMap (Cst : H →ₗ[ℝ] H)).fderiv (x := a)
      rw [show (⇑Cst : H → H) = ⇑(LinearMap.toContinuousLinearMap (Cst : H →ₗ[ℝ] H)) from rfl, h]
      rfl
  · intro r s t
    dsimp only
    refine ⟨fun v => ?_, fun B => ?_, fun a d => ?_, fun q dq a d => ?_, fun φ => ?_, ?_⟩
    · ext <;> simp [omega, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        mulRe, mulI, mulJ, mulK] <;> ring
    · constructor
      · intro h
        ext i j
        have := h j i
        fin_cases i <;> fin_cases j <;> simp [omega] at this ⊢ <;> linarith
      · rintro rfl i j
        fin_cases i <;> fin_cases j <;> simp [omega] <;> ring
    · simp only [spinEq, leftEq, rightEq, true_and]
      rw [star_add, star_mul, starRho]
      noncomm_ring
    · rw [rightEq]
      have h : q.val * star q.val = 1 := q.2.2
      calc d * q.val + a * dq - a * q.val * (star q.val * (rho r s t * q.val + dq))
          = d * q.val + a * dq - a * (q.val * star q.val) * (rho r s t * q.val)
            - a * (q.val * star q.val) * dq := by noncomm_ring
        _ = (d - a * rho r s t) * q.val := by rw [h]; noncomm_ring
    · simp only [spinEq, star_add, star_mul, starRho]
      constructor
      · intro h
        have := h 1 0
        simp only [star_zero, star_one, one_mul, zero_add, zero_sub, neg_inj] at this
        exact this.symm
      · rintro rfl a d
        noncomm_ring
    · constructor
      · intro h
        have h1 := congrArg QuaternionAlgebra.imJ (h I 0)
        have h2 := congrArg QuaternionAlgebra.imK (h I 0)
        have h3 := congrArg QuaternionAlgebra.imK (h J 0)
        simp [leftForm, rightForm, I, J, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero] at h1 h2 h3
        ext <;> simp [rho, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero] <;> linarith
      · intro hR
        have e1 := congrArg QuaternionAlgebra.imI hR
        have e2 := congrArg QuaternionAlgebra.imJ hR
        have e3 := congrArg QuaternionAlgebra.imK hR
        simp [rho, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero] at e1 e2 e3
        subst e1 e2 e3
        intro a d
        ext <;> simp [leftForm, rightForm]
