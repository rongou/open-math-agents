import OMAStatements.S_arxiv_2306_07378
import Mathlib

-- Problem: arxiv-2306.07378
-- Upstream: https://arxiv.org/abs/2306.07378
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_arxiv_2306_07378

open OMA.S_arxiv_2306_07378

def asMatrix (A : Mat2) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![A.1, A.2.1; A.2.2.1, A.2.2.2]

theorem asMatrix_inj : Function.Injective asMatrix := by
  intro A B h
  exact Prod.ext (congrFun (congrFun h 0) 0)
    (Prod.ext (congrFun (congrFun h 0) 1)
      (Prod.ext (congrFun (congrFun h 1) 0) (congrFun (congrFun h 1) 1)))

theorem asMatrix_add (A B : Mat2) :
    asMatrix (matAdd A B) = asMatrix A + asMatrix B := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem asMatrix_sub (A B : Mat2) :
    asMatrix (matSub A B) = asMatrix A - asMatrix B := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem asMatrix_mul (A B : Mat2) :
    asMatrix (matMul A B) = asMatrix A * asMatrix B := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [asMatrix, matMul, Matrix.mul_apply, Fin.sum_univ_two]

theorem asMatrix_neg (A : Mat2) :
    asMatrix (matSmul (-1) A) = -asMatrix A := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [asMatrix, matSmul]

theorem asMatrix_inv (A : Mat2) (h : matDet A = 1) :
    asMatrix (matAdj A) * asMatrix A = 1 := by
  rw [← asMatrix_mul]
  apply Matrix.ext
  intro i j
  unfold matDet at h
  fin_cases i <;> fin_cases j <;> simp [asMatrix, matMul, matAdj]
  all_goals first | linear_combination h | ring

theorem ring_covariance {R : Type*} [Ring R] (G I Gz Gt Gzt L Lt M Mz : R)
    (h : I * G = 1) :
    let Ltilde := G * L * I + Gz * I
    let Mtilde := G * M * I + Gt * I
    let It := -(I * Gt * I)
    let Iz := -(I * Gz * I)
    let Ltilde_t := Gt * L * I + G * Lt * I + G * L * It + (Gzt * I + Gz * It)
    let Mtilde_z := Gz * M * I + G * Mz * I + G * M * Iz + (Gzt * I + Gt * Iz)
    Ltilde_t - Mtilde_z + (Ltilde * Mtilde - Mtilde * Ltilde) =
      G * (Lt - Mz + (L * M - M * L)) * I := by
  dsimp
  simp only [add_mul, mul_add, sub_mul, mul_sub, mul_neg, ← mul_assoc]
  simp only [mul_assoc _ I G, h, mul_one]
  noncomm_ring

theorem partTwo (G Gz Gt Gzt L Lt M Mz : Mat2) (h : matDet G = 1) :
      let Ginv := matAdj G
      let Ltilde := matAdd (matMul (matMul G L) Ginv) (matMul Gz Ginv)
      let Mtilde := matAdd (matMul (matMul G M) Ginv) (matMul Gt Ginv)
      let dGinv_t := matSmul (-1) (matMul (matMul Ginv Gt) Ginv)
      let dGinv_z := matSmul (-1) (matMul (matMul Ginv Gz) Ginv)
      let Ltilde_t := matAdd
        (matAdd (matAdd (matMul (matMul Gt L) Ginv) (matMul (matMul G Lt) Ginv))
          (matMul (matMul G L) dGinv_t))
        (matAdd (matMul Gzt Ginv) (matMul Gz dGinv_t))
      let Mtilde_z := matAdd
        (matAdd (matAdd (matMul (matMul Gz M) Ginv) (matMul (matMul G Mz) Ginv))
          (matMul (matMul G M) dGinv_z))
        (matAdd (matMul Gzt Ginv) (matMul Gt dGinv_z))
      matAdd (matSub Ltilde_t Mtilde_z) (matComm Ltilde Mtilde) =
        matMul (matMul G (matAdd (matSub Lt Mz) (matComm L M))) Ginv := by
  dsimp
  apply asMatrix_inj
  simp only [matComm, asMatrix_add, asMatrix_sub, asMatrix_mul, asMatrix_neg]
  exact ring_covariance (asMatrix G) (asMatrix (matAdj G)) (asMatrix Gz)
    (asMatrix Gt) (asMatrix Gzt) (asMatrix L) (asMatrix Lt) (asMatrix M) (asMatrix Mz)
    (asMatrix_inv G h)

end OMA.Aux_arxiv_2306_07378

open OMA.S_arxiv_2306_07378 OMA.Aux_arxiv_2306_07378 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07378.main := by
  refine ⟨?_, partTwo, ?_, ?_, ?_, ?_⟩
  · intro a β c z hn ha hb hbb
    have d1 : deriv (fun w => (β w)⁻¹) z = -deriv β z / β z ^ 2 :=
      (hb.hasDerivAt.inv hn).deriv
    have d3 : deriv (fun w => (a w - deriv β w / β w) / β w) z =
        ((deriv a z - (deriv (deriv β) z * β z - deriv β z * deriv β z) / β z ^ 2) *
          β z - (a z - deriv β z / β z) * deriv β z) / β z ^ 2 :=
      ((ha.hasDerivAt.sub (hbb.hasDerivAt.div hb.hasDerivAt hn)).div hb.hasDerivAt hn).deriv
    constructor
    · simp [matDet, operGauge, hn]
    · simp only [matAdd, matMul, matAdj, matDeriv, operMat, operPotential, operGauge,
        sl2, d1, d3, deriv_const, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hn] <;> ring
  · intro a b c m₁ m₂ m₃ t ha hb hc h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun A : Mat2 => A.2.1) h
    have h3 := congrArg (fun A : Mat2 => A.2.2.1) h
    simp only [matDeriv, sl2, matComm, matSub, matMul] at h1 h2 h3
    change deriv a t = _ at h1
    change deriv b t = _ at h2
    change deriv c t = _ at h3
    have hd : deriv (fun s => -(a s * -a s - b s * c s)) t =
        -((deriv a t * -a t + a t * -deriv a t) - (deriv b t * c t + b t * deriv c t)) :=
      ((ha.hasDerivAt.mul ha.hasDerivAt.neg).sub (hb.hasDerivAt.mul hc.hasDerivAt)).neg.deriv
    change deriv (fun s => -(a s * -a s - b s * c s)) t = 0
    rw [hd, h1, h2, h3]
    ring
  · intro H q p hq
    dsimp only
    have daq : deriv (fun x : ℂ => -x * p) q = -1 * p :=
      ((hasDerivAt_id' q).neg.mul_const p).deriv
    have dap : deriv (fun y : ℂ => -q * y) p = -q * 1 :=
      ((hasDerivAt_id' p).const_mul (-q)).deriv
    have dcq : deriv (fun x : ℂ => (H - x ^ 2 * p ^ 2) / x) q =
        ((0 - (2 * q ^ (2 - 1) * 1) * p ^ 2) * q -
          (H - q ^ 2 * p ^ 2) * 1) / q ^ 2 :=
      (((hasDerivAt_const q H).sub (((hasDerivAt_id' q).pow 2).mul_const (p ^ 2))).div
        (hasDerivAt_id' q) hq).deriv
    have dcp : deriv (fun y : ℂ => (H - q ^ 2 * y ^ 2) / q) p =
        (0 - q ^ 2 * (2 * p ^ (2 - 1) * 1)) / q :=
      (((hasDerivAt_const p H).sub (((hasDerivAt_id' p).pow 2).const_mul (q ^ 2))).div_const q).deriv
    simp only [poissonBracket, daq, dap, dcq, dcp, deriv_const, (hasDerivAt_id' q).deriv]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hq] <;> ring
  · intro a b c
    simp only [matMul, sl2, matSmul, matDet, matOne, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · intro α q p t hn hq hp
    dsimp only
    have dQ : deriv (fun s => -p s / α) t = -deriv p t / α :=
      (hp.hasDerivAt.neg.div_const α).deriv
    have dP : deriv (fun s => p s ^ 2 + α * q s) t =
        2 * p t ^ (2 - 1) * deriv p t + α * deriv q t :=
      ((hp.hasDerivAt.pow 2).add (hq.hasDerivAt.const_mul α)).deriv
    have dQp : deriv (fun y : ℂ => -y / α) (p t) = -1 / α :=
      ((hasDerivAt_id' (p t)).neg.div_const α).deriv
    have dPq : deriv (fun x : ℂ => p t ^ 2 + α * x) (q t) = 0 + α * 1 :=
      ((hasDerivAt_const (q t) (p t ^ 2)).add
        ((hasDerivAt_id' (q t)).const_mul α)).deriv
    have dPp : deriv (fun y : ℂ => y ^ 2 + α * q t) (p t) =
        2 * p t ^ (2 - 1) * 1 + 0 :=
      (((hasDerivAt_id' (p t)).pow 2).add (hasDerivAt_const (p t) (α * q t))).deriv
    refine ⟨?_, ?_, ?_⟩
    · simp only [poissonBracket, deriv_const, dQp, dPq, dPp]
      field_simp [hn]
      ring
    · simp only [matDet, sl2]
      ring
    · rw [dQ, dP]
      constructor
      · rintro ⟨h1, h2⟩
        rw [h1, h2]
        constructor
        · field_simp [hn]
        · ring
      · rintro ⟨h1, h2⟩
        have h3 : deriv p t = -α := by
          field_simp [hn] at h1
          linear_combination -h1
        refine ⟨?_, h3⟩
        rw [h3] at h2
        apply mul_left_cancel₀ hn
        linear_combination h2
