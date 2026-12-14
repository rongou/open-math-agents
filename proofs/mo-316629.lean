import OMAStatements.S_mo_316629
import Mathlib

-- Problem: mo-316629
-- Upstream: https://mathoverflow.net/questions/316629
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_316629

open Matrix OMA.S_mo_316629

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

private theorem star_transpose (A : Mat n) : star A = Aᵀ :=
  conjTranspose_eq_transpose_of_trivial A

private theorem transpose_self {A : Mat n} (h : IsSelfAdjoint A) : Aᵀ = A :=
  star_transpose A ▸ h

private theorem cont_spec (A : Mat n) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) :=
  A.finite_real_spectrum.continuousOn f

private theorem spec_pos {A : Mat n} (h : A.PosDef) {t : ℝ}
    (ht : t ∈ spectrum ℝ A) : 0 < t := by
  rw [h.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨i, rfl⟩ := ht
  exact h.eigenvalues_pos i

private theorem cfc_mul_vec (f : ℝ → ℝ) {A : Mat n} (h : A.IsHermitian)
    {v : Fin n → ℝ} {a : ℝ} (hv : A *ᵥ v = a • v) :
    cfc f A *ᵥ v = f a • v := by
  let U := h.eigenvectorUnitary
  let w := star (U : Mat n) *ᵥ v
  have hw : (U : Mat n) *ᵥ w = v := by
    rw [show w = star (U : Mat n) *ᵥ v from rfl, mulVec_mulVec,
      ← Unitary.coe_star, Unitary.coe_mul_star_self, one_mulVec]
  have hD : diagonal h.eigenvalues *ᵥ w = a • w := by
    have hh := congrArg (fun z => star (U : Mat n) *ᵥ z) hv
    change star (U : Mat n) *ᵥ (A *ᵥ v) = star (U : Mat n) *ᵥ (a • v) at hh
    rw [mulVec_smul] at hh
    have hs : (star (U : Mat n)) * A * (U : Mat n) = diagonal h.eigenvalues := by
      simpa [U, Unitary.conjStarAlgAut_apply] using h.conjStarAlgAut_star_eigenvectorUnitary
    rw [← hs, ← mulVec_mulVec, ← mulVec_mulVec, hw]
    exact hh
  have hfD : diagonal (f ∘ h.eigenvalues) *ᵥ w = f a • w := by
    ext i
    have hi := congrFun hD i
    simp only [mulVec, dotProduct, diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply] at hi ⊢
    by_cases hz : w i = 0
    · simp [hz]
    · rw [mul_right_cancel₀ hz hi]
  rw [h.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  change ((U : Mat n) * diagonal (f ∘ h.eigenvalues) * star (U : Mat n)) *ᵥ v = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← show w = star (U : Mat n) *ᵥ v from rfl,
    hfD, mulVec_smul, hw]

private theorem cfc_diag (f : ℝ → ℝ) (d : Fin n → ℝ) :
    cfc f (diagonal d) = diagonal (f ∘ d) := by
  ext i j
  have hd : (diagonal d).IsHermitian := by
    change (diagonal d)ᴴ = diagonal d
    rw [conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have h := cfc_mul_vec f hd (v := Pi.single j 1) (a := d j) (by
    simp [← Pi.single_smul])
  have he : cfc f (diagonal d) *ᵥ Pi.single j 1 =
      diagonal (f ∘ d) *ᵥ Pi.single j 1 := by
    rw [h]
    simp [← Pi.single_smul]
  simpa only [mulVec_single_one, col_apply] using congrFun he i

private theorem cfc_conj (f : ℝ → ℝ) {Q A : Mat n}
    (hQ : Q * Qᵀ = 1) (hA : A.IsHermitian) :
    cfc f (Q * A * Qᵀ) = Q * cfc f A * Qᵀ := by
  let U : unitary (Mat n) :=
    ⟨Q, Unitary.mem_iff.mpr ⟨by rw [star_transpose]; exact mul_eq_one_comm.mp hQ,
      by rwa [star_transpose]⟩⟩
  let F := (Unitary.conjStarAlgAut ℝ (Mat n) U).toStarAlgHom
  have hF (B : Mat n) : F B = Q * B * Qᵀ := by
    simp [F, U, Unitary.conjStarAlgAut_apply, star_transpose]
  have hcont : Continuous F := by
    have he : (F : Mat n → Mat n) = fun B => Q * B * Qᵀ := funext hF
    rw [he]
    exact Continuous.matrix_mul
      (continuous_const.matrix_mul (continuous_id : Continuous fun B : Mat n => B))
      (continuous_const (y := Qᵀ))
  have hstar : IsSelfAdjoint (F A) := by
    show star (F A) = F A
    rw [← map_star, hA.isSelfAdjoint]
  simpa only [hF] using (F.map_cfc f A (cont_spec A f) hcont
    hA.isSelfAdjoint hstar).symm

private theorem frob_conj {Q : Mat n} (hQ : Q * Qᵀ = 1) (M : Mat n) :
    frobNorm (Q * M * Qᵀ) = frobNorm M := by
  have hQt : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  unfold frobNorm
  congr 1
  simp only [transpose_mul, transpose_transpose]
  have hprod : Q * (Mᵀ * Qᵀ) * (Q * M * Qᵀ) = Q * (Mᵀ * M) * Qᵀ := by
    calc
      _ = Q * Mᵀ * (Qᵀ * Q) * M * Qᵀ := by simp only [mul_assoc]
      _ = _ := by simp [hQt, mul_assoc]
  rw [hprod, trace_mul_comm (Q * (Mᵀ * M)), ← mul_assoc, hQt, one_mul]

private theorem sqrt_mul_sqrt {Y : Mat n} (hY : Y.PosDef) :
    cfc Real.sqrt Y * cfc Real.sqrt Y = Y := by
  rw [← cfc_mul Real.sqrt Real.sqrt Y (cont_spec Y _) (cont_spec Y _)]
  calc
    _ = cfc (fun t : ℝ => t) Y := by
      exact cfc_congr fun t ht => Real.mul_self_sqrt (spec_pos hY ht).le
    _ = Y := cfc_id' ℝ Y hY.isHermitian.isSelfAdjoint

private theorem sqrt_mul_invSqrt {Y : Mat n} (hY : Y.PosDef) :
    cfc Real.sqrt Y * spdInvSqrt Y = 1 := by
  unfold spdInvSqrt
  rw [← cfc_mul Real.sqrt (fun t => (Real.sqrt t)⁻¹) Y
      (cont_spec Y _) (cont_spec Y _),
    ← cfc_one ℝ Y hY.isHermitian.isSelfAdjoint]
  apply cfc_congr
  intro t ht
  exact mul_inv_cancel₀ (Real.sqrt_pos.2 (spec_pos hY ht)).ne'

private theorem invSqrt_conj_self {Y : Mat n} (hY : Y.PosDef) :
    spdInvSqrt Y * Y * spdInvSqrt Y = 1 := by
  have hl := sqrt_mul_invSqrt hY
  have hr := mul_eq_one_comm.mp hl
  calc
    spdInvSqrt Y * Y * spdInvSqrt Y =
        spdInvSqrt Y * (cfc Real.sqrt Y * cfc Real.sqrt Y) * spdInvSqrt Y :=
      congrArg (fun Z => spdInvSqrt Y * Z * spdInvSqrt Y) (sqrt_mul_sqrt hY).symm
    _ = 1 := by rw [← mul_assoc, hr, one_mul, hl]

private theorem invSqrt_transpose (Y : Mat n) : (spdInvSqrt Y)ᵀ = spdInvSqrt Y :=
  transpose_self (cfc_predicate _ Y)

private theorem posDef_conj {L X : Mat n} (hL : IsUnit L) (hX : X.PosDef) :
    (L * X * Lᵀ).PosDef :=
  star_transpose L ▸ hL.posDef_star_right_conjugate_iff.mpr hX

private theorem dr_congr (X Y L : Mat n) (hX : X.PosDef) (hY : Y.PosDef)
    (hL : IsUnit L.det) : dR (L * X * Lᵀ) (L * Y * Lᵀ) = dR X Y := by
  let S := cfc Real.sqrt Y
  let B := spdInvSqrt Y
  let C := spdInvSqrt (L * Y * Lᵀ)
  let U := C * L * S
  have hS : Sᵀ = S := transpose_self (cfc_predicate Real.sqrt Y)
  have hB : Bᵀ = B := invSqrt_transpose Y
  have hC : Cᵀ = C := invSqrt_transpose _
  have hSB : S * B = 1 := sqrt_mul_invSqrt hY
  have hSS : S * S = Y := sqrt_mul_sqrt hY
  have hU : U * Uᵀ = 1 := by
    calc
      U * Uᵀ = C * L * (S * S) * Lᵀ * C := by
        simp only [U, transpose_mul, hS, hC, mul_assoc]
      _ = C * (L * Y * Lᵀ) * C := by simp only [hSS, mul_assoc]
      _ = 1 := invSqrt_conj_self (posDef_conj (L.isUnit_iff_isUnit_det.mpr hL) hY)
  have hUB : U * B = C * L := by simp [U, mul_assoc, hSB]
  have hW : (B * X * B).IsHermitian := by
    change star (B * X * B) = B * X * B
    have hb' : star B = B := (star_transpose B).trans hB
    have hx' : star X = X := hX.isHermitian.isSelfAdjoint
    simp only [star_mul, hb', hx', mul_assoc]
  have hconj : U * (B * X * B) * Uᵀ = C * (L * X * Lᵀ) * C := by
    calc
      _ = (U * B) * X * (U * B)ᵀ := by simp only [transpose_mul, hB, mul_assoc]
      _ = _ := by simp only [hUB, transpose_mul, hC, mul_assoc]
  change frobNorm (cfc Real.log (C * (L * X * Lᵀ) * C)) =
    frobNorm (cfc Real.log (B * X * B))
  rw [← hconj, cfc_conj Real.log hU hW, frob_conj hU]

private theorem log_smul {X : Mat n} (hX : X.PosDef) {a : ℝ} (ha : 0 < a) :
    spdLog (a • X) = algebraMap ℝ (Mat n) (Real.log a) + spdLog X := by
  have hc : ContinuousOn Real.log ((a * ·) '' spectrum ℝ X) :=
    (X.finite_real_spectrum.image (a * ·)).continuousOn _
  unfold spdLog
  rw [← cfc_comp_const_mul a Real.log X hc hX.isHermitian.isSelfAdjoint,
    ← cfc_const_add (Real.log a) Real.log X (cont_spec X _) hX.isHermitian.isSelfAdjoint]
  apply cfc_congr
  intro t ht
  exact Real.log_mul ha.ne' (spec_pos hX ht).ne'

private theorem dle_congr (X Y Q : Mat n) (c : ℝ) (hX : X.PosDef) (hY : Y.PosDef)
    (hQ : Q * Qᵀ = 1) (hc : 0 < c) :
    dLE ((c • Q) * X * (c • Q)ᵀ) ((c • Q) * Y * (c • Q)ᵀ) = dLE X Y := by
  have hq : IsUnit Q := isUnit_iff_exists_inv.mpr ⟨Qᵀ, hQ⟩
  have hs (Z : Mat n) : (c • Q) * Z * (c • Q)ᵀ = (c * c) • (Q * Z * Qᵀ) := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  unfold dLE
  rw [hs, hs, log_smul (posDef_conj hq hX) (mul_pos hc hc),
    log_smul (posDef_conj hq hY) (mul_pos hc hc), add_sub_add_left_eq_sub]
  unfold spdLog
  rw [cfc_conj Real.log hQ hX.isHermitian, cfc_conj Real.log hQ hY.isHermitian,
    ← sub_mul, ← mul_sub, frob_conj hQ]

private theorem eigen_pos {Z : Mat n} (hZ : Z.PosDef)
    {v : Fin n → ℝ} (hv : v ≠ 0) {a : ℝ} (ha : Z *ᵥ v = a • v) : 0 < a := by
  have hp := hZ.dotProduct_mulVec_pos hv
  rw [ha, dotProduct_smul] at hp
  exact pos_of_mul_pos_left hp (dotProduct_star_self_nonneg v)

private theorem dle_eq_dr (X Y : Mat n) (hX : X.PosDef) (hY : Y.PosDef)
    (hXY : Commute X Y) : dLE X Y = dR X Y := by
  let T : Mat n ≃ₐ[ℝ] Module.End ℝ (EuclideanSpace ℝ (Fin n)) := toLpLinAlgEquiv 2
  let B := spdInvSqrt Y
  have hW : (B * X * B).IsHermitian := by
    change star (B * X * B) = B * X * B
    have hB : star B = B := (star_transpose B).trans (invSqrt_transpose Y)
    have hXt : star X = X := hX.isHermitian.isSelfAdjoint
    simp only [star_mul, hB, hXt, mul_assoc]
  have hXT : (T X).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hX.isHermitian
  have hYT : (T Y).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hY.isHermitian
  have hcomm : Commute (T X) (T Y) := hXY.map T
  have hj := hXT.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hYT hcomm
  unfold dLE dR
  apply congrArg frobNorm
  apply T.injective
  change T (spdLog X - spdLog Y) = T (spdLog (B * X * B))
  rw [← sub_eq_zero, ← LinearMap.ker_eq_top, eq_top_iff, ← hj]
  refine iSup_le fun a => iSup_le fun b => ?_
  intro v hv
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  by_cases hv0 : v = 0
  · simp [hv0]
  have hx := congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp hv.1)
  have hy := congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp hv.2)
  change X *ᵥ v.ofLp = a • v.ofLp at hx
  change Y *ᵥ v.ofLp = b • v.ofLp at hy
  have hv' : v.ofLp ≠ 0 := fun h => hv0 (WithLp.ofLp_injective 2 h)
  have ha := eigen_pos hX hv' hx
  have hb := eigen_pos hY hv' hy
  have hB : B *ᵥ v.ofLp = (Real.sqrt b)⁻¹ • v.ofLp :=
    cfc_mul_vec (fun t => (Real.sqrt t)⁻¹) hY.isHermitian hy
  have hw : (B * X * B) *ᵥ v.ofLp = (a / b) • v.ofLp := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hB, mulVec_smul, hx]
    simp only [mulVec_smul, hB, smul_smul]
    have hn : (Real.sqrt b)⁻¹ * (a * (Real.sqrt b)⁻¹) = a / b := by
      calc
        _ = a * ((Real.sqrt b)⁻¹ * (Real.sqrt b)⁻¹) := by ring
        _ = a / b := by rw [← mul_inv, Real.mul_self_sqrt hb.le, div_eq_mul_inv]
    rw [← mul_assoc] at hn
    rw [hn]
  have hlogx := cfc_mul_vec Real.log hX.isHermitian hx
  have hlogy := cfc_mul_vec Real.log hY.isHermitian hy
  have hlogw := cfc_mul_vec Real.log hW hw
  change (WithLp.toLp 2 _) = WithLp.toLp 2 _
  congr 1
  change (cfc Real.log X - cfc Real.log Y) *ᵥ v.ofLp =
    cfc Real.log (B * X * B) *ᵥ v.ofLp
  rw [sub_mulVec, hlogx, hlogy, hlogw, Real.log_div ha.ne' hb.ne', sub_smul]

private def diagTwo (a b : ℝ) : Mat 2 := !![a, 0; 0, b]

private theorem diagTwo_eq (a b : ℝ) : diagTwo a b = diagonal ![a, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagTwo]

private theorem cfc_diagTwo (f : ℝ → ℝ) (a b : ℝ) :
    cfc f (diagTwo a b) = diagTwo (f a) (f b) := by
  rw [diagTwo_eq, cfc_diag, diagTwo_eq]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem diagTwo_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (diagTwo a b).PosDef := by
  rw [diagTwo_eq, posDef_diagonal_iff]
  intro i
  fin_cases i
  · exact ha
  · exact hb

private def rot (c s : ℝ) : Mat 2 := !![c, -s; s, c]

private theorem rot_orthogonal {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    rot c s * (rot c s)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, mul_apply, Fin.sum_univ_two, transpose_apply] <;> nlinarith only [h]

private theorem log_one : spdLog (1 : Mat 2) = 0 := by
  have h : (1 : Mat 2) = diagTwo 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagTwo]
  rw [spdLog, h, cfc_diagTwo, Real.log_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagTwo]

private theorem example_ne :
    ∃ (X Y L : Mat 2), X.PosDef ∧ Y.PosDef ∧ IsUnit L.det ∧
      dLE X Y ≠ dR X Y ∧ dLE (L * X * Lᵀ) (L * Y * Lᵀ) ≠ dLE X Y := by
  let c := Real.sqrt (7 / 9)
  let s := Real.sqrt (2 / 9)
  let Q := rot c s
  let P := rot s c
  let Y := diagTwo 4 1
  let L := diagTwo (1 / 2) 1
  let X := Q * Y * Qᵀ
  let W := diagTwo 2 (1 / 2)
  have hc : c ^ 2 = 7 / 9 := Real.sq_sqrt (by norm_num)
  have hs : s ^ 2 = 2 / 9 := Real.sq_sqrt (by norm_num)
  have hQ : Q * Qᵀ = 1 := rot_orthogonal (by rw [hc, hs]; norm_num)
  have hP : P * Pᵀ = 1 := rot_orthogonal (by rw [hc, hs]; norm_num)
  have hY : Y.PosDef := diagTwo_pos (by norm_num) (by norm_num)
  have hX : X.PosDef := posDef_conj (isUnit_iff_exists_inv.mpr ⟨Qᵀ, hQ⟩) hY
  have hW : W.PosDef := diagTwo_pos (by norm_num) (by norm_num)
  have hL : IsUnit L.det := by
    rw [isUnit_iff_ne_zero]
    norm_num [L, diagTwo, det_fin_two_of]
  have hLt : Lᵀ = L := transpose_self (diagTwo_pos (a := 1 / 2) (b := 1)
    (by norm_num) (by norm_num)).isHermitian.isSelfAdjoint
  have hLY : L * Y * Lᵀ = 1 := by
    rw [hLt]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L, Y, diagTwo, mul_apply, Fin.sum_univ_two]
  have hLX : L * X * Lᵀ = P * W * Pᵀ := by
    rw [hLt]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, X, Q, P, W, Y, rot, diagTwo, mul_apply, vecMul, dotProduct, Fin.sum_univ_two, transpose_apply] <;>
      nlinarith only [hc, hs]
  have hInv : spdInvSqrt Y = L := by
    have h : Real.sqrt (4 : ℝ) = 2 := by norm_num
    unfold spdInvSqrt Y L
    rw [cfc_diagTwo, h, Real.sqrt_one, inv_one]
    norm_num
  have hR : dR X Y = frobNorm (spdLog W) := by
    unfold dR
    have hLX' := hLX
    rw [hLt] at hLX'
    rw [hInv, hLX']
    unfold spdLog
    rw [cfc_conj Real.log hP hW.isHermitian, frob_conj hP]
  have hLE' : dLE (L * X * Lᵀ) (L * Y * Lᵀ) = dR X Y := by
    rw [hLY, hR]
    unfold dLE
    rw [log_one, sub_zero, hLX]
    unfold spdLog
    rw [cfc_conj Real.log hP hW.isHermitian, frob_conj hP]
  have hlogY : spdLog Y = diagTwo (Real.log 4) 0 := by
    unfold spdLog Y
    rw [cfc_diagTwo, Real.log_one]
  have hlogX : spdLog X = Q * diagTwo (Real.log 4) 0 * Qᵀ := by
    unfold X spdLog
    rw [cfc_conj Real.log hQ hY.isHermitian]
    exact congrArg (fun Z => Q * Z * Qᵀ) hlogY
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hloghalf : Real.log (1 / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  let t := Real.log 2
  have ht : 0 < t := Real.log_pos (by norm_num)
  have hDiff : spdLog X - spdLog Y =
      !![(c ^ 2 - 1) * (2 * t), c * s * (2 * t);
        c * s * (2 * t), s ^ 2 * (2 * t)] := by
    rw [hlogX, hlogY, hlog4]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, rot, diagTwo, vecMul, dotProduct, Fin.sum_univ_two, transpose_apply, t] <;> ring
  have hLEval : dLE X Y = Real.sqrt ((16 / 9) * t ^ 2) := by
    unfold dLE frobNorm
    rw [hDiff]
    congr 1
    calc
      _ = ((c ^ 2 - 1)^2 + 2 * (c^2 * s^2) + (s^2)^2) * (2 * t)^2 := by
        simp [trace_fin_two, mul_apply, Fin.sum_univ_two, transpose_apply]
        ring
      _ = _ := by rw [hc, hs]; ring
  have hRval : dR X Y = Real.sqrt (2 * t ^ 2) := by
    rw [hR]
    unfold spdLog W
    rw [cfc_diagTwo, hloghalf]
    unfold frobNorm
    congr 1
    simp [diagTwo, trace_fin_two, mul_apply, Fin.sum_univ_two, transpose_apply, t]
    ring
  have hne : dLE X Y ≠ dR X Y := by
    rw [hLEval, hRval]
    intro he
    have h₁ : 0 ≤ (16 / 9 : ℝ) * t ^ 2 := mul_nonneg (by norm_num) (sq_nonneg t)
    have h₂ : 0 ≤ 2 * t ^ 2 := mul_nonneg (by norm_num) (sq_nonneg t)
    have hsq := congrArg (fun z : ℝ => z ^ 2) he
    change Real.sqrt _ ^ 2 = Real.sqrt _ ^ 2 at hsq
    rw [Real.sq_sqrt h₁, Real.sq_sqrt h₂] at hsq
    nlinarith only [hsq, sq_pos_of_pos ht]
  exact ⟨X, Y, L, hX, hY, hL, hne, hLE'.trans_ne hne.symm⟩

end OMA.Aux_mo_316629

open OMA.Aux_mo_316629 in
theorem OMA.solution : type_of% @OMA.S_mo_316629.main := by
  exact ⟨dle_eq_dr, dr_congr, dle_congr, example_ne⟩
