import OMAStatements.S_mo_404634
import Mathlib
-- Credit: @pankajarm

open Matrix

theorem OMA.x404634_part1 {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (hQ : Q.transpose * Q = 1) :
    ∑ i : Fin n, (Q.mulVec v i) ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  have h1 : ∑ i : Fin n, (Q.mulVec v i) ^ 2 = (Q.mulVec v) ⬝ᵥ (Q.mulVec v) := by
    simp [dotProduct, sq]
  have h2 : ∑ i : Fin n, (v i) ^ 2 = v ⬝ᵥ v := by
    simp [dotProduct, sq]
  rw [h1, h2, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]

theorem OMA.x404634_hh_sq {n : ℕ} (w : Fin n → ℝ) (c : ℝ) (hc : c * (w ⬝ᵥ w) = -2) :
    (1 + vecMulVec (c • w) w) * (1 + vecMulVec (c • w) w) = 1 := by
  have hA : vecMulVec (c • w) w * vecMulVec (c • w) w = (-2 : ℝ) • vecMulVec (c • w) w := by
    rw [vecMulVec_mul_vecMulVec, dotProduct_smul, smul_eq_mul, hc]
    ext i j
    simp [vecMulVec_apply]
    ring
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, hA]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem OMA.x404634_hh_det {n : ℕ} (w : Fin n → ℝ) (c : ℝ) :
    (1 + vecMulVec (c • w) w).det = 1 + c * (w ⬝ᵥ w) := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]

theorem OMA.x404634_hh_symm {n : ℕ} (w : Fin n → ℝ) (c : ℝ) :
    (1 + vecMulVec (c • w) w).transpose = 1 + vecMulVec (c • w) w := by
  rw [transpose_add, transpose_one]
  congr 1
  ext i j
  simp only [transpose_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem OMA.x404634_part2 {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (hv : ∑ i : Fin n, (v i) ^ 2 = 1) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      Q.transpose * Q = 1 ∧ Q.det = 1 ∧
      Q.mulVec (Pi.single ⟨0, by omega⟩ 1) = v := by
  set e : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1 with he
  by_cases hve : v = e
  · exact ⟨1, by simp, by simp, by simp [hve]⟩
  set w : Fin n → ℝ := e - v with hw
  have hvv : v ⬝ᵥ v = 1 := by rw [← hv]; simp [dotProduct, sq]
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  have hev : e ⬝ᵥ v = v ⟨0, by omega⟩ := by simp [he]
  have hww : w ⬝ᵥ w = 2 * (1 - v ⟨0, by omega⟩) := by
    rw [hw, sub_dotProduct, dotProduct_sub, dotProduct_sub, hee, hvv, hev, dotProduct_comm v e, hev]
    ring
  have hwpos : w ⬝ᵥ w ≠ 0 := by
    intro h0
    have : w = 0 := by
      have h0' : ∑ i, w i * w i = 0 := h0
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (w i))).mp h0'
      funext i; exact mul_self_eq_zero.mp (this i (Finset.mem_univ i))
    exact hve (sub_eq_zero.mp this).symm
  set c : ℝ := -2 / (w ⬝ᵥ w) with hc
  have hcs : c * (w ⬝ᵥ w) = -2 := by rw [hc]; field_simp
  let H : Matrix (Fin n) (Fin n) ℝ := 1 + vecMulVec (c • w) w
  let d : Fin n → ℝ := fun i => if i = ⟨1, by omega⟩ then -1 else 1
  let R : Matrix (Fin n) (Fin n) ℝ := diagonal d
  have hd2 : ∀ i, d i * d i = 1 := by intro i; simp only [d]; split_ifs <;> norm_num
  have hRR : R.transpose * R = 1 := by
    simp only [R, diagonal_transpose, diagonal_mul_diagonal, hd2]; rfl
  have hRdet : R.det = -1 := by
    simp only [R, det_diagonal, d]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have : (Finset.univ.filter fun i : Fin n => i = ⟨1, by omega⟩) = {⟨1, by omega⟩} := by
      ext i; simp
    rw [this, Finset.card_singleton, pow_one]
  have hRe : R.mulVec e = e := by
    rw [he]; ext i
    simp only [R, mulVec_diagonal]
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp [d, Fin.ext_iff]
    · simp [Pi.single_apply, hi]
  have hHH : H.transpose * H = 1 := by
    simp only [H]; rw [OMA.x404634_hh_symm]
    apply OMA.x404634_hh_sq
    exact hcs
  have hHdet : H.det = -1 := by
    simp only [H]; rw [OMA.x404634_hh_det, hcs]; norm_num
  have hwe : w ⬝ᵥ e = 1 - v ⟨0, by omega⟩ := by
    rw [hw, sub_dotProduct, hee, dotProduct_comm, hev]
  have hHe : H.mulVec e = v := by
    simp only [H]
    rw [add_mulVec, one_mulVec, vecMulVec_mulVec, hwe]
    have hcw : c * (1 - v ⟨0, by omega⟩) = -1 := by
      rw [hww] at hcs
      have : (1 - v ⟨0, by omega⟩) ≠ 0 := by
        intro h; apply hwpos; rw [hww, h, mul_zero]
      linarith
    ext i
    simp only [Pi.add_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Pi.smul_apply,
      smul_eq_mul, hw, Pi.sub_apply]
    linear_combination (e i - v i) * hcw
  refine ⟨H * R, ?_, ?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc H.transpose, hHH, Matrix.one_mul, hRR]
  · rw [det_mul, hHdet, hRdet]; norm_num
  · rw [← mulVec_mulVec, hRe, hHe]

theorem OMA.solution : type_of% @OMA.S_mo_404634.main := by
  intro n hn
  exact ⟨fun Q v hQ => OMA.x404634_part1 Q v hQ, fun v hv => OMA.x404634_part2 hn v hv⟩
