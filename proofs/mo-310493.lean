import OMAStatements.S_mo_310493

open OMA.S_mo_310493

namespace OMA.P_mo_310493

lemma sq_hw (t : ℝ) : halfWeight t ^ 2 = eigenvalue t := by
  unfold halfWeight eigenvalue
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma key (t : ℝ) (ht : eigenvalue t ≠ 1) :
    ((halfWeight t)⁻¹ - halfWeight t) /
      ((((1 : Matrix (Fin 2) (Fin 2) ℝ) - rotationPlane t).det : ℝ) : ℂ)
      = halfWeight t / (eigenvalue t - 1) := by
  have h0 : halfWeight t ≠ 0 := Complex.exp_ne_zero _
  have h2 : Complex.exp (↑t * Complex.I) = halfWeight t ^ 2 := by
    rw [sq_hw]; rfl
  have hm2 : Complex.exp (-↑t * Complex.I) = (halfWeight t)⁻¹ ^ 2 := by
    unfold halfWeight
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hmat : (1 : Matrix (Fin 2) (Fin 2) ℝ) - rotationPlane t
      = !![1 - Real.cos t, Real.sin t; -Real.sin t, 1 - Real.cos t] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotationPlane]
  have hr : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - rotationPlane t).det = 2 - 2 * Real.cos t := by
    rw [hmat, Matrix.det_fin_two_of]
    linear_combination Real.sin_sq_add_cos_sq t
  have hc : ((2 - 2 * Real.cos t : ℝ) : ℂ) = 2 - (halfWeight t ^ 2 + (halfWeight t)⁻¹ ^ 2) := by
    push_cast
    rw [Complex.two_cos, h2, hm2]
  rw [hr, hc]
  have hl : halfWeight t ^ 2 - 1 ≠ 0 := by
    rw [sq_hw]; exact sub_ne_zero.mpr ht
  have hden : 2 - (halfWeight t ^ 2 + (halfWeight t)⁻¹ ^ 2) ≠ 0 := by
    have e : 2 - (halfWeight t ^ 2 + (halfWeight t)⁻¹ ^ 2)
        = -((halfWeight t ^ 2 - 1) ^ 2 / halfWeight t ^ 2) := by
      field_simp
      ring
    rw [e, neg_ne_zero]
    exact div_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ h0)
  rw [← sq_hw, div_eq_div_iff hden hl]
  field_simp
  ring

end OMA.P_mo_310493

theorem OMA.solution : type_of% @OMA.S_mo_310493.main := by
  intro k t s ht
  refine ⟨fun j => if s && (j == 0) then -halfWeight (t j) else halfWeight (t j),
    fun j => rfl, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs <;> simp [neg_sq, OMA.P_mo_310493.sq_hw]
  · have hs : (∑ b : Fin (k+1) → Bool, ∏ j,
        if b j then -halfWeight (t j) else (halfWeight (t j))⁻¹)
        = ∏ j, ((halfWeight (t j))⁻¹ - halfWeight (t j)) := by
      rw [← Fintype.prod_sum (fun j (x : Bool) =>
        if x then -halfWeight (t j) else (halfWeight (t j))⁻¹)]
      apply Finset.prod_congr rfl
      intro j _
      rw [Fintype.sum_bool]
      simp only [if_true]
      simp
      ring
    unfold spinSupertrace
    rw [hs, ← Matrix.blockDiagonal_one (o := Fin (k+1)) (m := Fin 2) (α := ℝ),
      ← Matrix.blockDiagonal_sub, Matrix.det_blockDiagonal, Complex.ofReal_prod,
      mul_div_assoc, ← Finset.prod_div_distrib]
    have hk : ∀ j, ((halfWeight (t j))⁻¹ - halfWeight (t j)) /
        ((((1 : Fin (k+1) → Matrix (Fin 2) (Fin 2) ℝ) - fun j => rotationPlane (t j)) j).det : ℂ)
        = halfWeight (t j) / (eigenvalue (t j) - 1) := by
      intro j
      exact OMA.P_mo_310493.key (t j) (ht j)
    rw [Finset.prod_congr rfl (fun j _ => hk j)]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (f := fun j =>
      (if s && (j == 0) then -halfWeight (t j) else halfWeight (t j)) / (eigenvalue (t j) - 1))]
    have hsucc : ∀ i : Fin k, ((Fin.succ i : Fin (k+1)) == 0) = false := by
      intro i
      simp [Fin.succ_ne_zero]
    simp only [hsucc, Bool.and_false]
    cases s <;> simp <;> ring
