import OMAStatements.S_mo_316576
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_316576

lemma rx_orth (t : ℝ) : (Rx t).transpose * Rx t = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rx, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [Real.sin_sq_add_cos_sq t]

lemma ry_orth (t : ℝ) : (Ry t).transpose * Ry t = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Ry, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [Real.sin_sq_add_cos_sq t]

lemma rx_det (t : ℝ) : (Rx t).det = 1 := by
  rw [Matrix.det_fin_three]; simp [Rx]; nlinarith [Real.sin_sq_add_cos_sq t]

lemma ry_det (t : ℝ) : (Ry t).det = 1 := by
  rw [Matrix.det_fin_three]; simp [Ry]; nlinarith [Real.sin_sq_add_cos_sq t]

lemma rx_fix (t : ℝ) (h0 : 0 < t) (hπ : t < Real.pi) (v : Fin 3 → ℝ) :
    (Rx t).mulVec v = v ↔ v 1 = 0 ∧ v 2 = 0 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hsc := Real.sin_sq_add_cos_sq t
  constructor
  · intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2
    have e1 : v 1 * ((1 - Real.cos t)^2 + Real.sin t ^ 2) = 0 := by
      linear_combination (Real.cos t - 1) * h1 + Real.sin t * h2
    have e2 : v 2 * ((1 - Real.cos t)^2 + Real.sin t ^ 2) = 0 := by
      linear_combination (- Real.sin t) * h1 + (Real.cos t - 1) * h2
    have hp : (1 - Real.cos t)^2 + Real.sin t ^ 2 ≠ 0 := by positivity
    exact ⟨(mul_eq_zero.mp e1).resolve_right hp, (mul_eq_zero.mp e2).resolve_right hp⟩
  · rintro ⟨h1, h2⟩
    funext i; fin_cases i <;> simp [Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1, h2]

lemma ry_fix (t : ℝ) (h0 : 0 < t) (hπ : t < Real.pi) (v : Fin 3 → ℝ) :
    (Ry t).mulVec v = v ↔ v 0 = 0 ∧ v 2 = 0 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hsc := Real.sin_sq_add_cos_sq t
  constructor
  · intro h
    have h1 := congrFun h 0
    have h2 := congrFun h 2
    simp [Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2
    have e1 : v 0 * ((1 - Real.cos t)^2 + Real.sin t ^ 2) = 0 := by
      linear_combination (Real.cos t - 1) * h1 - Real.sin t * h2
    have e2 : v 2 * ((1 - Real.cos t)^2 + Real.sin t ^ 2) = 0 := by
      linear_combination (Real.sin t) * h1 + (Real.cos t - 1) * h2
    have hp : (1 - Real.cos t)^2 + Real.sin t ^ 2 ≠ 0 := by positivity
    exact ⟨(mul_eq_zero.mp e1).resolve_right hp, (mul_eq_zero.mp e2).resolve_right hp⟩
  · rintro ⟨h1, h2⟩
    funext i; fin_cases i <;> simp [Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1, h2]

lemma rx_move (t : ℝ) (q : Fin 3 → ℝ) :
    (∑ j, ((Rx t).mulVec q j - q j)^2) = (2 - 2 * Real.cos t) * (q 1 ^ 2 + q 2 ^ 2) := by
  simp [Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  linear_combination (q 1 ^ 2 + q 2 ^ 2) * Real.sin_sq_add_cos_sq t

lemma ry_move (t : ℝ) (q : Fin 3 → ℝ) :
    (∑ j, ((Ry t).mulVec q j - q j)^2) = (2 - 2 * Real.cos t) * (q 0 ^ 2 + q 2 ^ 2) := by
  simp [Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  linear_combination (q 0 ^ 2 + q 2 ^ 2) * Real.sin_sq_add_cos_sq t

end OMA.S_mo_316576

theorem OMA.solution : type_of% @OMA.S_mo_316576.main := by
  intro n p ε hε estimate hest
  set M : ℝ := 1 + ∑ i, ∑ j, (p i j)^2 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ i, ∑ j, (p i j)^2 := by positivity
    linarith
  have hpi : ∀ i, ∑ j, (p i j)^2 ≤ M := by
    intro i
    have : ∑ j, (p i j)^2 ≤ ∑ i, ∑ j, (p i j)^2 :=
      Finset.single_le_sum (f := fun i => ∑ j, (p i j)^2) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    linarith
  set t : ℝ := min 1 (ε / (4 * M)) with ht
  have hδ : 0 < ε / (4 * M) := by positivity
  have ht0 : 0 < t := lt_min one_pos hδ
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ ε / (4 * M) := min_le_right _ _
  have htpi : t < Real.pi := lt_of_le_of_lt ht1 (by linarith [Real.pi_gt_three])
  have hsin : Real.sin t ≤ t := Real.sin_le ht0.le
  have hsin0 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
  have hcos : 1 - t^2/2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have hcos1 : Real.cos t ≤ 1 := Real.cos_le_one t
  have htε : t ≤ ε / 4 := by
    calc t ≤ ε / (4 * M) := ht2
      _ ≤ ε / 4 := by
        apply div_le_div_of_nonneg_left hε.le (by norm_num); nlinarith
  have hmove : ∀ q : Fin 3 → ℝ, q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 ≤ M →
      (2 - 2 * Real.cos t) * (q 1 ^ 2 + q 2 ^ 2) < ε^2 ∧
      (2 - 2 * Real.cos t) * (q 0 ^ 2 + q 2 ^ 2) < ε^2 := by
    intro q hq
    have hc : 2 - 2 * Real.cos t ≤ t^2 := by linarith
    have htM : t * M ≤ ε / 4 := by
      have := mul_le_mul_of_nonneg_right ht2 (by linarith : (0:ℝ) ≤ M)
      rw [div_mul_eq_mul_div, mul_comm 4 M, ← div_div, mul_div_assoc, div_self (by linarith),
        mul_one] at this
      linarith
    have key : t^2 * M < ε^2 := by
      have : t^2 * M ≤ t * (ε/4) := by nlinarith
      nlinarith
    have hn : 0 ≤ 2 - 2 * Real.cos t := by linarith
    constructor
    · calc (2 - 2 * Real.cos t) * (q 1 ^ 2 + q 2 ^ 2) ≤ t^2 * M := by
            apply mul_le_mul hc (by nlinarith [sq_nonneg (q 0)]) (by positivity) (by positivity)
        _ < ε^2 := key
    · calc (2 - 2 * Real.cos t) * (q 0 ^ 2 + q 2 ^ 2) ≤ t^2 * M := by
            apply mul_le_mul hc (by nlinarith [sq_nonneg (q 1)]) (by positivity) (by positivity)
        _ < ε^2 := key
  refine ⟨t, ht0, htpi, OMA.S_mo_316576.rx_orth t, OMA.S_mo_316576.rx_det t,
    OMA.S_mo_316576.ry_orth t, OMA.S_mo_316576.ry_det t,
    OMA.S_mo_316576.rx_fix t ht0 htpi, OMA.S_mo_316576.ry_fix t ht0 htpi, ?_, ?_, ?_⟩
  · have a1 : 1 - Real.cos t < ε := by nlinarith
    have a2 : Real.sin t < ε := by linarith
    intro i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_316576.Rx, OMA.S_mo_316576.Ry] <;>
      (try rw [abs_of_nonneg (by linarith)]) <;> (try rw [abs_of_nonpos (by linarith)]) <;>
      linarith
  · intro i
    have hq := hpi i
    simp only [Fin.sum_univ_three] at hq
    have := hmove (p i) hq
    rw [OMA.S_mo_316576.rx_move, OMA.S_mo_316576.ry_move]
    exact this
  · simp only
    have h := hest (fun i => (p i, p i)) t
    simp only [Fin.sum_univ_three] at h
    by_contra hc
    push Not at hc
    nlinarith [sq_nonneg ((estimate (fun i => (p i, p i)) t) 2)]
