import OMAStatements.S_oeis_a127751

open Matrix Finset OMA.S_oeis_a127751

def r : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n % 2 = 0 then r (n / 2) + 3 else 3

theorem OMA.solution : type_of% @OMA.S_oeis_a127751.main := by
  have ro : ∀ m, r (2 * m + 1) = r m + 3 := fun m => by simp [r]
  have re : ∀ m, r (2 * m + 1 + 1) = 3 := fun m => by rw [r, if_neg (by omega)]
  have B : ∀ n, ∑ k ∈ Ico ((n + 1) / 2) (n + 1), r k = 3 * n + 1 := fun n => by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
      · rw [show (2 * m + 1) / 2 = m by omega, sum_eq_sum_Ico_succ_bot (by omega)] at ih
        rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, sum_Ico_succ_top (by omega), ro]; omega
      · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega] at ih
        rw [show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega, sum_Ico_succ_top (by omega), ih, re]; omega
  intro N n
  have hM : triangle N *ᵥ (fun k => r k) = fun _ => 1 := by
    funext ⟨i, hi⟩
    simp only [mulVec, dotProduct, triangle, ite_mul, zero_mul]
    rw [Fin.sum_univ_eq_sum_range
      (fun x => if x ≤ i ∧ i ≤ 2 * x then 1 / (3 * (i : ℚ) + 1) * r x else 0),
      ← sum_filter, ← mul_sum, show (range N).filter (fun x => x ≤ i ∧ i ≤ 2 * x)
      = Ico ((i + 1) / 2) (i + 1) by ext x; simp; omega, ← Nat.cast_sum, B]
    push_cast
    field_simp
  have hU : IsUnit (triangle N).det := by
    rw [det_of_isLowerTriangular (triangle N) fun i j (h : (i : ℕ) < j) => by simp only [triangle]; rw [if_neg (by omega)]]
    simp [triangle, prod_ne_zero_iff, show ∀ i, i ≤ 2 * i by omega]
    intro; positivity
  refine ⟨r n, ?_, ?_⟩
  · simpa [a, mulVec, dotProduct] using congrFun (show (triangle N)⁻¹ *ᵥ (fun _ => 1) = _ by
      rw [← hM, mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]) n
  · norm_cast
    unfold A035263
    induction (n : ℕ) using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · simp [r]
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
      · have := ih m (by omega)
        rw [ro, show 2 * (2 * m + 1 + 1) = 2 * (2 * (m + 1)) by ring,
          padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
        omega
      · rw [re, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
          padicValNat.eq_zero_of_not_dvd (by omega)]
