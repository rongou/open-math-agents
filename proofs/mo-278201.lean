import OMAStatements.S_mo_278201
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

open OMA.S_mo_278201

private lemma isStochastic_pow {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsStochastic M) (k : ℕ) :
    IsStochastic (M ^ k) := by
  induction k with
  | zero =>
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    · simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih.1 i l) (hM.1 l j)
    · simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hM.2, mul_one]
      exact ih.2 i

private lemma entry_le_one_of_isStochastic {α : Type*} [Fintype α]
    {M : Matrix α α ℝ} (hM : IsStochastic M) (i j : α) :
    M i j ≤ 1 := by
  calc M i j ≤ ∑ l, M i l :=
        Finset.single_le_sum (fun l _ => hM.1 i l) (Finset.mem_univ j)
    _ = 1 := hM.2 i

private lemma matrix_summable {α : Type*} {f : ℕ → Matrix α α ℝ}
    (hf : ∀ i j, Summable (fun k => f k i j)) : Summable f :=
  Pi.summable.mpr fun i => Pi.summable.mpr fun j => hf i j

private lemma matrix_tsum_apply {α : Type*} {f : ℕ → Matrix α α ℝ}
    (hf : ∀ i j, Summable (fun k => f k i j)) (i j : α) :
    (∑' k, f k) i j = ∑' k, f k i j := by
  have h1 : (∑' k, (f k : α → α → ℝ)) i = ∑' k, (f k : α → α → ℝ) i :=
    tsum_apply (Pi.summable.mpr fun a => Pi.summable.mpr fun b => hf a b)
  have h2 : (∑' k, (f k : α → α → ℝ) i) j = ∑' k, f k i j :=
    tsum_apply (Pi.summable.mpr fun b => hf i b)
  exact (congrFun h1 j).trans h2

private lemma exp_smul_one_eq {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix α α ℝ)) = Real.exp c • (1 : Matrix α α ℝ) := by
  have h1 : c • (1 : Matrix α α ℝ) = Matrix.diagonal (fun _ : α => c) := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [h1, Matrix.exp_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  split_ifs with hij
  · rw [NormedSpace.exp_eq_tsum_rat, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_rat]
    dsimp only
    have hpi : (∑' n : ℕ, (n.factorial : ℚ)⁻¹ • (fun _ : α => c) ^ n) i =
        ∑' n : ℕ, ((n.factorial : ℚ)⁻¹ • (fun _ : α => c) ^ n) i := by
      apply tsum_apply
      rw [Pi.summable]
      intro a
      simpa [Rat.smul_def, div_eq_inv_mul] using Real.summable_pow_div_factorial c
    rw [hpi]
    rfl
  · rfl

theorem OMA.solution : type_of% @OMA.S_mo_278201.main := by
  intro α _ _ M hM t ht
  have hpow : ∀ k : ℕ, IsStochastic (M ^ k) := isStochastic_pow hM
  have hsum_real : Summable (fun k : ℕ => Real.exp (-t) * t ^ k / (k.factorial : ℝ)) := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial t).mul_left (Real.exp (-t))
  have hsum_entry : ∀ i j : α,
      Summable (fun k : ℕ => (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) * (M ^ k) i j) := by
    intro i j
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hsum_real
    · exact mul_nonneg (div_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht k))
        (Nat.cast_nonneg _)) ((hpow k).1 i j)
    · exact mul_le_of_le_one_right
        (div_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht k)) (Nat.cast_nonneg _))
        (entry_le_one_of_isStochastic (hpow k) i j)
  have hsum_raw_entry : ∀ i j : α,
      Summable (fun k : ℕ => ((k.factorial : ℚ)⁻¹ • (t • M) ^ k) i j) := by
    intro i j
    have heq : (fun k : ℕ => ((k.factorial : ℚ)⁻¹ • (t • M) ^ k) i j) =
        fun k : ℕ => Real.exp t * ((Real.exp (-t) * t ^ k / (k.factorial : ℝ)) * (M ^ k) i j) := by
      funext k
      simp only [Matrix.smul_apply, smul_pow, Rat.smul_def, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, mul_div_assoc', ← mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]
      push_cast
      ring
    rw [heq]
    exact (hsum_entry i j).mul_left (Real.exp t)
  have hsum_raw : Summable (fun k : ℕ => (k.factorial : ℚ)⁻¹ • (t • M) ^ k) :=
    matrix_summable hsum_raw_entry
  have h_exp :
      (∑' k : ℕ, (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) • (M ^ k)) =
        NormedSpace.exp (t • (M - 1)) := by
    have hsplit : t • (M - 1) = (-t) • (1 : Matrix α α ℝ) + t • M := by
      simp [sub_eq_add_neg, add_comm]
    have hcomm : Commute ((-t) • (1 : Matrix α α ℝ)) (t • M) := by
      simp [Commute, SemiconjBy]
    rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_eq, smul_mul_assoc, one_mul,
      NormedSpace.exp_eq_tsum_rat, ← hsum_raw.tsum_const_smul]
    congr 1
    funext k
    ext i j
    simp only [Matrix.smul_apply, smul_pow, Rat.smul_def, smul_eq_mul]
    push_cast
    ring
  have h_entry : ∀ i j : α,
      (∑' k : ℕ, (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) • (M ^ k)) i j =
        ∑' k : ℕ, (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) * (M ^ k) i j :=
    matrix_tsum_apply hsum_entry
  refine ⟨h_exp, ?_, ?_⟩
  · intro f
    rw [← h_exp]
    ext i
    have hsum_vec : Summable (fun k : ℕ =>
        (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) • Matrix.mulVec (M ^ k) f) := by
      rw [Pi.summable]
      intro a
      simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
      exact summable_sum fun j _ => by
        simpa [mul_assoc] using (hsum_entry a j).mul_right (f j)
    rw [tsum_apply hsum_vec]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    simp_rw [h_entry, ← tsum_mul_right, mul_assoc]
    rw [← Summable.tsum_finsetSum (fun j _ => by
      simpa [mul_assoc] using (hsum_entry i j).mul_right (f j))]
  · rw [← h_exp]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [h_entry]
      exact tsum_nonneg fun k =>
        mul_nonneg (div_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht k))
          (Nat.cast_nonneg _)) ((hpow k).1 i j)
    · simp_rw [h_entry]
      rw [← Summable.tsum_finsetSum (fun j _ => hsum_entry i j)]
      simp_rw [← Finset.mul_sum, (hpow _).2, mul_one, mul_div_assoc]
      have h_exp_t : (∑' k : ℕ, t ^ k / (k.factorial : ℝ)) = Real.exp t := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      rw [tsum_mul_left, h_exp_t, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
