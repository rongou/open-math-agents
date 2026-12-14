import OMAStatements.S_mo_191274
import Mathlib
namespace H191274
open OMA.S_mo_191274 Finset

theorem p_ge (i : ℕ) : (2 : ℝ) ≤ p i := by
  unfold p; exact_mod_cast (Nat.prime_nth_prime i).two_le

theorem b_pos (i : ℕ) : 1 ≤ b i := by
  rcases i with _|_|_|_|_|_|i <;> simp [b]

theorem a_ge (m : ℕ) : (2 : ℝ) ^ m ≤ a m := by
  unfold a
  have : (2 : ℝ) ^ m = ∏ i ∈ range m, (2 : ℝ) := by simp
  rw [this]
  apply Finset.prod_le_prod
  · intros; norm_num
  · intro i _
    exact (p_ge i).trans (le_self_pow₀ (by linarith [p_ge i]) (by have := b_pos i; omega))

theorem product_pos (m : ℕ) (inc : Option ℕ) : 0 < product m inc := by
  unfold product
  apply Finset.prod_pos
  intro i _
  have h2 := p_ge i
  have : p i ≤ p i ^ (b i + 1 + if inc = some i then 1 else 0) :=
    le_self_pow₀ (by linarith) (by omega)
  linarith

theorem rhs_ge (m : ℕ) (hm : m ≠ 0) (inc : Option ℕ) : 1 ≤ rhs m inc := by
  unfold rhs
  simp only
  have hP := product_pos m inc
  rw [le_div_iff₀ hP, one_mul]
  have hx : 0 ≤ product m inc ^ (1 / (m : ℝ)) := Real.rpow_nonneg hP.le _
  calc product m inc = (product m inc ^ (1 / (m : ℝ))) ^ m := by
        rw [one_div, Real.rpow_inv_natCast_pow hP.le hm]
    _ ≤ (1 + product m inc ^ (1 / (m : ℝ))) ^ m := by
        apply pow_le_pow_left₀ hx; linarith

theorem div_lt_one' {c D : ℝ} (hD : |c| + 1 < D) : c / D < 1 := by
  have hD0 : 0 < D := by linarith [abs_nonneg c]
  rw [div_lt_one hD0]; linarith [le_abs_self c]

end H191274

theorem OMA.solution : type_of% @OMA.S_mo_191274.main := by
  intro c m hm _ _
  set T : ℝ := Real.exp (2 * |c| + 1) with hT
  obtain ⟨M, hM⟩ : ∃ M : ℕ, T < (M : ℝ) * Real.log 2 := by
    obtain ⟨M, hM⟩ := exists_nat_gt (T / Real.log 2)
    refine ⟨M, ?_⟩
    rwa [div_lt_iff₀ (Real.log_pos one_lt_two)] at hM
  filter_upwards [hm.eventually_ge_atTop (M + 1)] with n hn
  intro q _ _
  have hlogA : T < Real.log (OMA.S_mo_191274.a (m n)) := by
    have h1 := H191274.a_ge (m n)
    have h2 : Real.log ((2 : ℝ) ^ (m n)) ≤ Real.log (OMA.S_mo_191274.a (m n)) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : (M : ℝ) * Real.log 2 ≤ (m n : ℝ) * Real.log 2 := by
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg one_le_two)
      exact_mod_cast (by omega : M ≤ m n)
    linarith
  have hD : ∀ r : ℕ, 2 * |c| + 1 < Real.log (Real.log (OMA.S_mo_191274.a (m n)) + Real.log (OMA.S_mo_191274.p r)) := by
    intro r
    have hp := H191274.p_ge r
    have : 0 ≤ Real.log (OMA.S_mo_191274.p r) := Real.log_nonneg (by linarith)
    rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos (2 * |c| + 1)])]
    linarith
  have hmn : m n ≠ 0 := by omega
  constructor
  · refine lt_of_lt_of_le (H191274.div_lt_one' ?_) (H191274.rhs_ge _ hmn _)
    linarith [hD q, abs_nonneg c]
  · refine lt_of_lt_of_le (H191274.div_lt_one' ?_) (H191274.rhs_ge _ (by omega) _)
    have hp := H191274.p_ge (m n)
    have hr0 : 0 ≤ OMA.S_mo_191274.p (m n) / (OMA.S_mo_191274.p (m n) - 1) := by
      apply div_nonneg <;> linarith
    have hr : OMA.S_mo_191274.p (m n) / (OMA.S_mo_191274.p (m n) - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have : |OMA.S_mo_191274.p (m n) / (OMA.S_mo_191274.p (m n) - 1) * c| ≤ 2 * |c| := by
      rw [abs_mul, abs_of_nonneg hr0]
      exact mul_le_mul_of_nonneg_right hr (abs_nonneg c)
    linarith [hD (m n)]
