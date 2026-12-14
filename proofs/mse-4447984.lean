import OMAStatements.S_mse_4447984
namespace OMA.P4447984
lemma binom (a n : ℕ) : ∃ N : ℕ, (1 + a) ^ n = 1 + n * a + a ^ 2 * N := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + n + a * N, ?_⟩
    rw [pow_succ, hN]
    ring
lemma four_pow (s : ℕ) : (4 : ℝ) ^ (s + 1) = 4 * ((2 : ℝ) ^ s) ^ 2 := by
  have h : ((2 : ℝ) ^ s) ^ 2 = 4 ^ s := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [pow_succ, h]
  ring
lemma value (s t : ℕ) : ∃ N : ℕ,
    (((2 ^ s * t : ℕ) : ℝ) + 1 / 2) ^ (2 * (s + 1)) =
      1 / 4 ^ (s + 1) + ((s : ℝ) + 1) / 2 ^ s * t + N := by
  obtain ⟨N, hN⟩ := binom (2 ^ (s + 1) * t) (2 * (s + 1))
  refine ⟨t ^ 2 * N, ?_⟩
  have hN2 : ((1 : ℝ) + 2 ^ (s + 1) * t) ^ (2 * (s + 1)) =
      1 + ((2 * (s + 1) : ℕ) : ℝ) * (2 ^ (s + 1) * t) + (2 ^ (s + 1) * t) ^ 2 * N := by
    exact_mod_cast hN
  have h2 : ((2 : ℝ) ^ s) ≠ 0 := by positivity
  have e1 : (((2 ^ s * t : ℕ) : ℝ) + 1 / 2) = (1 + 2 ^ (s + 1) * t) / 2 := by
    push_cast
    ring
  have e2 : (2 : ℝ) ^ (2 * (s + 1)) = 4 ^ (s + 1) := by
    rw [pow_mul]
    norm_num
  rw [e1, div_pow, hN2, e2, four_pow]
  push_cast
  field_simp
  ring
end OMA.P4447984
open OMA.S_mse_4447984 OMA.P4447984 in
theorem OMA.solution : type_of% @OMA.S_mse_4447984.main := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  set η := min ε 1 / 2 with hη
  have := min_le_left ε 1
  have := min_le_right ε 1
  have := lt_min hε one_pos
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℕ, (s : ℝ) / 2 ^ s < η / 3 ∧ (1 / 2 : ℝ) ^ s < η / 3 := by
    have h3 : (0 : ℝ) < η / 3 := by linarith
    obtain ⟨s, a, b⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).eventually
      (gt_mem_nhds h3)).and ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).eventually (gt_mem_nhds h3))).exists
    exact ⟨s, by simpa using a, b⟩
  set δ := (s : ℝ) / 2 ^ s + (1 / 2 : ℝ) ^ s with hδ
  set c := (1 / 4 ^ (s + 1) : ℝ) with hc
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcc : c ≤ (1 / 2 : ℝ) ^ s := by
    rw [hc, one_div, one_div, inv_pow]
    exact inv_anti₀ (by positivity) ((pow_le_pow_left₀ (by norm_num) (by norm_num) s).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ s)))
  set u := max (x - η) 0 with hu
  have := le_max_left (x - η) 0
  have := le_max_right (x - η) 0
  have hu2 : u ≤ 1 - η := by rw [hu]; exact max_le (by linarith [hx.2]) (by linarith)
  have hu4 : u ≤ x := by rw [hu]; exact max_le (by linarith) hx.1
  set t := ⌊u / δ⌋₊ + 1 with ht
  have ht1 : u / δ < t := by rw [ht]; push_cast; exact Nat.lt_floor_add_one _
  have ht2 : (t : ℝ) ≤ u / δ + 1 := by
    rw [ht]; push_cast; linarith [Nat.floor_le (div_nonneg (by linarith : 0 ≤ u) hδ0.le)]
  have hm1 : u < δ * t := by rwa [div_lt_iff₀ hδ0, mul_comm] at ht1
  have hm2 := mul_le_mul_of_nonneg_left ht2 hδ0.le
  rw [mul_add, mul_div_cancel₀ _ hδ0.ne', mul_one] at hm2
  obtain ⟨N, hN⟩ := value s t
  refine ⟨c + δ * t, ⟨2 * (s + 1), 2 ^ s * t, by positivity,
    Nat.mul_pos (by positivity) (by omega), ?_⟩, ?_⟩
  · rw [hN, Int.fract_add_natCast, ← hc, add_div, ← one_div_pow, ← hδ]
    exact (Int.fract_eq_self.mpr ⟨add_nonneg hc0.le (mul_nonneg hδ0.le t.cast_nonneg),
      by linarith⟩).symm
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
