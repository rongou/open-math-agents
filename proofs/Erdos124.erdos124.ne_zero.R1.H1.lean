import OMAReductions.R_Erdos124_erdos124_ne_zero_R1

open Filter Finset
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos124_erdos124_ne_zero_R1.H1 := by
  intro h k hk D hD3 hsum hgcd
  have c (d) (hd : d ∈ D) : ((d - 1 : ℕ) : ℚ) = d - 1 := by rw [Nat.cast_sub (by linarith [hD3 d hd])]; simp
  have c3 (d) (hd : d ∈ D) : (3 : ℚ) ≤ d := by exact_mod_cast hD3 d hd
  have : ∑ d ∈ D, ((d : ℚ) - 1)⁻¹ ≤ D.card • (1 / 2) := sum_le_card_nsmul _ _ _ fun d hd => by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [c3 d hd])
  have hP : (0 : ℚ) < ∏ d ∈ D, ((d - 1 : ℕ) : ℚ) := prod_pos fun d hd => by rw [c d hd]; linarith [c3 d hd]
  have hm := mul_le_mul_of_nonneg_left hsum hP.le
  rw [mul_one, mul_sum, sum_congr rfl fun d hd => by rw [← prod_erase_mul D _ hd, c d hd, mul_assoc, mul_inv_cancel₀ (by linarith [c3 d hd]), mul_one]] at hm
  obtain ⟨N, hN⟩ := h k (by omega) D (by simp at this; exact_mod_cast (by linarith : (2 : ℚ) ≤ D.card)) hD3 (by exact_mod_cast hm) hgcd
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨f, rfl⟩ := hN n hn
  refine Set.finsetSum_mem_finsetSum _ _ _ fun d hd => ⟨(f d).image (k + ·), by simp, ?_⟩
  rw [sum_image (fun a _ b _ hab => by omega), mul_sum]
  exact sum_congr rfl fun j _ => by rw [pow_add]
