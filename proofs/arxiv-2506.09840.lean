import OMAStatements.S_arxiv_2506_09840

open OMA.S_arxiv_2506_09840
open scoped InnerProductSpace

namespace OMA.P_arxiv_2506_09840

theorem key (N t c s k r : ℝ) (hs : 0 < s) (hcs : s ^ 2 + c ^ 2 = 1) (hk : k * s = c)
    (hr : 0 < r) (ht : t ≤ 0) (htN : t ^ 2 ≤ N ^ 2) :
    (Real.sqrt (N ^ 2 + k ^ 2 * t ^ 2) - k * t) / s = r ↔
      N ^ 2 - 2 * (r * c) * t + (r * c) ^ 2 = r ^ 2 := by
  constructor
  · intro h
    rw [div_eq_iff hs.ne'] at h
    have h1 : Real.sqrt (N ^ 2 + k ^ 2 * t ^ 2) = r * s + k * t := by linarith
    have hA : 0 ≤ N ^ 2 + k ^ 2 * t ^ 2 := by positivity
    have h2 := Real.sq_sqrt hA
    rw [h1] at h2
    linear_combination (-1 : ℝ) * h2 + 2 * r * t * hk + r ^ 2 * hcs
  · intro h
    have hN2 : N ^ 2 = r ^ 2 * s ^ 2 + 2 * r * c * t := by
      linear_combination h - r ^ 2 * hcs
    have hmain : 0 ≤ r * s ^ 2 + c * t := by
      rcases le_or_gt c 0 with hc | hc
      · have h1 : 0 ≤ c * t := mul_nonneg_of_nonpos_of_nonpos hc ht
        have h2 : 0 ≤ r * s ^ 2 := by positivity
        linarith
      · have e1 : (t - r * (c - 1)) * (t - r * (c + 1)) = t ^ 2 - N ^ 2 := by
          linear_combination h
        have h3 : (t - r * (c - 1)) * (t - r * (c + 1)) ≤ 0 := by rw [e1]; linarith
        have h4' : 0 < r * (c + 1) := by positivity
        have h4 : t - r * (c + 1) < 0 := by linarith
        have h5 : 0 ≤ t - r * (c - 1) := by
          by_contra hneg
          push_neg at hneg
          nlinarith [mul_pos_of_neg_of_neg hneg h4]
        have hc1 : c ≤ 1 := by nlinarith [sq_nonneg s]
        have e2 : r * s ^ 2 + c * t = c * (t - r * (c - 1)) + r * (1 - c) := by
          linear_combination r * hcs
        have h6 := mul_nonneg hc.le h5
        have h7 := mul_nonneg hr.le (sub_nonneg.2 hc1)
        linarith
    have hnn : 0 ≤ r * s + k * t := by
      have e3 : (r * s + k * t) * s = r * s ^ 2 + c * t := by linear_combination t * hk
      by_contra hneg
      push_neg at hneg
      have := mul_neg_of_neg_of_pos hneg hs
      linarith
    have hsq : Real.sqrt (N ^ 2 + k ^ 2 * t ^ 2) = r * s + k * t := by
      rw [← Real.sqrt_sq hnn]
      congr 1
      linear_combination hN2 - 2 * r * t * hk
    rw [hsq]
    have e4 : r * s + k * t - k * t = r * s := by ring
    rw [e4, mul_div_assoc, div_self hs.ne', mul_one]

end OMA.P_arxiv_2506_09840

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_09840.main := by
  intro n e he θ hθ0 hθπ r hr
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  ext x
  simp only [Set.mem_setOf_eq]
  refine and_congr_right fun ht => ?_
  have htN : ⟪e, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := abs_real_inner_le_norm e x
    rw [he, one_mul] at h
    exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  have hnorm : ‖x - (r * Real.cos θ) • e‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * (r * Real.cos θ) * ⟪e, x⟫_ℝ + (r * Real.cos θ) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, he, mul_one, Real.norm_eq_abs,
      sq_abs, real_inner_comm e x]
    ring
  have hcs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hk : Real.cos θ / Real.sin θ * Real.sin θ = Real.cos θ := div_mul_cancel₀ _ hs.ne'
  unfold dualGauge
  rw [OMA.P_arxiv_2506_09840.key ‖x‖ ⟪e, x⟫_ℝ (Real.cos θ) (Real.sin θ) _ r hs hcs hk hr ht htN,
    ← hnorm, sq_eq_sq₀ (norm_nonneg _) hr.le]
