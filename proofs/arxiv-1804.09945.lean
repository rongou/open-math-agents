import OMAStatements.S_arxiv_1804_09945

open OMA.S_arxiv_1804_09945

namespace OMA.P_arxiv_1804_09945

lemma key {n : ℕ} (p μ : ℝ) (hμ : 0 ≤ μ) (ξ : EuclideanSpace ℝ (Fin n × Fin n)) :
    ‖strainMap p μ ξ‖ ^ 2 = (μ + ‖ξ‖ ^ 2) ^ ((p - 2) / 2) * ‖ξ‖ ^ 2 := by
  have hA : 0 ≤ μ + ‖ξ‖ ^ 2 := by positivity
  unfold strainMap
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hA _), mul_pow,
    ← Real.rpow_mul_natCast hA]
  congr 2
  push_cast
  ring

lemma part1 (p : ℝ) (hp : 1 < p) (x : ℝ) (hx : 0 ≤ x) :
    (0 + x ^ 2) ^ ((p - 2) / 2) * x ^ 2 = x ^ p := by
  rw [zero_add, ← Real.rpow_natCast_mul hx]
  push_cast
  rcases hx.lt_or_eq with h | h
  · rw [← Real.rpow_two, ← Real.rpow_add h]
    congr 1
    ring
  · subst h
    rw [Real.zero_rpow (by linarith : p ≠ 0)]
    simp

end OMA.P_arxiv_1804_09945

open OMA.P_arxiv_1804_09945 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_09945.main := by
  intro p hp
  refine ⟨fun n ξ => ?_, 2 + 2 ^ (p / 2), by positivity, fun n μ hμ ξ => ?_⟩
  · rw [key p 0 le_rfl ξ]
    exact part1 p hp ‖ξ‖ (norm_nonneg _)
  · rw [key p μ hμ.le ξ]
    set x := ‖ξ‖ with hxdef
    have hA : 0 < μ + x ^ 2 := by positivity
    set R := (μ + x ^ 2) ^ ((p - 2) / 2) with hR
    have hR0 : 0 ≤ R := Real.rpow_nonneg hA.le _
    have h1 : (μ + x ^ 2) ^ (p / 2) = R * (μ + x ^ 2) := by
      rw [hR, ← Real.rpow_add_one hA.ne']
      congr 1
      ring
    have h2 : (μ + x ^ 2) ^ (p / 2 - 1) = R := by
      rw [hR]
      congr 1
      ring
    have hx2 : 0 ≤ x ^ 2 := by positivity
    have hP : 0 ≤ (2 : ℝ) ^ (p / 2) := by positivity
    have hM : 0 ≤ μ ^ (p / 2) := Real.rpow_nonneg hμ.le _
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]
      nlinarith
    · rw [h1, h2]
      ring
    · rcases le_total (x ^ 2) μ with h | h
      · have h3 : (μ + x ^ 2) ^ (p / 2) ≤ (2 * μ) ^ (p / 2) :=
          Real.rpow_le_rpow hA.le (by linarith) (by linarith)
        rw [Real.mul_rpow (by norm_num) hμ.le] at h3
        have h4 : 0 ≤ R * x ^ 2 := mul_nonneg hR0 hx2
        nlinarith [mul_nonneg hP hM, mul_nonneg hP h4]
      · rw [h1]
        have h4 : 0 ≤ R * x ^ 2 := mul_nonneg hR0 hx2
        have h5 : R * (μ + x ^ 2) ≤ 2 * (R * x ^ 2) := by nlinarith
        nlinarith [mul_nonneg hP hM, mul_nonneg hP h4]
