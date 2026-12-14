import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R1

-- Shorter proof: ported from the twin step Erdos1029.erdos_1029.R1.H2.R1.H2.R1.H1 (identical hypothesis statement).

/-!
# The symmetric Lovasz local lemma condition

Assume `e * p * (D + 1) <= 1`.

* If `D = 0`, take `x = p`: then `p <= 1 / e < 1` and `x * (1 - x) ^ 0 = p`.
* If `D >= 1`, take `x = 1 / (D + 1) < 1`. Then `1 - x = D / (D + 1)`. From `1 + t <= exp t`
  with `t = 1 / D` we get `(1 + 1 / D) ^ D <= exp 1`, that is `((D + 1) / D) ^ D <= e`, so
  `(D / (D + 1)) ^ D >= 1 / e`. Hence `x * (1 - x) ^ D >= 1 / (e * (D + 1)) >= p`.
-/

namespace OMAProof.Erdos1029LLL

theorem pow_ge_inv_exp (D : ℕ) (hD : 1 ≤ D) :
    (Real.exp 1)⁻¹ ≤ ((D : ℝ) / ((D : ℝ) + 1)) ^ D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : 1 + 1 / (D : ℝ) ≤ Real.exp (1 / (D : ℝ)) := by
    have := Real.add_one_le_exp (1 / (D : ℝ))
    linarith
  have h2 : (1 + 1 / (D : ℝ)) ^ D ≤ Real.exp 1 := by
    calc (1 + 1 / (D : ℝ)) ^ D ≤ (Real.exp (1 / (D : ℝ))) ^ D :=
          pow_le_pow_left₀ (by positivity) h1 D
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
  have h3 : (D : ℝ) / ((D : ℝ) + 1) = (1 + 1 / (D : ℝ))⁻¹ := by
    field_simp
  rw [h3, inv_pow]
  exact inv_anti₀ (by positivity) h2

end OMAProof.Erdos1029LLL

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R1.H1 := by
  intro D p hp hcond
  have he : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    refine ⟨p, hp, ?_, by simp⟩
    simp at hcond
    nlinarith
  · have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    refine ⟨1 / ((D : ℝ) + 1), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · have hx : 1 - 1 / ((D : ℝ) + 1) = (D : ℝ) / ((D : ℝ) + 1) := by
        field_simp
        ring
      rw [hx]
      have hpow := OMAProof.Erdos1029LLL.pow_ge_inv_exp D hD
      have hep : 0 < Real.exp 1 := Real.exp_pos 1
      have hp' : p ≤ (Real.exp 1)⁻¹ * (1 / ((D : ℝ) + 1)) := by
        rw [inv_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
        nlinarith
      calc p ≤ (Real.exp 1)⁻¹ * (1 / ((D : ℝ) + 1)) := hp'
        _ ≤ ((D : ℝ) / ((D : ℝ) + 1)) ^ D * (1 / ((D : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = 1 / ((D : ℝ) + 1) * ((D : ℝ) / ((D : ℝ) + 1)) ^ D := by ring
