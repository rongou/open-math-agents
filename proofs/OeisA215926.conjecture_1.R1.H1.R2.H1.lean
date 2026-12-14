import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R2

-- Step OeisA215926.conjecture_1.R1.H1.R2.H1: hypothesis H1 of reduction OeisA215926.conjecture_1.R1.H1.R2
-- Credit: @alpofreely
-- H1 := ∀ k p : ℕ, Odd k → 1 + σ 1 k = 2 * k → p.Prime → p ∣ k →     ¬ p ∣ 1 + σ 1 (k / p ^ k.factorization p) → k = 1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R2.H1 := by
  intro k p hk he hp hpk hnd
  exfalso
  apply hnd
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  set e := k.factorization p
  set m := k / p ^ e
  have hpe : p ^ e ∣ k := Nat.ordProj_dvd k p
  have hk_eq : k = p ^ e * m := (Nat.mul_div_cancel' hpe).symm
  have hcop : (p ^ e).Coprime m :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hk0)).pow_left e
  have hσ_mul : σ 1 k = σ 1 (p ^ e) * σ 1 m := by
    conv_lhs => rw [hk_eq]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  have hσ_pow : σ 1 (p ^ e) = 1 + p * ∑ i ∈ Finset.range e, p ^ i := by
    rw [sigma_apply_prime_pow hp]
    simp only [mul_one, one_mul, pow_one]
    rw [Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsum : (1 + σ 1 m) + p * ((∑ i ∈ Finset.range e, p ^ i) * σ 1 m) = 2 * k := by
    rw [← he, hσ_mul, hσ_pow]
    ring
  have hdvd_rhs : p ∣ (1 + σ 1 m) + p * ((∑ i ∈ Finset.range e, p ^ i) * σ 1 m) := by
    rw [hsum]
    exact dvd_mul_of_dvd_right hpk 2
  exact (Nat.dvd_add_left (dvd_mul_right p _)).mp hdvd_rhs


