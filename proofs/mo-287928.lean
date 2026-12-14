import OMAStatements.S_mo_287928

open OMA.S_mo_287928

namespace OMA.S_mo_287928

lemma pair_error_bound (x y z μ ν : ℝ) :
    (x - y)^2 / 2 ≤ (z - ν)^2 + (x - μ)^2 + (y - μ)^2 := by
  nlinarith [sq_nonneg (x + y - 2 * μ), sq_nonneg (z - ν)]

lemma errorSq_weighted (a b c μ ν : ℝ) (w : Fin 3 → ℝ)
    (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1) :
    errorSq ![a,b,c] μ ν w =
      w 0 ^ 2 * ((a - ν)^2 + (b - μ)^2 + (c - μ)^2) +
      w 1 ^ 2 * ((b - ν)^2 + (a - μ)^2 + (c - μ)^2) +
      w 2 ^ 2 * ((c - ν)^2 + (a - μ)^2 + (b - μ)^2) := by
  norm_num [errorSq, Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
    show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show ![a,b,c] (2 : Fin 3) = c by rfl]
  linear_combination
    ((ν - μ)^2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) -
      ((a - μ)^2 + (b - μ)^2 + (c - μ)^2)) * hw

end OMA.S_mo_287928

theorem OMA.solution : type_of% @OMA.S_mo_287928.main := by
  intro A hA σ a b c hac hbc
  constructor
  · rw [errorSq_weighted]
    · norm_num [show (![0,0,1] : Fin 3 → ℝ) 2 = 1 by rfl]
      ring
    · norm_num [show (![0,0,1] : Fin 3 → ℝ) 2 = 1 by rfl]
  · intro μ ν w hw
    rw [Fin.sum_univ_three] at hw
    rw [errorSq_weighted a b c μ ν w hw]
    have h₀ : (a - b)^2 / 2 ≤ (a - ν)^2 + (b - μ)^2 + (c - μ)^2 :=
      (div_le_div_of_nonneg_right hbc (by norm_num)).trans (pair_error_bound b c a μ ν)
    have h₁ : (a - b)^2 / 2 ≤ (b - ν)^2 + (a - μ)^2 + (c - μ)^2 :=
      (div_le_div_of_nonneg_right hac (by norm_num)).trans (pair_error_bound a c b μ ν)
    have h₂ := pair_error_bound a b c μ ν
    calc
      (a - b)^2 / 2 =
          w 0 ^ 2 * ((a - b)^2 / 2) + w 1 ^ 2 * ((a - b)^2 / 2) +
            w 2 ^ 2 * ((a - b)^2 / 2) := by
        rw [← add_mul, ← add_mul, hw, one_mul]
      _ ≤ _ := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _))
          (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)))
        (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
