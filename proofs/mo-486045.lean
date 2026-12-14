import OMAStatements.S_mo_486045
import Mathlib
open Filter OMA.S_mo_486045
open scoped Topology
private lemma s (a : ℤ) (H : ℕ) (h : -(H : ℤ) ≤ a ∧ a ≤ H) : coeffs {a} H = {a} := by
  classical
  ext b
  simp [coeffs, and_comm]
  aesop

/-- Point masses at the separable quadratics X² - 1 and X² + 1 give opposite limits. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486045.main) := by
  classical
  rintro ⟨L, h⟩
  have v (b : ℤ) (d : -1 ≤ b ∧ b ≤ 1) :
      L = if ∃ x : ℚ, x ^ 2 + (b : ℚ) = 0 then (1 : ℝ) else 0 := by
    apply tendsto_nhds_unique (h {0} {b} (by simp) (by simp))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with H e
    unfold ratio
    rw [s 0 H (by constructor <;> omega), s b H (by constructor <;> omega)]
    simp only [Finset.singleton_product_singleton, Finset.filter_singleton, Int.cast_zero,
      zero_mul, add_zero]
    split_ifs <;> simp
  have a := v (-1) (by decide)
  have c := v 1 (by decide)
  rw [if_pos ⟨1, by norm_num⟩] at a
  rw [if_neg (by
    rintro ⟨x, f⟩
    exact (show 0 < x ^ 2 + ((1 : ℤ) : ℚ) by positivity).ne' f)] at c
  linarith
