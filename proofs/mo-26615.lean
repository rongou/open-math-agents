import OMAStatements.S_mo_26615
import Mathlib

namespace OMA.MO26615

open OMA.S_mo_26615

lemma identity (x y : ℝ) :
    f x y = x ^ 10 + (1 - 5000 * y ^ 2) * (x ^ 2 * y ^ 2 + y ^ 10)
      + 5000 * y ^ 4 * (x - y ^ 4) ^ 2 := by
  unfold f
  ring

theorem main : ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : ℝ, 0 < x ^ 2 + y ^ 2 → x ^ 2 + y ^ 2 < δ → f 0 0 < f x y := by
  refine ⟨1 / 5000, by norm_num, fun x y h0 hδ => ?_⟩
  have hf0 : f 0 0 = 0 := by unfold f; ring
  rw [hf0, identity]
  have hy2 : y ^ 2 < 1 / 5000 := by nlinarith [sq_nonneg x]
  have hc : 0 < 1 - 5000 * y ^ 2 := by linarith
  have h3 : 0 ≤ 5000 * y ^ 4 * (x - y ^ 4) ^ 2 := by positivity
  rcases eq_or_ne y 0 with hy | hy
  · subst hy
    have hx : x ≠ 0 := by
      rintro rfl
      norm_num at h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      add_zero, zero_mul] at *
    positivity
  · positivity

end OMA.MO26615

theorem OMA.solution : type_of% @OMA.S_mo_26615.main := OMA.MO26615.main

