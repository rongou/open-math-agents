import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1
import Mathlib

namespace E101W

lemma par (x c : Fin 3 → ℝ) (h01 : x 0 * c 1 = x 1 * c 0) (h12 : x 1 * c 2 = x 2 * c 1)
    (h02 : x 0 * c 2 = x 2 * c 0) (k : Fin 3) (hk : c k ≠ 0) : x = (x k / c k) • c := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hk]
  fin_cases k <;> fin_cases i <;> simp <;> linarith

end E101W

open E101W in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1.H2 := by
  intro u v a b hv hb hu ha ⟨hau, hav, hbu, hbv⟩
  let c : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
  have hc0 : c 0 = u 1 * v 2 - u 2 * v 1 := rfl
  have hc1 : c 1 = u 2 * v 0 - u 0 * v 2 := rfl
  have hc2 : c 2 = u 0 * v 1 - u 1 * v 0 := rfl
  have hc : ∃ k, c k ≠ 0 := by
    by_contra hall
    push_neg at hall
    have e0 := hall 0
    have e1 := hall 1
    have e2 := hall 2
    rw [hc0] at e0
    rw [hc1] at e1
    rw [hc2] at e2
    have hvv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≠ 0 := by
      intro h
      apply hv
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      funext i
      fin_cases i <;> simp [h0, h1, h2]
    apply hu ((u 0 * v 0 + u 1 * v 1 + u 2 * v 2) / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2))
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hvv]
    fin_cases i
    · show u 0 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * v 0
      linear_combination v 1 * e2 - v 2 * e1
    · show u 1 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * v 1
      linear_combination -(v 0 * e2) + v 2 * e0
    · show u 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * v 2
      linear_combination v 0 * e1 - v 1 * e0
  obtain ⟨k, hk⟩ := hc
  have hpar : ∀ x : Fin 3 → ℝ, x 0 * u 0 + x 1 * u 1 + x 2 * u 2 = 0 →
      x 0 * v 0 + x 1 * v 1 + x 2 * v 2 = 0 → x = (x k / c k) • c := by
    intro x hxu hxv
    apply par x c _ _ _ k hk
    · rw [hc0, hc1]; linear_combination u 2 * hxv - v 2 * hxu
    · rw [hc1, hc2]; linear_combination u 0 * hxv - v 0 * hxu
    · rw [hc0, hc2]; linear_combination v 1 * hxu - u 1 * hxv
  have hA := hpar a hau hav
  have hB := hpar b hbu hbv
  have hbk : b k ≠ 0 := by
    intro h0
    apply hb
    rw [hB, h0, zero_div, zero_smul]
  apply ha (a k / b k)
  funext i
  have hai := congrFun hA i
  have hbi := congrFun hB i
  simp only [Pi.smul_apply, smul_eq_mul] at hai hbi ⊢
  rw [hai, hbi]
  field_simp
