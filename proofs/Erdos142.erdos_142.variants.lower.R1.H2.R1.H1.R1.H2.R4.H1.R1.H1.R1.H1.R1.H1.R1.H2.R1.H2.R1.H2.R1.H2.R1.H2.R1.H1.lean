import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The positive masked correlation inequality in OpenAI’s cyclic density argument. Registry integration by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
open Real Set
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N _ p P ε a f φ v b hε ha hφ hv hs
  have ha0 := (exp_pos (-p)).trans_le ha
  cases b with
  | false =>
    have hz : (𝔼 z, ((1:ℝ)-(1+ε))*v z) ≤ 0 := by
      calc
        _ ≤ 𝔼 _ : ZMod N, (0:ℝ) := Finset.expect_le_expect fun z _ =>
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (hv z)
        _ = 0 := by simp
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    linarith [exp_pos (-P)]
  | true =>
    simp only [↓reduceIte] at hs
    calc
      exp (-(p+P)) = exp (-p)*exp (-P) := by rw [neg_add,exp_add]
      _ ≤ a*exp (-P) := mul_le_mul_of_nonneg_right ha (exp_nonneg _)
      _ ≤ a*(𝔼 z, (1+φ z*(f z/a-1)-(1+ε))*v z) := mul_le_mul_of_nonneg_left hs.le ha0.le
      _ = 𝔼 z, a*((1+φ z*(f z/a-1)-(1+ε))*v z) := Finset.mul_expect ..
      _ ≤ _ := by
        apply Finset.expect_le_expect
        intro z _
        have heq : (f z-(1+ε)*a)*(φ z*v z) =
            a*((1+φ z*(f z/a-1)-(1+ε))*v z) + (a*ε)*((1-φ z)*v z) := by
          field_simp
          ring
        rw [heq]
        exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha0.le hε)
          (mul_nonneg (sub_nonneg.mpr (hφ z).2) (hv z)))
