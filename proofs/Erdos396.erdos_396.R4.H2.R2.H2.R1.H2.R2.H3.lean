import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R2
import Mathlib.Analysis.PSeries

/-! Bound the reciprocal-square tail over primes by the full interval sum. -/

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R2.H3 := by
  intro k C
  let D := C * (k + 1)
  let B := 2 * D + k + 2
  refine ⟨B, by dsimp [B]; omega, B, le_rfl, ?_⟩
  intro Y hY
  have hB : 2 * D < B := by dsimp [B]; omega
  have hb : (2 : ℝ) * D < B := by exact_mod_cast hB
  have hy : (B : ℝ) ≤ Y := by exact_mod_cast hY
  have bp : (0 : ℝ) < B := by positivity
  have yp : (0 : ℝ) < Y := bp.trans_le hy
  let S := (Ioc B Y).filter Nat.Prime
  have hsum : (∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹) ≤ (B : ℝ)⁻¹ := calc
    _ ≤ ∑ p ∈ Ioc B Y, ((p : ℝ) ^ 2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
    _ ≤ _ := (sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega) hY).trans (by simp)
  have hc : S.card ≤ Y := (card_le_card (filter_subset ..)).trans (by
    rw [Nat.card_Ioc]; omega)
  have hs : ((∑ p ∈ S, (Y ^ 2 / p ^ 2 + 1) : ℕ) : ℝ) ≤
      (Y : ℝ) ^ 2 * (B : ℝ)⁻¹ + Y := by
    push_cast
    calc
      _ ≤ ∑ p ∈ S, ((Y : ℝ)^2 * ((p : ℝ)^2)⁻¹ + 1) := by
        apply sum_le_sum
        intro p hp
        apply add_le_add_left
        rw [← div_eq_mul_inv]
        rw [← Nat.cast_pow, ← Nat.cast_pow]
        exact Nat.cast_div_le
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        simpa using add_le_add (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
          (show (S.card : ℝ) ≤ Y by exact_mod_cast hc)
  rw [← Nat.mul_assoc]
  change D * (∑ p ∈ S, (Y ^ 2 / p ^ 2 + 1)) < Y ^ 2
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg D)).trans_lt
  have hfrac : (D : ℝ) / B < 1 / 2 := (div_lt_iff₀ bp).2 (by linarith)
  have ha := mul_lt_mul_of_pos_right hfrac (sq_pos_of_pos yp)
  have hd : (D : ℝ) < Y / 2 := by linarith
  have hdy := mul_lt_mul_of_pos_right hd yp
  rw [div_eq_mul_inv] at ha
  nlinarith
