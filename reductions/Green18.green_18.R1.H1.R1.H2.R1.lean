import OMAReductions.R_Green18_green_18_R1_H1_R1
import Mathlib

-- Source: reductions/Green18.green_18.R1.H1.R1.lean
namespace OMA.R_Green18_green_18_R1_H1_R1_H2_R1

private def BoundOn (C : ℕ → Prop) : Prop :=
  ∀ k : ℕ, ∃ c > (0 : ℝ), ∃ m₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G)),
      (∃ a b : G, a * b ≠ b * a) →
      Odd (Fintype.card G) → C (Fintype.card G) →
      Fintype.card G ≥ m₀ →
      (Fintype.card G : ℝ)^2 ≤ (k + 1 : ℝ) * A.card →
      (Green18.numNaiveCorners A : ℝ) ≥ c * (Fintype.card G) ^ 3

def H1 : Prop := BoundOn (fun n => 3 ∣ n)

def H2 : Prop := BoundOn (fun n => Nat.Coprime n 6)

theorem main : H1 → H2 → OMA.R_Green18_green_18_R1_H1_R1.H2 := by
  intro h₃ h₆ α hα
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hα
  obtain ⟨c, hc, m, h⟩ := h₃ k
  obtain ⟨d, hd, l, g⟩ := h₆ k
  refine ⟨min c d, lt_min hc hd, max m l, ?_⟩
  intro G _ _ _ A na odd size dense
  have pos : 0 < (k + 1 : ℝ) := by positivity
  have low : 1 / (k + 1 : ℝ) * (Fintype.card G : ℝ)^2 ≤ A.card :=
    (mul_le_mul_of_nonneg_right hk.le (sq_nonneg _)).trans dense
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ pos, mul_comm (A.card : ℝ)] at low
  have cube : 0 ≤ (Fintype.card G : ℝ)^3 := by positivity
  by_cases three : 3 ∣ Fintype.card G
  · exact (mul_le_mul_of_nonneg_right (min_le_left c d) cube).trans
      (h G A na odd three ((le_max_left m l).trans size) low)
  · have primeTo : Nat.Coprime (Fintype.card G) 3 :=
      ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr three).symm
    have cop : Nat.Coprime (Fintype.card G) 6 :=
      Nat.Coprime.mul_right odd.coprime_two_right primeTo
    exact (mul_le_mul_of_nonneg_right (min_le_right c d) cube).trans
      (g G A na odd cop ((le_max_right m l).trans size) low)

end OMA.R_Green18_green_18_R1_H1_R1_H2_R1
