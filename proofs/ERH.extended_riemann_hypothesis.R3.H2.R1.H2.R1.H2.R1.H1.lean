import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H2_R1_H2_R1
import Mathlib

namespace N3ERHR1H1

theorem radius (f : ℂ → ℂ)
    (hyp : ∀ k : ℕ, ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ‖iteratedDeriv n f 0‖ * ((k : ℝ) + 1) ^ n ≤ (C : ℝ) * (n.factorial : ℝ) * ((k : ℝ) + 2) ^ n) :
    ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ n : ℕ,
      ‖iteratedDeriv n f 0 / n.factorial‖ * r ^ n ≤ C := by
  intro r hr0 hr1
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - r))
  have h1r : 0 < 1 - r := by linarith
  have hk' : 1 < (k : ℝ) * (1 - r) := by
    rw [div_lt_iff₀ h1r] at hk
    exact hk
  have hrk : r * ((k : ℝ) + 2) ≤ (k : ℝ) + 1 := by nlinarith
  obtain ⟨C, hC⟩ := hyp k
  refine ⟨max (C : ℝ) ‖iteratedDeriv 0 f 0‖, fun n => ?_⟩
  rcases n with _ | n
  · simpa using le_max_right (C : ℝ) ‖iteratedDeriv 0 f 0‖
  · have h := hC (n + 1) (by omega)
    have hb : (0 : ℝ) < ((k : ℝ) + 2) ^ (n + 1) := by positivity
    have hF : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hrab : (r * ((k : ℝ) + 2)) ^ (n + 1) ≤ ((k : ℝ) + 1) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) hrk _
    have e : ‖iteratedDeriv (n + 1) f 0‖ * r ^ (n + 1) * ((k : ℝ) + 2) ^ (n + 1)
        ≤ (C : ℝ) * ((n + 1).factorial : ℝ) * ((k : ℝ) + 2) ^ (n + 1) := by
      calc ‖iteratedDeriv (n + 1) f 0‖ * r ^ (n + 1) * ((k : ℝ) + 2) ^ (n + 1)
          = ‖iteratedDeriv (n + 1) f 0‖ * (r * ((k : ℝ) + 2)) ^ (n + 1) := by
            rw [mul_pow]
            ring
        _ ≤ ‖iteratedDeriv (n + 1) f 0‖ * ((k : ℝ) + 1) ^ (n + 1) :=
            mul_le_mul_of_nonneg_left hrab (norm_nonneg _)
        _ ≤ (C : ℝ) * ((n + 1).factorial : ℝ) * ((k : ℝ) + 2) ^ (n + 1) := h
    have key : ‖iteratedDeriv (n + 1) f 0‖ * r ^ (n + 1) ≤ (C : ℝ) * ((n + 1).factorial : ℝ) :=
      le_of_mul_le_mul_right e hb
    have hnorm : ‖iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)‖
        = ‖iteratedDeriv (n + 1) f 0‖ / ((n + 1).factorial : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
    rw [hnorm, div_mul_eq_mul_div, div_le_iff₀ hF]
    exact le_trans key (mul_le_mul_of_nonneg_right (le_max_left _ _) hF.le)

end N3ERHR1H1

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H2_R1_H2_R1.H1
  intro h K _ _
  have hK := h K
  dsimp only at hK ⊢
  exact N3ERHR1H1.radius _ hK
