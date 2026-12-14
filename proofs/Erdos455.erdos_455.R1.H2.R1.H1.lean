import OMAReductions.R_Erdos455_erdos_455_R1_H2_R1
import Mathlib

/-!
# Erdos455.erdos_455.R1.H2.R1.H1: from integer multiples to the little-o density bound

Given `ε > 0`, take an integer `m + 1 > 1 / ε`. The hypothesis gives `D₀` with
`(m + 1) * c ≤ D` for all `D ≥ D₀`, so `c ≤ ε * (m + 1) * c ≤ ε * D`.
-/

theorem OMA.solution : OMA.R_Erdos455_erdos_455_R1_H2_R1.H1 := by
  intro hA q hq hp ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  obtain ⟨D₀, hD₀⟩ := hA q hq hp (m + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨D₀, fun D hD M => ?_⟩
  have h := hD₀ D hD M
  generalize ((Finset.range M).filter
    (fun n => q (n + 1) - q n ≤ D ∧ 3 ∣ q (n + 1) - q n)).card = c at h ⊢
  have hc : ((m : ℝ) + 1) * (c : ℝ) ≤ (D : ℝ) := by exact_mod_cast h
  have h1 : 1 < ε * ((m : ℝ) + 1) := by
    rw [div_lt_iff₀ hε] at hm
    nlinarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  nlinarith [mul_le_mul_of_nonneg_left hc hε.le, mul_nonneg (sub_nonneg.2 h1.le) hc0]
