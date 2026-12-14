import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1
import Mathlib

/-!
# Erdos126.erdos_126.variants.isLittleO.R1.H2.R1.H1: integer multiples give the `ε 2^k / k` bound

Given `ε > 0` take `m + 1 > 1 / ε`. For `k ≥ K` the hypothesis gives `A` with
`(m+1) k c ≤ 2^k`, hence `k c ≤ ε (m+1) k c ≤ ε 2^k`.
-/

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1.H1 := by
  intro hA ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  obtain ⟨K, hK1, hK⟩ := hA (m + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨A, hA1, hA2⟩ := hK k hk
  refine ⟨A, hA1, ?_⟩
  generalize (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card = c at hA2 ⊢
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le hK1 hk)
  rw [le_div_iff₀ hk0]
  have hc : ((m : ℝ) + 1) * k * c ≤ 2 ^ k := by exact_mod_cast hA2
  have h1 : 1 < ε * ((m : ℝ) + 1) := by
    rw [div_lt_iff₀ hε] at hm
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc hε.le,
    mul_nonneg (sub_nonneg.2 h1.le) (mul_nonneg hk0.le (Nat.cast_nonneg c))]
