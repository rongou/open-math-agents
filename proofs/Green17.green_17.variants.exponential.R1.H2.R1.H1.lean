import OMAReductions.R_Green17_green_17_variants_exponential_R1_H2_R1
import Mathlib

-- Step Green17.green_17.variants.exponential.R1.H2.R1.H1: hypothesis H1 of reduction Green17.green_17.variants.exponential.R1.H2.R1

/-!
Bridge. Take `c = 1 / k` with `k ≥ 2`. Then `(1 - c) ^ n 3 ^ n = (3 (k - 1)) ^ n / k ^ n`, so
`(1 - c) ^ n 3 ^ n ≤ |A|` gives `(3 (k - 1)) ^ n ≤ |A| k ^ n`, and the hypothesis provides such
`n` beyond every bound, which is frequently along `atTop`.
-/

theorem OMA.solution : OMA.R_Green17_green_17_variants_exponential_R1_H2_R1.H1 := by
  unfold OMA.R_Green17_green_17_variants_exponential_R1_H2_R1.H1
  rintro ⟨k, hk, h⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), by positivity, by rw [div_lt_one hkpos]; linarith, ?_⟩
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hA⟩ := h N
  refine ⟨n, hn, fun A hcard => hA A ?_⟩
  have hkk : (1 - 1 / (k : ℝ)) * 3 = (3 * ((k : ℝ) - 1)) / k := by field_simp
  rw [← mul_pow, hkk, div_pow, div_le_iff₀ (by positivity)] at hcard
  have hsub : ((3 * (k - 1) : ℕ) : ℝ) = 3 * ((k : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  rw [← hsub] at hcard
  exact_mod_cast hcard
