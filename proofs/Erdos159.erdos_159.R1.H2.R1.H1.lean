import OMAReductions.R_Erdos159_erdos_159_R1_H2_R1
import Mathlib

/-!
# Erdos159.erdos_159.R1.H2.R1.H1: the k-th root of a moment bound

From |S|^k ≤ A^k n^(2k-1) take k-th roots: |S| ≤ A n^(2 - 1/k). So ε = 1/k and the same A.
-/

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H2_R1.H1 := by
  rintro ⟨k, A, hk, hA, hb⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkne : k ≠ 0 := by omega
  refine ⟨(k : ℝ)⁻¹, A, inv_pos.mpr hk0, inv_le_one_of_one_le₀ (by exact_mod_cast hk),
    by exact_mod_cast hA, ?_⟩
  intro n m G S hn h1 h2 h3 h4
  have hB := hb n m G S hn h1 h2 h3 h4
  have hY : ((n : ℝ) ^ (2 - (k : ℝ)⁻¹)) ^ k = (n : ℝ) ^ (2 * k - 1) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (2 - (k : ℝ)⁻¹)), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (n : ℝ) (2 * k - 1)]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
  have hR : ((S.card : ℝ)) ^ k ≤ ((A : ℝ) * (n : ℝ) ^ (2 - (k : ℝ)⁻¹)) ^ k := by
    rw [mul_pow, hY]
    exact_mod_cast hB
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hkne).mp hR
