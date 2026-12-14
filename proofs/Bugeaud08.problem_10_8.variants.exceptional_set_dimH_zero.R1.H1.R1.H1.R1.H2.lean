import OMAReductions.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1_H1_R1
import Mathlib

theorem OMA.solution :
    OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1_H1_R1.H2 := by
  intro A hA hev ε hε
  obtain ⟨C, N, hCN⟩ := hev ε hε
  refine ⟨max C ((2 : ℝ) ^ N), fun n => ?_⟩
  have hmax_nn : (0 : ℝ) ≤ max C ((2 : ℝ) ^ N) := le_trans (by positivity) (le_max_right _ _)
  by_cases hn : N ≤ n
  · obtain ⟨J, hJ, hcov⟩ := hCN n hn
    exact ⟨J, hJ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), hcov⟩
  · let J : Finset ℤ := (Finset.range (2 ^ n)).map ⟨Int.ofNat, Int.ofNat_injective⟩
    refine ⟨J, ?_, ?_⟩
    · have hcard : (J.card : ℝ) = (2 : ℝ) ^ n := by
        simp [J]
      have hpow_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hrpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      rw [hcard]
      calc
        (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N := hpow_le
        _ ≤ max C ((2 : ℝ) ^ N) := le_max_right _ _
        _ = max C ((2 : ℝ) ^ N) * 1 := (mul_one _).symm
        _ ≤ max C ((2 : ℝ) ^ N) * (2 : ℝ) ^ (ε * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_ge hmax_nn
    · intro ξ hξ
      obtain ⟨h0, h1⟩ := hA hξ
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2n_ge1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      by_cases hξ1 : ξ = 1
      · subst hξ1
        refine ⟨((2 ^ n - 1 : ℕ) : ℤ), ?_, ?_, ?_⟩
        · simp only [J, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
          exact ⟨2 ^ n - 1, by omega, rfl⟩
        · rw [div_le_iff₀ hpow_pos, one_mul]
          have hcast : (((2 ^ n - 1 : ℕ) : ℤ) : ℝ) = (2 : ℝ) ^ n - 1 := by
            rw [Int.cast_natCast, Nat.cast_sub h2n_ge1]
            norm_num
          linarith
        · rw [le_div_iff₀ hpow_pos, one_mul]
          have hcast : (((2 ^ n - 1 : ℕ) : ℤ) : ℝ) = (2 : ℝ) ^ n - 1 := by
            rw [Int.cast_natCast, Nat.cast_sub h2n_ge1]
            norm_num
          linarith
      · have hξ_lt : ξ < 1 := lt_of_le_of_ne h1 hξ1
        let k : ℕ := ⌊(2 : ℝ) ^ n * ξ⌋₊
        have hk_lt : k < 2 ^ n := by
          rw [Nat.floor_lt (by positivity)]
          have hmul : (2 : ℝ) ^ n * ξ < (2 : ℝ) ^ n * 1 := mul_lt_mul_of_pos_left hξ_lt hpow_pos
          simpa using hmul
        refine ⟨(k : ℤ), ?_, ?_, ?_⟩
        · simp only [J, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
          exact ⟨k, hk_lt, rfl⟩
        · rw [div_le_iff₀ hpow_pos]
          have hfl : (k : ℝ) ≤ (2 : ℝ) ^ n * ξ := Nat.floor_le (by positivity)
          simpa [Int.cast_natCast, mul_comm] using hfl
        · rw [le_div_iff₀ hpow_pos]
          have hfl : (2 : ℝ) ^ n * ξ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
          have hfl' : (2 : ℝ) ^ n * ξ ≤ (k : ℝ) + 1 := le_of_lt hfl
          simpa [Int.cast_natCast, mul_comm] using hfl'
