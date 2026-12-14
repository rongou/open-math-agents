import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1_H2_R1

-- Step Erdos295.erdos_295.R1.H2.R1.H2.R1.H1
-- Credit: @saques
-- Each 1/a_i ≤ 1/N and m ≤ N - 2, so 1 - ∑ 1/a_i ≥ 2/N, while 1/q + 1/z < 2/N.

namespace OMA.P_Erdos295_R1_H2_R1_H2_R1_H1

theorem crude : ∀ (N m : ℕ) (a : Fin m → ℕ), 3 ≤ N → m + 2 ≤ N → StrictMono a →
    (∀ i, N ≤ a i) → ∀ q z : ℕ, N ≤ q → (∀ i, a i < q) → q < z →
      1 - ∑ i, 1 / (a i : ℚ) = 1 / (q : ℚ) + 1 / (z : ℚ) → False := by
  intro N m a hN hm _ ha q z hq _ hqz h
  have hN0 : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hterm : ∀ i, 1 / (a i : ℚ) ≤ 1 / (N : ℚ) := fun i =>
    one_div_le_one_div_of_le hN0 (by exact_mod_cast ha i)
  have hsum : ∑ i, 1 / (a i : ℚ) ≤ (m : ℚ) * (1 / (N : ℚ)) := by
    calc ∑ i, 1 / (a i : ℚ) ≤ ∑ _i : Fin m, 1 / (N : ℚ) := Finset.sum_le_sum fun i _ => hterm i
      _ = (m : ℚ) * (1 / (N : ℚ)) := by simp
  have hmN : (m : ℚ) + 2 ≤ N := by exact_mod_cast hm
  have hq' : 1 / (q : ℚ) ≤ 1 / (N : ℚ) := one_div_le_one_div_of_le hN0 (by exact_mod_cast hq)
  have hz' : 1 / (z : ℚ) < 1 / (N : ℚ) :=
    one_div_lt_one_div_of_lt hN0 (by exact_mod_cast (show N < z by omega))
  have key : (m : ℚ) * (1 / (N : ℚ)) + 2 * (1 / (N : ℚ)) ≤ 1 := by
    have : ((m : ℚ) + 2) * (1 / (N : ℚ)) ≤ (N : ℚ) * (1 / (N : ℚ)) :=
      mul_le_mul_of_nonneg_right hmN (by positivity)
    have hNN : (N : ℚ) * (1 / (N : ℚ)) = 1 := by field_simp
    linarith
  linarith

end OMA.P_Erdos295_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Erdos295_R1_H2_R1_H2_R1_H1.crude
