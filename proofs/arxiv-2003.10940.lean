import OMAStatements.S_arxiv_2003_10940

namespace OMA.Dorf

theorem S_ge (s : ℝ) (hs : 0 < s) (M : ℕ) (hM : 0 < M) :
    (M : ℝ) * (2 : ℝ) ^ (-s) ≤ ∑ j ∈ Finset.range M, ((2 : ℝ) ^ (-s / (M : ℝ))) ^ j := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hterm : ∀ j ∈ Finset.range M, (2 : ℝ) ^ (-s) ≤ ((2 : ℝ) ^ (-s / (M : ℝ))) ^ j := by
    intro j hj
    have hj' : (j : ℝ) ≤ M := by exact_mod_cast (Finset.mem_range.mp hj).le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h1 : -s / (M : ℝ) * (j : ℝ) = -(s * ((j : ℝ) / M)) := by ring
    rw [h1]
    have h2 : (j : ℝ) / M ≤ 1 := (div_le_one hM').mpr hj'
    nlinarith
  calc (M : ℝ) * (2 : ℝ) ^ (-s) = ∑ _j ∈ Finset.range M, (2 : ℝ) ^ (-s) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum hterm

theorem growth (s a : ℝ) (ha : a < s) (M : ℕ) (hM : 0 < M) (N E : ℕ → ℝ)
    (hN : ∀ l, (M : ℝ) * 2 ^ l ≤ N l)
    (hE : ∀ l, E l = ((2 : ℝ) ^ (-(a + s))) ^ l) (hs : 0 < s) (B : ℝ) :
    ∃ l, B < (N l) ^ (2 * s) * E l := by
  have hb : 1 < (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (-(a + s)) := by
    rw [← Real.rpow_add (by norm_num)]
    apply Real.one_lt_rpow (by norm_num)
    linarith
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt B hb
  refine ⟨l, lt_of_lt_of_le hl ?_⟩
  rw [mul_pow, hE l]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h1 : ((2 : ℝ) ^ (2 * s)) ^ l = ((2 : ℝ) ^ l) ^ (2 * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [h1]
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h2 : (0 : ℝ) < 2 ^ l := by positivity
  nlinarith [hN l]

end OMA.Dorf

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10940.main := by
  intro θ ε s hθ0 hθ1 hε hs
  obtain ⟨M, hMK⟩ := exists_nat_gt ((1 / θ + 1 + (1 - θ) / ε + 1) * (2 : ℝ) ^ s)
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hK : (0 : ℝ) < 1 / θ + 1 + (1 - θ) / ε + 1 := by
    have h1 : 0 < 1 / θ := by positivity
    have h2 : 0 ≤ (1 - θ) / ε := div_nonneg (by linarith) hε.le
    linarith
  have hM' : (0 : ℝ) < M := lt_trans (mul_pos hK h2s) hMK
  have hM : 0 < M := by exact_mod_cast hM'
  have hSge := OMA.Dorf.S_ge s hs M hM
  have hS1 : 1 / θ + 1 + (1 - θ) / ε + 1 < ∑ j ∈ Finset.range M, ((2 : ℝ) ^ (-s / (M : ℝ))) ^ j := by
    refine lt_of_lt_of_le ?_ hSge
    rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, lt_div_iff₀ h2s]
    exact hMK
  generalize hSdef : ∑ j ∈ Finset.range M, ((2 : ℝ) ^ (-s / (M : ℝ))) ^ j = S at hS1 hSge
  have hθinv : 0 < 1 / θ := by positivity
  have hdiv : 0 ≤ (1 - θ) / ε := div_nonneg (by linarith) hε.le
  have hSgt1 : 1 < S := by linarith
  have hSm : 0 < S - 1 := by linarith
  have hθS : 1 < θ * S := by
    have h1 : 1 / θ < S := by linarith
    rw [div_lt_iff₀ hθ0] at h1
    linarith
  have hεS : 1 - θ < ε * (S - 1) := by
    have h1 : (1 - θ) / ε < S - 1 := by linarith
    rw [div_lt_iff₀ hε] at h1
    linarith
  have hMne : (M : ℝ) ≠ 0 := hM'.ne'
  refine ⟨M, (θ * S - 1) / (S - 1), s / (2 * M), hM, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_pos (by linarith) hSm
  · rw [div_lt_iff₀ hSm]
    nlinarith
  · have h1 : θ - ε < (θ * S - 1) / (S - 1) := by
      rw [lt_div_iff₀ hSm]
      nlinarith
    linarith
  · positivity
  · have h1 : s / (2 * (M : ℝ)) * M = s / 2 := by
      field_simp
    rw [h1]
    linarith
  · show (θ * S - 1) / (S - 1) + (1 - (θ * S - 1) / (S - 1)) / (∑ j ∈ Finset.range M, ((2 : ℝ) ^ (-s / (M : ℝ))) ^ j) = θ
    rw [hSdef]
    have hS0 : S ≠ 0 := by linarith
    have hSm0 : S - 1 ≠ 0 := hSm.ne'
    field_simp
    ring
  · intro N E hN hE B
    have h1 : s / (2 * (M : ℝ)) * M = s / 2 := by
      field_simp
    apply OMA.Dorf.growth s (s / (2 * (M : ℝ)) * M) (by rw [h1]; linarith) M hM N E hN hE hs B
