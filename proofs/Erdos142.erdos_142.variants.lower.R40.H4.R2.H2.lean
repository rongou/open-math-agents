import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R2

/-! Iteration of a conditional density increment along halved indices. -/

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2.H2 := by
  intro f hf hrec δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hrec δ hδ)
  let C : ℝ := ((N : ℝ) + 3) ^ 2
  have bound (j : ℕ) : δ < (j : ℝ) * f j → ((j : ℝ) + 1) ^ 2 * f j ≤ C := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases hs : j < N + 2
      · have hcast : (j : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast hs.le
        calc
          _ ≤ ((j : ℝ) + 1) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (hf j).2 (sq_nonneg _)
          _ ≤ C := by dsimp [C]; rw [mul_one]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      · have hj2 : 2 ≤ j := by omega
        have hg := hN j (by omega) hj
        let q := j / 2
        have hsmall : q < j := by dsimp [q]; omega
        have ha : (j : ℝ) ≤ 4 * (q : ℝ) := by
          exact_mod_cast (show j ≤ 4 * q by dsimp [q]; omega)
        have hb : (j : ℝ) + 1 ≤ 2 * ((q : ℝ) + 1) := by
          exact_mod_cast (show j + 1 ≤ 2 * (q + 1) by dsimp [q]; omega)
        change 4 * f j ≤ f q at hg
        have hq : δ < (q : ℝ) * f q := by
          nlinarith [mul_le_mul_of_nonneg_right ha (hf j).1,
            mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) q)]
        calc
          _ ≤ (2 * ((q : ℝ) + 1)) ^ 2 * f j := by gcongr <;> exact (hf j).1
          _ = ((q : ℝ) + 1) ^ 2 * (4 * f j) := by ring
          _ ≤ ((q : ℝ) + 1) ^ 2 * f q := by gcongr
          _ ≤ C := ih q hsmall hq
  obtain ⟨M, hM⟩ := exists_nat_gt (C / δ)
  filter_upwards [eventually_ge_atTop M] with j hj
  by_contra! hbad
  have hx : C < (j : ℝ) * δ := (div_lt_iff₀ hδ).1
    (hM.trans_le (by exact_mod_cast hj))
  have hy := mul_le_mul_of_nonneg_left hbad.le (Nat.cast_nonneg (α := ℝ) j)
  nlinarith [bound j hbad, (hf j).1, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (hf j).1]
