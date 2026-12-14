import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R1_H1_R1.H2 := by
  intro D J hb hstep
  refine ⟨(J : ℝ) ^ 4, by positivity, ?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro x hx
    obtain ⟨hx0, hx1⟩ := hb j x hx
    by_cases hj : J ≤ j
    · obtain ⟨k, hkj, hscale, y, hy, hgain⟩ := hstep j hj x hx
      have hs : (j : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by exact_mod_cast hscale
      calc
        x * ((j : ℝ) + 1) ^ 4 ≤ x * (2 * ((k : ℝ) + 1)) ^ 4 := by gcongr
        _ = (16 * x) * ((k : ℝ) + 1) ^ 4 := by ring
        _ ≤ y * ((k : ℝ) + 1) ^ 4 := by gcongr
        _ ≤ (J : ℝ) ^ 4 := ih k hkj y hy
    · have hs : (j : ℝ) + 1 ≤ J := by exact_mod_cast (show j + 1 ≤ J by omega)
      calc
        x * ((j : ℝ) + 1) ^ 4 ≤ 1 * (J : ℝ) ^ 4 := by gcongr
        _ = (J : ℝ) ^ 4 := one_mul _
