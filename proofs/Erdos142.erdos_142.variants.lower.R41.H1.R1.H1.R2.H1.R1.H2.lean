import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R2_H1_R1

-- Reused by lts-wiki: OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R2_H1_R1.H2 states the same proposition as OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R1_H1_R1.H2,
-- solved in proofs/Erdos142.erdos_142.variants.lower.R41.H1.R1.H1.R1.H1.R1.H2.lean (LTS c09ffbc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos142.erdos_142.variants.lower.R41.H1.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R2_H1_R1.H2 := by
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
