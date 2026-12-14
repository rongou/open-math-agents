import OMAReductions.R_Erdos101_erdos_101_R14_H2_R1_H2_R1_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos101_erdos_101_R14_H2_R1_H2_R1_H2_R1.H1 states the same proposition as OMA.R_Erdos101_erdos_101_R23_H2_R1_H2_R1.H1,
-- solved in proofs/Erdos101.erdos_101.R23.H2.R1.H2.R1.H1.lean (LTS b87f826). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b87f826fcf41e5c5c866ec0e496c01ebfed17fda/proofs/Erdos101.erdos_101.R23.H2.R1.H2.R1.H1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R14_H2_R1_H2_R1_H2_R1.H1 := by
  intro c M I w hc hM hI hw hsum
  classical
  set P : (ℝ × ℝ) × (ℝ × ℝ) → Prop := fun i => (c / 2) * (M : ℝ) ≤ (w i : ℝ) with hP
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have split := Finset.sum_filter_add_sum_filter_not I P (fun i => (w i : ℝ))
  have h1 : ∑ i ∈ I.filter P, (w i : ℝ) ≤ ∑ i ∈ I.filter P, (M : ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    exact_mod_cast hw i (Finset.mem_filter.mp hi).1
  have h2 : ∑ i ∈ I.filter (fun i => ¬ P i), (w i : ℝ) ≤ ∑ i ∈ I.filter (fun i => ¬ P i), (c / 2) * (M : ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    simp only [hP] at this
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at h1 h2
  have h3 : ((I.filter (fun i => ¬ P i)).card : ℝ) ≤ I.card := by
    exact_mod_cast Finset.card_filter_le I _
  have h4 : ((I.filter (fun i => ¬ P i)).card : ℝ) * ((c / 2) * (M : ℝ)) ≤ (M:ℝ)^2 * ((c / 2) * (M : ℝ)) := by
    apply mul_le_mul_of_nonneg_right (h3.trans hI); positivity
  have key : c * (M:ℝ)^3 / 2 ≤ ((I.filter P).card : ℝ) * M := by nlinarith
  have : (c / 2) * (M : ℝ) ^ 2 * M ≤ ((I.filter P).card : ℝ) * M := by nlinarith
  exact le_of_mul_le_mul_right this hMr
