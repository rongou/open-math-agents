import OMAReductions.R_mo_479710_R1

open Filter

lemma OMA.b (s : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |2 * ((s n : ℕ) : ℤ) - 1 * ((n : ℕ) : ℤ)| < 2 * ((n : ℕ) : ℤ)) :
    Tendsto (fun n : ℕ => ((s n : ℕ) : ℝ) / n) atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε p
  obtain ⟨k, q⟩ := exists_nat_one_div_lt p
  obtain ⟨N, t⟩ := h k
  refine ⟨N, fun n r => ?_⟩
  have b : ((((k : ℤ) + 1) * |2 * ((s n : ℕ) : ℤ) - 1 * ((n : ℕ) : ℤ)| : ℤ) : ℝ)
      < (((2 * ((n : ℕ) : ℤ)) : ℤ) : ℝ) := Int.cast_lt.mpr (t n r)
  push_cast at b
  have c : ((k : ℝ) + 1) * |2 * (s n : ℝ) - (n : ℝ)| < 2 * (n : ℝ) := by
    simpa only [one_mul] using b
  have d : 0 ≤ |2 * (s n : ℝ) - (n : ℝ)| := abs_nonneg _
  have f : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have g : (0 : ℝ) < (n : ℝ) := by linarith [mul_nonneg f.le d]
  have a : (n : ℝ) ≠ 0 := g.ne'
  rw [Real.dist_eq]
  have e : (s n : ℝ) / n - 1 / 2 = (2 * (s n : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) := by
    field_simp <;> ring
  rw [e, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (n : ℝ)),
    div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (n : ℝ))]
  rw [div_lt_iff₀ f] at q
  have i := mul_lt_mul_of_pos_left c p
  have j : 0 ≤ |2 * (s n : ℝ) - (n : ℝ)| * (ε * ((k : ℝ) + 1) - 1) :=
    mul_nonneg d (by linarith)
  nlinarith

theorem OMA.solution : OMA.R_mo_479710_R1.H1 := by
  intro h
  exact OMA.b (fun n => ∑ i ∈ Finset.range (n + 1), OMA.S_mo_479710.f i) h
