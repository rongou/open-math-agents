import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3_H2_R1

open Filter Real in
/-- The primes have density zero: `A · #{p < X prime} ≤ X` for all large `X`. -/
theorem primes_density_zero : ∀ A : ℕ, 1 ≤ A → ∃ X₀ : ℕ, ∀ X ≥ X₀,
    A * ((Finset.range X).filter Nat.Prime).card ≤ X := by
  intro A hA
  have h1 := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have h2 : ∀ᶠ x : ℝ in atTop, (A : ℝ) * (Real.log 4 + 1) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 (h1.and (h2.and (eventually_ge_atTop (2 : ℝ))))
  refine ⟨⌈x0⌉₊, fun X hX => ?_⟩
  have hXx : x0 ≤ (X : ℝ) := (Nat.le_ceil x0).trans (by exact_mod_cast hX)
  obtain ⟨hpi, hlog, h2le⟩ := hx0 X hXx
  rw [Nat.floor_natCast] at hpi
  have hcard : ((Finset.range X).filter Nat.Prime).card ≤ Nat.primeCounting X := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.count_monotone _ (Nat.le_succ X)
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have key : (A : ℝ) * (Nat.primeCounting X : ℝ) ≤ X := by
    calc (A : ℝ) * (Nat.primeCounting X : ℝ)
        ≤ A * ((Real.log 4 + 1) * X / Real.log X) := mul_le_mul_of_nonneg_left hpi hA0
      _ = (A * (Real.log 4 + 1)) * X / Real.log X := by ring
      _ ≤ Real.log X * X / Real.log X := by
          apply div_le_div_of_nonneg_right _ hlogpos.le
          exact mul_le_mul_of_nonneg_right hlog (by linarith)
      _ = X := by field_simp
  have : (A * ((Finset.range X).filter Nat.Prime).card : ℝ) ≤ X :=
    le_trans (by exact_mod_cast Nat.mul_le_mul_left A hcard) key
  exact_mod_cast this

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3_H2_R1.H2 := primes_density_zero
