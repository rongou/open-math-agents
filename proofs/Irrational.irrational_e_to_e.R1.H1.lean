import OMAReductions.R_Irrational_irrational_e_to_e_R1

/-! oeis-a073226.R1.H1: e is irrational (Fourier). If e = p/n then n!·e and n!·Σ_{m≤n} 1/m! are
integers whose difference lies strictly between 0 and (n+2)/(n+1)² < 1, by `Real.exp_bound`. -/

theorem OMA.solution : OMA.R_Irrational_irrational_e_to_e_R1.H1 := by
  rintro ⟨r, hr⟩
  set n := r.den with hn_def
  have hn : 0 < n := r.den_pos
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  set S : ℝ := ∑ m ∈ Finset.range (n + 1), (1 : ℝ) / (m.factorial : ℝ) with hS
  -- upper bound on the tail
  have hbound := Real.exp_bound (x := 1) (by norm_num) (n := n + 1) (by omega)
  simp only [one_pow, abs_one, one_mul] at hbound
  have hup : Real.exp 1 - S ≤ ((n + 1).succ : ℝ) / (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
    (abs_le.mp hbound).2
  -- the tail is positive
  have hpos : S < Real.exp 1 := by
    have h1 := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) (n + 2)
    simp only [one_pow] at h1
    rw [Finset.sum_range_succ] at h1
    have : (0 : ℝ) < 1 / ((n + 1).factorial : ℝ) := by positivity
    linarith
  -- n! * e is an integer
  obtain ⟨c, hc⟩ : n ∣ n.factorial := Nat.dvd_factorial hn le_rfl
  have hK : ((r.num * (c : ℤ) : ℤ) : ℝ) = n.factorial * Real.exp 1 := by
    rw [← hr, Rat.cast_def, ← hn_def, hc]
    have hnR : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  -- n! * S is an integer
  have hB : ((∑ m ∈ Finset.range (n + 1), n.factorial / m.factorial : ℕ) : ℝ) = n.factorial * S := by
    rw [hS, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n := by simp at hm; omega
    rw [Nat.cast_div (Nat.factorial_dvd_factorial hm') (by positivity)]
    ring
  set B : ℕ := ∑ m ∈ Finset.range (n + 1), n.factorial / m.factorial with hBdef
  set d : ℤ := r.num * (c : ℤ) - (B : ℤ) with hd
  have hdR : (d : ℝ) = n.factorial * (Real.exp 1 - S) := by
    rw [hd, Int.cast_sub, hK, Int.cast_natCast, hB]; ring
  have hd0 : (0 : ℝ) < d := by rw [hdR]; exact mul_pos hfac (by linarith)
  have hd1 : (1 : ℝ) ≤ d := by
    have : (0 : ℤ) < d := by exact_mod_cast hd0
    exact_mod_cast this
  have hlt : (n.factorial : ℝ) * (Real.exp 1 - S) < 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc (n.factorial : ℝ) * (Real.exp 1 - S)
        ≤ (n.factorial : ℝ) * (((n + 1).succ : ℝ) / (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hup hfac.le
      _ = ((n : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
          rw [Nat.factorial_succ]; push_cast; field_simp; ring
      _ < 1 := by
          rw [div_lt_one (by positivity)]; nlinarith
  linarith
