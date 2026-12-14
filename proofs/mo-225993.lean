import OMAStatements.S_mo_225993

open OMA.S_mo_225993

theorem OMA.solution : type_of% @OMA.S_mo_225993.main := by
  intro k a b n hn ha hab hb P B X
  set p : ℕ := 2 ^ k * b + 1 with hp
  have hn2 : (2 : ℕ) < n := by
    rw [hn]; nlinarith
  have hnR : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  have hPe : P.eval (b : ℤ) = ((p : ℕ) : ℤ) := by
    simp [P, hp]
  have hpn : (n : ℝ) ≤ (p : ℝ) ^ 2 := by
    have : n ≤ p ^ 2 := by rw [hn, sq]; exact Nat.mul_le_mul_right _ hab.le
    exact_mod_cast this
  have hBp : B ≤ (p : ℤ) := by
    simp only [B]
    rw [Int.ceil_le]
    rw [Real.sqrt_le_left (by positivity)]
    exact_mod_cast hpn
  have hsB : Real.sqrt n ≤ (B : ℝ) := Int.le_ceil _
  have hlogB : Real.log (n : ℝ) / 2 ≤ Real.log (B : ℝ) := by
    rw [← Real.log_sqrt hn0.le]
    exact Real.log_le_log (Real.sqrt_pos.mpr hn0) hsB
  have hX : (X : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4 - 0.05) := Int.floor_le _
  refine ⟨?_, ?_, (b : ℤ), rfl, ?_, ?_⟩
  · simp only [P]
    exact Polynomial.natDegree_linear (by positivity)
  · have hdeg : P.natDegree = 1 := Polynomial.natDegree_linear (by positivity)
    rw [hdeg]
    have h1 : (n : ℝ) ^ ((1 : ℝ) / 4 - 0.05) < Real.exp (Real.log n / 4) := by
      rw [Real.rpow_def_of_pos hn0]
      apply Real.exp_lt_exp.mpr
      norm_num
      nlinarith
    have h2 : Real.log n / 4 ≤ Real.log (B : ℝ) ^ 2 / ((1 : ℕ) * Real.log n) := by
      rw [Nat.cast_one, one_mul, le_div_iff₀ hL]
      nlinarith
    calc (X : ℝ) ≤ _ := hX
      _ < _ := h1
      _ ≤ _ := Real.exp_le_exp.mpr h2
  · have hb0 : (0 : ℝ) ≤ b := by positivity
    have : (b : ℝ) ≤ ⌊(n : ℝ) ^ ((1 : ℝ) / 4 - 0.05)⌋ := by
      have : b ≤ ⌊(n : ℝ) ^ ((1 : ℝ) / 4 - 0.05)⌋ := by
        rw [Int.le_floor]; push_cast; exact hb.le
      exact_mod_cast this
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast this
  · intro d
    have hd : d = p := by
      simp only [d, hPe]
      have : (n : ℤ) = (a : ℤ) * ((p : ℕ) : ℤ) := by rw [hn]; push_cast; ring
      rw [this, Int.gcd_mul_left_left]
      simp
    rw [hd]
    refine ⟨hBp, by omega, ?_, ?_⟩
    · rw [hn]; nlinarith
    · rw [hn]; exact Dvd.intro_left _ rfl
