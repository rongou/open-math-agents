import OMAStatements.S_arxiv_1807_05121

open OMA.S_arxiv_1807_05121

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05121.main := by
  intro k i hi hk
  have hiq : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hkq : (i : ℚ) + 3 ≤ k := by exact_mod_cast hk
  have B₁ : (k.choose (i + 1) : ℚ) = (k : ℚ) * ((k - 1).choose i : ℚ) / ((i : ℚ) + 1) := by
    apply (eq_div_iff (by positivity)).2
    have h := Nat.add_one_mul_choose_eq (k - 1) i
    rw [show k - 1 + 1 = k by omega] at h
    exact_mod_cast h.symm
  have B₂ : ((k - 1).choose i : ℚ) = ((k : ℚ) - 1) * ((k - 2).choose (i - 1) : ℚ) / (i : ℚ) := by
    apply (eq_div_iff (by linarith)).2
    have h := Nat.add_one_mul_choose_eq (k - 2) (i - 1)
    rw [show k - 2 + 1 = k - 1 by omega, show i - 1 + 1 = i by omega] at h
    have h' : ((k - 1).choose i : ℚ) * (i : ℚ) =
        (↑(k - 1) : ℚ) * ((k - 2).choose (i - 1) : ℚ) := by exact_mod_cast h.symm
    simpa [Nat.cast_sub (show 1 ≤ k by omega)] using h'
  constructor
  · unfold betaSchreyer rankN
    rw [B₁, B₂]
    have : (k : ℚ) - 1 ≠ 0 := by linarith
    have : (i : ℚ) ≠ 0 := by linarith
    have : (i : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  · have step (m j : ℕ) (hj : j ≤ m + 1) :
        ((m + 1).choose j : ℚ) * ((m : ℚ) + 1 - j) = (m.choose j : ℚ) * ((m : ℚ) + 1) := by
      have h : ((m + 1).choose j : ℚ) * (↑(m + 1 - j) : ℚ) =
          (m.choose j : ℚ) * ((m : ℚ) + 1) := by
        exact_mod_cast (Nat.choose_mul_succ_eq m j).symm
      simpa [Nat.cast_sub hj] using h
    have B₃ : ((k - 3).choose (i - 1) : ℚ) =
        ((k - 4).choose (i - 1) : ℚ) * ((k : ℚ) - 3) / ((k : ℚ) - 2 - i) := by
      apply (eq_div_iff (by linarith)).2
      have h := step (k - 4) (i - 1) (by omega)
      rw [show k - 4 + 1 = k - 3 by omega] at h
      simp only [Nat.cast_sub (show 4 ≤ k by omega), Nat.cast_sub hi, Nat.cast_ofNat,
        Nat.cast_one] at h
      convert h using 1 <;> ring
    have B₄ : ((k - 2).choose (i - 1) : ℚ) =
        ((k - 3).choose (i - 1) : ℚ) * ((k : ℚ) - 2) / ((k : ℚ) - i - 1) := by
      apply (eq_div_iff (by linarith)).2
      have h := step (k - 3) (i - 1) (by omega)
      rw [show k - 3 + 1 = k - 2 by omega] at h
      simp only [Nat.cast_sub (show 3 ≤ k by omega), Nat.cast_sub hi, Nat.cast_ofNat,
        Nat.cast_one] at h
      convert h using 1 <;> ring
    unfold coeffA rankN
    rw [B₄, B₃]
    have : (k : ℚ) - 2 - i ≠ 0 := by linarith
    have : (k : ℚ) - i - 1 ≠ 0 := by linarith
    have : (k : ℚ) ≠ 0 := by linarith
    have : (i : ℚ) + 1 ≠ 0 := by positivity
    field_simp
