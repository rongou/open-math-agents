import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H1_R2

-- Credit: @longvvy

/-! An upper bound for the combined deficit of three Euler factors. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H1_R2.H1 := by
  intro A B x p q D hA hp hpq hpx hx balance deficit
  have hK : 0 < ((x : ℤ) + 1) * (1 + p) * (1 + q) := by positivity
  let K : ℤ := (x + 1 : ℤ) * (1 + p) * (1 + q)
  let L : ℤ := (x : ℤ) * p * q
  have hKL : L ≤ K := by
    dsimp [K, L]
    gcongr <;> omega
  have eq : (A : ℤ) * K = B * L := by
    have e : ((x : ℤ) + 1) * A * (1 + p) * (1 + q) = x * B * p * q := by
      exact_mod_cast balance
    dsimp [K, L]
    linear_combination e
  have Bt : 0 < (B : ℤ) := by
    by_contra! h
    have hz : B = 0 := by omega
    have e0 : (A : ℤ) * K = 0 := by simpa [hz] using eq
    exact (ne_of_gt (mul_pos (by exact_mod_cast hA : 0 < (A : ℤ)) hK)) e0
  have AB : A ≤ B := by
    by_contra! h
    have h' : (B : ℤ) < A := by exact_mod_cast h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hKL Bt.le))
      (eq ▸ mul_lt_mul_of_pos_right h' hK)
  have d₁ : (p : ℤ) * (1 + p) * (1 + q) ≤ K := by
    dsimp [K]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hpx) (by positivity)) (by positivity)
  have d₂ : (x : ℤ) * p * (1 + q) ≤ K := by
    dsimp [K]
    gcongr <;> omega
  have d₃ : (x : ℤ) * p * p ≤ K := by
    dsimp [K]
    gcongr <;> omega
  have loss : (p : ℤ) * (K - L) ≤ 3 * K := by
    dsimp [K, L] at d₁ d₂ d₃ ⊢
    linarith only [add_le_add (add_le_add d₁ d₂) d₃,
      show (p : ℤ) * ((x + 1) * (1 + p) * (1 + q) - x * p * q) =
        p * (1 + p) * (1 + q) + x * p * (1 + q) + x * p * p by ring]
  have scale : (p : ℤ) * (B - A) * K ≤ 3 * B * K := by
    calc
      _ = B * (p * (K - L)) := by linear_combination -(p : ℤ) * eq
      _ ≤ B * (3 * K) := mul_le_mul_of_nonneg_left loss Bt.le
      _ = _ := by ring
  have small : (p : ℤ) * (B - A) ≤ 3 * B := by
    exact le_of_not_gt fun h => (not_lt_of_ge scale) (mul_lt_mul_of_pos_right h hK)
  have large : (B : ℤ) ≤ D * (B - A) := by exact_mod_cast deficit
  have gap : 0 < (B : ℤ) - A := by
    by_contra! h
    have nonpos := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg D) h
    omega
  have result : (p : ℤ) ≤ 3 * D := by
    by_contra! h
    have big := mul_lt_mul_of_pos_right h gap
    linarith only [big, small, large,
      show (3 * (D : ℤ)) * (B - A) = 3 * (D * (B - A)) by ring]
  exact_mod_cast (show (p : ℤ) ≤ 8 * D by omega)
