import OMAStatements.S_mo_504391

open OMA.S_mo_504391

private lemma sq_add_sq_ne_mod_four_three (a b : ℤ) (n : ℕ) (hn : n % 4 = 3) :
    a ^ 2 + b ^ 2 ≠ (n : ℤ) := by
  intro h
  have hmod : (a ^ 2 + b ^ 2) % 4 = ((n : ℤ) % 4) := congr_arg (· % 4) h
  have hn4 : (n : ℤ) % 4 = 3 := by omega
  have ha : (a % 4) ^ 2 % 4 = 0 ∨ (a % 4) ^ 2 % 4 = 1 := by
    have : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have hb : (b % 4) ^ 2 % 4 = 0 ∨ (b % 4) ^ 2 % 4 = 1 := by
    have : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have hsq : (a ^ 2 + b ^ 2) % 4 = ((a % 4) ^ 2 % 4 + (b % 4) ^ 2 % 4) % 4 := by
    simp [pow_two, Int.add_emod, Int.mul_emod]
  omega

private lemma cmNewform32Coeff_mod_four_three (n : ℕ) (hn : n % 4 = 3) :
    cmNewform32Coeff n = 0 := by
  unfold cmNewform32Coeff
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  dsimp only
  have hne : ((i : ℤ) - (n : ℤ)) ^ 2 + ((j : ℤ) - (n : ℤ)) ^ 2 ≠ (n : ℤ) :=
    sq_add_sq_ne_mod_four_three ((i : ℤ) - (n : ℤ)) ((j : ℤ) - (n : ℤ)) n hn
  simp [hne]

theorem OMA.solution : type_of% @OMA.S_mo_504391.main := by
  refine ⟨by decide, by decide, ?_, fun p hp => cmNewform32Coeff_mod_four_three p hp⟩
  intro n hn
  have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases h4 with h1 | h3
  · simp [chi4, hn, h1]
  · rw [cmNewform32Coeff_mod_four_three n h3, mul_zero]
