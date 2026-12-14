import OMAStatements.S_oeis_a389472

open Finset OMA.S_oeis_a389472 in
theorem OMA.solution : type_of% @OMA.S_oeis_a389472.main := by
  have L (p k j : ℕ) [Fact p.Prime] (h : (k % p).choose (j % p) = 0) : p ∣ k.choose j :=
    Nat.modEq_zero_iff_dvd.mp (by simpa [h] using Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := k) (k := j))
  have P1 : ∀ N : ℕ, 3 ≤ N → N % 2 = 1 → 2 ∣ a N :=
    fun N => Nat.strong_induction_on N fun N ih hN hodd => by
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
      rw [a]
      refine dvd_sum fun k _ => ?_
      have := k.isLt
      split_ifs with hk
      · by_cases he : (k : ℕ) % 2 = 0
        · exact (L 2 _ _ (by simp [he, show (n + 5 - 2 * (k:ℕ)) % 2 = 1 by omega])).mul_left _
        · by_cases h1 : (k : ℕ) = 1
          · simp [h1, Nat.choose_eq_zero_of_lt (by omega : 1 < n + 3)]
          · exact (ih k (by omega) (by omega) (by omega)).mul_right _
      · exact dvd_zero 2
  have P2 : ∀ N : ℕ, 5 ≤ N → N % 3 = 2 → 3 ∣ a N :=
    fun N => Nat.strong_induction_on N fun N ih hN hmod => by
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
      rw [a]
      refine dvd_sum fun k _ => ?_
      have := k.isLt
      split_ifs with hk
      · by_cases h0 : (k : ℕ) % 3 = 0
        · exact (L 3 _ _ (by simp [h0, show (n + 5 - 2 * (k:ℕ)) % 3 = 1 by omega])).mul_left _
        · by_cases h1 : (k : ℕ) % 3 = 1
          · exact (L 3 _ _ (by simp [h1, show (n + 5 - 2 * (k:ℕ)) % 3 = 2 by omega])).mul_left _
          · by_cases h2 : (k : ℕ) = 2
            · simp [h2, Nat.choose_eq_zero_of_lt (by omega : 2 < n + 1)]
            · exact (ih k (by omega) (by omega) (by omega)).mul_right _
      · exact dvd_zero 3
  exact ⟨fun n hn => P1 _ (by omega) (by omega),
    fun n hn => P2 _ (by omega) (by omega)⟩
