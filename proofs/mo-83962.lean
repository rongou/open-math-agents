import OMAStatements.S_mo_83962

namespace OMA.S_mo_83962

theorem main_proof : ∀ n k : ℕ, 2 * k ≤ n → P n k 1 = (n.choose k : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; simp [P]
  | succ n ih =>
    intro k hk
    rcases k with _ | j
    · by_cases h : 2 * 0 + 2 ≤ n + 1
      · simp only [P]
        rw [if_pos h, ih 0 (by omega)]; simp
      · have hn : n = 0 := by omega
        subst hn
        simp [P]; norm_num
    · have hprev : P n j 1 = (n.choose j : ℝ) := ih j (by omega)
      simp only [P]
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, hprev]
      by_cases h1 : 2 * (j + 1) + 2 ≤ n + 1
      · rw [if_pos h1, ih (j + 1) (by omega), Nat.choose_succ_succ]; push_cast; ring
      · rw [if_neg h1]
        by_cases h2 : 2 * (j + 1) + 1 = n + 1
        · rw [if_pos h2, ih (j + 1) (by omega), Nat.choose_succ_succ]; push_cast; ring
        · rw [if_neg h2]
          have h3 : 2 * (j + 1) = n + 1 := by omega
          rw [if_pos h3]
          have hn : n = 2 * j + 1 := by omega
          subst hn
          have hs : (2 * j + 1).choose (j + 1) = (2 * j + 1).choose j := by
            rw [Nat.choose_symm_of_eq_add]; omega
          rw [Nat.choose_succ_succ, hs]; push_cast; ring

end OMA.S_mo_83962

theorem OMA.solution : type_of% @OMA.S_mo_83962.main := OMA.S_mo_83962.main_proof
