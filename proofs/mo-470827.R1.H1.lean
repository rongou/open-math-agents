import OMAReductions.R_mo_470827_R1

/- Credit: @bigdegenenergy -/

theorem OMA.solution : OMA.R_mo_470827_R1.H1 := by
  intro b _ hb u hu n
  obtain ⟨h₀, h₁, hrec⟩ := hu
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hbase : n = 1
    · subst n
      simpa using h₁
    have hn₂ : 2 ≤ n := by omega
    have hnprev : n - 1 < n := by omega
    have hprev := ih (n - 1) hnprev (by omega)
    have hodd (k : ℕ) (hk : k < n) : u k % 2 = 1 := by
      by_cases hk₀ : k = 0
      · rw [hk₀, h₀]
      · rw [ih k hk (by omega)]
        omega
    let admissible : Set ℕ := {m | u (n - 1) < m ∧
      ¬ ∃ i j : ℕ, i < j ∧ j < n ∧ u i + u j = m}
    -- Sums of two earlier terms are even, so the next odd value is admissible.
    have hnext : u (n - 1) + 2 ∈ admissible := by
      refine ⟨by omega, ?_⟩
      rintro ⟨i, j, hij, hj, hsum⟩
      have hiOdd := hodd i (lt_trans hij hj)
      have hjOdd := hodd j hj
      have hpOdd := hodd (n - 1) hnprev
      omega
    -- Every admissible value is at least this large: the one skipped value
    -- is the sum of the first and the immediately preceding terms.
    have hlower (m : ℕ) (hm : m ∈ admissible) : u (n - 1) + 2 ≤ m := by
      change u (n - 1) < m ∧ ¬ ∃ i j : ℕ, i < j ∧ j < n ∧ u i + u j = m at hm
      have hne : m ≠ u (n - 1) + 1 := by
        intro heq
        exact hm.2 ⟨0, n - 1, by omega, hnprev, by rw [h₀, heq, Nat.add_comm]⟩
      have hlt := hm.1
      omega
    have hval : u n = sInf admissible := hrec n hn₂
    have hstep : u n = u (n - 1) + 2 := by
      rw [hval]
      exact le_antisymm (Nat.sInf_le hnext) (hlower _ (Nat.sInf_mem ⟨_, hnext⟩))
    omega
