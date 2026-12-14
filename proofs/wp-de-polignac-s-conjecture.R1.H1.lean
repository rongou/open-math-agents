import OMAReductions.R_wp_de_polignac_s_conjecture_R1

-- Step wp-de-polignac-s-conjecture.R1.H1: hypothesis H1 of reduction wp-de-polignac-s-conjecture.R1
-- Credit: @eraZnus
-- H1 := (∀ k : ℕ, 1 ≤ k → ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p % 2 = 1 ∧ p.Prime ∧ (p + 2 * k).Prime ∧     ∀ j : ℕ, 1 ≤ j → j < k → ¬ (p + 2 * j).Prime) →   (∀ n : ℕ, 0 < n → Even n →     {p : ℕ | p.Prime ∧ (p + n).Prime ∧ ∀ q : ℕ, p < q → q < p + n → ¬ q.Prime}.Infinite)

/-! For an even gap `n = 2k`, the witness `p` of the hypothesis is odd, so every prime strictly
between `p` and `p + n` is odd (it exceeds `2`) and hence of the form `p + 2j` with `1 ≤ j < k`,
which the hypothesis excludes. Witnesses above every bound give infinitely many such `p`. -/

theorem OMA.solution : OMA.R_wp_de_polignac_s_conjecture_R1.H1 := by
  intro h n hn hev
  obtain ⟨k, rfl⟩ := hev
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨p, hMp, hodd, hp, hpk, hno⟩ := h k (by omega) (a + 1)
  refine ⟨p, ⟨hp, by rwa [← two_mul], fun q hpq hqn hq => ?_⟩, by omega⟩
  rcases hq.eq_two_or_odd with h2 | hq2
  · have := hp.two_le
    omega
  · exact hno ((q - p) / 2) (by omega) (by omega) (by rwa [show p + 2 * ((q - p) / 2) = q by omega])
