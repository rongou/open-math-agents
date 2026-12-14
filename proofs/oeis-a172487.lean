import OMAStatements.S_oeis_a172487

-- The first proof is credited to @rickmanelius. This version shares the exclusion of multiples of three.

open OMA.S_oeis_a172487

private lemma twinResidue {p : ℕ} (hp : InA172487 p) (h : 3 < p) : p % 6 = 5 := by
  have noThree {q : ℕ} (prime : q.Prime) (large : 3 < q) : ¬3 ∣ q := by
    intro divides
    have := prime.eq_one_or_self_of_dvd 3 divides
    omega
  have := noThree hp.2.1 h
  have := noThree hp.2.2 (by omega)
  obtain ⟨k, hk⟩ := hp.1.2.1
  have : p % 3 = 2 := by omega
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a172487.main := by
  intro n hn h next
  have step : a n < a (n + 1) :=
    Nat.nth_lt_nth' (by omega) (Nat.lt_card_toFinset_of_nth_ne_zero next.2.1.ne_zero)
  have := twinResidue (p := a n) (Nat.nth_mem_of_ne_zero (show a n ≠ 0 by omega)) h
  have := twinResidue next (h.trans step)
  omega
