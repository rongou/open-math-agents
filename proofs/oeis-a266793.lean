import OMAStatements.S_oeis_a266793

open OMA.S_oeis_a266793 PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a266793.main := by
  have pat : ∀ m : ℕ, 2 ≤ m → (∀ i, row 61 (2 * m + 1) i = decide (i ≤ -m - 2 ∨ i = -m ∨ -m + 4 ≤ i)) ∧
      ∀ i, row 61 (2 * m + 2) i = decide (i = -m - 1 ∨ i = -m ∨ i = -m + 1 ∨ i = -m + 2 ∨ i = -m + 4) := by
    have oe : ∀ m : ℕ, (∀ i, row 61 (2 * m + 1) i = decide (i ≤ -m - 2 ∨ i = -m ∨ -m + 4 ≤ i)) →
        ∀ i, row 61 (2 * m + 2) i = decide (i = -m - 1 ∨ i = -m ∨ i = -m + 1 ∨ i = -m + 2 ∨ i = -m + 4) := by
      intro m h i; show rule 61 _ _ _ = _; simp only [h]
      rcases (by omega : (-m - 4 ≤ i ∧ i ≤ -m + 6) ∨ i < -m - 4 ∨ -m + 6 < i) with ⟨h, h'⟩|h
      · obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j ≤ 10 ∧ i = j - m - 4 := ⟨(i + m + 4).toNat, by omega, by omega⟩
        interval_cases j <;> simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide
      · simp (disch := omega) only [decide_eq_true, decide_eq_false]; decide
    intro m hm; induction m, hm using Nat.le_induction with
    | base =>
      have : ∀ i, row 61 (2 * 2 + 1) i = decide (i ≤ -((2:ℕ):ℤ) - 2 ∨ i = -((2:ℕ):ℤ) ∨ -((2:ℕ):ℤ) + 4 ≤ i) := fun i => by
        rcases (by omega : (-7 ≤ i ∧ i ≤ 7) ∨ i < -7 ∨ 7 < i) with ⟨_, _⟩|h
        · interval_cases i <;> decide
        · simp (disch := omega) only [row, decide_eq_false, decide_eq_true]; decide
      exact ⟨this, oe 2 this⟩
    | succ m _ ih =>
      have : ∀ i, row 61 (2 * (m + 1) + 1) i = decide (i ≤ -↑(m + 1) - 2 ∨ i = -↑(m + 1) ∨ -↑(m + 1) + 4 ≤ i) := by
        intro i; show rule 61 (row 61 (2 * m + 2) (i - 1)) (row 61 (2 * m + 2) i) (row 61 (2 * m + 2) (i + 1)) = _
        simp only [ih.2]; push_cast
        rcases (by omega : (-m - 4 ≤ i ∧ i ≤ -m + 6) ∨ i < -m - 4 ∨ -m + 6 < i) with ⟨h, h'⟩|h
        · obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j ≤ 10 ∧ i = j - m - 4 := ⟨(i + m + 4).toNat, by omega, by omega⟩
          interval_cases j <;> simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide
        · simp (disch := omega) only [decide_eq_true, decide_eq_false]; decide
      exact ⟨this, oe _ this⟩
  have ov : ∀ m, 2 ≤ m → (on (2 * m + 1) : ℤ) = 4 * m - 1 ∧ on (2 * m + 2) = 5 := fun m hm => by
    constructor
    · have h := card_filter_add_card_filter_not (s := range (2 * (2 * m + 1) + 1)) (fun k : ℕ => row 61 (2 * m + 1) ((k : ℤ) - (2 * m + 1 : ℕ)) = true)
      rw [show (range _).filter (fun k : ℕ => ¬ row 61 (2 * m + 1) ((k : ℤ) - (2 * m + 1 : ℕ)) = true) = {m, m + 2, m + 3, m + 4} by
        ext k; simp [(pat m hm).1]; omega] at h
      rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
        card_singleton, card_range] at h
      rw [on]; omega
    · rw [on, show (range _).filter _ = {m + 1, m + 2, m + 3, m + 4, m + 6} by ext k; simp [(pat m hm).2]; omega]
      rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
        card_insert_of_notMem (by simp), card_singleton]
  have cf : ∀ n, 3 < n → 4 * (a n : ℤ) = 1 + 7 * (-1) ^ n - 2 * (-3 + (-1) ^ n) * n + 2 * n ^ 2 := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base => rw [show a 4 = 14 by decide +kernel]; norm_num
    | succ n hn ih =>
      rw [show a (n + 1) = a n + on (n + 1) from sum_range_succ _ _]
      obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      · have := (ov m (by omega)).1; push_cast at ih ⊢; simp [pow_succ, pow_mul, this] at ih ⊢; linarith
      · have := (ov m (by omega)).2; rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring]
        push_cast at ih this ⊢; simp [pow_succ, pow_mul] at ih ⊢; linarith
  have rc : ∀ n, 8 < n → (a n : ℤ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    simp only [show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega,
      show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
    have := cf (m + 9) (by omega); have := cf (m + 8) (by omega); have := cf (m + 7) (by omega)
    have := cf (m + 6) (by omega); have := cf (m + 5) (by omega); have := cf (m + 4) (by omega)
    push_cast at *; ring_nf at *; linarith
  refine ⟨cf, rc, ?_⟩
  have hv : ∀ n, 3 < n → (a n : ℤ) = (1 + 7 * (-1) ^ n - 2 * (-3 + (-1) ^ n) * n + 2 * n ^ 2) / 4 := fun n h => by rw [← cf n h]; omega
  generalize hg : (fun n => (a n : ℤ)) = g
  have hr : ∀ k, g (k + 9) = g (k + 8) + 2 * g (k + 7) - 2 * g (k + 6) - g (k + 5) + g (k + 4) := fun k => by
    subst hg; exact rc (k + 9) (by omega)
  obtain ⟨h0, h1, h2, h3⟩ : g 0 = 1 ∧ g 1 = 3 ∧ g 2 = 5 ∧ g 3 = 10 := by subst hg; decide +kernel
  obtain ⟨h4, h5, h6, h7, h8⟩ : g 4 = 14 ∧ g 5 = 21 ∧ g 6 = 26 ∧ g 7 = 37 ∧ g 8 = 42 := by subst hg; simp [hv]
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℤ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℤ⟦X⟧, g * ((1 - X) ^ 3 * (1 + X) ^ 2) = g - g * X - 2 * (g * X ^ 2) + 2 * (g * X ^ 3) + g * X ^ 4 - g * X ^ 5 by intro; ring]
  rcases k with _|_|_|_|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_zero_mul_X, h0, h1, h2, h3, h4, h5, h6, h7, h8, hr, -coeff_zero_eq_constantCoeff]
  ring
