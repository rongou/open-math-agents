import OMAStatements.S_oeis_a267262

open OMA.S_oeis_a267262 PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a267262.main := by
  have pat : ∀ m : ℕ, 2 ≤ m → (∀ i, row 111 (2 * m + 1) i = decide (i ≤ 2 * m - 4 ∨ i = 2 * m ∨ 2 * m + 2 ≤ i)) ∧
      ∀ i, row 111 (2 * m + 2) i = decide (i = 2 * m - 4 ∨ (2 * m - 2 ≤ i ∧ i ≤ 2 * m + 2)) := by
    have oe : ∀ m : ℕ, (∀ i, row 111 (2 * m + 1) i = decide (i ≤ 2 * m - 4 ∨ i = 2 * m ∨ 2 * m + 2 ≤ i)) →
        ∀ i, row 111 (2 * m + 2) i = decide (i = 2 * m - 4 ∨ (2 * m - 2 ≤ i ∧ i ≤ 2 * m + 2)) := by
      intro m h i; show rule 111 _ _ _ = _; simp only [h]
      rcases (by omega : (2 * m - 6 ≤ i ∧ i ≤ 2 * m + 6) ∨ i < 2 * m - 6 ∨ 2 * m + 6 < i) with ⟨h, h'⟩|h
      · obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j ≤ 12 ∧ i = j + 2 * m - 6 := ⟨(i - 2 * m + 6).toNat, by omega, by omega⟩
        interval_cases j <;> simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide
      · simp (disch := omega) only [decide_eq_true, decide_eq_false]; decide
    intro m hm; induction m, hm using Nat.le_induction with
    | base =>
      have : ∀ i, row 111 (2 * 2 + 1) i = decide (i ≤ 2 * ((2:ℕ):ℤ) - 4 ∨ i = 2 * ((2:ℕ):ℤ) ∨ 2 * ((2:ℕ):ℤ) + 2 ≤ i) := fun i => by
        rcases (by omega : (-7 ≤ i ∧ i ≤ 7) ∨ i < -7 ∨ 7 < i) with ⟨_, _⟩|h
        · interval_cases i <;> decide
        · simp (disch := omega) only [row, decide_eq_false, decide_eq_true]; decide
      exact ⟨this, oe 2 this⟩
    | succ m _ ih =>
      have : ∀ i, row 111 (2 * (m + 1) + 1) i = decide (i ≤ 2 * ↑(m + 1) - 4 ∨ i = 2 * ↑(m + 1) ∨ 2 * ↑(m + 1) + 2 ≤ i) := by
        intro i; show rule 111 (row 111 (2 * m + 2) (i - 1)) (row 111 (2 * m + 2) i) (row 111 (2 * m + 2) (i + 1)) = _
        simp only [ih.2]; push_cast
        rcases (by omega : (2 * m - 6 ≤ i ∧ i ≤ 2 * m + 6) ∨ i < 2 * m - 6 ∨ 2 * m + 6 < i) with ⟨h, h'⟩|h
        · obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j ≤ 12 ∧ i = j + 2 * m - 6 := ⟨(i - 2 * m + 6).toNat, by omega, by omega⟩
          interval_cases j <;> simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide
        · simp (disch := omega) only [decide_eq_true, decide_eq_false]; decide
      exact ⟨this, oe _ this⟩
  have ov : ∀ m, 2 ≤ m → off (2 * m + 1) = 4 ∧ (off (2 * m + 2) : ℤ) = 4 * m - 1 := fun m hm => by
    constructor
    · rw [off, show (range _).filter _ = {4 * m - 2, 4 * m - 1, 4 * m, 4 * m + 2} by ext k; simp [(pat m hm).1]; omega]
      rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp), card_singleton]
    · have h := card_filter_add_card_filter_not (s := range (2 * (2 * m + 2) + 1)) (fun k : ℕ => row 111 (2 * m + 2) ((k : ℤ) - (2 * m + 2 : ℕ)) = false)
      rw [show (range _).filter (fun k : ℕ => ¬ row 111 (2 * m + 2) ((k : ℤ) - (2 * m + 2 : ℕ)) = false) = {4 * m - 2, 4 * m, 4 * m + 1, 4 * m + 2, 4 * m + 3, 4 * m + 4} by
        ext k; simp [(pat m hm).2]; omega] at h
      rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
        card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_singleton, card_range] at h
      rw [off]; omega
  have cf : ∀ n, 3 < n → 2 * (a n : ℤ) = n ^ 2 + (-1) ^ n * (n - 4) + 2 := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base => rw [show a 4 = 9 by decide +kernel]; norm_num
    | succ n hn ih =>
      rw [show a (n + 1) = a n + off (n + 1) from sum_range_succ _ _]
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
  have hv : ∀ n, 3 < n → (a n : ℤ) = (n ^ 2 + (-1) ^ n * (n - 4) + 2) / 2 := fun n h => by rw [← cf n h]; omega
  generalize hg : (fun n => (a n : ℤ)) = g
  have hr : ∀ k, g (k + 9) = g (k + 8) + 2 * g (k + 7) - 2 * g (k + 6) - g (k + 5) + g (k + 4) := fun k => by
    subst hg; exact rc (k + 9) (by omega)
  obtain ⟨h0, h1, h2, h3⟩ : g 0 = 0 ∧ g 1 = 1 ∧ g 2 = 3 ∧ g 3 = 5 := by subst hg; decide +kernel
  obtain ⟨h4, h5, h6, h7, h8⟩ : g 4 = 9 ∧ g 5 = 13 ∧ g 6 = 20 ∧ g 7 = 24 ∧ g 8 = 35 := by subst hg; simp [hv]
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℤ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℤ⟦X⟧, g * ((1 - X) ^ 3 * (1 + X) ^ 2) = g - g * X - 2 * (g * X ^ 2) + 2 * (g * X ^ 3) + g * X ^ 4 - g * X ^ 5 by intro; ring,
    show (X * (1 + 2 * X + X ^ 4 + X ^ 5 - 2 * X ^ 6 + X ^ 7) : ℤ⟦X⟧) = X + 2 * X ^ 2 + X ^ 5 + X ^ 6 - 2 * X ^ 7 + X ^ 8 by ring]
  rcases k with _|_|_|_|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_zero_mul_X, h0, h1, h2, h3, h4, h5, h6, h7, h8, hr, -coeff_zero_eq_constantCoeff]
  ring
