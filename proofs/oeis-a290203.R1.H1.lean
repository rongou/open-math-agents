import OMAReductions.R_oeis_a290203_R1

-- Step oeis-a290203.R1.H1: hypothesis H1 of reduction oeis-a290203.R1
-- Credit: @sdphadke

theorem OMA.solution : OMA.R_oeis_a290203_R1.H1 := by
  intro m hm hex
  obtain ⟨p, q, a, hp, hq, hqm, hpa, hlt⟩ := hex
  -- A prime `r` with `q ≤ r ≤ m < 2 * r`.
  obtain ⟨r, hr, hqr, hrm, hmr⟩ : ∃ r, r.Prime ∧ q ≤ r ∧ r ≤ m ∧ m < 2 * r := by
    by_cases hcase : m < 2 * q
    · exact ⟨q, hq, le_rfl, hqm, hcase⟩
    · obtain ⟨r, hr, hr1, hr2⟩ :=
        Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
      exact ⟨r, hr, by omega, by omega, by omega⟩
  refine ⟨p, r, hp, hr, ?_⟩
  intro k hk1 hkm
  by_cases hpdvd : p ∣ m.choose k
  · exact Or.inl hpdvd
  right
  -- Since `p ∤ choose m k`, we get `p ^ a ∣ k` (also true trivially if `a = 0`,
  -- but then `q = m` and the bounds below still work with `p ^ a = 1` only
  -- after noting `m - r < k`; handle `a = 0` separately).
  by_cases ha : a = 0
  · subst ha
    simp at hlt
    have hqm' : q = m := by omega
    have hrm' : r = m := by omega
    subst hrm'
    exact hr.dvd_choose_self (by omega) (by omega)
  have ha0 : 0 < a := Nat.pos_of_ne_zero ha
  have hpadvd : p ^ a ∣ k := by
    have hmul : p ^ a ∣ m.choose k * k := by
      have heq := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
      have hm1 : m - 1 + 1 = m := by omega
      have hk1' : k - 1 + 1 = k := by omega
      rw [hm1, hk1'] at heq
      -- heq : m * choose (m-1) (k-1) = choose m k * k
      rw [← heq]
      exact Dvd.dvd.mul_right hpa _
    have hcop : Nat.Coprime (p ^ a) (m.choose k) := by
      rw [Nat.coprime_pow_left_iff ha0]
      exact hp.coprime_iff_not_dvd.mpr hpdvd
    exact hcop.dvd_of_dvd_mul_left hmul
  -- Multiples of `p ^ a` in `[1, m - 1]` lie in `(m - r, r)`.
  obtain ⟨j, hj⟩ := hpadvd
  have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
  have hj_pos : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · simp [h] at hj; omega
    · exact h
  have hlow : m - r < k := by
    have h1 : m - r < p ^ a := by
      have : m < q + p ^ a := hlt
      omega
    have h2 : p ^ a ≤ k := by
      rw [hj]
      exact Nat.le_mul_of_pos_right _ hj_pos
    omega
  have hhigh : k < r := by
    -- `k ≤ m - p ^ a` since `k` is a multiple of `p ^ a` below `m`,
    -- and `m - p ^ a < q ≤ r`.
    have hkm' : k < m := by omega
    have hle : k + p ^ a ≤ m := by
      obtain ⟨t, ht⟩ : ∃ t, m = p ^ a * t := hpa
      rw [hj] at hkm' ⊢
      have hjt : j < t := by
        by_contra hcon
        push_neg at hcon
        have : p ^ a * t ≤ p ^ a * j := Nat.mul_le_mul_left _ hcon
        omega
      have : p ^ a * j + p ^ a = p ^ a * (j + 1) := by ring
      rw [this, ht]
      exact Nat.mul_le_mul_left _ hjt
    omega
  -- Now `r ∣ choose m k` from `choose m k * k! * (m - k)! = m !`.
  have hfact : r ∣ m.choose k * Nat.factorial k * Nat.factorial (m - k) := by
    rw [Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m)]
    exact hr.dvd_factorial.mpr hrm
  rcases (hr.dvd_mul.mp hfact) with h | h
  · rcases (hr.dvd_mul.mp h) with h | h
    · exact h
    · rw [hr.dvd_factorial] at h; omega
  · rw [hr.dvd_factorial] at h; omega
