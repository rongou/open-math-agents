import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2.H1 := by
  intro p i v m hp hip hv
  have hp2 : 2 ≤ p := hp.two_le
  have hpv_pos : 0 < p ^ v := Nat.pow_pos hp.pos
  have hi_lt_pv : i < p ^ v := by
    calc i < p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v := Nat.pow_le_pow_right hp.pos hv
  have hmod_ge (k : ℕ) : (p ^ v * m + i) % p ^ (k + v) = p ^ v * (m % p ^ k) + i := by
    rw [pow_add, mul_comm (p ^ k) (p ^ v)]
    have hlt : p ^ v * (m % p ^ k) + i < p ^ v * p ^ k := by
      have hmk : m % p ^ k < p ^ k := Nat.mod_lt m (Nat.pow_pos hp.pos)
      nlinarith
    have hdiv : p ^ v * m + i = p ^ v * p ^ k * (m / p ^ k) + (p ^ v * (m % p ^ k) + i) := by
      have := Nat.div_add_mod m (p ^ k)
      nlinarith
    conv_lhs => rw [hdiv]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hmod_le (j : ℕ) (hj1 : 1 ≤ j) (hjv : j ≤ v) : (p ^ v * m + i) % p ^ j = i := by
    have hdvd : p ^ j ∣ p ^ v * m := dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hjv) m
    rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, zero_add, Nat.mod_mod]
    apply Nat.mod_eq_of_lt
    calc i < p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
  have hcond (k : ℕ) :
      p ^ (k + v) ≤ 2 * ((p ^ v * m + i) % p ^ (k + v)) ↔ p ^ k ≤ 2 * (m % p ^ k) := by
    rw [hmod_ge k, pow_add, mul_comm (p ^ k) (p ^ v)]
    constructor
    · intro h
      have h1 : p ^ v * p ^ k < p ^ v * (2 * (m % p ^ k) + 1) := by
        calc p ^ v * p ^ k ≤ 2 * (p ^ v * (m % p ^ k) + i) := h
          _ = p ^ v * (2 * (m % p ^ k)) + 2 * i := by ring
          _ < p ^ v * (2 * (m % p ^ k)) + p ^ v := by
            have : 2 * i < p ^ v := by
              calc 2 * i < p := hip
                _ = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ v := Nat.pow_le_pow_right hp.pos hv
            omega
          _ = p ^ v * (2 * (m % p ^ k) + 1) := by ring
      have h2 := Nat.lt_of_mul_lt_mul_left h1
      omega
    · intro h
      calc p ^ v * p ^ k ≤ p ^ v * (2 * (m % p ^ k)) := Nat.mul_le_mul_left (p ^ v) h
        _ ≤ 2 * (p ^ v * (m % p ^ k) + i) := by nlinarith
  symm
  refine Finset.card_bij (fun k _ => k + v) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
    rcases hk with ⟨⟨hk1, _⟩, hpk⟩
    have hpk_le : p ^ k ≤ 2 * m := le_trans hpk (Nat.mul_le_mul_left 2 (Nat.mod_le m (p ^ k)))
    have hlt_pow (n : ℕ) : n < p ^ n := by
      calc n < 2 ^ n := Nat.lt_two_pow_self
        _ ≤ p ^ n := Nat.pow_le_pow_left hp2 n
    have hkv_lt : k + v < 2 * (p ^ v * m + i) + 1 := by
      have h1 : k + v < p ^ (k + v) := hlt_pow (k + v)
      have h2 : p ^ (k + v) ≤ p ^ v * (2 * m) := by
        rw [pow_add, mul_comm (p ^ k) (p ^ v)]
        exact Nat.mul_le_mul_left (p ^ v) hpk_le
      nlinarith
    exact ⟨⟨by omega, hkv_lt⟩, (hcond k).mpr hpk⟩
  · intro k1 _ k2 _ h
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    rcases hj with ⟨⟨hj1, _⟩, hpj⟩
    by_cases hjv : j ≤ v
    · rw [hmod_le j hj1 hjv] at hpj
      have : p ^ j ≥ p := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
      omega
    · have hvj : v < j := by omega
      refine ⟨j - v, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have hsub : j - v + v = j := by omega
      have hpj' : p ^ (j - v + v) ≤ 2 * ((p ^ v * m + i) % p ^ (j - v + v)) := by
        simpa [hsub] using hpj
      have hpk : p ^ (j - v) ≤ 2 * (m % p ^ (j - v)) := (hcond (j - v)).mp hpj'
      have hpk_le : p ^ (j - v) ≤ 2 * m :=
        le_trans hpk (Nat.mul_le_mul_left 2 (Nat.mod_le m (p ^ (j - v))))
      have hlt_pow : j - v < p ^ (j - v) := by
        calc j - v < 2 ^ (j - v) := Nat.lt_two_pow_self
          _ ≤ p ^ (j - v) := Nat.pow_le_pow_left hp2 (j - v)
      exact ⟨⟨by omega, by omega⟩, hpk⟩
