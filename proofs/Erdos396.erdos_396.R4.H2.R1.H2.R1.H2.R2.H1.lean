import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R2

/-! Small prime exclusion by counting the carries in the sum of two copies of q. -/

private lemma carry_of_offset {p a i q d : ℕ} (hp : 0 < p)
    (hd : 0 < d) (hsmall : 2 * d < p ^ (a + i))
    (hdiv : p ^ (a + i) ∣ d + p ^ a * q) :
    p ^ i ≤ q % p ^ i + q % p ^ i := by
  have hlt : d < p ^ (a + i) := by omega
  have h := Nat.le_mod_add_mod_of_dvd_add_of_not_dvd hdiv
    (fun h => hlt.not_ge (Nat.le_of_dvd hd h))
  rw [Nat.mod_eq_of_lt hlt, pow_add, Nat.mul_mod_mul_left] at h
  rw [pow_add] at hsmall
  have hpos := pow_pos hp a
  by_contra! hn
  have hh := Nat.mul_lt_mul_of_pos_left hn hpos
  rw [Nat.mul_add] at hh
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R2.H1 := by
  intro k t ht m hm p q hp hpk he
  obtain ⟨hlo, hhi⟩ := hm
  let d := t - m
  have hd : 0 < d := by dsimp [d]; omega
  have hdk : d ≤ k := by dsimp [d]; omega
  let a := q.centralBinom.factorization p + 1
  change p ^ a * q = m at he
  have hsum : d + p ^ a * q = t := by rw [he]; dsimp [d]; omega
  have hpower (j : ℕ) (hj : j ≤ 2 * k + 2) : p ^ j ∣ t :=
    (pow_dvd_pow p hj).trans ((pow_dvd_pow_of_dvd
      (Nat.dvd_factorial hp.pos (show p ≤ k + 2 by omega)) _).trans ht)
  have hak : a ≤ k := by
    by_contra! h
    have h1 := hpower (k+1) (by omega)
    have h2 : p ^ (k+1) ∣ p ^ a * q := dvd_mul_of_dvd_left (pow_dvd_pow p h) _
    rw [← hsum] at h1
    have hh := Nat.le_of_dvd hd ((Nat.dvd_add_iff_left h2).mpr h1)
    have hl : k+1 < p ^ (k+1) := Nat.lt_pow_self hp.one_lt
    omega
  let b := Nat.log p (q + q) + k + 3
  have hcard := Nat.factorization_choose' (n := q) (k := q) hp
    (show Nat.log p (q + q) < b by dsimp [b]; omega)
  have hsub : Finset.Icc (k + 2 - a) (k + 1) ⊆
      (Finset.Ico 1 b).filter (fun i => p ^ i ≤ q % p ^ i + q % p ^ i) := by
    intro i hi
    obtain ⟨hil, hir⟩ := Finset.mem_Icc.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, ?_⟩
    apply carry_of_offset (a := a) hp.pos hd
    · have hl : k+1 < p ^ (k+1) := Nat.lt_pow_self hp.one_lt
      have hbound : 2 * d < p ^ (k+2) := by
        rw [pow_succ]
        have := hp.two_le
        nlinarith
      exact hbound.trans_le (Nat.pow_le_pow_right hp.pos (by omega))
    · rw [hsum]
      exact hpower _ (by omega)
  have hh := Finset.card_le_card hsub
  rw [Nat.card_Icc, ← hcard, ← two_mul, ← Nat.centralBinom_eq_two_mul_choose] at hh
  dsimp [a] at *
  omega
