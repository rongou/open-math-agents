import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2_H3_R3_H3_R41

theorem OMAup_mem (n : ℕ) (hn : 0 < n) (d : ℕ) :
    d ∈ insert n (Erdos1052.properUnitaryDivisors n) ↔ d ∣ n ∧ d.Coprime (n / d) := by
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · exact ⟨dvd_rfl, by rw [Nat.div_self hn]; exact Nat.coprime_one_right _⟩
    · exact h
  · rintro ⟨hd, hc⟩
    have hle : d ≤ n := Nat.le_of_dvd hn hd
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    rcases Nat.lt_or_ge d n with h | h
    · exact Or.inr ⟨⟨hpos, h⟩, hd, hc⟩
    · exact Or.inl (le_antisymm hle h)

theorem OMAup_B (n : ℕ) (hn : 0 < n) (d : ℕ) (hd : d ∣ n) (hc : d.Coprime (n / d)) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd hn).ne'
  have hq0 : n / d ≠ 0 := by
    intro h
    have := Nat.div_mul_cancel hd
    rw [h, zero_mul] at this
    omega
  have key : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
    intro p hp
    have h1 : n.factorization p = (d * (n / d)).factorization p := by
      rw [Nat.mul_div_cancel' hd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply] at h1
    have h2 : (n / d).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpd
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hg : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpd
      rw [Nat.Coprime.gcd_eq_one hc] at hg
      exact hp'.one_lt.ne' (Nat.dvd_one.mp hg)
    omega
  rw [Finset.prod_congr rfl (fun p hp => by rw [key p hp])]
  have := Nat.prod_factorization_pow_eq_self hd0
  rwa [Finsupp.prod, Nat.support_factorization] at this

theorem OMAup_C (n : ℕ) (hn : 0 < n) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∣ n ∧
      (∏ p ∈ S, p ^ n.factorization p).Coprime (n / ∏ p ∈ S, p ^ n.factorization p) := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have := Nat.prod_factorization_pow_eq_self hn.ne'
    rwa [Finsupp.prod, Nat.support_factorization] at this
  have hsplit : (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) *
      (∏ p ∈ S, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hS, hprod]
  have hdpos : 0 < ∏ p ∈ S, p ^ n.factorization p :=
    Finset.prod_pos (fun p hp => pow_pos (Nat.pos_of_mem_primeFactors (hS hp)) _)
  have hdiv : n / (∏ p ∈ S, p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p :=
    Nat.div_eq_of_eq_mul_left hdpos hsplit.symm
  refine ⟨Dvd.intro_left _ hsplit, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  have hpp := Nat.prime_of_mem_primeFactors (hS hp)
  have hqq := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
  have hne : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hpp hqq).mpr hne)

theorem OMAup_A (n : ℕ) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : s ⊆ n.primeFactors := fun q hq => hS (Finset.mem_insert_of_mem hq)
    obtain ⟨hap, hdvd, hn0⟩ := Nat.mem_primeFactors.mp (hS (Finset.mem_insert_self a s))
    have hk : n.factorization a ≠ 0 := (hap.factorization_pos_of_dvd hn0 hdvd).ne'
    rw [Finset.prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ hap.ne_zero)
      (Finset.prod_ne_zero_iff.mpr (fun p hp =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs hp)).ne_zero)),
      Nat.primeFactors_prime_pow hk hap, ih hs]
    exact (Finset.insert_eq a s).symm

theorem OMAup_main (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hsum, hn⟩ := h
  refine ⟨hn, ?_⟩
  rw [Finset.prod_one_add]
  have hbij : ∑ t ∈ n.primeFactors.powerset, ∏ p ∈ t, p ^ n.factorization p =
      ∑ d ∈ insert n (Erdos1052.properUnitaryDivisors n), d := by
    refine Finset.sum_bij' (fun t _ => ∏ p ∈ t, p ^ n.factorization p)
      (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      exact (OMAup_mem n hn _).mpr (OMAup_C n hn t (Finset.mem_powerset.mp ht))
    · intro d hd
      have := (OMAup_mem n hn d).mp hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono this.1 hn.ne')
    · intro t ht
      exact OMAup_A n t (Finset.mem_powerset.mp ht)
    · intro d hd
      have := (OMAup_mem n hn d).mp hd
      exact OMAup_B n hn d this.1 this.2
    · intro t ht; rfl
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [hbij, Finset.sum_insert hnot, hsum, two_mul]

theorem OMAn_small (n p : ℕ) (hup : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hp2 : p ≠ 2) (hmin : ∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q)
    (hv : n.factorization p = 1) : ∃ c : ℕ, p + 1 = 2 ^ c := by
  obtain ⟨hn, h⟩ := OMAup_main n hup
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hd : 1 + p ∣ 2 * n := by
    have hh : 1 + p ^ n.factorization p ∣
        ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
      Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rw [hv, pow_one, h] at hh
    exact hh
  refine ⟨(p + 1).factorization 2, ?_⟩
  have hsplit : 2 ^ (p + 1).factorization 2 * ((p + 1) / 2 ^ (p + 1).factorization 2) =
      p + 1 := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  by_contra hne
  have hm1 : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hsplit
    exact hne hsplit.symm
  obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm1
  have hrodd : r ≠ 2 := by
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : p + 1 ≠ 0) hrm
  have hrp1 : r ∣ p + 1 := by
    rw [← hsplit]
    exact Dvd.dvd.mul_left hrm _
  have hr2n : r ∣ 2 * n := by
    have hh : r ∣ 1 + p := by rwa [add_comm] at hrp1
    exact hh.trans hd
  have hrn : r ∣ n := by
    rcases (Nat.Prime.dvd_mul hr).1 hr2n with h2 | hn'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h2) hrodd
    · exact hn'
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hr, hrn, hn.ne'⟩
  have hpr : p ≤ r := hmin r hrmem hrodd
  have hpodd : Odd p := hpp.odd_of_ne_two hp2
  have h2dvd : 2 ∣ p + 1 := by
    rcases hpodd with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  have hc1 : 1 ≤ (p + 1).factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).1 h2dvd
  have hpow : 2 ≤ 2 ^ (p + 1).factorization 2 := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (p + 1).factorization 2 := Nat.pow_le_pow_right (by norm_num) hc1
  have hmpos : 0 < (p + 1) / 2 ^ (p + 1).factorization 2 := by
    rcases Nat.eq_zero_or_pos ((p + 1) / 2 ^ (p + 1).factorization 2) with h0 | h0
    · rw [h0, mul_zero] at hsplit
      omega
    · exact h0
  have hrle : r ≤ (p + 1) / 2 ^ (p + 1).factorization 2 := Nat.le_of_dvd hmpos hrm
  have h2m : 2 * ((p + 1) / 2 ^ (p + 1).factorization 2) ≤ p + 1 := by
    calc 2 * ((p + 1) / 2 ^ (p + 1).factorization 2)
        ≤ 2 ^ (p + 1).factorization 2 * ((p + 1) / 2 ^ (p + 1).factorization 2) :=
          Nat.mul_le_mul_right _ hpow
      _ = p + 1 := hsplit
  have hp3 : 2 ≤ p := hpp.two_le
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2_H3_R3_H3_R41.H2 := by
  intro n p h hp hp2 hmin hv
  exact OMAn_small n p h hp hp2 hmin hv
