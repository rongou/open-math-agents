import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1_H2_R1_H1_R41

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

theorem OMAup_two_adic (n : ℕ) (hup : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ 1 + n.factorization 2 := by
  obtain ⟨hn, h⟩ := OMAup_main n hup
  have h1 : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp' := Finset.mem_erase.mp hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp'.2
    have hodd : Odd p := hpp.odd_of_ne_two hp'.1
    have h2 : Odd (p ^ n.factorization p) := hodd.pow
    exact even_iff_two_dvd.mp (odd_one.add_odd h2)
  have h2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have h3 : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := h ▸ h1.trans h2
  have h4 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : 2 * n ≠ 0)).mp h3
  rw [Nat.factorization_mul (by norm_num) (by omega)] at h4
  simpa [Nat.Prime.factorization_self Nat.prime_two] using h4

theorem OMAn_large (n P : ℕ) (hup : Erdos1052.IsUnitaryPerfect n) (hP : P ∈ n.primeFactors)
    (hmax : ∀ q ∈ n.primeFactors, q ≤ P) :
    P ∣ 2 ^ padicValNat 2 n + 1 ∨ ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r ∧
      P ∣ 1 + r ^ n.factorization r := by
  obtain ⟨hn, h⟩ := OMAup_main n hup
  have hPp : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hPn : P ∣ n := Nat.dvd_of_mem_primeFactors hP
  have hP2n : P ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [h]
    exact Dvd.dvd.mul_left hPn 2
  obtain ⟨q, hq, hPq0⟩ := (Prime.dvd_finset_prod_iff (Nat.Prime.prime hPp) _).1 hP2n
  have hPq : P ∣ 1 + q ^ n.factorization q := hPq0
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  by_cases hq2 : q = 2
  · left
    rw [hq2] at hPq
    rw [← Nat.factorization_def n Nat.prime_two, add_comm]
    exact hPq
  · right
    have hv1 : 1 ≤ n.factorization q :=
      (Nat.Prime.dvd_iff_one_le_factorization hqp hn.ne').1 (Nat.dvd_of_mem_primeFactors hq)
    by_cases hv2 : 2 ≤ n.factorization q
    · exact ⟨q, hq, hq2, hv2, hPq⟩
    · exfalso
      have hv : n.factorization q = 1 := by omega
      rw [hv, pow_one] at hPq
      have hle : P ≤ 1 + q := Nat.le_of_dvd (by omega) hPq
      have hqP := hmax q hq
      have hqodd : Odd q := hqp.odd_of_ne_two hq2
      have hq2le := hqp.two_le
      rcases Nat.lt_or_ge q P with hlt | hge
      · have hPeven : 2 ∣ P := by
          rcases hqodd with ⟨k, hk⟩
          exact ⟨k + 1, by omega⟩
        have hP2 : 2 = P := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hPp).1 hPeven
        omega
      · have hPq' : P = q := by omega
        rw [hPq'] at hPq
        have hq1 : q ∣ 1 := by
          first
            | exact (Nat.dvd_add_iff_left (dvd_refl q)).2 hPq
            | exact (Nat.dvd_add_left (dvd_refl q)).1 hPq
            | exact (Nat.dvd_add_right (dvd_refl q)).1 hPq
        have hq1' := Nat.le_of_dvd (by norm_num) hq1
        omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1_H2_R1_H1_R41.H3 := by
  intro n P h hP hmax
  exact OMAn_large n P h hP hmax
