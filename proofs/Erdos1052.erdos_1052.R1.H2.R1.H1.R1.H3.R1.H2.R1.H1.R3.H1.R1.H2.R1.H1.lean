import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H2_R1

theorem OMA.aux_prod_all (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

theorem OMA.aux_split (n : ℕ) (hn : n ≠ 0) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p) * (∏ p ∈ T, p ^ n.factorization p) = n := by
  rw [Finset.prod_sdiff hT]
  exact OMA.aux_prod_all n hn

theorem OMA.aux_cop (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    Nat.Coprime (∏ p ∈ T, p ^ n.factorization p)
      (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hT hp)
  have hqq : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
  have hne : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hpp hqq).mpr hne)

theorem OMA.aux_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hd, _⟩
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hT hp)
    have : q = p := (Nat.prime_dvd_prime_iff_eq hq hpp).mp (hq.dvd_of_dvd_pow hqp)
    rw [this]; exact hp
  · intro hq
    have hqq : q.Prime := Nat.prime_of_mem_primeFactors (hT hq)
    have hpos : 0 < n.factorization q :=
      hqq.factorization_pos_of_dvd (Nat.mem_primeFactors.mp (hT hq)).2.2
        (Nat.dvd_of_mem_primeFactors (hT hq))
    refine ⟨hqq, ?_, ?_⟩
    · exact (dvd_pow_self q hpos.ne').trans (Finset.dvd_prod_of_mem _ hq)
    · exact Finset.prod_ne_zero_iff.mpr
        (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hT hp)).ne_zero)

theorem OMA.aux_back (n d : ℕ) (hn : n ≠ 0) (hd : d ∣ n) (hc : d.Coprime (n / d)) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  have hd0 : d ≠ 0 := fun h => hn (by rw [h] at hd; exact Nat.eq_zero_of_zero_dvd hd)
  have hq0 : n / d ≠ 0 := by
    intro h
    have := Nat.div_mul_cancel hd
    rw [h] at this; omega
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have key : ∀ p ∈ d.primeFactors, p ^ n.factorization p = p ^ d.factorization p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h
      have h1 : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hpd h
      rw [hc] at h1
      exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
    have e : n.factorization p = d.factorization p + (n / d).factorization p := by
      conv_lhs => rw [hmul]
      rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply]
    rw [e, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  rw [Finset.prod_congr rfl key]
  exact OMA.aux_prod_all d hd0

theorem OMA.aux_total (n : ℕ) (hn : 0 < n) :
    ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, p ^ n.factorization p =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
  have hn0 : n ≠ 0 := hn.ne'
  refine Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
    have hs := OMA.aux_split n hn0 T hT'
    have hpos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
        (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hT' hp)).ne_zero))
    have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := ⟨_, by rw [mul_comm]; exact hs.symm⟩
    have hdiv : n / (∏ p ∈ T, p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
      Nat.div_eq_of_eq_mul_left hpos hs.symm
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hpos, Nat.le_of_dvd hn hdvd⟩, hdvd, ?_⟩
    rw [hdiv]
    exact OMA.aux_cop n T hT'
  · intro d hd
    rw [Finset.mem_filter] at hd
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hd.2.1 hn0)
  · intro T hT
    exact OMA.aux_pf_prod n T (Finset.mem_powerset.mp hT)
  · intro d hd
    rw [Finset.mem_filter] at hd
    exact OMA.aux_back n d hn0 hd.2.1 hd.2.2
  · intro T _
    rfl

theorem OMA.aux_sum_proper (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d =
      ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n := by
  have h1 : (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      rcases Nat.lt_or_eq_of_le h2 with h | h
      · exact Or.inr ⟨⟨h1, h⟩, h3, h4⟩
      · exact Or.inl h
    · rintro (h | ⟨⟨h1, h2⟩, h3, h4⟩)
      · subst h
        refine ⟨⟨hn, le_rfl⟩, dvd_rfl, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right d
      · exact ⟨⟨h1, h2.le⟩, h3, h4⟩
  have h2 : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [h1, Finset.sum_insert h2, add_comm]

theorem OMA.aux_e7 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  intro n ⟨hsum, hn⟩
  rw [Finset.prod_one_add, OMA.aux_total n hn, OMA.aux_sum_proper n hn, hsum]
  ring

theorem OMA.aux_main : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  intro n h
  refine ⟨h.2, ?_⟩
  rw [← OMA.aux_e7 n h]
  exact Finset.prod_congr rfl (fun p _ => add_comm _ _)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H2_R1.H1 := OMA.aux_main
