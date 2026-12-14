import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R1

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R1.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R1.H3.R1
-- Credit: @cristianuibar
-- H2 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- The sum of all unitary divisors of a unitary perfect n equals 2n
(proper unitary divisors sum to n, and n itself is unitary). -/
private lemma unitary_divisors_sum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d = 2 * n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsplit : n.divisors.filter (fun d => d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hdn, _⟩, hcop⟩
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hn.2
      have hdle : d ≤ n := Nat.le_of_dvd hn.2 hdn
      rcases eq_or_lt_of_le hdle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hdpos, hlt⟩, hdn, hcop⟩
    · rintro (rfl | ⟨⟨_, hlt⟩, hdn, hcop⟩)
      · exact ⟨⟨dvd_rfl, hn0⟩, by simp [Nat.div_self hn.2]⟩
      · exact ⟨⟨hdn, hn0⟩, hcop⟩
  have hn_not : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [hsplit, Finset.sum_insert hn_not, hn.1]
  omega

/-- Euler product of unitary sigma equals the sum of unitary divisors. -/
private lemma unitary_prod_eq_sum (n : ℕ) (hn0 : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d := by
  have hbij : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ s, p ^ n.factorization p := by
    have hcomm : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) :=
      Finset.prod_congr rfl fun _ _ => Nat.add_comm 1 _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  rw [hbij]
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p ^ n.factorization p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    have hs' : s ⊆ n.primeFactors := Finset.mem_powerset.mp hs
    have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
      Nat.prod_factorization_pow_eq_self hn0
    have hsplit : (∏ p ∈ s, p ^ n.factorization p) *
        (∏ p ∈ n.primeFactors \ s, p ^ n.factorization p) = n := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hs', hself]
    have hdvd : ∏ p ∈ s, p ^ n.factorization p ∣ n := ⟨_, hsplit.symm⟩
    have hpos : 0 < ∏ p ∈ s, p ^ n.factorization p :=
      Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hs' hp)).pos _
    have hdiv : n / ∏ p ∈ s, p ^ n.factorization p =
        ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p :=
      Nat.div_eq_of_eq_mul_left hpos (by rw [mul_comm]; exact hsplit.symm)
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, ?_⟩
    rw [hdiv]
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hpP := Nat.prime_of_mem_primeFactors (hs' hp)
    have hqP := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hpq : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
    exact ((Nat.coprime_primes hpP hqP).mpr hpq).pow _ _
  · intro s1 hs1 s2 hs2 heq
    have hs1' := Finset.mem_powerset.mp hs1
    have hs2' := Finset.mem_powerset.mp hs2
    ext p
    constructor <;> intro hp
    · have hpP := Nat.prime_of_mem_primeFactors (hs1' hp)
      have hpe : 1 ≤ n.factorization p :=
        (hpP.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors (hs1' hp))
      have hpd : p ∣ ∏ q ∈ s1, q ^ n.factorization q :=
        (dvd_pow_self p (by omega)).trans (Finset.dvd_prod_of_mem _ hp)
      rw [heq] at hpd
      obtain ⟨q, hqs2, hpq⟩ := (Prime.dvd_finsetProd_iff hpP.prime _).mp hpd
      have hqP := Nat.prime_of_mem_primeFactors (hs2' hqs2)
      have := (Nat.prime_dvd_prime_iff_eq hpP hqP).mp (hpP.dvd_of_dvd_pow hpq)
      rwa [this]
    · have hpP := Nat.prime_of_mem_primeFactors (hs2' hp)
      have hpe : 1 ≤ n.factorization p :=
        (hpP.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors (hs2' hp))
      have hpd : p ∣ ∏ q ∈ s2, q ^ n.factorization q :=
        (dvd_pow_self p (by omega)).trans (Finset.dvd_prod_of_mem _ hp)
      rw [← heq] at hpd
      obtain ⟨q, hqs1, hpq⟩ := (Prime.dvd_finsetProd_iff hpP.prime _).mp hpd
      have hqP := Nat.prime_of_mem_primeFactors (hs1' hqs1)
      have := (Nat.prime_dvd_prime_iff_eq hpP hqP).mp (hpP.dvd_of_dvd_pow hpq)
      rwa [this]
  · intro d hd
    obtain ⟨hdv, hcop⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hdv
    have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0))
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdn hn0), ?_⟩
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
    refine Finset.prod_congr rfl fun p hp => ?_
    congr 1
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpnd : ¬ p ∣ n / d := fun h => hpP.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hnd0 : n / d ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact hn0 hmul.symm
    have hfac := congrArg (fun m => m.factorization p) hmul
    rw [Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero] at hfac
    exact hfac.symm

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R1.H2 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  rw [unitary_prod_eq_sum n hn0, unitary_divisors_sum hn]
