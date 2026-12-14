import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R3_H3_R2

/-! Proof of `Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R1.H2.R3.H1`. -/

-- Credit: @Lexovian

private lemma unitary_prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  set U : Finset ℕ := n.divisors.filter (fun d => d.Coprime (n / d))
  have hmem_n : n ∈ U := by
    simp [U, Nat.mem_divisors, hn0, Nat.div_self hpos]
  have hproper : Erdos1052.properUnitaryDivisors n = U.erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, U, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_Ico, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, hdlt⟩, hdvd, hcop⟩
      exact ⟨hdlt.ne, ⟨hdvd, hn0⟩, hcop⟩
    · rintro ⟨hdne, ⟨hdvd, _⟩, hcop⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hpos, lt_of_le_of_ne (Nat.le_of_dvd hpos hdvd) hdne⟩,
        hdvd, hcop⟩
  have hsumU : ∑ d ∈ U, d = 2 * n := by
    have h1 := Finset.add_sum_erase U (fun d => d) hmem_n
    rw [← hproper, hn.1] at h1
    omega
  let f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p ^ n.factorization p
  have hf_mem : ∀ S ∈ n.primeFactors.powerset, f S ∈ U := by
    intro S hS
    have hSsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hfac : f S * f (n.primeFactors \ S) = n := by
      dsimp only [f]
      rw [mul_comm, Finset.prod_sdiff hSsub]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hdvd : f S ∣ n := ⟨f (n.primeFactors \ S), hfac.symm⟩
    have hfpos : 0 < f S := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hSsub hp)).pos _
    have hdiv : n / f S = f (n.primeFactors \ S) := by
      conv_lhs => rw [← hfac]
      exact Nat.mul_div_cancel_left _ hfpos
    have hcop : (f S).Coprime (n / f S) := by
      rw [hdiv]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hp' := Nat.prime_of_mem_primeFactors (hSsub hp)
      have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
      have hne : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
      exact ((hp'.coprime_iff_not_dvd).mpr fun h => hne ((hq'.dvd_iff_eq hp'.ne_one).mp h).symm).pow _ _
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, hcop⟩
  have hf_pf : ∀ S, S ⊆ n.primeFactors → (f S).primeFactors = S := by
    intro S hS
    ext p
    have hf0 : f S ≠ 0 := (Finset.prod_pos fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors (hS hq)).pos _).ne'
    simp only [Nat.mem_primeFactors, ne_eq, hf0, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      obtain ⟨q, hqS, hq⟩ := hp.prime.exists_mem_finset_dvd hdvd
      have hqp : p ∣ q := hp.dvd_of_dvd_pow hq
      have hqprime := Nat.prime_of_mem_primeFactors (hS hqS)
      exact ((hqprime.dvd_iff_eq hp.ne_one).mp hqp) ▸ hqS
    · intro hpS
      have hp := Nat.prime_of_mem_primeFactors (hS hpS)
      have hpos_e : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp hn0
        (Nat.dvd_of_mem_primeFactors (hS hpS))
      exact ⟨hp, dvd_trans (dvd_pow_self p hpos_e.ne') (Finset.dvd_prod_of_mem _ hpS)⟩
  have hf_inj : ∀ S₁ ∈ n.primeFactors.powerset, ∀ S₂ ∈ n.primeFactors.powerset,
      f S₁ = f S₂ → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ h
    rw [← hf_pf S₁ (Finset.mem_powerset.mp hS₁), ← hf_pf S₂ (Finset.mem_powerset.mp hS₂), h]
  have hf_surj : ∀ d ∈ U, ∃ S ∈ n.primeFactors.powerset, f S = d := by
    intro d hd
    simp only [U, Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdvd, _⟩, hcop⟩
    have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdvd hpos)
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn0), ?_⟩
    dsimp only [f]
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hq0 : n / d ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact hn0 hmul.symm
    have hcongr : ∀ p ∈ d.primeFactors, p ^ n.factorization p = p ^ d.factorization p := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpnd : ¬ p ∣ n / d := fun h => hp'.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
      have hfeq : n.factorization p = d.factorization p := by
        rw [← hmul, Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero]
      rw [hfeq]
    rw [Finset.prod_congr rfl hcongr]
    exact Nat.prod_factorization_pow_eq_self hd0
  have hbij : ∑ S ∈ n.primeFactors.powerset, f S = ∑ d ∈ U, d :=
    Finset.sum_nbij f hf_mem hf_inj hf_surj (fun _ _ => rfl)
  rw [← hsumU, ← hbij]
  have hpoa := Finset.prod_one_add (s := n.primeFactors) (f := fun p => p ^ n.factorization p)
  simpa [f, add_comm] using hpoa

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R3_H3_R2.H1 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    unitary_prod_eq_two_mul hn
  have h2dvd : 2 ∣ n := by
    by_contra hodd
    have hne1 : n ≠ 1 := by intro h1; rw [h1] at hprod; simp at hprod
    obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < n)
    have hqprime := Nat.prime_of_mem_primeFactors hq
    have hqodd : Odd q := hqprime.odd_of_ne_two (fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hq))
    have h2_fac : 2 ∣ 1 + q ^ n.factorization q := by
      obtain ⟨k, hk⟩ := hqodd.pow (n := n.factorization q)
      exact ⟨k + 1, by omega⟩
    have hcard_ge2 : ∃ q2 ∈ n.primeFactors, q2 ≠ q := by
      by_contra hno
      push Not at hno
      have hpf_eq : n.primeFactors = {q} := by
        ext p
        simp only [Finset.mem_singleton]
        exact ⟨fun hp => hno p hp, fun hp => hp ▸ hq⟩
      rw [hpf_eq, Finset.prod_singleton] at hprod
      have hneq : n = q ^ n.factorization q := by
        have hself := Nat.prod_factorization_pow_eq_self hn0
        rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton] at hself
        exact hself.symm
      have hqpow : 1 < q ^ n.factorization q := by
        have := hqprime.one_lt
        have he : 0 < n.factorization q :=
          Nat.Prime.factorization_pos_of_dvd hqprime hn0 (Nat.dvd_of_mem_primeFactors hq)
        exact one_lt_pow₀ this he.ne'
      linarith
    obtain ⟨q2, hq2, hq2ne⟩ := hcard_ge2
    have hq2prime := Nat.prime_of_mem_primeFactors hq2
    have hq2odd : Odd q2 := hq2prime.odd_of_ne_two (fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hq2))
    have h2_fac2 : 2 ∣ 1 + q2 ^ n.factorization q2 := by
      obtain ⟨k, hk⟩ := hq2odd.pow (n := n.factorization q2)
      exact ⟨k + 1, by omega⟩
    have hsub : ({q, q2} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h4_prod : 4 ∣ 2 * n := by
      rw [← hprod]
      have hmul4 : 4 ∣ (1 + q ^ n.factorization q) * (1 + q2 ^ n.factorization q2) :=
        mul_dvd_mul h2_fac h2_fac2
      have hpair : (1 + q ^ n.factorization q) * (1 + q2 ^ n.factorization q2) =
          ∏ p ∈ ({q, q2} : Finset ℕ), (1 + p ^ n.factorization p) :=
        (Finset.prod_pair (f := fun p => 1 + p ^ n.factorization p) hq2ne.symm).symm
      rw [hpair] at hmul4
      exact dvd_trans hmul4 (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    obtain ⟨m, hm⟩ := h4_prod
    exact hodd ⟨m, by omega⟩
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h1le : 1 ≤ padicValNat 2 n := by
    have := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2dvd
    omega
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hq_prod : ∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
    have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
    have hcast_prod : ∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ) = 2 * (n : ℚ) := by
      have := congrArg (fun x : ℕ => (x : ℚ)) hprod
      simpa using this
    have hcast_self : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = (n : ℚ) := by
      have := congrArg (fun x : ℕ => (x : ℚ)) hself
      simpa using this
    have hn_qpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hpos
    have hmul_q : (∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹)) * (n : ℚ) =
        2 * (n : ℚ) := by
      conv_lhs => rw [← hcast_self, ← Finset.prod_mul_distrib]
      have hcongr : ∏ p ∈ n.primeFactors,
          (((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) * ((p : ℚ) ^ n.factorization p)) =
          ∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpp : ((p : ℚ) ^ n.factorization p) ≠ 0 := by
          exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
        rw [add_mul, one_mul, inv_mul_cancel₀ hpp]
        push_cast
        ring
      rw [hcongr, hcast_prod]
    exact mul_right_cancel₀ hn_qpos.ne' hmul_q
  have herase_eq : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_union, R, S, Finset.mem_filter]
    constructor
    · rintro ⟨hp2, hpmem⟩
      by_cases h1 : n.factorization p = 1
      · exact Or.inr ⟨hpmem, hp2, h1⟩
      · exact Or.inl ⟨hpmem, hp2, h1⟩
    · rintro (⟨hpmem, hp2, _⟩ | ⟨hpmem, hp2, _⟩) <;> exact ⟨hp2, hpmem⟩
  have hdisj : Disjoint R S := by
    rw [Finset.disjoint_left]
    intro p hpR hpS
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hS_prod : ∏ p ∈ S, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) =
      ∏ p ∈ S, ((1 : ℚ) + (p : ℚ)⁻¹) :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hbal : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, ((1 : ℚ) + (p : ℚ)⁻¹)) = 2 := by
    have hsp := Finset.mul_prod_erase n.primeFactors
      (fun p => ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹)) h2mem
    rw [hq_prod, herase_eq, Finset.prod_union hdisj, hS_prod, hfac2] at hsp
    rw [mul_assoc]
    exact hsp
  refine ⟨h1le, hbal, ?_⟩
  have h2pow : (2 : ℚ) ≤ (2 : ℚ) ^ padicValNat 2 n := by
    have hnat : 2 ≤ 2 ^ padicValNat 2 n := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by omega) h1le
    exact_mod_cast hnat
  have hinv_le : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 1 / 2 := by
    have := inv_anti₀ (by norm_num : (0 : ℚ) < 2) h2pow
    simpa [one_div] using this
  have hprod_pos : (0 : ℚ) < (∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, ((1 : ℚ) + (p : ℚ)⁻¹)) :=
    mul_pos (Finset.prod_pos fun _ _ => by positivity) (Finset.prod_pos fun _ _ => by positivity)
  have hbal' : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ n.factorization q)⁻¹)) *
        (∏ p ∈ S, ((1 : ℚ) + (p : ℚ)⁻¹))) = 2 := by
    linarith [mul_assoc ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹)
      (∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ n.factorization q)⁻¹))
      (∏ p ∈ S, ((1 : ℚ) + (p : ℚ)⁻¹)), hbal]
  nlinarith
