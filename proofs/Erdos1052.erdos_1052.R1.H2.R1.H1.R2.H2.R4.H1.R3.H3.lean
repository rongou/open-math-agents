import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R3

/-! Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R4.H2.R3.H3`. -/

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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R3.H3 := by
  intro n hn q hq
  have hqmem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    unitary_prod_eq_two_mul hn
  have hsplit : (1 + q ^ n.factorization q) *
      ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) = 2 * n := by
    rw [Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) hqmem, hprod]
  have hqdvd : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
  have h2n : 2 * n = q ^ n.factorization q * (2 * (n / q ^ n.factorization q)) := by
    calc
      2 * n = 2 * (q ^ n.factorization q * (n / q ^ n.factorization q)) := by
        rw [Nat.mul_div_cancel' hqdvd]
      _ = q ^ n.factorization q * (2 * (n / q ^ n.factorization q)) := by ring
  rw [h2n] at hsplit
  have hcop : (q ^ n.factorization q).Coprime (1 + q ^ n.factorization q) := by
    rw [add_comm]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  constructor
  · exact hcop.dvd_of_dvd_mul_left ⟨2 * (n / q ^ n.factorization q), hsplit⟩
  · exact hcop.symm.dvd_of_dvd_mul_left
      ⟨∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p), hsplit.symm⟩
