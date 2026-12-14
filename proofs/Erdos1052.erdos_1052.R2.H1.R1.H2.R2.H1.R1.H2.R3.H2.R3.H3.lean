import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R3_H2_R3

open Finset

lemma od_ppe {n : ℕ} (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  Nat.prod_factorization_pow_eq_self hn

lemma od_g_pf (e : ℕ → ℕ) (T : Finset ℕ) : (∀ p ∈ T, p.Prime ∧ e p ≠ 0) →
    (∏ p ∈ T, p ^ e p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    intro hT
    have ⟨hap, he⟩ := hT a (mem_insert_self a T)
    rw [prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ hap.ne_zero)
      (prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT p (mem_insert_of_mem hp)).1.ne_zero),
      Nat.primeFactors_pow _ he, hap.primeFactors, ih fun p hp => hT p (mem_insert_of_mem hp)]
    rfl

lemma od_usum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  have hP : ∀ p ∈ n.primeFactors, p.Prime ∧ n.factorization p ≠ 0 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Finsupp.mem_support_iff.mp (by simpa using hp)⟩
  have hins : {d ∈ Icc 1 n | d ∣ n ∧ d.Coprime (n / d)} =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    rw [Erdos1052.properUnitaryDivisors, ← Ico_insert_right hn, filter_insert,
      if_pos ⟨dvd_rfl, by simp [Nat.div_self hn]⟩]
  rw [prod_one_add, add_comm, ← show ∑ d ∈ insert n (Erdos1052.properUnitaryDivisors n), d = _ from
    sum_insert (by simp [Erdos1052.properUnitaryDivisors]), ← hins]
  refine (sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
    ?_ ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro T hT
    simp only [mem_powerset] at hT ⊢
    have hsd := prod_sdiff (f := fun p => p ^ n.factorization p) hT
    rw [od_ppe hn.ne'] at hsd
    have hapos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
      prod_pos fun p hp => pow_pos (hP p (hT hp)).1.pos _
    have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := Dvd.intro_left _ hsd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hapos, Nat.le_of_dvd hn hdvd⟩, hdvd, ?_⟩
    rw [Nat.div_eq_of_eq_mul_left hapos hsd.symm]
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hq' := mem_sdiff.mp hq
    exact Nat.coprime_pow_primes _ _ (hP p (hT hp)).1 (hP q hq'.1).1 fun h => hq'.2 (h ▸ hp)
  · intro d hd
    simp only [mem_filter] at hd
    exact mem_powerset.mpr (Nat.primeFactors_mono hd.2.1 hn.ne')
  · intro T hT
    simp only [mem_powerset] at hT
    exact od_g_pf _ T fun p hp => hP p (hT hp)
  · intro d hd
    simp only [mem_filter, mem_Icc] at hd
    obtain ⟨⟨hd1, -⟩, hdn, hcop⟩ := hd
    conv_rhs => rw [← od_ppe (n := d) (by omega)]
    refine prod_congr rfl fun p hp => ?_
    conv_lhs => rw [← Nat.mul_div_cancel' hdn]
    rw [Nat.factorization_mul (by omega) (Nat.div_pos (Nat.le_of_dvd hn hdn) hd1).ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (n := n / d) fun h => ?_, add_zero]
    have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h
    rw [hcop.gcd_eq_one] at this
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.mp this)

lemma unitary_product_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n ∧
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  ⟨hn.2, by rw [← od_usum n hn.2, hn.1, two_mul], od_ppe hn.2.ne'⟩

lemma two_mem_primeFactors_of_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  obtain ⟨hpos, hprod, hself⟩ := unitary_product_eq hn
  by_contra h2
  have hfac2 : n.factorization 2 = 0 := by
    by_contra hne
    exact h2 (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne)
  have h2n_fac : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, hfac2]
  have hcard_le : n.primeFactors.card ≤ 1 := by
    have hfac_eq := congrArg (fun m => m.factorization 2) hprod
    have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply, h2n_fac] at hfac_eq
    have hge : n.primeFactors.card ≤
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
      calc n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
        _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
          have hodd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
          have hpow : p ^ n.factorization p % 2 = 1 := by rw [Nat.pow_mod, hodd]; norm_num
          have h2d : 2 ∣ 1 + p ^ n.factorization p := Nat.dvd_of_mod_eq_zero (by omega)
          exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 h2d
    omega
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
  rcases hcases with hc0 | hc1
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc0
    rw [hemp, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    rw [hp_eq, Finset.prod_singleton] at hprod hself
    have hmem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hpp := Nat.prime_of_mem_primeFactors hmem
    have he1 : 1 ≤ n.factorization p := by
      have : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hmem)
      omega
    have hge2 : 2 ≤ p ^ n.factorization p := by
      calc 2 ≤ p := hpp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos he1
    omega


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R3_H2_R3.H3 := by
  intro n hn
  obtain ⟨hpos, hprod, -⟩ := unitary_product_eq hn
  have h2mem := two_mem_primeFactors_of_up hn
  have h2n_fac : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]; omega
  have hfac_eq := congrArg (fun m => m.factorization 2) hprod
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply, h2n_fac,
      ← Finset.add_sum_erase _ _ h2mem] at hfac_eq
  have hsum_le : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤
      n.factorization 2 + 1 := by omega
  set E := n.primeFactors.erase 2
  set Q := E.filter (fun p => n.factorization p = 1 ∧ p % 4 = 3)
  set R := E.filter (fun p => ¬ (n.factorization p = 1 ∧ p % 4 = 3))
  have hQ_eq : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3) = Q := by
    ext p
    simp only [Q, E, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h2, h1⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h2, h1, h3, h4⟩⟩
  rw [hQ_eq]
  have hge1 : ∀ p ∈ E, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hodd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
    have hpow : p ^ n.factorization p % 2 = 1 := by rw [Nat.pow_mod, hodd]; norm_num
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mod_eq_zero (by omega))
  have hge2 : ∀ p ∈ Q, 2 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨_, he1, hp4⟩ := Finset.mem_filter.mp hp
    rw [he1, pow_one]
    have h4d : 2 ^ 2 ∣ 1 + p := Nat.dvd_of_mod_eq_zero (by omega)
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4d
  have hsplit : ∑ p ∈ E, (1 + p ^ n.factorization p).factorization 2 =
      (∑ p ∈ Q, (1 + p ^ n.factorization p).factorization 2) +
      (∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2) :=
    (Finset.sum_filter_add_sum_filter_not E (fun p => n.factorization p = 1 ∧ p % 4 = 3)
      (fun p => (1 + p ^ n.factorization p).factorization 2)).symm
  have hcsplit : Q.card + R.card = E.card := by
    simpa [Q, R] using Finset.sum_filter_add_sum_filter_not E (fun p => n.factorization p = 1 ∧ p % 4 = 3) (fun _ => (1 : ℕ))
  have hs1 : 2 * Q.card ≤ ∑ p ∈ Q, (1 + p ^ n.factorization p).factorization 2 := by
    calc 2 * Q.card = ∑ _p ∈ Q, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ Q, (1 + p ^ n.factorization p).factorization 2 := Finset.sum_le_sum hge2
  have hs2 : R.card ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 := by
    calc R.card = ∑ _p ∈ R, 1 := by simp
      _ ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum (fun p hp => hge1 p (Finset.mem_filter.mp hp).1)
  have hsum_le' : ∑ p ∈ E, (1 + p ^ n.factorization p).factorization 2 ≤ n.factorization 2 + 1 := hsum_le
  omega
