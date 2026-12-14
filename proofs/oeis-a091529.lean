import OMAStatements.S_oeis_a091529

open Filter Topology OMA.S_oeis_a091529

private lemma prod_Icc_one_eq_factorial : ∀ k : ℕ, ∏ i ∈ Finset.Icc 1 k, i = k.factorial
  | 0 => by simp
  | k + 1 => by
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.prod_insert hnot, prod_Icc_one_eq_factorial k, Nat.factorial_succ]

private lemma dvd_term_of_three_mul_le {d n k j : ℕ} (hd : 1 ≤ d) (h3 : 3 * d ≤ n + 1)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    d ∣ (k.factorial / j) * (n - k).factorial := by
  by_cases hnk : d ≤ n - k
  · exact dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) hnk) _
  · have h2d : 2 * d ≤ k := by omega
    have hj_mem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj1, hjk⟩
    have hfac : k.factorial = j * ∏ i ∈ (Finset.Icc 1 k).erase j, i := by
      rw [← prod_Icc_one_eq_factorial k, ← Finset.mul_prod_erase _ _ hj_mem]
    have hdiv : k.factorial / j = ∏ i ∈ (Finset.Icc 1 k).erase j, i := by
      rw [hfac, Nat.mul_div_cancel_left _ (by omega)]
    refine dvd_mul_of_dvd_left ?_ _
    rw [hdiv]
    by_cases hjd : j = d
    · have h2mem : 2 * d ∈ (Finset.Icc 1 k).erase j := by
        rw [Finset.mem_erase, Finset.mem_Icc]
        omega
      exact dvd_trans ⟨2, by ring⟩ (Finset.dvd_prod_of_mem _ h2mem)
    · have hdmem : d ∈ (Finset.Icc 1 k).erase j := by
        rw [Finset.mem_erase, Finset.mem_Icc]
        omega
      exact Finset.dvd_prod_of_mem _ hdmem

private lemma residue_eq_zero_of_two_odd_primes {n p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpq : p ≠ q)
    (hpm : p ∣ n + 1) (hqm : q ∣ n + 1) : residue n = 0 := by
  let m := n + 1
  have hm0 : m ≠ 0 := by positivity
  let e := m.factorization p
  let a := p ^ e
  let b := m / a
  have ha_dvd : a ∣ m := Nat.ordProj_dvd m p
  have hab : a * b = m := Nat.mul_div_cancel' ha_dvd
  have he1 : 1 ≤ e := by
    have hne : e ≠ 0 := by
      intro h0
      have := (hp.dvd_iff_one_le_factorization hm0).mp hpm
      omega
    omega
  have ha3 : 3 ≤ a := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.one_le he1
  have hcop_ab : Nat.Coprime a b := (Nat.coprime_ordCompl hp hm0).pow_left e
  have hq_cop_a : Nat.Coprime q a := by
    refine (hq.coprime_iff_not_dvd.mpr ?_).pow_right e
    intro hqp
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
  have hq_dvd_b : q ∣ b := hq_cop_a.dvd_of_dvd_mul_left (by rwa [hab])
  have hb0 : b ≠ 0 := fun h0 => by rw [h0, mul_zero] at hab; exact hm0 hab.symm
  have hb3 : 3 ≤ b := le_trans hq3 (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hq_dvd_b)
  have h3a : 3 * a ≤ n + 1 := by
    calc 3 * a = a * 3 := by ring
      _ ≤ a * b := Nat.mul_le_mul_left a hb3
      _ = n + 1 := hab
  have h3b : 3 * b ≤ n + 1 := by
    calc 3 * b ≤ a * b := Nat.mul_le_mul_right b ha3
      _ = n + 1 := hab
  have hdvd_a : a ∣ ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k,
      (k.factorial / j) * (n - k).factorial := by
    refine Finset.dvd_sum fun k hk => Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hk hj
    exact dvd_term_of_three_mul_le (by omega) h3a hk.1 hk.2 hj.1 hj.2
  have hdvd_b : b ∣ ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k,
      (k.factorial / j) * (n - k).factorial := by
    refine Finset.dvd_sum fun k hk => Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hk hj
    exact dvd_term_of_three_mul_le (by omega) h3b hk.1 hk.2 hj.1 hj.2
  have hdvd_m : n + 1 ∣ ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k,
      (k.factorial / j) * (n - k).factorial := by
    change m ∣ _
    rw [← hab]
    exact hcop_ab.mul_dvd_of_dvd_of_dvd hdvd_a hdvd_b
  exact Nat.mod_eq_zero_of_dvd hdvd_m

private lemma exists_prime_finset_prod_lt (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ M < p) ∧
      ∏ p ∈ S, (1 - 1 / (p : ℝ)) < ε := by
  let f : ℕ → ℝ := fun p => if p.Prime ∧ 3 ≤ p ∧ M < p then 1 / (p : ℝ) else 0
  have hf_nonneg : ∀ p, 0 ≤ f p := by
    intro p; dsimp [f]; split_ifs <;> positivity
  have hnot_sum : ¬ Summable f := by
    intro hsum
    have hall : Summable (fun p : ℕ => if p.Prime then 1 / (p : ℝ) else 0) := by
      have hfin : Summable (fun p : ℕ =>
          if p.Prime ∧ ¬ (3 ≤ p ∧ M < p) then 1 / (p : ℝ) else 0) := by
        refine summable_of_ne_finset_zero (s := Finset.range (max 3 (M + 1))) ?_
        intro p hp
        rw [Finset.mem_range] at hp
        have hcond : ¬ (p.Prime ∧ ¬ (3 ≤ p ∧ M < p)) := by omega
        exact if_neg hcond
      have hadd := hsum.add hfin
      refine hadd.congr fun p => ?_
      dsimp [f]
      by_cases hp : p.Prime <;> by_cases hcond : 3 ≤ p ∧ M < p <;> simp [hp, hcond]
    have hprimes : Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℕ)) := by
      have := hall.subtype {p : ℕ | p.Prime}
      refine this.congr fun p => ?_
      exact if_pos p.2
    exact Nat.Primes.not_summable_one_div hprimes
  have htend : Tendsto (fun N : ℕ => ∑ p ∈ Finset.range N, f p) atTop atTop :=
    not_summable_iff_tendsto_nat_atTop_of_nonneg hf_nonneg |>.mp hnot_sum
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend (-Real.log ε + 1)).exists
  let S := (Finset.range N).filter (fun p => p.Prime ∧ 3 ≤ p ∧ M < p)
  refine ⟨S, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  have hsum_eq : ∑ p ∈ S, (1 / (p : ℝ)) = ∑ p ∈ Finset.range N, f p := by
    rw [Finset.sum_filter]
  have hprod_le : ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ Real.exp (- ∑ p ∈ S, (1 / (p : ℝ))) := by
    calc ∏ p ∈ S, (1 - 1 / (p : ℝ))
        ≤ ∏ p ∈ S, Real.exp (-(1 / (p : ℝ))) := by
          refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
          · have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2.2.1
            have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
            have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hpR (by positivity)
            linarith
          · linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
      _ = Real.exp (∑ p ∈ S, -(1 / (p : ℝ))) := (Real.exp_sum _ _).symm
      _ = Real.exp (- ∑ p ∈ S, (1 / (p : ℝ))) := by rw [Finset.sum_neg_distrib]
  have hexp_lt : Real.exp (- ∑ p ∈ S, (1 / (p : ℝ))) < ε := by
    rw [hsum_eq]
    calc Real.exp (- ∑ p ∈ Finset.range N, f p)
        < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε
  exact lt_of_le_of_lt hprod_le hexp_lt

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine hp_prime.coprime_iff_not_dvd.mpr ?_
      intro hdvd
      rw [hp_prime.prime.dvd_finsetProd_iff] at hdvd
      rcases hdvd with ⟨q, hqs, hpq⟩
      have heq := (Nat.prime_dvd_prime_iff_eq hp_prime (hs_prime q hqs)).mp hpq
      exact hp (heq ▸ hqs)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hcop,
      Nat.totient_prime hp_prime, ih hs_prime]

private lemma card_coprime_range_mul (P : ℕ) (hP : 0 < P) :
    ∀ Q : ℕ, ((Finset.range (Q * P)).filter (fun m => Nat.Coprime m P)).card = Q * P.totient
  | 0 => by simp
  | Q + 1 => by
    have hsplit : Finset.range ((Q + 1) * P) =
        Finset.range (Q * P) ∪ (Finset.range P).map (addLeftEmbedding (Q * P)) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_map, addLeftEmbedding_apply]
      constructor
      · intro hm
        by_cases h : m < Q * P
        · exact Or.inl h
        · right
          refine ⟨m - Q * P, ?_, by omega⟩
          have : (Q + 1) * P = Q * P + P := by ring
          omega
      · rintro (h | ⟨r, hr, rfl⟩)
        · have : Q * P ≤ (Q + 1) * P := Nat.mul_le_mul_right P (Nat.le_succ Q)
          omega
        · have : (Q + 1) * P = Q * P + P := by ring
          omega
    have hdisj : Disjoint (Finset.range (Q * P))
        ((Finset.range P).map (addLeftEmbedding (Q * P))) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_range] at hm1
      rw [Finset.mem_map] at hm2
      rcases hm2 with ⟨r, _, rfl⟩
      simp only [addLeftEmbedding_apply] at hm1
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      card_coprime_range_mul P hP Q]
    have hblock : (((Finset.range P).map (addLeftEmbedding (Q * P))).filter
        (fun m => Nat.Coprime m P)).card = P.totient := by
      rw [Finset.filter_map, Finset.card_map]
      have hcongr : (Finset.range P).filter (fun r => Nat.Coprime (Q * P + r) P) =
          (Finset.range P).filter (fun r => Nat.Coprime P r) := by
        refine Finset.filter_congr fun r _ => ?_
        rw [mul_comm Q P, Nat.coprime_mul_left_add_left, Nat.coprime_comm]
      change ((Finset.range P).filter (fun r => Nat.Coprime (Q * P + r) P)).card = P.totient
      rw [hcongr]
      rfl
    rw [hblock]
    ring

private lemma card_coprime_Icc_le (P N : ℕ) (hP : 0 < P) :
    (((Finset.Icc 1 N).filter (fun n => Nat.Coprime (n + 1) P)).card : ℝ) ≤
      ((P.totient : ℝ) / (P : ℝ)) * (N + 2 : ℝ) + (P.totient : ℝ) := by
  let Q := (N + 2) / P + 1
  have hle_mul : N + 2 ≤ Q * P := by
    dsimp [Q]
    have := Nat.lt_div_mul_add (a := N + 2) hP
    linarith
  have hcard_le : ((Finset.Icc 1 N).filter (fun n => Nat.Coprime (n + 1) P)).card ≤
      ((Finset.range (Q * P)).filter (fun m => Nat.Coprime m P)).card := by
    refine Finset.card_le_card_of_injOn (fun n => n + 1) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
      exact ⟨by omega, hn.2⟩
    · intro a _ b _ hab
      dsimp only at hab
      omega
  rw [card_coprime_range_mul P hP Q] at hcard_le
  have hnat : (((Finset.Icc 1 N).filter (fun n => Nat.Coprime (n + 1) P)).card : ℝ) ≤
      (Q : ℝ) * (P.totient : ℝ) := by exact_mod_cast hcard_le
  have hdiv : ((N + 2) / P : ℕ) * P ≤ N + 2 := Nat.div_mul_le_self (N + 2) P
  have hdivR : (((N + 2) / P : ℕ) : ℝ) ≤ (N + 2 : ℝ) / (P : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hP : (0 : ℝ) < P)]
    exact_mod_cast hdiv
  have hQ : (Q : ℝ) ≤ (N + 2 : ℝ) / (P : ℝ) + 1 := by
    dsimp [Q]
    push_cast
    linarith
  have htot_nonneg : (0 : ℝ) ≤ (P.totient : ℝ) := Nat.cast_nonneg _
  calc (((Finset.Icc 1 N).filter (fun n => Nat.Coprime (n + 1) P)).card : ℝ)
      ≤ (Q : ℝ) * (P.totient : ℝ) := hnat
    _ ≤ ((N + 2 : ℝ) / (P : ℝ) + 1) * (P.totient : ℝ) :=
      mul_le_mul_of_nonneg_right hQ htot_nonneg
    _ = ((P.totient : ℝ) / (P : ℝ)) * (N + 2 : ℝ) + (P.totient : ℝ) := by ring

theorem OMA.solution : type_of% @OMA.S_oeis_a091529.main := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A, hA_spec, hA_prod⟩ := exists_prime_finset_prod_lt 2 (by linarith : 0 < ε / 3)
  let MA := A.sup id
  obtain ⟨B, hB_spec, hB_prod⟩ := exists_prime_finset_prod_lt MA (by linarith : 0 < ε / 3)
  let PA := ∏ p ∈ A, p
  let PB := ∏ q ∈ B, q
  have hPA_pos : 0 < PA := Finset.prod_pos fun p hp => (hA_spec p hp).1.pos
  have hPB_pos : 0 < PB := Finset.prod_pos fun q hq => (hB_spec q hq).1.pos
  have hPA_ratio : (PA.totient : ℝ) / (PA : ℝ) = ∏ p ∈ A, (1 - 1 / (p : ℝ)) := by
    rw [totient_prod_primes A (fun p hp => (hA_spec p hp).1)]
    push_cast [PA]
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (hA_spec p hp).1.one_le
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hA_spec p hp).1.ne_zero
    rw [Nat.cast_sub hp1, Nat.cast_one]
    field_simp [hp0]
  have hPB_ratio : (PB.totient : ℝ) / (PB : ℝ) = ∏ q ∈ B, (1 - 1 / (q : ℝ)) := by
    rw [totient_prod_primes B (fun q hq => (hB_spec q hq).1)]
    push_cast [PB]
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (hB_spec q hq).1.one_le
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (hB_spec q hq).1.ne_zero
    rw [Nat.cast_sub hq1, Nat.cast_one]
    field_simp [hq0]
  have hsub : ∀ N : ℕ, (Finset.Icc 1 N).filter (fun n => residue n ≠ 0) ⊆
      (Finset.Icc 1 N).filter (fun n => Nat.Coprime (n + 1) PA) ∪
        (Finset.Icc 1 N).filter (fun n => Nat.Coprime (n + 1) PB) := by
    intro N n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hnot
    push Not at hnot
    have hnotA : ¬ Nat.Coprime (n + 1) PA := hnot.1 hn.1
    have hnotB : ¬ Nat.Coprime (n + 1) PB := hnot.2 hn.1
    obtain ⟨p, hp_prime, hpn, hpPA⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnotA
    obtain ⟨q, hq_prime, hqn, hqPB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnotB
    rw [hp_prime.prime.dvd_finsetProd_iff] at hpPA
    rcases hpPA with ⟨p', hp'A, hpp'⟩
    have hp_eq : p = p' := (Nat.prime_dvd_prime_iff_eq hp_prime (hA_spec p' hp'A).1).mp hpp'
    subst hp_eq
    rw [hq_prime.prime.dvd_finsetProd_iff] at hqPB
    rcases hqPB with ⟨q', hq'B, hqq'⟩
    have hq_eq : q = q' := (Nat.prime_dvd_prime_iff_eq hq_prime (hB_spec q' hq'B).1).mp hqq'
    subst hq_eq
    have hpq : p ≠ q := by
      have hp_le : p ≤ MA := Finset.le_sup (f := id) hp'A
      have hq_gt : MA < q := (hB_spec q hq'B).2.2
      omega
    exact hn.2 (residue_eq_zero_of_two_odd_primes hp_prime hq_prime
      (hA_spec p hp'A).2.1 (hB_spec q hq'B).2.1 hpq hpn hqn)
  let C : ℝ := 4 * (ε / 3) + (PA.totient : ℝ) + (PB.totient : ℝ)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 * C / ε)
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (le_max_left _ _) hN
    exact_mod_cast (by omega : 0 < N)
  have hcard_le : (((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ) ≤
      (2 * ε / 3) * (N : ℝ) + C := by
    have h1 : ((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card ≤
        ((Finset.Icc 1 N).filter (fun n => Nat.Coprime (n + 1) PA)).card +
          ((Finset.Icc 1 N).filter (fun n => Nat.Coprime (n + 1) PB)).card :=
      le_trans (Finset.card_le_card (hsub N)) (Finset.card_union_le _ _)
    have h1R : (((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n => Nat.Coprime (n + 1) PA)).card : ℝ) +
          (((Finset.Icc 1 N).filter (fun n => Nat.Coprime (n + 1) PB)).card : ℝ) := by
      exact_mod_cast h1
    have hA_bd := card_coprime_Icc_le PA N hPA_pos
    have hB_bd := card_coprime_Icc_le PB N hPB_pos
    rw [hPA_ratio] at hA_bd
    rw [hPB_ratio] at hB_bd
    have hN2 : (0 : ℝ) ≤ (N + 2 : ℝ) := by positivity
    have hA_bd' : (((Finset.Icc 1 N).filter (fun n => Nat.Coprime (n + 1) PA)).card : ℝ) ≤
        (ε / 3) * (N + 2 : ℝ) + (PA.totient : ℝ) := by
      nlinarith
    have hB_bd' : (((Finset.Icc 1 N).filter (fun n => Nat.Coprime (n + 1) PB)).card : ℝ) ≤
        (ε / 3) * (N + 2 : ℝ) + (PB.totient : ℝ) := by
      nlinarith
    dsimp [C]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rw [div_lt_iff₀ hN_pos]
  have hN_gt : 3 * C / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hCN : C < (ε / 3) * (N : ℝ) := by
    have hmul := (div_lt_iff₀ hε).mp hN_gt
    linarith
  linarith
