import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2

namespace OMA.Aux470

lemma pt (p : ℕ) : 55 * p ^ 20 ≤ (p + 1) ^ 21 := by
  rcases Nat.lt_or_ge p 55 with h | h
  · interval_cases p <;> norm_num
  · calc 55 * p ^ 20 ≤ p * p ^ 20 := Nat.mul_le_mul_right _ h
      _ = p ^ 21 := by ring
      _ ≤ (p + 1) ^ 21 := Nat.pow_le_pow_left (Nat.le_succ p) 21

lemma geom3 (k : ℕ) : 2 * (∑ i ∈ Finset.range k, 3 ^ i) + 1 = 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma pp_le (p j : ℕ) : p ^ (j + 1) * (p + 1) ≤ (∑ i ∈ Finset.range (j + 1 + 1), p ^ i) * p := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
  generalize ∑ i ∈ Finset.range j, p ^ i = S
  generalize p ^ j = x
  have h : (S + x + x * p) * p = S * p + x * p * (p + 1) := by ring
  rw [h]; exact Nat.le_add_left _ _

lemma sig_lb (m : ℕ) (hm : m ≠ 0) :
    m * ∏ p ∈ m.primeFactors, (p + 1) ≤ (∑ i ∈ m.divisors, i) * ∏ p ∈ m.primeFactors, p := by
  have h1 : (∑ i ∈ m.divisors, i) =
      ∏ p ∈ m.primeFactors, (∑ i ∈ (p ^ m.factorization p).divisors, i) := by
    have := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma hm
    simp only [ArithmeticFunction.sigma_one_apply] at this
    rw [this, Finsupp.prod, Nat.support_factorization]
  have h2 : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
    conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hm]
    rw [Finsupp.prod, Nat.support_factorization]
  calc m * ∏ p ∈ m.primeFactors, (p + 1)
      = (∏ p ∈ m.primeFactors, p ^ m.factorization p) * ∏ p ∈ m.primeFactors, (p + 1) := by
        rw [h2]
    _ = ∏ p ∈ m.primeFactors, (p ^ m.factorization p * (p + 1)) := (Finset.prod_mul_distrib).symm
    _ ≤ ∏ p ∈ m.primeFactors, ((∑ i ∈ (p ^ m.factorization p).divisors, i) * p) := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpos : 0 < m.factorization p :=
          hpp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)
        obtain ⟨j, hj⟩ : ∃ j, m.factorization p = j + 1 := ⟨m.factorization p - 1, by omega⟩
        rw [hj]
        have h' : ∑ i ∈ (p ^ (j + 1)).divisors, i = ∑ i ∈ Finset.range (j + 1 + 1), p ^ i :=
          Nat.sum_divisors_prime_pow hpp
        rw [h']
        exact pp_le p j
    _ = (∑ i ∈ m.divisors, i) * ∏ p ∈ m.primeFactors, p := by
        rw [Finset.prod_mul_distrib, h1]

lemma key (A B : ℕ) (hAB : 55 ^ 8 * B ^ 20 ≤ A ^ 21) (hB : B * 3 ^ 22 < 10 ^ 21) :
    41841412812 * B ≤ A * 31381059608 := by
  by_contra hlt
  push_neg at hlt
  have h1 : (A * 31381059608) ^ 21 < (41841412812 * B) ^ 21 :=
    Nat.pow_lt_pow_left hlt (by norm_num)
  have e1 : (A * 31381059608) ^ 21 = A ^ 21 * 31381059608 ^ 21 := mul_pow _ _ _
  have e2 : (41841412812 * B) ^ 21 = 41841412812 ^ 21 * B ^ 21 := mul_pow _ _ _
  rw [e1, e2] at h1
  have h3 : 55 ^ 8 * 31381059608 ^ 21 * B ^ 20 < 41841412812 ^ 21 * B * B ^ 20 := by
    calc 55 ^ 8 * 31381059608 ^ 21 * B ^ 20 = 55 ^ 8 * B ^ 20 * 31381059608 ^ 21 := by ring
      _ ≤ A ^ 21 * 31381059608 ^ 21 := Nat.mul_le_mul_right _ hAB
      _ < 41841412812 ^ 21 * B ^ 21 := h1
      _ = 41841412812 ^ 21 * B * B ^ 20 := by ring
  have h4 := Nat.lt_of_mul_lt_mul_right h3
  have h5 : 41841412812 ^ 21 * B * 3 ^ 22 < 41841412812 ^ 21 * 10 ^ 21 := by
    rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hB (by positivity)
  have h6 : 55 ^ 8 * 31381059608 ^ 21 * 3 ^ 22 < 41841412812 ^ 21 * 10 ^ 21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ h4.le) h5
  norm_num at h6

end OMA.Aux470

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2.H1 := by
  intro n hn ho _ha hprim _h3 hc h22
  exfalso
  have hn0 : n ≠ 0 := ho.pos.ne'
  have hnm : 3 ^ n.factorization 3 * (n / 3 ^ n.factorization 3) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 3
  have hm3 : ¬ 3 ∣ n / 3 ^ n.factorization 3 := Nat.not_dvd_ordCompl Nat.prime_three hn0
  generalize n / 3 ^ n.factorization 3 = m at hnm hm3
  generalize n.factorization 3 = a at hnm h22
  obtain ⟨t, rfl⟩ : ∃ t, a = t + 22 := ⟨a - 22, by omega⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hnm
    exact hn0 hnm.symm
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  have hX : 0 < 3 ^ (t + 21) * m := Nat.mul_pos (by positivity) hmpos
  have hnd : n = (3 ^ (t + 21) * m) * 3 := by rw [← hnm]; ring
  have hdmem : 3 ^ (t + 21) * m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨⟨3, hnd⟩, by omega⟩
  have hdef : ∑ i ∈ (3 ^ (t + 21) * m).properDivisors, i < 3 ^ (t + 21) * m := hprim _ hdmem
  have hcop : Nat.Coprime (3 ^ (t + 21)) m :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hm3)
  have hmul : ∑ i ∈ (3 ^ (t + 21) * m).divisors, i =
      (∑ i ∈ (3 ^ (t + 21)).divisors, i) * ∑ i ∈ m.divisors, i := by
    have := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
    simp only [ArithmeticFunction.sigma_one_apply] at this
    exact this
  have hsd := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 3 ^ (t + 21) * m)
  have hlt : (∑ i ∈ (3 ^ (t + 21)).divisors, i) * (∑ i ∈ m.divisors, i)
      < 2 * (3 ^ (t + 21) * m) := by
    rw [← hmul]; omega
  have h3s : ∑ i ∈ (3 ^ (t + 21)).divisors, i = ∑ i ∈ Finset.range (t + 21 + 1), 3 ^ i :=
    Nat.sum_divisors_prime_pow Nat.prime_three
  have hg := OMA.Aux470.geom3 (t + 21 + 1)
  rw [← h3s] at hg
  have hsm := OMA.Aux470.sig_lb m hm0
  have hBpos : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hBm : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd hmpos (Nat.prod_primeFactors_dvd m)
  have hcard : 8 ≤ m.primeFactors.card := by
    have h1 := Finset.card_union_le (3 ^ (t + 22)).primeFactors m.primeFactors
    have hpf : (3 ^ (t + 22) * m).primeFactors = (3 ^ (t + 22)).primeFactors ∪ m.primeFactors :=
      Nat.primeFactors_mul (by positivity) hm0
    have hp3 : (3 ^ (t + 22)).primeFactors = {3} :=
      Nat.primeFactors_prime_pow (by omega) Nat.prime_three
    rw [← hpf, hnm, hc, hp3, Finset.card_singleton] at h1
    omega
  have hAB : 55 ^ 8 * (∏ p ∈ m.primeFactors, p) ^ 20 ≤ (∏ p ∈ m.primeFactors, (p + 1)) ^ 21 := by
    calc 55 ^ 8 * (∏ p ∈ m.primeFactors, p) ^ 20
        ≤ 55 ^ m.primeFactors.card * (∏ p ∈ m.primeFactors, p) ^ 20 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hcard)
      _ = ∏ p ∈ m.primeFactors, (55 * p ^ 20) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow]
      _ ≤ ∏ p ∈ m.primeFactors, (p + 1) ^ 21 :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => OMA.Aux470.pt p)
      _ = (∏ p ∈ m.primeFactors, (p + 1)) ^ 21 := Finset.prod_pow _ _ _
  have hm22 : m * 3 ^ 22 < 10 ^ 21 := by
    have h' : 3 ^ 22 ≤ 3 ^ (t + 22) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc m * 3 ^ 22 ≤ m * 3 ^ (t + 22) := Nat.mul_le_mul_left _ h'
      _ = n := by rw [← hnm, mul_comm]
      _ < 10 ^ 21 := hn
  have hBb : (∏ p ∈ m.primeFactors, p) * 3 ^ 22 < 10 ^ 21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hBm) hm22
  have hk := OMA.Aux470.key _ _ hAB hBb
  generalize ∏ p ∈ m.primeFactors, (p + 1) = A at hk hsm
  generalize ∏ p ∈ m.primeFactors, p = B at hk hsm hBpos
  generalize ∑ i ∈ (3 ^ (t + 21)).divisors, i = s3 at hlt hg
  generalize ∑ i ∈ m.divisors, i = sm at hlt hsm
  have e1 : 3 ^ (t + 21) = 3 ^ t * 10460353203 := by rw [pow_add]; norm_num
  have e2 : 3 ^ (t + 21 + 1) = 3 ^ t * 31381059609 := by
    rw [show t + 21 + 1 = t + 22 by ring, pow_add]; norm_num
  rw [e1] at hlt
  rw [e2] at hg
  have hXpos : 0 < 3 ^ t := by positivity
  generalize 3 ^ t = X at hlt hg hXpos
  have F12 : (s3 * m * 41841412812) * B ≤ (s3 * sm * 31381059608) * B := by
    have F1 := Nat.mul_le_mul_left (s3 * 31381059608) hsm
    have F2 := Nat.mul_le_mul_left (s3 * m) hk
    calc s3 * m * 41841412812 * B = s3 * m * (41841412812 * B) := by ring
      _ ≤ s3 * m * (A * 31381059608) := F2
      _ = s3 * 31381059608 * (m * A) := by ring
      _ ≤ s3 * 31381059608 * (sm * B) := F1
      _ = s3 * sm * 31381059608 * B := by ring
  have F3 := Nat.le_of_mul_le_mul_right F12 hBpos
  have hgm : 2 * (s3 * m) + m = 31381059609 * (X * m) := by
    calc 2 * (s3 * m) + m = (2 * s3 + 1) * m := by ring
      _ = (X * 31381059609) * m := by rw [hg]
      _ = 31381059609 * (X * m) := by ring
  have hXm : m ≤ X * m := Nat.le_mul_of_pos_left _ hXpos
  linarith
