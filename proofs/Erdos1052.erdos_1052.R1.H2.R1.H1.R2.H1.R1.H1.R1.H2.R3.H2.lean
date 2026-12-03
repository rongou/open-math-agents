import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R1.H2.R3.H2
-- σ*(n) = ∏ (1 + p^e) = 2n で、因子 1 + 2^a は奇数なので、2n = 2^(a+1) · (n / 2^a) の奇数部分 n / 2^a を割る。

open OMA.R_Erdos1052_erdos_1052_R1

-- 奇数の unitary perfect number は存在しない：奇素因数の個数が 1 以下になり、n = q^e で 1 + q^e = 2 q^e となって矛盾。
private lemma even_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 1 ≤ padicValNat 2 n := by
  have hpos := hn.2
  by_contra h0
  have h2 : ¬ 2 ∣ n := fun hd => by
    have := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp hd
    rw [Nat.factorization_def n Nat.prime_two] at this; omega
  have hflt : n.primeFactors.filter (· ≠ 2) = n.primeFactors :=
    Finset.filter_eq_self.mpr fun p hp hp2 => absurd (hp2 ▸ Nat.dvd_of_mem_primeFactors hp) h2
  have hc := card_odd_primeFactors_le hn
  rw [hflt, Nat.eq_zero_of_not_pos h0] at hc
  have hne1 : n ≠ 1 := by
    rintro rfl; simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  have hc1 : n.primeFactors.card = 1 :=
    le_antisymm hc (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega)))
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc1
  have hbal := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hpos.ne'
  rw [hq, Finset.prod_singleton] at hbal hself; omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R3.H2 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha := even_up hn
  set a := n.factorization 2 with ha_def
  refine ⟨by omega, ?_⟩
  have h2m : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  -- 1 + 2^a は積 ∏ (1 + p^e) = 2n の因子
  have hdvd2n : 2 ^ a + 1 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase _ _ h2m, add_comm]
    exact dvd_mul_right _ _
  -- n = 2^a · (n / 2^a)
  have hsplit : 2 * n = 2 ^ (a + 1) * (n / 2 ^ a) := by
    rw [pow_succ, mul_comm (2 ^ a) 2, mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)]
  rw [hsplit] at hdvd2n
  -- 1 + 2^a は奇数なので 2^(a+1) と互いに素
  have hodd : Odd (2 ^ a + 1) := by
    have : Even (2 ^ a) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    exact this.add_one
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
  exact hcop.dvd_of_dvd_mul_left hdvd2n
