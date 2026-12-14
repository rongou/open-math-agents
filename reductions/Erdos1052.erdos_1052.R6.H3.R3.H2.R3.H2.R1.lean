import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3_H2_R1

open OMA.R_Erdos1052_erdos_1052_R6_H3_R3

/- Bound the smallest half-order among the deficient seed primes. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    52 ≤ n.factorization 2 → 4 ∣ n.factorization 2 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    (∃ q, q ∈ (1 + 2 ^ n.factorization 2).primeFactors ∧
      q % 24 = 17 ∧ Odd ((1 + 2 ^ n.factorization 2).factorization q) ∧
      (1 + 2 ^ n.factorization 2).factorization q < n.factorization q) →
    ∃ q, (q ∈ (1 + 2 ^ n.factorization 2).primeFactors ∧
      q % 24 = 17 ∧ Odd ((1 + 2 ^ n.factorization 2).factorization q) ∧
      (1 + 2 ^ n.factorization 2).factorization q < n.factorization q) ∧ orderOf (2 : ZMod q) / 2 ≤ D

/- At each fixed half-order, bound the odd multiplier in the exponent. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    52 ≤ n.factorization 2 → 4 ∣ n.factorization 2 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    ∀ q, (q ∈ (1 + 2 ^ n.factorization 2).primeFactors ∧
      q % 24 = 17 ∧ Odd ((1 + 2 ^ n.factorization 2).factorization q) ∧
      (1 + 2 ^ n.factorization 2).factorization q < n.factorization q) →
    orderOf (2 : ZMod q) = 2 * d → n.factorization 2 / d ≤ M

lemma ord_two_dvd_seed {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a)
    (hdvd : p ∣ 2 ^ a + 1) :
    ∃ d : ℕ, orderOf (2 : ZMod p) = 2 * d ∧ d ∣ a ∧ Odd (a / d) ∧
      2 * d ∣ p - 1 ∧ p ∣ 2 ^ d + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd2).symm
  have hpow_neg : (2 : ZMod p) ^ a = -1 := by
    have hz : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at hz
    linear_combination hz
  have hneg_ne : (-1 : ZMod p) ≠ 1 := by
    intro h
    exact h2ne0 (by linear_combination -h)
  have hpow2a : (2 : ZMod p) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hpow_neg]
    norm_num
  set d₀ : ℕ := orderOf (2 : ZMod p)
  have hd₀_dvd_2a : d₀ ∣ 2 * a := orderOf_dvd_of_pow_eq_one hpow2a
  have hd₀_not_dvd_a : ¬ d₀ ∣ a := by
    intro h
    have h1 : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    exact hneg_ne (hpow_neg.symm.trans h1)
  have hd₀_pos : 0 < d₀ := Nat.pos_of_dvd_of_pos hd₀_dvd_2a (by omega)
  have hd₀_even : 2 ∣ d₀ := by
    by_contra hnot2
    have hcop : Nat.Coprime d₀ 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
    exact hd₀_not_dvd_a (hcop.dvd_of_dvd_mul_left hd₀_dvd_2a)
  obtain ⟨d, hd_eq⟩ := hd₀_even
  have hd_pos : 0 < d := by omega
  have hd_dvd_a : d ∣ a := by
    rw [hd_eq] at hd₀_dvd_2a
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd₀_dvd_2a
  have hq_odd : Odd (a / d) := by
    by_contra hnotodd
    rw [Nat.not_odd_iff_even] at hnotodd
    obtain ⟨r, hr⟩ := hnotodd
    have hda : d * (a / d) = a := Nat.mul_div_cancel' hd_dvd_a
    have hdiv : d₀ ∣ a := ⟨r, by rw [hd_eq, ← hda, hr]; ring⟩
    exact hd₀_not_dvd_a hdiv
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hd₀_dvd_pm1 : d₀ ∣ p - 1 := orderOf_dvd_of_pow_eq_one hflt
  have hsq : ((2 : ZMod p) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hd_eq]
    exact pow_orderOf_eq_one (2 : ZMod p)
  have h2d_neg : (2 : ZMod p) ^ d = -1 := by
    rcases sq_eq_one_iff.mp hsq with h1 | hneg
    · have hdiv : d₀ ∣ d := orderOf_dvd_of_pow_eq_one h1
      have hle : d₀ ≤ d := Nat.le_of_dvd hd_pos hdiv
      omega
    · exact hneg
  have hp_dvd_2d : p ∣ 2 ^ d + 1 := by
    refine (ZMod.natCast_eq_zero_iff (2 ^ d + 1) p).mp ?_
    push_cast
    linear_combination h2d_neg
  exact ⟨d, hd_eq, hd_dvd_a, hq_odd, hd_eq ▸ hd₀_dvd_pm1, hp_dvd_2d⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3.H2 := by
  rintro ⟨D, hD⟩ hM
  choose M hbound using hM
  let B := (Finset.range (D + 1)).sup M
  refine ⟨D * B + 2, ?_⟩
  intro n hn ha hfour hmod hex
  obtain ⟨q, hw, hsmall⟩ := hD n hn ha hfour hmod hex
  obtain ⟨hq, hr, ho, hlt⟩ := hw
  obtain ⟨d, hord, hd, _, _, _⟩ := ord_two_dvd_seed
    (Nat.prime_of_mem_primeFactors hq) (by omega) (by omega : 0 < n.factorization 2)
    (by simpa [add_comm] using Nat.dvd_of_mem_primeFactors hq)
  have hdle : d ≤ D := by omega
  have hm := hbound d n hn ha hfour hmod q ⟨hq, hr, ho, hlt⟩ hord
  have hb : M d ≤ B := Finset.le_sup (f := M) (Finset.mem_range.mpr (by omega))
  have hav : n.factorization 2 ≤ D * B := by
    calc
      _ = d * (n.factorization 2 / d) := (Nat.mul_div_cancel' hd).symm
      _ ≤ _ := Nat.mul_le_mul hdle (hm.trans hb)
  have hc := card_odd_le_a_add_one hn
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have := Finset.card_erase_add_one hmem
  omega

end OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3_H2_R1
