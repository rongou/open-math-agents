import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H2_R1

/-! Decompose the order of two modulo the largest prime into its power of two and odd parts. -/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H2_R1_H2_R1

-- Bound the common power of two in the two prime predecessors.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n P r s : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    P ∣ 2 ^ padicValNat 2 n + 1 → 2 ≤ n.factorization P →
    r ∈ n.primeFactors → s ∈ n.primeFactors → s < P →
    orderOf (2 : ZMod r) = 2 * padicValNat 2 n →
    orderOf (P : ZMod s) = 2 * n.factorization P →
    ∀ k : ℕ, 2 ^ k ∣ r - 1 → 2 ^ k ∣ P - 1 → 2 ^ k ≤ B

-- Bound odd common divisors of the exponent at two and the largest prime predecessor.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n P r s : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    P ∣ 2 ^ padicValNat 2 n + 1 → 2 ≤ n.factorization P →
    r ∈ n.primeFactors → s ∈ n.primeFactors → s < P →
    orderOf (2 : ZMod r) = 2 * padicValNat 2 n →
    orderOf (P : ZMod s) = 2 * n.factorization P →
    ∀ d : ℕ, Odd d → d ∣ padicValNat 2 n → d ∣ P - 1 → d ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨2 ^ (A * B), ?_⟩
  intro n P r s hn hp h5 hmax hd he hr hs hlt hor hos
  specialize hA n P r s hn hp h5 hmax hd he hr hs hlt hor hos
  specialize hB n P r s hn hp h5 hmax hd he hr hs hlt hor hos
  let : Fact P.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  let : Fact r.Prime := ⟨Nat.prime_of_mem_primeFactors hr⟩
  have hnz : (2 : ZMod P) ≠ 0 := by
    change ((2 : ℕ) : ZMod P) ≠ 0
    intro hz
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff ..).mp hz)
    omega
  let a := padicValNat 2 n
  have ha : a ≠ 0 := by
    intro hz
    change P ∣ 2 ^ a + 1 at hd
    rw [hz] at hd
    have := Nat.le_of_dvd (by decide) hd
    norm_num at this
    omega
  have hrnz : (2 : ZMod r) ≠ 0 := by
    intro hz
    rw [hz, orderOf_zero] at hor
    change 0 = 2 * a at hor
    omega
  let m := orderOf (2 : ZMod P)
  have hmP : m ∣ P - 1 := ZMod.orderOf_dvd_card_sub_one hnz
  have hmpos : m ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hmP
    omega
  have hneg : (2 : ZMod P) ^ a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff ..).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hma : m ∣ 2 * a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, hneg]
    norm_num
  have hrr := ZMod.orderOf_dvd_card_sub_one hrnz
  rw [hor] at hrr
  obtain ⟨k, d, hodd, hfac⟩ := Nat.exists_eq_two_pow_mul_odd hmpos
  have hk : 2 ^ k ∣ m := ⟨d, hfac⟩
  have hdm : d ∣ m := hfac ▸ dvd_mul_left _ _
  have hkb := hA k (hk.trans (hma.trans hrr)) (hk.trans hmP)
  have hdb := hB d hodd (hodd.coprime_two_right.dvd_of_dvd_mul_left (hdm.trans hma)) (hdm.trans hmP)
  have hmb : m ≤ A * B := hfac ▸ Nat.mul_le_mul hkb hdb
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
  have hdiv : P ∣ 2 ^ m - 1 := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    push_cast [Nat.cast_sub hpow]
    exact sub_eq_zero.mpr (pow_orderOf_eq_one _)
  have hbig : 1 < 2 ^ m := Nat.one_lt_pow (by omega) (by decide)
  exact (Nat.le_of_dvd (by omega) hdiv).trans
    ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hmb))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H2_R1_H2_R1
