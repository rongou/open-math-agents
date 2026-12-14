import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H3_R1

/-! Group the qualifying bases by the least prime divisor of their cofactor. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H3_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R4 (balance_eq)

/-- Count distinct least prime divisors of the odd-exponent cofactors. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ Q : Finset ℕ,
    (∀ q ∈ Q, q.Prime ∧ q ∣ n ∧ ∃ p ∈ n.primeFactors,
      7 ≤ p ∧ p % 3 = 1 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧
      q = ((1 + p ^ n.factorization p) / (1 + p)).minFac) → Q.card ≤ A

/-- Bound the number of distinct prime bases supplying a common cofactor prime. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q : ℕ, q.Prime → q ∣ n →
    ∀ P : Finset ℕ, (∀ p ∈ P, p ∈ n.primeFactors ∧ 7 ≤ p ∧ p % 3 = 1 ∧
      3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧
      (1 + p) * q ∣ 1 + p ^ n.factorization p) → P.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨B * A, ?_⟩
  intro n hn D hD
  let base := fun d : ℕ => 2 * d - 1
  let P := D.image base
  let co := fun p : ℕ => (1 + p ^ n.factorization p) / (1 + p)
  let f := fun p => (co p).minFac
  have data {p} (hp : p ∈ P) : p ∈ n.primeFactors ∧ 7 ≤ p ∧ p % 3 = 1 ∧
      3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧ 2 ∣ 1 + p := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_, h4, h3, p, hm, he, ha, ho⟩ := hD d hd
    have hb : base d = p := by dsimp [base]; omega
    rw [hb]
    exact ⟨hm, by omega, by omega, ha, ho, by omega⟩
  have factors {p} (hp : p ∈ P) : (f p).Prime ∧ f p ∣ n ∧
      (1 + p) * f p ∣ 1 + p ^ n.factorization p := by
    obtain ⟨hm, h7, _, ha, ho, he⟩ := data hp
    have hd : 1 + p ∣ 1 + p ^ n.factorization p := by
      simpa using ho.nat_add_dvd_pow_add_pow 1 p
    have hmul : (1 + p) * co p = 1 + p ^ n.factorization p :=
      Nat.mul_div_cancel' hd
    have hpow : p ^ 3 ≤ p ^ n.factorization p :=
      Nat.pow_le_pow_right (by omega) ha
    have hc : co p ≠ 1 := by
      intro h
      rw [h, mul_one] at hmul
      nlinarith [show 1 < p ^ 2 by nlinarith]
    have hq : f p ∣ co p := Nat.minFac_dvd _
    have hlink : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← balance_eq hn]
      exact Finset.dvd_prod_of_mem _ hm
    have hprod : (1 + p) * f p ∣ 1 + p ^ n.factorization p :=
      hmul ▸ Nat.mul_dvd_mul_left _ hq
    exact ⟨Nat.minFac_prime hc, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      ((Nat.mul_dvd_mul he (dvd_refl (f p))).trans (hprod.trans hlink)), hprod⟩
  have hcount := hA n hn (P.image f) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hm, h7, hr, ha, ho, _⟩ := data hp
    exact ⟨(factors hp).1, (factors hp).2.1, p, hm, h7, hr, ha, ho, rfl⟩)
  have hbound := Finset.card_le_mul_card_image (f := f) P B (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    apply hB n hn _ (factors hp).1 (factors hp).2.1
    intro r hr
    obtain ⟨hr, he⟩ := Finset.mem_filter.mp hr
    obtain ⟨hm, h7, hmod, ha, ho, _⟩ := data hr
    exact ⟨hm, h7, hmod, ha, ho, he ▸ (factors hr).2.2⟩)
  have hcard : P.card = D.card := by
    apply Finset.card_image_of_injOn
    intro a _ b _ hab
    change 2 * a - 1 = 2 * b - 1 at hab
    omega
  exact hcard ▸ hbound.trans (Nat.mul_le_mul_left B hcount)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H3_R1_H2_R1
