import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2

/-! Separate shared prime divisors by the multiplicative orders of their two sources. -/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2_H3_R2

-- Extract the first exponent attaining minus one modulo an odd prime.
-- Its double is the multiplicative order, and the original exponent
-- is an odd multiple of this first exponent.
def H1 : Prop :=
  ∀ q p e : ℕ, q.Prime → 2 < q → q ∣ 1 + p ^ e →
    ∃ d : ℕ, 0 < d ∧ d ∣ e ∧ Odd (e / d) ∧
      orderOf (p : ZMod q) = 2 * d ∧ q ∣ 1 + p ^ d

-- Two order-two sources lie in the same progression modulo q.
-- In this regime bound q using the spacing between the source primes.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ q : ℕ, q.Prime → q ∣ n → Even (n.factorization q) →
    ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p < r →
      Odd (n.factorization p) → Odd (n.factorization r) →
      q ∣ 1 + p → q ∣ r - p → q ≤ 2 * padicValNat 2 n

-- For higher orders, sieve the two exponents by their divisors.
-- A simultaneous pair of exact orders cannot occur above the bound.
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → B < padicValNat 2 n →
    ∀ q : ℕ, q.Prime → q ∣ n → Even (n.factorization q) → 2 * padicValNat 2 n < q →
    ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r →
    ∀ d f : ℕ, 1 < max d f → d ∣ n.factorization p → f ∣ n.factorization r →
      Odd (n.factorization p / d) → Odd (n.factorization r / f) →
      orderOf (p : ZMod q) = 2 * d → orderOf (r : ZMod q) ≠ 2 * f

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2.H3 := by
  rintro hfirst ⟨A, hlinear⟩ ⟨B, hhigher⟩
  refine ⟨max A B, ?_⟩
  rintro n hn hab q hq hqn he ⟨p, hp, r, hr, hne, hqp, hqr⟩
  by_contra! hlarge
  have ha := lt_of_le_of_lt (le_max_left A B) hab
  have hb := lt_of_le_of_lt (le_max_right A B) hab
  have hodd : 2 < q := by omega
  obtain ⟨d, hd, hdp, hop, hpo, hpd⟩ := hfirst q p _ hq hodd hqp
  obtain ⟨f, hf, hfr, hor, hro, hrf⟩ := hfirst q r _ hq hodd hqr
  by_cases hmax : 1 < max d f
  · exact hhigher n hn hb q hq hqn he hlarge p hp r hr hne d f hmax hdp hfr hop hor hpo hro
  have hd1 : d = 1 := by omega
  have hf1 : f = 1 := by omega
  simp only [hd1, hf1, pow_one] at hpd hrf
  simp only [hd1, hf1, Nat.div_one] at hop hor
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff := Nat.dvd_sub hrf hpd
    exact (Nat.not_le_of_lt hlarge) (hlinear n hn ha q hq hqn he p hp r hr hlt hop hor hpd (by
      rwa [show 1 + r - (1 + p) = r - p by omega] at hdiff))
  · have hdiff := Nat.dvd_sub hpd hrf
    exact (Nat.not_le_of_lt hlarge) (hlinear n hn ha q hq hqn he r hr p hp hgt hor hop hrf (by
      rwa [show 1 + p - (1 + r) = p - r by omega] at hdiff))

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2_H3_R2
