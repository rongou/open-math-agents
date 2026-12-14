import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2

/-! A residue obstruction extracts a large prime from each sufficiently large prime index. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H1_R1

-- For odd q the quotient of x^q + 1 by x + 1 is 1 - x modulo 2*x.
-- Some prime factor therefore differs from 1 modulo 2*x. When q > x+1
-- this prime cannot divide x+1, so x has multiplicative order 2*q modulo it.
def H1 : Prop :=
  ∀ x q : ℕ, 2 ≤ x → Even x → q.Prime → x + 1 < q →
    ∃ p : ℕ, p.Prime ∧ p ∣ x ^ q + 1 ∧ p % (2 * x) ≠ 1 ∧ q ≤ p

-- Bound only the prime divisors of the shifted two-part which differ from
-- 1 modulo twice the base associated to its exponent valuation.
def H2 : Prop :=
  ∀ t : ℕ, ∃ C : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    padicValNat 2 (padicValNat 2 n) = t → p.Prime →
    p ∣ 2 ^ padicValNat 2 n + 1 → p % (2 * 2 ^ (2 ^ t)) ≠ 1 → p ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2.H1 := by
  intro hextract hbound t
  obtain ⟨C, hC⟩ := hbound t
  let x : ℕ := 2 ^ (2 ^ t)
  have hx : Even x := Even.pow_of_ne_zero (by decide : Even 2) (by positivity)
  have hxpos : 0 < x := by dsimp [x]; positivity
  refine ⟨max (x + 1) C, ?_⟩
  intro n u q hn hthree hu ha hq hd
  by_cases hsmall : q ≤ x + 1
  · exact hsmall.trans (le_max_left _ _)
  obtain ⟨p, hp, hpd, hres, hqp⟩ :=
    hextract x q (by obtain ⟨k, hk⟩ := hx; omega) hx hq (Nat.lt_of_not_ge hsmall)
  have hshift : x ^ q + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    simpa only [x, pow_mul] using hd
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have htu : padicValNat 2 (padicValNat 2 n) = t := by
    rw [ha, padicValNat.mul (by positivity) hu0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by obtain ⟨k, hk⟩ := hu; omega),
      Nat.add_zero]
  exact (hqp.trans (hC n p hn hthree htu hp (hpd.trans hshift) hres)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H1_R1
