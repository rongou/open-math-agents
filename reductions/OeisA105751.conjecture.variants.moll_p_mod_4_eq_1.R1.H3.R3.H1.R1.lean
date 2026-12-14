import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3_H1_R1

/-- Large primes. Only nonzero terms can have positive valuation in Lean. -/
def H1 : Prop :=
  ∀ n : ℕ, OeisA105751.a n ≠ 0 → ∀ p : ℕ, p.Prime → p % 4 = 1 →
    n + 1 < p → ¬ (p : ℤ)^3 ∣ OeisA105751.a n

/-- For the remaining primes test only the part left after removing the
factorial valuation. The digit sum gives an additional integral allowance. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ n : ℕ, p ≤ n + 1 →
    ∀ u : ℤ, u ≠ 0 →
      OeisA105751.a n = (p : ℤ) ^ padicValNat p n.factorial * u →
      ¬ (p : ℤ)^((p.digits n).sum / (p - 1) + 2 * (Nat.log p (n + 1) + 1) + 1) ∣ u

theorem main : H1 → H2 → OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3.H1 := by
  intro large small p hp hmod n
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hz : OeisA105751.a n = 0
  · simp [hz, padicValInt.zero]
  rcases lt_or_ge (n+1) p with h | h
  · have hv : padicValInt p (OeisA105751.a n) ≤ 2 := by
      by_contra! ht
      exact large n hz p hp hmod h ((padicValInt_dvd_iff _ _).2 (Or.inr ht))
    have hv' := Nat.mul_le_mul_left (p-1) hv
    have hslack := Nat.mul_le_mul_left (2 * (p-1)) (show 1 ≤ Nat.log p (n+1) + 1 by omega)
    rw [Nat.mul_one] at hslack
    omega
  let f := padicValNat p n.factorial
  let d := (p.digits n).sum
  let L := Nat.log p (n+1) + 1
  let t := d / (p-1) + 2 * L
  have hv : padicValInt p (OeisA105751.a n) ≤ f + t := by
    by_contra! ht
    have hd : (p : ℤ)^(f+(t+1)) ∣ OeisA105751.a n :=
      (padicValInt_dvd_iff _ _).2 (Or.inr (by omega))
    obtain ⟨z, hz'⟩ := hd
    rw [pow_add, mul_assoc] at hz'
    have hne : (p : ℤ)^(t+1) * z ≠ 0 := by
      intro hzero
      exact hz (by rw [hz', hzero, mul_zero])
    exact small p hp hmod n h _ hne hz' ⟨z, rfl⟩
  have hfact : (p-1)*f = n-d := sub_one_mul_padicValNat_factorial (p := p) n
  have hsum : d ≤ n := Nat.digit_sum_le p n
  have hfloor : (p-1)*(d/(p-1)) ≤ d := Nat.mul_div_le d (p-1)
  calc
    _ ≤ (p-1)*(f+t) := Nat.mul_le_mul_left _ hv
    _ = (p-1)*f + (p-1)*(d/(p-1)) + 2*(p-1)*L := by unfold t; ring
    _ ≤ n + 2*(p-1)*L := by omega

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3_H1_R1
