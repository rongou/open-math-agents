import OMAReductions.R_oeis_a080262_R1_H2_R1

-- Reduction oeis-a080262.R1.H2.R1.H3.R1 of step oeis-a080262.R1.H2.R1.H3
-- Credit: @anywheredoor

/-!
Every perfect power admits a representation with a prime exponent.
At distance two the bases are coprime and the exponents in such a
representation are distinct. The two directions involving a square are
stated separately from the case with two odd prime exponents.

The square on the lower side gives the Lebesgue–Nagell equation
(see https://arxiv.org/abs/math/0405220 for the classification at D = 2).
The square on the upper side gives the equation at m = 1 in
https://doi.org/10.1090/S0002-9939-97-04093-8.
-/

namespace OMA.R_oeis_a080262_R1_H2_R1_H3_R1

open OMA.S_oeis_a080262

/-- The lower power is a square. -/
def H1 : Prop :=
  ∀ a b q : ℕ, Odd a → Odd b → Nat.Coprime a b → q.Prime → 3 ≤ q →
    27 ≤ a ^ 2 → a ^ 2 + 2 ≠ b ^ q

/-- The upper power is a square. -/
def H2 : Prop :=
  ∀ a b p : ℕ, Odd a → Odd b → Nat.Coprime a b → p.Prime → 3 ≤ p →
    27 ≤ a ^ p → a ^ p + 2 ≠ b ^ 2

/-- Both exponents are distinct odd primes. -/
def H3 : Prop :=
  ∀ a b p q : ℕ, Odd a → Odd b → Nat.Coprime a b →
    p.Prime → q.Prime → 3 ≤ p → 3 ≤ q → p ≠ q →
    27 ≤ a ^ p → a ^ p + 2 ≠ b ^ q

private theorem exists_prime_exponent {x : ℕ} (hx : IsPerfectPower x) :
    ∃ a p : ℕ, p.Prime ∧ a ^ p = x := by
  obtain ⟨a, n, _, hn, rfl⟩ := hx
  obtain ⟨p, hp, j, rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  exact ⟨a ^ j, p, hp, by rw [← pow_mul, mul_comm j p]⟩

private theorem same_exponent_gap {a b p : ℕ} (ha : 1 ≤ a) (hp : 2 ≤ p) :
    a ^ p + 2 ≠ b ^ p := by
  intro h
  have hab : a < b := by
    by_contra! hba
    have hle := Nat.pow_le_pow_left hba p
    omega
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 2 := ⟨p - 2, by omega⟩
  have hsq : a ^ 2 + 2 < b ^ 2 := by
    have hisq := Nat.pow_le_pow_left (show a + 1 ≤ b by omega) 2
    nlinarith
  have hk : a ^ k ≤ b ^ k := Nat.pow_le_pow_left hab.le k
  have hpos : 0 < a ^ k := by positivity
  have hlo : a ^ k * a ^ 2 + 2 ≤ a ^ k * (a ^ 2 + 2) := by
    rw [Nat.mul_add, Nat.mul_comm (a ^ k) 2]
    omega
  have hmid := Nat.mul_lt_mul_of_pos_left hsq hpos
  have hhi := Nat.mul_le_mul_right (b ^ 2) hk
  rw [pow_add, pow_add] at h
  exact (hlo.trans_lt (hmid.trans_le hhi)).ne h

private theorem coprime_of_gap_two {a b p q : ℕ} (ha : Odd a) (hp : p ≠ 0)
    (hq : q ≠ 0) (h : a ^ p + 2 = b ^ q) : Nat.Coprime a b := by
  have hda : a.gcd b ∣ a ^ p := dvd_pow (Nat.gcd_dvd_left a b) hp
  have hdb : a.gcd b ∣ b ^ q := dvd_pow (Nat.gcd_dvd_right a b) hq
  have htwo := Nat.dvd_sub hdb hda
  rw [← h, Nat.add_sub_cancel_left] at htwo
  rcases (Nat.dvd_prime Nat.prime_two).mp htwo with hg | hg
  · exact hg
  · have hdiv : 2 ∣ a := hg ▸ Nat.gcd_dvd_left a b
    exact ((Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr hdiv)).elim

theorem main : H1 → H2 → H3 → OMA.R_oeis_a080262_R1_H2_R1.H3 := by
  intro h1 h2 h3 x hx hodd _ hlow hupp
  obtain ⟨a, p, hp, hpa⟩ := exists_prime_exponent hlow
  obtain ⟨b, q, hq, hqb⟩ := exists_prime_exponent hupp
  have hgap : a ^ p + 2 = b ^ q := by rw [hpa, hqb]
  have hbound : 27 ≤ a ^ p := hpa.symm ▸ hx
  have hao : Odd a := (Nat.odd_pow_iff hp.ne_zero).mp (hpa.symm ▸ hodd)
  have hbo : Odd b := (Nat.odd_pow_iff hq.ne_zero).mp
    (hqb.symm ▸ (show Odd (x + 2) by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by omega⟩))
  have hab := coprime_of_gap_two hao hp.ne_zero hq.ne_zero hgap
  have hpq : p ≠ q := by
    intro heq
    subst q
    have hapos : 1 ≤ a := by obtain ⟨k, hk⟩ := hao; omega
    exact same_exponent_gap hapos hp.two_le hgap
  have hp' := hp.two_le
  have hq' := hq.two_le
  by_cases hptwo : p = 2
  · subst p
    exact h1 a b q hao hbo hab hq (by omega) hbound hgap
  by_cases hqtwo : q = 2
  · subst q
    exact h2 a b p hao hbo hab hp (by omega) hbound hgap
  exact h3 a b p q hao hbo hab hp hq (by omega) (by omega) hpq hbound hgap

end OMA.R_oeis_a080262_R1_H2_R1_H3_R1
