import OMAReductions.R_oeis_a222227_R1

namespace OMA.R_oeis_a222227_R1_H1_R1

/-- The Mersenne exponents left after the divisors 11, 17 and 31 are excluded. -/
def H1 : Prop :=
  {k : ℕ | k.Prime ∧ 5 ≤ k ∧ (k % 12 = 1 ∨ k % 12 = 5 ∨ k % 12 = 11) ∧
    k % 10 ≠ 7 ∧ k % 8 ≠ 1 ∧ k % 5 ≠ 4 ∧
    (2 ^ k - 1).Prime ∧ (2 ^ k + 15).Prime}.Finite

/-- The even Fermat indices left after the divisors 53, 71 and 65521 are excluded. -/
def H2 : Prop :=
  {m : ℕ | 5 ≤ m ∧ m % 2 = 0 ∧ m % 12 ≠ 4 ∧ m % 12 ≠ 6 ∧ m % 12 ≠ 10 ∧
    (2 ^ (2 ^ m) - 15).Prime ∧ (2 ^ (2 ^ m) + 1).Prime}.Finite

lemma pow_on_progression {b a t q : ℕ} (h : b ^ a * b ^ t ≡ b ^ a [MOD q]) (i : ℕ) :
    b ^ (a + i * t) ≡ b ^ a [MOD q] := by
  induction i with
  | zero => simpa using (Nat.ModEq.refl (b ^ a) : b ^ a ≡ b ^ a [MOD q])
  | succ i ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, pow_add]
    exact (ih.mul_right _).trans h

lemma pow_reduce_exponent {b t q : ℕ} (h : b ^ t ≡ 1 [MOD q]) (i : ℕ) :
    b ^ i ≡ b ^ (i % t) [MOD q] := by
  have hred := (h.pow (i / t)).mul_right (b ^ (i % t))
  rwa [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at hred

lemma mersenne_side_exclusion {k p t r : ℕ} (hk : k % t = r)
    (hp : p ≠ 1) (hlt : p < 2 ^ k + 15)
    (hperiod : (2 : ℕ) ^ t ≡ 1 [MOD p])
    (hzero : (2 : ℕ) ^ r + 15 ≡ 0 [MOD p]) :
    ¬ (2 ^ k + 15).Prime := by
  intro hprime
  have h := (pow_reduce_exponent hperiod k).add_right 15
  rw [hk] at h
  have hd := Nat.modEq_zero_iff_dvd.mp (h.trans hzero)
  exact hlt.ne ((hprime.dvd_iff_eq hp).mp hd).symm

lemma fermat_side_exclusion {m p t a s : ℕ} (hm : m = a + ((m - a) / s) * s)
    (hp : p ≠ 1) (hlt : p < 2 ^ (2 ^ m) - 15)
    (hstart : (2 : ℕ) ^ a * 2 ^ s ≡ 2 ^ a [MOD t])
    (hperiod : (2 : ℕ) ^ t ≡ 1 [MOD p])
    (hresidue : (2 : ℕ) ^ (2 ^ a % t) ≡ 15 [MOD p]) :
    ¬ (2 ^ (2 ^ m) - 15).Prime := by
  intro hprime
  have hinner := pow_on_progression hstart ((m - a) / s)
  have hr : (2 : ℕ) ^ m % t = 2 ^ a % t := by
    rw [hm]
    exact hinner
  have houter := pow_reduce_exponent hperiod (2 ^ m)
  rw [hr] at houter
  have hd : p ∣ 2 ^ (2 ^ m) - 15 := (houter.trans hresidue).symm.dvd'
  exact hlt.ne ((hprime.dvd_iff_eq hp).mp hd).symm

set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_oeis_a222227_R1.H1 := by
  intro hm hf
  refine (((Set.finite_lt_nat 5).union hm).union
    (((Set.finite_lt_nat 5).union hf).image fun m => 2 ^ m)).subset ?_
  intro k hk
  rcases hk with ⟨hclass, hlow, hhigh⟩ | ⟨_, hlow, hhigh⟩
  · by_cases hsmall : k < 5
    · exact Or.inl (Or.inl hsmall)
    have hp := (Nat.prime_of_pow_sub_one_prime (by omega : k ≠ 1) hlow).2
    have hbig : 32 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 5 ≤ k)
    have h7 : k % 10 ≠ 7 := fun h =>
      mersenne_side_exclusion (p := 11) h (by decide) (by omega) (by decide) (by decide) hhigh
    have h1 : k % 8 ≠ 1 := fun h =>
      mersenne_side_exclusion (p := 17) h (by decide) (by omega) (by decide) (by decide) hhigh
    have h4 : k % 5 ≠ 4 := fun h =>
      mersenne_side_exclusion (p := 31) h (by decide) (by omega) (by decide) (by decide) hhigh
    exact Or.inl (Or.inr ⟨hp, by omega, hclass, h7, h1, h4, hlow, hhigh⟩)
  · have hkpos : k ≠ 0 := by
      rintro rfl
      norm_num at hlow
    obtain ⟨m, rfl⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < (2 : ℕ)) hkpos hhigh
    refine Or.inr ⟨m, ?_, rfl⟩
    by_cases hsmall : m < 5
    · exact Or.inl hsmall
    have hexp : (2 : ℕ) ^ 5 ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    have hbig : 4294967296 ≤ (2 : ℕ) ^ (2 ^ m) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hexp
    have heven : m % 2 = 0 := by
      by_contra h
      exact fermat_side_exclusion (p := 241) (t := 24) (a := 3) (s := 2)
        (by omega) (by decide) (by omega) (by decide) (by decide) (by decide) hlow
    have h4 : m % 12 ≠ 4 := fun h =>
      fermat_side_exclusion (p := 65521) (t := 1170) (a := 4) (s := 12)
        (by omega) (by decide) (by omega) (by decide) (by decide +kernel) (by decide) hlow
    have h6 : m % 12 ≠ 6 := fun h =>
      fermat_side_exclusion (p := 53) (t := 52) (a := 6) (s := 12)
        (by omega) (by decide) (by omega) (by decide) (by decide) (by decide) hlow
    have h10 : m % 12 ≠ 10 := fun h =>
      fermat_side_exclusion (p := 71) (t := 35) (a := 10) (s := 12)
        (by omega) (by decide) (by omega) (by decide) (by decide) (by decide) hlow
    exact Or.inr ⟨by omega, heven, h4, h6, h10, hlow, hhigh⟩

end OMA.R_oeis_a222227_R1_H1_R1
