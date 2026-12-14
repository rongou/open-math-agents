import OMAReductions.R_oeis_a220951_R1

namespace OMA.R_oeis_a220951_R1_H3_R1

/-- The odd Fermat indices that remain after the factors 251 and 401 are excluded. -/
def H1 : Prop :=
  {m : ℕ | 4 ≤ m ∧ m % 2 = 1 ∧ m % 20 ≠ 3 ∧ m % 20 ≠ 11 ∧
    (2 ^ (2 ^ m) - 5).Prime ∧ (2 ^ (2 ^ m) + 1).Prime}.Finite

/-- The even Fermat indices that remain after the factors 11 and 19 are excluded. -/
def H2 : Prop :=
  {m : ℕ | 4 ≤ m ∧ m % 2 = 0 ∧ m % 4 ≠ 2 ∧ m % 6 ≠ 4 ∧
    (2 ^ (2 ^ m) - 5).Prime ∧ (2 ^ (2 ^ m) + 1).Prime}.Finite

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

lemma excluded_progression {m p t a s : ℕ} (hm : m = a + (m / s) * s)
    (hp : p ≠ 1) (hsmall : p < 2 ^ (2 ^ m) - 5)
    (hstart : (2 : ℕ) ^ a * 2 ^ s ≡ 2 ^ a [MOD t])
    (hperiod : (2 : ℕ) ^ t ≡ 1 [MOD p])
    (hresidue : (2 : ℕ) ^ (2 ^ a % t) ≡ 5 [MOD p]) :
    ¬ (2 ^ (2 ^ m) - 5).Prime := by
  intro hprime
  have hinner := pow_on_progression hstart (m / s)
  have hr : (2 : ℕ) ^ m % t = 2 ^ a % t := by
    rw [hm] at ⊢
    exact hinner
  have houter := pow_reduce_exponent hperiod (2 ^ m)
  rw [hr] at houter
  have hd : p ∣ 2 ^ (2 ^ m) - 5 := (houter.trans hresidue).symm.dvd'
  exact hsmall.ne ((hprime.dvd_iff_eq hp).mp hd).symm

theorem main : H1 → H2 → OMA.R_oeis_a220951_R1.H3 := by
  intro hodd heven
  refine (((Set.finite_lt_nat 4).union (hodd.union heven)).image fun m => 2 ^ m).subset ?_
  intro k hk
  change (_ ∨ _ ∨ _) ∧ (2 ^ k - 5).Prime ∧ (2 ^ k + 1).Prime at hk
  obtain ⟨_, hlow, hhigh⟩ := hk
  have hkpos : k ≠ 0 := by
    rintro rfl
    norm_num at hlow
  obtain ⟨m, rfl⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < (2 : ℕ)) hkpos hhigh
  refine ⟨m, ?_, rfl⟩
  by_cases hm : m < 4
  · exact Or.inl hm
  have hexp : (2 : ℕ) ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have hbig : 65536 ≤ (2 : ℕ) ^ (2 ^ m) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hexp
  rcases (show m % 2 = 1 ∨ m % 2 = 0 by omega) with ho | he
  · have h3 : m % 20 ≠ 3 := fun h =>
      excluded_progression (p := 251) (t := 50) (a := 3) (s := 20)
        (by omega) (by decide) (by omega) (by decide) (by decide) (by decide) hlow
    have h11 : m % 20 ≠ 11 := fun h =>
      excluded_progression (p := 401) (t := 200) (a := 11) (s := 20)
        (by omega) (by decide) (by omega) (by decide) (by decide) (by decide) hlow
    exact Or.inr (Or.inl ⟨by omega, ho, h3, h11, hlow, hhigh⟩)
  · have h2 : m % 4 ≠ 2 := fun h =>
      excluded_progression (p := 11) (t := 10) (a := 2) (s := 4)
        (by omega) (by decide) (by omega) (by decide) (by decide) (by decide) hlow
    have h4 : m % 6 ≠ 4 := fun h =>
      excluded_progression (p := 19) (t := 18) (a := 4) (s := 6)
        (by omega) (by decide) (by omega) (by decide) (by decide) (by decide) hlow
    exact Or.inr (Or.inr ⟨by omega, he, h2, h4, hlow, hhigh⟩)

end OMA.R_oeis_a220951_R1_H3_R1
