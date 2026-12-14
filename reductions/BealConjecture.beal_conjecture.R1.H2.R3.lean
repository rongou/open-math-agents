import OMAReductions.R_BealConjecture_beal_conjecture_R1

/-!
Reduction `BealConjecture.beal_conjecture.R1.H2.R3` of Beal's conjecture for exponent triples
containing at least one fourth power (`x = 4 ∨ y = 4 ∨ z = 4`).

Unconditionally proves:
1. Exact pairwise-coprimality reduction: WLOG `A, B, C` are pairwise coprime.
2. Symmetry in `(A, x)` and `(B, y)`: whenever `x = 4 ∨ y = 4`, WLOG `x = 4`.
3. Mod-8 obstruction eliminating `x = 4 ∧ y = 4 ∧ Even C`: for odd `A, B`, `A^4 + B^4 ≡ 2 (mod 8)`,
   whereas `C^z ≡ 0 (mod 8)` for even `C` and `z ≥ 3`.

Splits the remaining pairwise-coprime frontier into:
- `H1`: `z = 4` (`A^x + B^y = C^4`), with `¬ (x = 4 ∧ y = 4 ∧ Even C)`.
- `H2`: `x = 4` and `2 < z ∧ z.Prime` (`A^4 + B^y = C^z`), with `¬ (y = 4 ∧ Even C)`.
-/

-- Reduction BealConjecture.beal_conjecture.R1.H2.R3 of step BealConjecture.beal_conjecture.R1.H2
-- Credit: @danwahl

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R3

private lemma exists_common_prime_of_not_coprime_AB {A B C x y z : ℕ}
    (hnot : ¬ Nat.Coprime A B) (hx : 1 ≤ x) (hy : 1 ≤ y) (heq : A ^ x + B ^ y = C ^ z) :
    ∃ p : ℕ, p.Prime ∧ p ∣ A ∧ p ∣ B ∧ p ∣ C := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hnot
  have hpA : p ∣ A := dvd_trans hpd (Nat.gcd_dvd_left A B)
  have hpB : p ∣ B := dvd_trans hpd (Nat.gcd_dvd_right A B)
  have hpCz : p ∣ C ^ z := by
    rw [← heq]
    exact dvd_add (dvd_pow hpA (by omega)) (dvd_pow hpB (by omega))
  exact ⟨p, hp, hpA, hpB, hp.dvd_of_dvd_pow hpCz⟩

private lemma exists_common_prime_of_not_coprime_AC {A B C x y z : ℕ}
    (hnot : ¬ Nat.Coprime A C) (hx : 1 ≤ x) (hz : 1 ≤ z) (heq : A ^ x + B ^ y = C ^ z) :
    ∃ p : ℕ, p.Prime ∧ p ∣ A ∧ p ∣ B ∧ p ∣ C := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hnot
  have hpA : p ∣ A := dvd_trans hpd (Nat.gcd_dvd_left A C)
  have hpC : p ∣ C := dvd_trans hpd (Nat.gcd_dvd_right A C)
  have hpBy : p ∣ B ^ y := by
    have hsub : C ^ z - A ^ x = B ^ y := by omega
    rw [← hsub]
    exact Nat.dvd_sub (dvd_pow hpC (by omega)) (dvd_pow hpA (by omega))
  exact ⟨p, hp, hpA, hp.dvd_of_dvd_pow hpBy, hpC⟩

private lemma exists_common_prime_of_not_coprime_BC {A B C x y z : ℕ}
    (hnot : ¬ Nat.Coprime B C) (hy : 1 ≤ y) (hz : 1 ≤ z) (heq : A ^ x + B ^ y = C ^ z) :
    ∃ p : ℕ, p.Prime ∧ p ∣ A ∧ p ∣ B ∧ p ∣ C := by
  obtain ⟨p, hp, hpB, hpA, hpC⟩ :=
    exists_common_prime_of_not_coprime_AC hnot hy hz (by omega : B ^ y + A ^ x = C ^ z)
  exact ⟨p, hp, hpA, hpB, hpC⟩

private lemma odd_pow_four_mod_eight {n : ℕ} (hn : Odd n) : n ^ 4 % 8 = 1 := by
  rcases hn with ⟨k, rfl⟩
  have : (2 * k + 1) ^ 4 = 8 * (2 * k ^ 4 + 4 * k ^ 3 + 3 * k ^ 2 + k) + 1 := by ring
  omega

private lemma elim_four_four_even_C {A B C z : ℕ}
    (hAC : Nat.Coprime A C) (hBC : Nat.Coprime B C) (hz : 3 ≤ z)
    (hCe : Even C) (heq : A ^ 4 + B ^ 4 = C ^ z) : False := by
  have hAo : Odd A := Nat.not_even_iff_odd.mp fun hAe => by
    have h2 : 2 ∣ Nat.gcd A C := Nat.dvd_gcd (even_iff_two_dvd.mp hAe) (even_iff_two_dvd.mp hCe)
    rw [hAC.gcd_eq_one] at h2
    omega
  have hBo : Odd B := Nat.not_even_iff_odd.mp fun hBe => by
    have h2 : 2 ∣ Nat.gcd B C := Nat.dvd_gcd (even_iff_two_dvd.mp hBe) (even_iff_two_dvd.mp hCe)
    rw [hBC.gcd_eq_one] at h2
    omega
  have hA4 : A ^ 4 % 8 = 1 := odd_pow_four_mod_eight hAo
  have hB4 : B ^ 4 % 8 = 1 := odd_pow_four_mod_eight hBo
  have h8C : 8 ∣ C ^ z := by
    have h2C : 2 ∣ C := even_iff_two_dvd.mp hCe
    have h2z : 2 ^ z ∣ C ^ z := pow_dvd_pow_of_dvd h2C z
    exact dvd_trans (show 8 ∣ 2 ^ z from by
      change 2 ^ 3 ∣ 2 ^ z
      exact pow_dvd_pow 2 hz) h2z
  rcases h8C with ⟨t, ht⟩
  omega

/-- Fourth power on the RHS (`z = 4`): pairwise-coprime `A^x + B^y = C^4`, with
`x = y = 4 → ¬ Even C` eliminated mod 8. -/
def H1 : Prop :=
  ∀ {A B C x y : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    Nat.Coprime A B → Nat.Coprime A C → Nat.Coprime B C →
    (x = 4 ∨ (2 < x ∧ x.Prime)) → (y = 4 ∨ (2 < y ∧ y.Prime)) →
    ¬ (x = 4 ∧ y = 4 ∧ Even C) →
    A ^ x + B ^ y = C ^ 4 → False

/-- Fourth power on the LHS (`x = 4`) and odd prime `z`: pairwise-coprime `A^4 + B^y = C^z`,
with `y = 4 → ¬ Even C` eliminated mod 8. -/
def H2 : Prop :=
  ∀ {A B C y z : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    Nat.Coprime A B → Nat.Coprime A C → Nat.Coprime B C →
    (y = 4 ∨ (2 < y ∧ y.Prime)) → (2 < z ∧ z.Prime) →
    ¬ (y = 4 ∧ Even C) →
    A ^ 4 + B ^ y = C ^ z → False

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1.H2 := by
  intro h1 h2 A B C x y z hA hB hC hx hy hz hfour heq
  have hx1 : 1 ≤ x := by rcases hx with rfl | ⟨h, _⟩ <;> omega
  have hy1 : 1 ≤ y := by rcases hy with rfl | ⟨h, _⟩ <;> omega
  have hz3 : 3 ≤ z := by rcases hz with rfl | ⟨h, _⟩ <;> omega
  by_cases hAB : Nat.Coprime A B
  · by_cases hAC : Nat.Coprime A C
    · by_cases hBC : Nat.Coprime B C
      · exfalso
        rcases hz with rfl | hzp
        · have hno : ¬ (x = 4 ∧ y = 4 ∧ Even C) := by
            rintro ⟨rfl, rfl, hCe⟩
            exact elim_four_four_even_C hAC hBC (by norm_num) hCe heq
          exact h1 hA hB hC hAB hAC hBC hx hy hno heq
        · rcases hfour with rfl | rfl | hz4
          · have hno : ¬ (y = 4 ∧ Even C) := by
              rintro ⟨rfl, hCe⟩
              exact elim_four_four_even_C hAC hBC (by omega) hCe heq
            exact h2 hA hB hC hAB hAC hBC hy hzp hno heq
          · have hno : ¬ (x = 4 ∧ Even C) := by
              rintro ⟨rfl, hCe⟩
              exact elim_four_four_even_C hBC hAC (by omega) hCe (by omega)
            exact h2 hB hA hC hAB.symm hBC hAC hx hzp hno (by omega)
          · have := hzp.2
            rw [hz4] at this
            exact absurd this (by decide)
      · exact exists_common_prime_of_not_coprime_BC hBC hy1 (by omega) heq
    · exact exists_common_prime_of_not_coprime_AC hAC hx1 (by omega) heq
  · exact exists_common_prime_of_not_coprime_AB hAB hx1 hy1 heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R3
