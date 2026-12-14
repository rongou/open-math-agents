import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1

/-! Exponent of 17 (in S): 2 mod 4 forces 5 and 29; 16 mod 32 forces 257; 32 mod 64 forces 1409 and 165569 into S. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)

/-- An odd prime that is 2 mod 3 and divides a component 1 + p^e is a repeated prime of n. -/
private theorem forced_member {n p q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r = 1 → r % 3 = 1)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (h2 : q ≠ 2) (h3 : q % 3 = 2) (hc : q.Coprime 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∈ S := by
  have hqn : q ∣ n := hc.dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hp hd)
  have hqf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hne : n.factorization q ≠ 1 := fun h1 => by
    have := hsimple q hqf h2 h1
    omega
  have hpos := hq.factorization_pos_of_dvd hn.2.ne' hqn
  exact (hS q).2 ⟨hq, h2, (hq.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩

/-- Exponent of 17 is 2 mod 4: 5 and 29 divide 17^2+1 and are forced into S. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    354689 ∣ padicValNat 2 n →
    (∀ j : ℕ, j+1 ≤ padicValNat 354689 (padicValNat 2 n) →
      ∃ r ∈ S, 354689 < r ∧ r%3=2 ∧ 354689^(j+1) ∣ r-1 ∧
        ¬r ∣ ((2:ℕ)^68)^(354689^j)+1) →
    n.factorization 17 % 4 = 2 → 5 ∈ S → 29 ∈ S →
    padicValNat 2 n ≤ A

/-- Exponent of 17 is 16 mod 32: 257 divides 17^16+1 and is forced into S. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    354689 ∣ padicValNat 2 n →
    (∀ j : ℕ, j+1 ≤ padicValNat 354689 (padicValNat 2 n) →
      ∃ r ∈ S, 354689 < r ∧ r%3=2 ∧ 354689^(j+1) ∣ r-1 ∧
        ¬r ∣ ((2:ℕ)^68)^(354689^j)+1) →
    n.factorization 17 % 32 = 16 → 257 ∈ S →
    padicValNat 2 n ≤ A

/-- Exponent of 17 is 32 mod 64: 1409 and 165569 divide 17^32+1 and are forced into S. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    354689 ∣ padicValNat 2 n →
    (∀ j : ℕ, j+1 ≤ padicValNat 354689 (padicValNat 2 n) →
      ∃ r ∈ S, 354689 < r ∧ r%3=2 ∧ 354689^(j+1) ∣ r-1 ∧
        ¬r ∣ ((2:ℕ)^68)^(354689^j)+1) →
    n.factorization 17 % 64 = 32 → 1409 ∈ S → 165569 ∈ S →
    padicValNat 2 n ≤ A

/-- Exponent of 17 lies in none of the residue classes above. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    354689 ∣ padicValNat 2 n →
    (∀ j : ℕ, j+1 ≤ padicValNat 354689 (padicValNat 2 n) →
      ∃ r ∈ S, 354689 < r ∧ r%3=2 ∧ 354689^(j+1) ∣ r-1 ∧
        ¬r ∣ ((2:ℕ)^68)^(354689^j)+1) →
    n.factorization 17 % 4 ≠ 2 → n.factorization 17 % 32 ≠ 16 → n.factorization 17 % 64 ≠ 32 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n hn S hS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
  obtain ⟨pz, _, hsq⟩ := (hS 17).mp x11
  have hf := Nat.mem_primeFactors.mpr
    ⟨pz, (dvd_pow_self 17 (by decide : (2 : ℕ) ≠ 0)).trans hsq, hn.2.ne'⟩
  by_cases c1 : n.factorization 17 % 4 = 2
  · have hs : 1 + (17 : ℕ) ^ 2 ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul c1
    have m1 : 5 ∈ S := forced_member hn hS x5 hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 5 ∣ 1 + (17 : ℕ) ^ 2).trans hs)
    have m2 : 29 ∈ S := forced_member hn hS x5 hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 29 ∣ 1 + (17 : ℕ) ^ 2).trans hs)
    have hb := h1 n hn S hS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 c1 m1 m2
    exact le_max_of_le_left hb
  by_cases c2 : n.factorization 17 % 32 = 16
  · have hs : 1 + (17 : ℕ) ^ 16 ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul c2
    have m1 : 257 ∈ S := forced_member hn hS x5 hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 257 ∣ 1 + (17 : ℕ) ^ 16).trans hs)
    have hb := h2 n hn S hS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 c2 m1
    exact le_max_of_le_right (le_max_of_le_left hb)
  by_cases c3 : n.factorization 17 % 64 = 32
  · have hs : 1 + (17 : ℕ) ^ 32 ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul c3
    have m1 : 1409 ∈ S := forced_member hn hS x5 hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 1409 ∣ 1 + (17 : ℕ) ^ 32).trans hs)
    have m2 : 165569 ∈ S := forced_member hn hS x5 hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 165569 ∣ 1 + (17 : ℕ) ^ 32).trans hs)
    have hb := h3 n hn S hS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 c3 m1 m2
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left hb))
  have hb := h4 n hn S hS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 c1 c2 c3
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right hb))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
