import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R2
import Mathlib

/-!
# The suppliers of seven and nineteen

The two suppliers either coincide in one class modulo 798 or are
distinct. In the latter case the factor from 19 rules out three
early candidates 97, 139, 181 for the supplier of seven.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R1

/-- A two-factor consequence of the unitary divisor sum identity. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 19 ∣ n → ¬ 19 ^ 2 ∣ n →
    ∀ q ∈ n.primeFactors, q ≠ 19 → n.factorization q = 1 → 10 * (1 + q) ∣ n

/-- The two suppliers coincide. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    ∀ q ∈ n.primeFactors, q ∉ S → n.factorization q = 1 →
    1063 ≤ q → q % 798 = 265 → 10 * (1 + q) ∣ n →
    (∀ r ∈ n.primeFactors.erase q,
      ¬ 7 ∣ 1 + r ^ n.factorization r ∧ ¬ 19 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

/-- The suppliers are distinct, with extra restrictions from the factor 20. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    ∀ q ∈ n.primeFactors, q ∉ S → n.factorization q = 1 →
    223 ≤ q → q % 42 = 13 → 10 * (1 + q) ∣ n →
    ¬ 5 ∣ 1 + q → ¬ 49 ∣ 1 + q → ¬ 13 ∣ 1 + q →
    (∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    ∀ p ∈ n.primeFactors, p ≠ q → p ∉ S → n.factorization p = 1 →
    37 ≤ p → p % 114 = 37 → 10 * (1 + p) ∣ n →
    (∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R2.H2 := by
  rintro pair ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  intro n hn pos dvd ns S hs size prod lo mul d3 d5 d7 d19 no13 shape src7 src19
  have small : ∀ l : ℕ, Nat.Prime l → l ≠ 2 → l < 128 → ¬ l ^ 2 ∣ n := by
    intro l hl ne lt h
    exact (not_le_of_gt lt) (size l ((hs l).mpr ⟨hl, ne, h⟩)).1
  have pair' := pair n hn d19 (small 19 (by decide) (by decide) (by decide))
  obtain ⟨q, hq, outq, eq, bq, mq, _, uq⟩ := src7
  obtain ⟨p, hp, outp, ep, bp, mp, _, up⟩ := src19
  have prime := Nat.prime_of_mem_primeFactors hq
  have dq := pair' q hq (by omega) eq
  have dp := pair' p hp (by omega) ep
  have notFive : ¬ 5 ∣ q := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) prime).mp h
    omega
  by_cases same : p = q
  · subst p
    have neq : q ≠ 265 := by intro e; apply notFive; rw [e]; exact ⟨53, rfl⟩
    have cls : q % 798 = 265 := by
      have m42 : q % 798 % 42 = 13 := by
        rw [Nat.mod_mod_of_dvd q (by decide : 42 ∣ 798), mq]
      have m114 : q % 798 % 114 = 37 := by
        rw [Nat.mod_mod_of_dvd q (by decide : 114 ∣ 798), mp]
      have lim := Nat.mod_lt q (by decide : 0 < 798)
      have table : ∀ k : Fin 19, (42 * k.val + 13) % 114 = 37 →
          42 * k.val + 13 = 265 := by decide
      have e : q % 798 = 42 * (q % 798 / 42) + 13 := by omega
      exact e.trans (table ⟨q % 798 / 42, by omega⟩ (by
        change (42 * (q % 798 / 42) + 13) % 114 = 37
        rw [← e, m114]))
    apply le_trans _ (le_max_left A B)
    exact ha n hn pos dvd ns S hs size prod lo mul d3 d5 d7 d19 no13 shape
      q hq outq eq (by omega) cls dq (fun r hr => ⟨uq r hr, up r hr⟩)
  · have n5 : ¬ 25 ∣ n := small 5 (by decide) (by decide) (by decide)
    have n7 : ¬ 49 ∣ n := small 7 (by decide) (by decide) (by decide)
    have a : ¬ 5 ∣ 1 + q := fun h => n5 (dvd_trans (by omega : 25 ∣ 10 * (1 + q)) dq)
    have b : ¬ 49 ∣ 1 + q := fun h => n7 (dvd_trans (dvd_mul_of_dvd_right h 10) dq)
    have c : ¬ 13 ∣ 1 + q := fun h => no13 (dvd_trans (dvd_mul_of_dvd_right h 10) dq)
    have neq : q ≠ 55 := by intro e; apply notFive; rw [e]; exact ⟨11, rfl⟩
    have no97 : q ≠ 97 := by intro e; apply b; rw [e]; decide
    have no139 : q ≠ 139 := by intro e; apply a; rw [e]; decide
    have no181 : q ≠ 181 := by intro e; apply c; rw [e]; decide
    have bound : 223 ≤ q := by omega
    apply le_trans _ (le_max_right A B)
    exact hb n hn pos dvd ns S hs size prod lo mul d3 d5 d7 d19 no13 shape
      q hq outq eq bound mq dq a b c uq p hp same outp ep bp mp dp up

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R1
