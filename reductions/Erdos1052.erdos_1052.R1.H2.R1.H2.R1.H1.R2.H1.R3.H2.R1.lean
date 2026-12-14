import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R3
import Mathlib

/-!
# Linear, cubic and ninth-power sources of 7 and 19

A residue with a power equal to -1 has order 2, 6 or 18.
Compute this on one period, then remove all unbounded exponentiation
from the source conditions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R3_H2_R1

/-- A repeated prime itself is minus one modulo the supplied prime. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n < n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ z ∈ S, n.factorization z % 2 = 1 ∧ (z % 7 = 6 ∨ z % 19 = 18)) →
    padicValNat 2 n ≤ A

/-- Order six forces the multiplicity into the class 3 modulo 6. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n < n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ z ∈ S, n.factorization z % 6 = 3 ∧
      (z % 7 = 3 ∨ z % 7 = 5 ∨ z % 19 = 8 ∨ z % 19 = 12)) →
    padicValNat 2 n ≤ A

/-- Only 19 admits the order eighteen alternative. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n < n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ z ∈ S, n.factorization z % 18 = 9 ∧
      (z % 19 = 2 ∨ z % 19 = 3 ∨ z % 19 = 10 ∨
       z % 19 = 13 ∨ z % 19 = 14 ∨ z % 19 = 15)) →
    padicValNat 2 n ≤ A

section Helpers

private lemma reduce_exp (q z e : ℕ) (hq : q = 7 ∨ q = 19)
    (hd : q ∣ 1 + z ^ e) :
    (z % q) ^ (e % 18) % q = q - 1 := by
  have hz : z ^ e % q = q - 1 := by rcases hq with rfl | rfl <;> omega
  have hn : z % q ≠ 0 := by
    intro h
    rw [Nat.pow_mod, h] at hz
    cases e with
    | zero => rw [pow_zero] at hz; rcases hq with rfl | rfl <;> omega
    | succ i =>
      rw [zero_pow (Nat.succ_ne_zero i), Nat.zero_mod] at hz
      omega
  have unit : z ^ 18 ≡ 1 [MOD q] := by
    change z ^ 18 % q = 1 % q
    rw [Nat.pow_mod]
    rcases hq with rfl | rfl
    · exact (by decide : ∀ r : Fin 7, r.val ≠ 0 → r.val ^ 18 % 7 = 1 % 7)
        ⟨z % 7, Nat.mod_lt _ (by decide)⟩ hn
    · exact (by decide : ∀ r : Fin 19, r.val ≠ 0 → r.val ^ 18 % 19 = 1 % 19)
        ⟨z % 19, Nat.mod_lt _ (by decide)⟩ hn
  have step := (unit.pow (e / 18)).mul_left (z ^ (e % 18))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at step
  rw [← Nat.pow_mod]
  exact Eq.trans (show z ^ (e % 18) % q = z ^ e % q from step.symm) hz

private lemma table7 : ∀ r : Fin 7, ∀ j : Fin 18,
    r.val ^ j.val % 7 = 6 →
    (j.val % 2 = 1 ∧ r.val = 6) ∨
    (j.val % 6 = 3 ∧ (r.val = 3 ∨ r.val = 5)) := by decide

private lemma table19 : ∀ r : Fin 19, ∀ j : Fin 18,
    r.val ^ j.val % 19 = 18 →
    (j.val % 2 = 1 ∧ r.val = 18) ∨
    (j.val % 6 = 3 ∧ (r.val = 8 ∨ r.val = 12)) ∨
    (j.val = 9 ∧ (r.val = 2 ∨ r.val = 3 ∨ r.val = 10 ∨
      r.val = 13 ∨ r.val = 14 ∨ r.val = 15)) := by decide

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R3.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩ ⟨C, hc⟩
  refine ⟨A + B + C, ?_⟩
  intro n hn lt ns S hs size prod lo mul d3 d5 d7 d19 no13 shape src
  have a := ha n hn lt ns S hs size prod lo mul d3 d5 d7 d19 no13 shape
  have b := hb n hn lt ns S hs size prod lo mul d3 d5 d7 d19 no13 shape
  have c := hc n hn lt ns S hs size prod lo mul d3 d5 d7 d19 no13 shape
  rcases src with ⟨z, hz, hd⟩ | ⟨z, hz, hd⟩
  · have h := table7 ⟨z % 7, Nat.mod_lt _ (by decide)⟩
      ⟨n.factorization z % 18, Nat.mod_lt _ (by decide)⟩
      (reduce_exp 7 z _ (.inl rfl) hd)
    dsimp only at h
    rcases h with ⟨he, hr⟩ | ⟨he, hr⟩
    · exact (a ⟨z, hz, by omega, .inl hr⟩).trans (by omega)
    · exact (b ⟨z, hz, by omega, by omega⟩).trans (by omega)
  · have h := table19 ⟨z % 19, Nat.mod_lt _ (by decide)⟩
      ⟨n.factorization z % 18, Nat.mod_lt _ (by decide)⟩
      (reduce_exp 19 z _ (.inr rfl) hd)
    dsimp only at h
    rcases h with ⟨he, hr⟩ | ⟨he, hr⟩ | ⟨he, hr⟩
    · exact (a ⟨z, hz, by omega, .inr hr⟩).trans (by omega)
    · exact (b ⟨z, hz, by omega, .inr (.inr hr)⟩).trans (by omega)
    · exact (c ⟨z, hz, he, hr⟩).trans (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R3_H2_R1
