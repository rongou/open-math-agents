import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H1_R2
import Mathlib.NumberTheory.Multiplicity

/-! Split the three-adic contribution of a shifted prime power by lifting the exponent. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H1_R2_H2_R1

/-- Bound the depth of the residue class of the prime base at minus one. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    5 ≤ n.primeFactors.card → ∀ p ∈ n.primeFactors.erase 3,
    Odd (n.factorization p) → 3 ∣ 1 + p → padicValNat 3 (1 + p) ≤ A

/-- Bound the power of three in an odd exponent on a contributing prime. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    5 ≤ n.primeFactors.card → ∀ p ∈ n.primeFactors.erase 3,
    Odd (n.factorization p) → 3 ∣ 1 + p → padicValNat 3 (n.factorization p) ≤ B

lemma contributing {p e : ℕ} (hd : 3 ∣ 1 + p ^ e) :
    Odd e ∧ 3 ∣ 1 + p := by
  have hr : p ^ e % 3 = 2 := by omega
  constructor
  · by_contra h
    obtain ⟨k, hk⟩ := (Nat.not_odd_iff_even.mp h)
    rw [hk, pow_add, Nat.mul_mod] at hr
    have hb := Nat.mod_lt (p ^ k) (by decide : 0 < 3)
    interval_cases v : p ^ k % 3 <;> simp at hr
  · by_cases he : e = 0
    · simp [he] at hr
    have hb := Nat.mod_lt p (by decide : 0 < 3)
    rw [Nat.pow_mod] at hr
    interval_cases v : p % 3
    · simp [zero_pow he] at hr
    · simp at hr
    · omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H1_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, ?_⟩
  intro n hn h3 hk p hp hd
  have base : 3 ∣ 1 + p ^ n.factorization p :=
    (dvd_pow_self 3 (Nat.succ_ne_zero _)).trans hd
  obtain ⟨ho, hb⟩ := contributing base
  have ha := hA n hn h3 hk p hp ho hb
  have he := hB n hn h3 hk p hp ho hb
  have heq := padicValNat.pow_add_pow (p := 3) (x := 1) (y := p)
    (by decide : Odd 3) hb (by decide) ho
  rw [one_pow] at heq
  have hle := (padicValNat_dvd_iff_le (by positivity : 1 + p ^ n.factorization p ≠ 0)).mp hd
  omega

end OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H1_R2_H2_R1
