import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R2
import Mathlib

/-!
# Separating support size from congruences of odd prime factors

Whenever p is odd, every power of two dividing 1 + p^e divides
1 + p. Lift this one bit at a time via the square of p.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R2_H2_R1

/-- Bound the number of distinct odd prime factors. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ C

/-- Exclude a fixed residue class for prime factors of odd multiplicity. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors.erase 2, Odd (n.factorization p) →
      ¬ 2 ^ K ∣ 1 + p

section Helpers

private lemma descend (p e : ℕ) (hp : Odd p) (k : ℕ)
    (hd : 2 ^ k ∣ 1 + p ^ e) :
    2 ^ k ∣ 2 ∨ (Odd e ∧ 2 ^ k ∣ 1 + p) := by
  induction k with
  | zero => left; simp
  | succ k ih =>
    have prev : 2 ^ k ∣ 1 + p := by
      rcases ih (dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) hd) with h | h
      · exact dvd_trans h (by obtain ⟨u, rfl⟩ := hp; exact ⟨u + 1, by ring⟩)
      · exact h.2
    have sq : p ^ 2 ≡ 1 [MOD 2 ^ (k + 1)] := by
      obtain ⟨u, rfl⟩ := hp
      obtain ⟨v, hv⟩ := prev
      have eq : (2 * u + 1) ^ 2 = 1 + 2 ^ (k + 1) * (v * u) := by
        rw [pow_succ 2 k]
        calc
          _ = 1 + (1 + (2 * u + 1)) * 2 * u := by ring
          _ = _ := by rw [hv]; ring
      rw [eq]
      have m : 2 ^ (k + 1) * (v * u) ≡ 0 [MOD 2 ^ (k + 1)] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa only [add_zero] using m.add_left 1
    have m := Nat.modEq_zero_iff_dvd.mpr hd
    rcases Nat.even_or_odd e with ⟨u, hu⟩ | ⟨u, hu⟩
    · left
      rw [hu, ← two_mul u, pow_mul] at m
      have z := ((sq.pow u).add_left 1).symm.trans m
      simpa only [one_pow, show (1 : ℕ) + 1 = 2 from rfl] using Nat.modEq_zero_iff_dvd.mp z
    · right
      refine ⟨⟨u, hu⟩, ?_⟩
      rw [hu, pow_succ p (2 * u), pow_mul] at m
      have z := (((sq.pow u).mul_right p).add_left 1).symm.trans m
      simpa only [one_pow, one_mul] using Nat.modEq_zero_iff_dvd.mp z

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R2.H2 := by
  rintro ⟨C, hc⟩ ⟨K, hk⟩
  refine ⟨C * (K + 1), ?_⟩
  intro n hn
  calc
    _ ≤ ∑ _p ∈ n.primeFactors.erase 2, (K + 1) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
      have oddp := (Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne
      by_contra! big
      have hd : 2 ^ (K + 2) ∣ 1 + p ^ n.factorization p :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr big
      rcases descend p _ oddp (K + 2) hd with h | ⟨he, h⟩
      · exact (by decide : ¬ 2 ^ 2 ∣ (2 : ℕ))
          (dvd_trans (pow_dvd_pow 2 (by omega : 2 ≤ K + 2)) h)
      · exact hk n hn p hp he (dvd_trans (pow_dvd_pow 2 (by omega : K ≤ K + 2)) h)
    _ = (n.primeFactors.erase 2).card * (K + 1) := by simp
    _ ≤ C * (K + 1) := Nat.mul_le_mul_right _ (hc n hn)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R2_H2_R1
