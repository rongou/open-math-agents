import OMAReductions.R_mo_376777_R1
import Mathlib

-- Source: reductions/mo-376777.R1.lean
namespace OMA.R_mo_376777_R1_H1_R2

open ArithmeticFunction

private def weight (m : ℕ) := Nat.totient (m ^ 2) * sigma 1 (m ^ 2)

private lemma strictOnDvd {m n : ℕ} (hm : 0 < m) (lt : m < n) (dvd : m ∣ n) :
    weight m < weight n := by
  have hn : 0 < n := hm.trans lt
  have square : m^2 < n^2 := by nlinarith
  have divides : m^2 ∣ n^2 := pow_dvd_pow_of_dvd dvd 2
  have hφ := Nat.le_of_dvd (Nat.totient_pos.mpr (pow_pos hn 2)) (Nat.totient_dvd_of_dvd divides)
  have hσ : sigma 1 (m^2) < sigma 1 (n^2) := by
    simp only [sigma_apply, pow_one]
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n^2)]
    have sub := Nat.divisors_subset_properDivisors (pow_ne_zero 2 hn.ne') divides square.ne
    exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset sub) (Nat.lt_add_of_pos_right (pow_pos hn 2))
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hσ (Nat.totient_pos.mpr (pow_pos hm 2)))
    (Nat.mul_le_mul_right _ hφ)

def H1 : Prop := ∀ m n : ℕ, 0 < m → m < n → ¬ m ∣ n → m.Coprime n → weight m ≠ weight n

def H2 : Prop := ∀ m n : ℕ, 0 < m → m < n → ¬ m ∣ n → ¬ m.Coprime n → weight m ≠ weight n

theorem main : H1 → H2 → OMA.R_mo_376777_R1.H1 := by
  intro cop common
  have separate (m n : ℕ) (hm : 0 < m) (lt : m < n) : weight m ≠ weight n := by
    by_cases hd : m ∣ n
    · exact (strictOnDvd hm lt hd).ne
    by_cases hc : m.Coprime n
    · exact cop m n hm lt hd hc
    · exact common m n hm lt hd hc
  intro m n hm hn eq
  rcases lt_trichotomy m n with lt | same | gt
  · exact (separate m n hm lt eq).elim
  · exact same
  · exact (separate n m hn gt eq.symm).elim

end OMA.R_mo_376777_R1_H1_R2
