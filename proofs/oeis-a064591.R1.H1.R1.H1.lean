import OMAReductions.R_oeis_a064591_R1_H1_R1
import Mathlib



open Finset

namespace LB1sqp

theorem sigma_odd (k : ℕ) (hk : Odd (k * k)) : Odd (∑ d ∈ (k * k).divisors, d) := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  have hcard : Odd (k * k).divisors.card := by
    rw [Nat.card_divisors (mul_ne_zero hk0 hk0)]
    apply Finset.prod_induction (p := Odd)
    · intro a b ha hb
      exact ha.mul hb
    · exact odd_one
    · intro p _
      rw [Nat.factorization_mul hk0 hk0, Finsupp.add_apply]
      exact ⟨k.factorization p, by ring⟩
  have hmod : (∑ d ∈ (k * k).divisors, d) % 2 = (k * k).divisors.card % 2 := by
    rw [Finset.sum_nat_mod, Finset.card_eq_sum_ones, Finset.sum_nat_mod (f := fun _ => 1)]
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.odd_iff.mp (Odd.of_dvd_nat hk (Nat.dvd_of_mem_divisors hd))]
  rw [Nat.odd_iff] at hcard ⊢
  omega

theorem not_perfect : ∀ m : ℕ, Odd m → IsSquare m → ¬ m.Perfect := by
  rintro m hm ⟨k, rfl⟩ hp
  have h := (Nat.perfect_iff_sum_divisors_eq_two_mul hm.pos).mp hp
  have := sigma_odd k hm
  rw [h] at this
  exact (Nat.not_even_iff_odd.mpr this) (even_two_mul _)

end LB1sqp

theorem OMA.solution : OMA.R_oeis_a064591_R1_H1_R1.H1 :=
  LB1sqp.not_perfect

