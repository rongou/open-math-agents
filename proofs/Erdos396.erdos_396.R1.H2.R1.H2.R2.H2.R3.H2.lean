import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3

open Finset

/-- At each place, the quotient difference is the indicator of a carry. -/
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3.H2 := by
  intro p n hp
  have carry (j : ℕ) :
      (2 * n) / p ^ j - 2 * (n / p ^ j) =
        if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
    simp only [two_mul, Nat.add_div (pow_pos hp.pos j), Nat.add_sub_cancel_left]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_le_sum (fun j _ => (carry j).le)
