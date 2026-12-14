import OMAStatements.S_oeis_a108954
open Finset

-- pi(2n) - pi(n) counts k < n with n + 1 + k prime (Nat.count_add); reindex Icc 1 n as a range.
theorem OMA.solution : type_of% @OMA.S_oeis_a108954.main := by
  ext n
  simp only [PowerSeries.coeff_mk]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rw [if_neg hn.ne', OMA.S_oeis_a108954.a]
  simp only [Nat.primeCounting, Nat.primeCounting']
  rw [show 2 * n + 1 = n + 1 + n by ring, Nat.count_add, Nat.add_sub_cancel_left, Nat.count_eq_card_filter_range,
    card_filter, card_filter, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun k _ => by ring_nf
