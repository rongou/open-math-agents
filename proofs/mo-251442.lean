import OMAStatements.S_mo_251442
open Nat

open OMA.S_mo_251442

theorem OMA.solution : type_of% @OMA.S_mo_251442.main := by
  intro k m n
  by_cases hm : k ≤ m
  · have hm0 := (choose_pos hm).ne'
    by_cases hn : k ≤ n
    · simp only [not_lt.mpr hm, false_or, hn, true_and]
      rw [← factorization_le_iff_dvd (choose_pos hn).ne' hm0]
      constructor
      · intro h p hp
        simpa only [carries, ← factorization_choose hp hn (lt_succ_self _),
          ← factorization_choose hp hm (lt_succ_self _)] using h p
      · intro h p
        by_cases hp : p.Prime
        · simpa only [carries, ← factorization_choose hp hn (lt_succ_self _),
            ← factorization_choose hp hm (lt_succ_self _)] using h p hp
        · simp [factorization_eq_zero_of_not_prime _ hp]
    · simp [choose_eq_zero_of_lt (lt_of_not_ge hn), hn, not_lt.mpr hm, hm0]
  · simp [choose_eq_zero_of_lt (lt_of_not_ge hm), lt_of_not_ge hm]
