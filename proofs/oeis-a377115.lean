import OMAStatements.S_oeis_a377115
open Nat

open OMA.S_oeis_a377115 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377115.main) := by
  intro h
  let P := (2 ∣ a ·)
  have u : nth P 1 = 2 := nth_count (p := P) (n := 2) (by decide)
  have v : nth P 4 = 5 := nth_count (p := P) (n := 5) (by decide)
  have w : nth P 5 = 6 := nth_count (p := P) (n := 6) (by decide)
  have t := ((h 2 prime_two).2 [2,1,1,2] (by decide)).2.1.2 0
  norm_num [gap,u,v,w,nth_zero_of_zero (p := P) (by decide),P] at t
