import OMAStatements.S_oeis_a002791

-- Credit: @ivillar. Sum the three individual divisor indicators directly.
open OMA.S_oeis_a002791 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a002791.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have h : ∑ d ∈ n.divisors, (4*(d:ℤ)) =
      ∑ d ∈ n.divisors, ((if d≤4 then (d:ℤ)^2 else 0)+4*(if 4<d then (d:ℤ) else 0)+
        (if d=1 then 3 else 0)+(if d=2 then 4 else 0)+(if d=3 then 3 else 0)) := by
    apply sum_congr rfl
    intro d hd
    have hp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega : 0<n)
    by_cases h : d≤4
    · interval_cases d <;> decide
    · simp [show ¬d≤4 from h,show 4<d by omega,show d≠1 by omega,show d≠2 by omega,show d≠3 by omega]
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',Nat.mem_divisors,hn0,and_true,one_dvd,if_true] at h
  rw [← sum_filter,← sum_filter] at h
  simp [hn0] at h
  rw [a,ArithmeticFunction.sigma_one_apply]
  push_cast
  have hr : n%6<6 := Nat.mod_lt _ (by decide)
  have hf : f (n%6) = 3+(if 2∣n then 4 else 0)+(if 3∣n then 3 else 0) := by
    generalize he : n%6=r at hr ⊢
    interval_cases r <;> simp [f] <;> split_ifs <;> omega
  rw [hf]
  linarith
