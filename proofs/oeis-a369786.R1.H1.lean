import OMAReductions.R_oeis_a369786_R1
import Mathlib

-- Step oeis-a369786.R1.H1: hypothesis H1 of reduction oeis-a369786.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a369786 Polynomial Finset Filter
open scoped Topology Asymptotics
open OMA.S_oeis_a369786 Filter


open OMA.S_oeis_a369786 Polynomial

theorem OMA.solution : OMA.R_oeis_a369786_R1.H1 := by
  unfold OMA.R_oeis_a369786_R1.H1
  intro n
  induction n with
  | zero =>
    have h : poly 0 = 1 := by simp [poly]
    rw [h]
    constructor
    · simp
    · change reverse (C (1 : ℕ)) = C 1
      simp [reverse]
  | succ n ih =>
    have step : poly (n+1) = poly n * (X ^ ((n+1)^2) + C 1) := by
      unfold poly
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n+1)]
      simp [add_comm]
    have hn : poly n ≠ 0 := by
      intro he
      by_cases hz : n = 0
      · simp [hz, poly] at he
      · have hd := ih.1
        rw [he, natDegree_zero] at hd
        have hp : 0 < n*(n+1)*(2*n+1) := by positivity
        omega
    have hf : (X ^ ((n+1)^2) + C 1 : Polynomial ℕ) ≠ 0 := by
      intro he
      have hd := congrArg natDegree he
      rw [natDegree_X_pow_add_C, natDegree_zero] at hd
      simp at hd
    rw [step]
    constructor
    · rw [natDegree_mul hn hf, natDegree_X_pow_add_C, mul_add, ih.1]
      ring
    · rw [reverse_mul_of_domain, ih.2]
      congr 1
      rw [reverse, natDegree_X_pow_add_C, reflect_add, reflect_monomial,
        reflect_C, revAt_le le_rfl]
      simp [add_comm]
