import OMAStatements.S_oeis_a227387

/-!
A227387. Same argument as the earlier proof: `M = ∏ p^e` below has `σ(M) > 7M`, and `σ(Mt) ≥ t σ(M)`.
By Dirichlet's theorem there are infinitely many primes `p ≡ -1 (mod M)`; for each, `M ∣ p + 1`, so
`σ(p + 1) > 7(p + 1) = 7 σ(p)`.
-/

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

private def pw : Finset (ℕ × ℕ) :=
  {(2,6), (3,4), (5,3), (7,3), (11,2), (13,2), (17,2), (19,2),
   (23,1), (29,1), (31,1), (37,1), (41,1), (43,1), (47,1)}

private def M : ℕ := ∏ pe ∈ pw, pe.1 ^ pe.2

instance : NeZero M := ⟨by decide +kernel⟩

private lemma ab : 7 * M < σ 1 M := by
  have hp : ∀ pe ∈ pw, pe.1.Prime := by decide +kernel
  rw [M, isMultiplicative_sigma.map_prod _ _ (by decide +kernel),
    prod_congr rfl fun pe hpe => sigma_one_apply_prime_pow (hp pe hpe)]
  decide +kernel

private lemma sm {m t : ℕ} (hmt : m * t ≠ 0) : t * σ 1 m ≤ σ 1 (m * t) := by
  simp only [sigma_eq_sum_div, pow_one, mul_sum]
  exact (sum_congr rfl fun d hd => by
      rw [mul_comm m t, Nat.mul_div_assoc _ (Nat.dvd_of_mem_divisors hd)]).trans_le
    (sum_le_sum_of_subset fun d hd =>
      Nat.mem_divisors.2 ⟨(Nat.dvd_of_mem_divisors hd).trans (dvd_mul_right m t), hmt⟩)

theorem OMA.solution : type_of% @OMA.S_oeis_a227387.main := by
  refine (Nat.infinite_setOfPred_prime_and_eq_mod (q := M) isUnit_one.neg).mono fun p hp => ?_
  obtain ⟨hp, hmod⟩ := hp
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff (p + 1) M).1 (by simp [hmod])
  have hle := sm (m := M) (t := t) (by omega)
  have hlt := Nat.mul_lt_mul_of_pos_left ab (Nat.pos_of_ne_zero (n := t) (by rintro rfl; simp at ht))
  rw [← ht] at hle
  refine ⟨hp.two_le, ?_⟩
  rw [sigma_one_apply p, hp.divisors, sum_pair hp.ne_one.symm]
  generalize M = K at *
  linarith

