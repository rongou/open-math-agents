import OMAStatements.S_oeis_a363151
import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-! Von Staudt–Clausen bounds the denominator of each Bernoulli number by a
primorial. A single squared primorial then clears every term of the convolution. -/

open Finset

private theorem bernoulliDenDvdPrimorial (j : ℕ) :
    (bernoulli' j).den ∣ primorial (j + 1) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
    let primes := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)
    let correction := ∑ q ∈ primes, (1 : ℚ) / q
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    change (z : ℚ) = bernoulli (2 * k) + correction at hz
    rw [eq_sub_of_add_eq hz.symm]
    refine (Rat.sub_den_dvd_lcm _ _).trans ?_
    simp only [Rat.den_intCast, Nat.lcm_one_left]
    refine (Rat.den_sum_dvd_lcm_den primes _).trans (Finset.lcm_dvd fun q hq => ?_)
    obtain ⟨hqRange, hqPrime, _⟩ := Finset.mem_filter.mp hq
    rw [one_div, Rat.inv_natCast_den_of_pos hqPrime.pos]
    exact hqPrime.dvd_primorial_iff.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hqRange))
  · rcases k with _ | k
    · rw [show 2 * 0 + 1 = 1 by rfl, bernoulli'_one]
      change (1 / ((2 : ℕ) : ℚ)).den ∣ primorial 2
      rw [one_div, Rat.inv_natCast_den_of_pos (by decide : 0 < (2 : ℕ)), primorial_two]
    · rw [bernoulli'_eq_zero_of_odd ⟨k + 1, rfl⟩ (by omega)]
      simp

theorem OMA.solution : type_of% @OMA.S_oeis_a363151.main := by
  intro n p hp divisible
  unfold OMA.S_oeis_a363151.a at divisible
  simp only [Polynomial.bernoulli_eval_one] at divisible
  let P := primorial (n + 1)
  have termDen (j : ℕ) (hj : j ≤ n) : (bernoulli' j).den ∣ P :=
    (bernoulliDenDvdPrimorial j).trans (primorial_dvd_primorial (by omega))
  have bound := (Rat.den_sum_dvd_lcm_den (range (n + 1))
    (fun j => bernoulli' j * bernoulli' (n - j))).trans
      (Finset.lcm_dvd (a := P ^ 2) fun j hj => by
        have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [pow_two]
        exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul (termDen j hj')
          (termDen (n - j) (Nat.sub_le ..))))
  have impossible := divisible.trans bound
  have hP : P ≠ 0 := primorial_ne_zero _
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hP), Nat.factorization_pow] at impossible
  have exponent := (Nat.squarefree_iff_factorization_le_one hP).mp (squarefree_primorial _) p
  simp at impossible
  omega
