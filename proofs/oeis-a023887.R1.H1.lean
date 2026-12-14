import OMAReductions.R_oeis_a023887_R1

theorem OMA.solution : OMA.R_oeis_a023887_R1.H1 := by
  intro n s t
  by_contra u
  push Not at u
  have a : n ≠ 1 := by
    rintro rfl
    exact u 2 0 Nat.prime_two (by norm_num)
  set p := n.minFac with v
  have c : p.Prime := Nat.minFac_prime a
  set a := p ^ n.factorization p with ha
  set b := n / a with hb
  have d : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have e : Nat.Coprime a b := Nat.coprime_ordCompl c s.ne' |>.pow_left _
  have f : b ≠ 1 := by
    intro i
    have h : a = n := by have := d; rw [i, mul_one] at this; exact this
    exact u p (n.factorization p) c h.symm
  have g : b ≠ 0 := by
    intro j; rw [j, mul_zero] at d; omega
  have k : 1 < a := by
    have : 0 < n.factorization p :=
      (Nat.Prime.factorization_pos_of_dvd c s.ne' (Nat.minFac_dvd n))
    exact Nat.one_lt_pow this.ne' c.one_lt
  have l : ArithmeticFunction.sigma n n =
      ArithmeticFunction.sigma n a * ArithmeticFunction.sigma n b := by
    rw [← d]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime e
  have m : ∀ m : ℕ, 1 < m → 1 < ArithmeticFunction.sigma n m := by
    intro m q
    rw [ArithmeticFunction.sigma_apply]
    have i : 1 ∈ m.divisors := Nat.one_mem_divisors.2 (by omega)
    have o : m ∈ m.divisors := Nat.mem_divisors_self m (by omega)
    have r : (1 : ℕ) ≠ m := by omega
    calc 1 < 1 ^ n + m ^ n := by
          have : 0 < m ^ n := pow_pos (by omega) n
          simp; omega
      _ = ∑ d ∈ {1, m}, d ^ n := by rw [Finset.sum_pair r]
      _ ≤ ∑ d ∈ m.divisors, d ^ n := by
          apply Finset.sum_le_sum_of_subset
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  rw [l] at t
  have := Nat.prime_mul_iff.1 t
  rcases this with ⟨_, h⟩ | ⟨_, h⟩
  · have := m b (Nat.lt_of_le_of_ne (Nat.one_le_iff_ne_zero.2 g) (Ne.symm f)); omega
  · have := m a k; omega

