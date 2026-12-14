import OMAStatements.S_mo_369853

-- Problem: mo-369853 (statement written in this run, statements/mo-369853.lean)
-- Credit: @julianibarz

open scoped BigOperators

theorem OMA.mo369853_scaled_sum_bound (a : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ n, ‖a n‖ ≤ M) (f : ℕ → ℕ) (p k x : ℕ) (hx : 0 < x)
    (hpk : p * k ≤ x) :
    ‖(p : ℂ) / (x : ℂ) * ∑ i ∈ Finset.Icc 1 k, a (f i)‖ ≤ M := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hsum : ‖∑ i ∈ Finset.Icc 1 k, a (f i)‖ ≤ (k : ℝ) * M := by
    calc
      _ ≤ ∑ i ∈ Finset.Icc 1 k, ‖a (f i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.Icc 1 k, M := Finset.sum_le_sum fun i _ ↦ ha (f i)
      _ = _ := by simp [nsmul_eq_mul]
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  calc
    _ ≤ ((p : ℝ) / x) * ((k : ℝ) * M) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((p : ℝ) * k / x) * M := by ring
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right
      ((div_le_one hxR).mpr (by exact_mod_cast hpk)) hM
    _ = M := one_mul M

theorem OMA.mo369853_prime_proportion (Q : ℕ) (hQ : 1 < Q) :
    (Nat.primeCounting Q : ℝ) / Q ≤
      Real.log 4 / Real.log (Real.sqrt Q) + Real.sqrt Q / Q := by
  have hQ1 : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := zero_lt_one.trans hQ1
  have hp := Chebyshev.pi_le_log4_mul_div hQ1
  rw [Nat.floor_natCast] at hp
  apply (div_le_iff₀ hQ0).mpr
  calc
    (Nat.primeCounting Q : ℝ) ≤ Real.log 4 * Q / Real.log (Real.sqrt Q) +
        Real.sqrt Q := hp
    _ = (Real.log 4 / Real.log (Real.sqrt Q) + Real.sqrt Q / Q) * Q := by
      rw [add_mul, div_mul_cancel₀ _ hQ0.ne']
      ring

theorem OMA.solution : type_of% @OMA.S_mo_369853.main := by
  intro a M hM ha x Q hx hQ
  dsimp only
  have hterm (p : ℕ) :
      ‖(p : ℂ) / (x : ℂ) * ∑ k ∈ Finset.Icc 1 (x / p), a (p * k) -
        (1 / (x : ℂ)) * ∑ k ∈ Finset.Icc 1 x, a k‖ ≤ 2 * M := by
    refine (norm_sub_le _ _).trans ?_
    have hp := OMA.mo369853_scaled_sum_bound a M hM ha (p * ·) p (x / p) x hx
      (by simpa [Nat.mul_comm] using Nat.div_mul_le_self x p)
    have hall := OMA.mo369853_scaled_sum_bound a M hM ha id 1 x x hx (by simp)
    simp only [Nat.cast_one, id_eq] at hall
    linarith
  have hsum := Finset.sum_le_sum (s := Q.primesLE) fun p _ ↦ hterm p
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting] at hsum
  have hfirst : (∑ p ∈ Q.primesLE,
      ‖(p : ℂ) / (x : ℂ) * ∑ k ∈ Finset.Icc 1 (x / p), a (p * k) -
        (1 / (x : ℂ)) * ∑ k ∈ Finset.Icc 1 x, a k‖) / (Q : ℝ) ≤
      2 * M * ((Nat.primeCounting Q : ℝ) / Q) := by
    calc
      _ ≤ (Nat.primeCounting Q : ℝ) * (2 * M) / Q :=
        div_le_div_of_nonneg_right hsum (by positivity)
      _ = _ := by ring
  exact ⟨hfirst, hfirst.trans (mul_le_mul_of_nonneg_left
    (OMA.mo369853_prime_proportion Q hQ) (by positivity))⟩
