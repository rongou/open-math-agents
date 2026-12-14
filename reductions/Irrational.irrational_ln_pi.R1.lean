import FormalConjectures.Wikipedia.Irrational

-- Reduction Irrational.irrational_ln_pi.R1 of Open questions on irrationality of numbers — irrational ln pi
-- Credit: @green-notes
-- Reduces the irrationality of log(pi) to Schanuel's conjecture (H1) and a finite-extension transcendence degree bridge from adjoined {a, I*b, 1, -1} to algebraic independence of {a, b} (H2).

namespace OMA.R_Irrational_irrational_ln_pi_R1

def H1 : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

def H2 : Prop :=
  ∀ a b : ℝ,
    (2 : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ ({(a : ℂ), Complex.I * (b : ℂ), 1, -1} : Set ℂ)) →
    AlgebraicIndependent ℚ ![a, b]

theorem main : H1 → H2 → type_of% @Irrational.irrational_ln_pi := by
  intro h1 h2
  set z : Fin 2 → ℂ := ![Complex.I * (Real.pi : ℂ), 1]
  have hz_indep : LinearIndependent ℚ z := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
      eq_ratCast] at hg
    have him := congrArg Complex.im hg
    have hre := congrArg Complex.re hg
    simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero, zero_add, one_mul, mul_one, mul_zero,
      Complex.add_re, Complex.mul_re, Complex.zero_re, sub_zero] at him hre
    have hg0 : g 0 = 0 := by
      have : (g 0 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right Real.pi_ne_zero
      exact_mod_cast this
    have hg1 : g 1 = 0 := by exact_mod_cast hre
    fin_cases i
    · exact hg0
    · exact hg1
  have htrdeg := h1 2 z hz_indep
  have hrange : Set.range z ∪ Set.range (Complex.exp ∘ z) =
      ({(Real.exp 1 : ℂ), Complex.I * (Real.pi : ℂ), 1, -1} : Set ℂ) := by
    ext w
    simp only [Set.mem_union, Set.mem_range, Function.comp_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.exists_fin_two, z, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ((hw | hw) | (hw | hw))
      · right; left; exact hw.symm
      · right; right; left; exact hw.symm
      · right; right; right
        rw [← hw, mul_comm, Complex.exp_pi_mul_I]
      · left
        rw [← hw, Complex.ofReal_exp, Complex.ofReal_one]
    · rintro (rfl | rfl | rfl | rfl)
      · right; right; rw [Complex.ofReal_exp, Complex.ofReal_one]
      · left; left; rfl
      · left; right; rfl
      · right; left; rw [mul_comm, Complex.exp_pi_mul_I]
  have htrdeg' : (2 : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ ({(Real.exp 1 : ℂ), Complex.I * (Real.pi : ℂ), 1, -1} : Set ℂ)) :=
    (congrArg (fun s : Set ℂ =>
      (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s)) hrange).mp htrdeg
  have halg : AlgebraicIndependent ℚ ![Real.exp 1, Real.pi] :=
    h2 (Real.exp 1) Real.pi htrdeg'
  rintro ⟨q, hq⟩
  have hq' : (q.den : ℝ) * Real.log Real.pi = (q.num : ℝ) := by
    have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den q).symm
    rw [hq_eq] at hq
    have hden_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
    rw [div_eq_iff (ne_of_gt hden_pos)] at hq
    linarith
  have hexp_eq : Real.pi ^ q.den = Real.exp (q.num : ℝ) := by
    calc Real.pi ^ q.den
      _ = Real.exp ((q.den : ℝ) * Real.log Real.pi) := by
          rw [Real.exp_nat_mul, Real.exp_log Real.pi_pos]
      _ = Real.exp (q.num : ℝ) := by rw [hq']
  have h_aeval_zero : ∀ P : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.aeval ![Real.exp 1, Real.pi] P = 0 → P = 0 :=
    fun P hP => halg (hP.trans (map_zero _).symm)
  rcases le_or_gt 0 q.num with hnum_nn | hnum_neg
  · set m : ℕ := q.num.toNat
    have hm : (m : ℤ) = q.num := Int.toNat_of_nonneg hnum_nn
    have hpow_eq : Real.pi ^ q.den = (Real.exp 1) ^ m := by
      rw [hexp_eq, ← Real.exp_nat_mul, mul_one, ← hm]
      simp
    set P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ q.den - MvPolynomial.X 0 ^ m
    have hP0 : MvPolynomial.aeval ![Real.exp 1, Real.pi] P = 0 := by
      simp [P, hpow_eq]
    have hP_ne : P ≠ 0 := by
      intro hP_zero
      have hev := congrArg (MvPolynomial.aeval (![(1 : ℚ), 2])) hP_zero
      simp only [P, map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero, one_pow, map_zero] at hev
      have hgt : (1 : ℚ) < (2 : ℚ) ^ q.den := one_lt_pow₀ (by norm_num) q.den_nz
      linarith
    exact hP_ne (h_aeval_zero P hP0)
  · set m : ℕ := (-q.num).toNat
    have hm : (m : ℤ) = -q.num := Int.toNat_of_nonneg (by omega)
    have hpow_eq : Real.pi ^ q.den * (Real.exp 1) ^ m = 1 := by
      rw [hexp_eq, ← Real.exp_nat_mul, mul_one, ← Real.exp_add]
      have hsum0 : (q.num : ℝ) + (m : ℝ) = 0 := by exact_mod_cast (by omega : q.num + (m : ℤ) = 0)
      rw [hsum0, Real.exp_zero]
    set P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ q.den * MvPolynomial.X 0 ^ m - 1
    have hP0 : MvPolynomial.aeval ![Real.exp 1, Real.pi] P = 0 := by
      simp only [P, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X,
        Matrix.cons_val_one, Matrix.cons_val_zero, sub_eq_zero]
      exact hpow_eq
    have hP_ne : P ≠ 0 := by
      intro hP_zero
      have hev := congrArg (MvPolynomial.aeval (![(0 : ℚ), 0])) hP_zero
      simp only [P, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X,
        Matrix.cons_val_one, Matrix.cons_val_zero, zero_pow q.den_nz, zero_mul,
        zero_sub, map_zero] at hev
      norm_num at hev
    exact hP_ne (h_aeval_zero P hP0)

end OMA.R_Irrational_irrational_ln_pi_R1
