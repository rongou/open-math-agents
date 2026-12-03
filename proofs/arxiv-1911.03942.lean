import OMAStatements.S_arxiv_1911_03942

open MeasureTheory

namespace OMA.Herm

theorem integ (k : ℕ) : Integrable (fun x : ℝ => x ^ k * Real.exp (-2 * x ^ 2)) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by
    have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 2) (by norm_num) (s := (k : ℝ)) hk
  simpa [Real.rpow_natCast] using h

noncomputable def I (k : ℕ) : ℝ := ∫ x : ℝ, x ^ k * Real.exp (-2 * x ^ 2)

theorem I_zero : I 0 = Real.sqrt (Real.pi / 2) := by
  unfold I
  simpa using integral_gaussian 2

theorem rec (k : ℕ) : 4 * I (k + 1) = k * I (k - 1) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ k * Real.exp (-2 * x ^ 2))
      ((k : ℝ) * (x ^ (k - 1) * Real.exp (-2 * x ^ 2)) - 4 * (x ^ (k + 1) * Real.exp (-2 * x ^ 2))) x := by
    intro x
    have h1 := (hasDerivAt_pow k x).mul (((hasDerivAt_pow 2 x).const_mul (-2)).exp)
    refine h1.congr_deriv ?_
    have e : (2 - 1 : ℕ) = 1 := rfl
    rw [e]
    push_cast
    ring
  have hi : Integrable (fun x : ℝ =>
      (k : ℝ) * (x ^ (k - 1) * Real.exp (-2 * x ^ 2)) - 4 * (x ^ (k + 1) * Real.exp (-2 * x ^ 2))) :=
    ((integ (k - 1)).const_mul _).sub ((integ (k + 1)).const_mul _)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd hi (integ k)
  rw [integral_sub ((integ (k - 1)).const_mul _) ((integ (k + 1)).const_mul _),
    integral_const_mul, integral_const_mul] at h0
  unfold I
  linarith

theorem gM_rec (d : ℕ) : OMA.S_arxiv_1911_03942.gaussianMoment (d + 2) =
    ((d : ℝ) + 1) / 4 * OMA.S_arxiv_1911_03942.gaussianMoment d := by
  unfold OMA.S_arxiv_1911_03942.gaussianMoment
  by_cases hd : Even d
  · have hd2 : Even (d + 2) := hd.add (by decide)
    rw [if_pos hd, if_pos hd2]
    have e1 : (d + 2) / 2 = d / 2 + 1 := Nat.add_div_right d (by norm_num)
    have e2 : d + 2 - 1 = d + 1 := by omega
    rw [e1, e2, Nat.doubleFactorial_add_one, pow_succ]
    push_cast
    field_simp
  · have hd2 : ¬ Even (d + 2) := by
      intro h
      apply hd
      rcases h with ⟨r, hr⟩
      exact ⟨r - 1, by omega⟩
    rw [if_neg hd, if_neg hd2, mul_zero]

theorem moment (d : ℕ) : Real.sqrt (2 / Real.pi) * I d = OMA.S_arxiv_1911_03942.gaussianMoment d ∧
    Real.sqrt (2 / Real.pi) * I (d + 1) = OMA.S_arxiv_1911_03942.gaussianMoment (d + 1) := by
  induction d with
  | zero =>
    constructor
    · rw [I_zero, ← Real.sqrt_mul (by positivity)]
      have h : 2 / Real.pi * (Real.pi / 2) = 1 := by
        field_simp
      rw [h, Real.sqrt_one]
      simp [OMA.S_arxiv_1911_03942.gaussianMoment]
    · have h := rec 0
      simp only [Nat.cast_zero, zero_mul, zero_add] at h
      have h1 : I 1 = 0 := by linarith
      rw [zero_add, h1, mul_zero]
      simp [OMA.S_arxiv_1911_03942.gaussianMoment]
  | succ d ih =>
    refine ⟨ih.2, ?_⟩
    have h := rec (d + 1)
    simp only [Nat.add_sub_cancel] at h
    rw [show d + 1 + 1 = d + 2 from rfl, gM_rec, ← ih.1]
    have h2 : I (d + 2) = ((d : ℝ) + 1) / 4 * I d := by
      push_cast at h
      linarith
    rw [h2]
    ring

theorem gen (p : Polynomial ℝ) :
    Real.sqrt (2 / Real.pi) * (∫ x : ℝ, p.eval x * Real.exp (-2 * x ^ 2)) =
      ∑ d ∈ p.support, p.coeff d * OMA.S_arxiv_1911_03942.gaussianMoment d := by
  have h1 : ∀ x : ℝ, p.eval x * Real.exp (-2 * x ^ 2) =
      ∑ d ∈ p.support, p.coeff d * (x ^ d * Real.exp (-2 * x ^ 2)) := by
    intro x
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    ring
  simp_rw [h1]
  rw [integral_finsetSum _ (fun d _ => (integ d).const_mul _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [integral_const_mul, ← (moment d).1]
  unfold I
  ring

end OMA.Herm

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03942.main := by
  intro n m l k
  exact OMA.Herm.gen _
