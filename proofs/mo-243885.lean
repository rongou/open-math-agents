import OMAStatements.S_mo_243885
import Mathlib

open OMA.S_mo_243885

lemma OMA243885_sq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    ((Real.sqrt (1 - q ^ (2 * k)) : ℂ)) * (Real.sqrt (1 - q ^ (2 * k)) : ℂ)
      = 1 - (q : ℂ) ^ (2 * k) := by
  have h : 0 ≤ 1 - q ^ (2 * k) := by
    have : q ^ (2 * k) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    linarith
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt h]
  push_cast; ring

lemma OMA243885_chars : ∀ q : ℝ, 0 < q → q < 1 → ∀ a c : ℂ, (star a * a + star c * c = 1 ∧ a * star a + (q : ℂ) ^ 2 * (c * star c) = 1 ∧
        a * c = q * (c * a) ∧ a * star c = q * (star c * a)) ↔ (c = 0 ∧ star a * a = 1) := by
  intro q hq0 hq1 a c
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hq : (1 - (q : ℂ)) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hac : a * c = 0 := by
      have : (1 - (q : ℂ)) * (a * c) = 0 := by linear_combination h3
      exact (mul_eq_zero.1 this).resolve_left hq
    rcases mul_eq_zero.1 hac with ha | hc
    · exfalso
      subst ha
      have e : ((q : ℂ) ^ 2 - 1) = 0 := by
        have : star c * c = c * star c := mul_comm _ _
        simp at h1 h2
        linear_combination h2 - (q:ℂ)^2 * h1 + (q:ℂ)^2 * this
      have e' : ((q ^ 2 - 1 : ℝ) : ℂ) = 0 := by push_cast; exact e
      rw [Complex.ofReal_eq_zero] at e'
      nlinarith
    · subst hc; simpa using h1
  · rintro ⟨rfl, h⟩
    refine ⟨by simpa using h, ?_, by simp, by simp⟩
    simpa [mul_comm] using h

lemma OMA243885_exp (θ : ℝ) : Complex.exp (-(θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

lemma OMA243885_rep (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (θ : ℝ) :
      (∀ m n : ℕ, opA q (Pi.single n 1) m = star (opAstar q (Pi.single m 1) n)) ∧
      (∀ m n : ℕ, opC q θ (Pi.single n 1) m = star (opCstar q θ (Pi.single m 1) n)) ∧
      (∀ x, opAstar q (opA q x) + opCstar q θ (opC q θ x) = x) ∧
      (∀ x, opA q (opAstar q x) + (q : ℂ) ^ 2 • opC q θ (opCstar q θ x) = x) ∧
      (∀ x, opC q θ (opCstar q θ x) = opCstar q θ (opC q θ x)) ∧
      (∀ x, opA q (opC q θ x) = (q : ℂ) • opC q θ (opA q x)) ∧
      (∀ x, opA q (opCstar q θ x) = (q : ℂ) • opCstar q θ (opA q x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n
    cases n with
    | zero => simp [opA, opAstar]
    | succ k =>
      by_cases h : m = k
      · subst h; simp [opA, opAstar, Complex.conj_ofReal]
      · simp [opA, opAstar, h, Ne.symm h]
  · intro m n
    by_cases h : m = n
    · subst h; simp [opC, opCstar, ← Complex.exp_conj, Complex.conj_ofReal, map_neg]
    · simp [opC, opCstar, h, Ne.symm h]
  · intro x; funext n
    cases n with
    | zero =>
      simp only [Pi.add_apply, opAstar, opCstar, opC]
      rw [zero_add, pow_zero]; linear_combination (x 0) * OMA243885_exp θ
    | succ k =>
      simp only [Pi.add_apply, opAstar, opCstar, opC, opA]
      linear_combination (x (k+1)) * OMA243885_sq q hq0 hq1 (k+1) + (q:ℂ)^(2*(k+1)) * x (k+1) * OMA243885_exp θ
  · intro x; funext n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, opAstar, opCstar, opC, opA]
    linear_combination (x n) * OMA243885_sq q hq0 hq1 (n+1) + (q:ℂ)^(2*(n+1)) * x n * OMA243885_exp θ
  · intro x; funext n; simp [opC, opCstar]; ring
  · intro x; funext n; simp [opA, opC]; ring
  · intro x; funext n; simp [opA, opCstar]; ring

theorem OMA.solution : type_of% @OMA.S_mo_243885.main := by
  intro q hq0 hq1
  exact ⟨OMA243885_chars q hq0 hq1, OMA243885_rep q hq0 hq1⟩
