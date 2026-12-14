import OMAStatements.S_mo_63377
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_63377 MeasureTheory

namespace OMA.P_mo_63377

private lemma hasDerivAt_antideriv (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (antideriv a f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a x)
    (hf.stronglyMeasurableAtFilter volume (nhds x)) hf.continuousAt

private lemma continuous_antideriv (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (antideriv a f) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_antideriv a hf x).continuousAt

private lemma cauchy_schwarz_ab {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b)) :
    (∫ x in a..b, u x * v x) ^ 2 ≤
      (∫ x in a..b, (u x) ^ 2) * (∫ x in a..b, (v x) ^ 2) := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hiu2 : IntervalIntegrable (fun x => (u x) ^ 2) volume a b :=
    (huIcc ▸ (hu.pow 2)).intervalIntegrable
  have hiv2 : IntervalIntegrable (fun x => (v x) ^ 2) volume a b :=
    (huIcc ▸ (hv.pow 2)).intervalIntegrable
  have hiuv : IntervalIntegrable (fun x => u x * v x) volume a b :=
    (huIcc ▸ (hu.mul hv)).intervalIntegrable
  set A := ∫ x in a..b, (u x) ^ 2
  set B := ∫ x in a..b, (v x) ^ 2
  set S := ∫ x in a..b, u x * v x
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * S + B := by
    intro t
    have hnn : 0 ≤ ∫ x in a..b, (t * u x - v x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
    have hexp : (fun x => (t * u x - v x) ^ 2) =
        fun x => (t ^ 2 * (u x) ^ 2 - (2 * t) * (u x * v x)) + (v x) ^ 2 := by
      funext x; ring
    rw [hexp,
      intervalIntegral.integral_add ((hiu2.const_mul (t ^ 2)).sub (hiuv.const_mul (2 * t))) hiv2,
      intervalIntegral.integral_sub (hiu2.const_mul (t ^ 2)) (hiuv.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, zero_mul]
    have hS0 : S = 0 := by
      by_contra hSne
      have h1 := hquad ((B + 1) / (2 * S))
      rw [← hA0, mul_zero, zero_sub] at h1
      have hcancel : 2 * ((B + 1) / (2 * S)) * S = B + 1 := by
        field_simp [hSne]
      linarith
    rw [hS0]
    norm_num
  · have h1 := hquad (S / A)
    have hmul := mul_nonneg (le_of_lt hA_pos) h1
    have hsimp : A * ((S / A) ^ 2 * A - 2 * (S / A) * S + B) = A * B - S ^ 2 := by
      have hAne : A ≠ 0 := ne_of_gt hA_pos
      field_simp [hAne]
      ring
    linarith

end OMA.P_mo_63377

theorem OMA.solution : type_of% @OMA.S_mo_63377.main := by
  intro a b hab f hf hzero
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hFa : antideriv a f a = 0 := by simp [antideriv]
  have hFb : antideriv a f b = 0 := hzero
  have hFcont : Continuous (antideriv a f) := OMA.P_mo_63377.continuous_antideriv a hf
  have hibp : ∀ (φ : ℝ → ℝ),
      (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ φ x) →
      ContinuousOn φ (Set.Icc a b) →
      ContinuousOn (deriv φ) (Set.Icc a b) →
      (∫ x in a..b, f x * φ x) = -(∫ x in a..b, antideriv a f x * deriv φ x) := by
    intro φ hφdiff hφcont hφ'cont
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun s => antideriv a f s * φ s)
          (f x * φ x + antideriv a f x * deriv φ x) x := by
      intro x hx
      rw [huIcc] at hx
      exact (OMA.P_mo_63377.hasDerivAt_antideriv a hf x).mul (hφdiff x hx).hasDerivAt
    have hi1 : IntervalIntegrable (fun x => f x * φ x) volume a b :=
      (huIcc ▸ (hf.continuousOn.mul hφcont)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun x => antideriv a f x * deriv φ x) volume a b :=
      (huIcc ▸ (hFcont.continuousOn.mul hφ'cont)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.add hi2)
    rw [hFb, hFa, zero_mul, zero_mul, sub_self, intervalIntegral.integral_add hi1 hi2] at hftc
    linarith
  refine ⟨hFa, hFb, ?_, ?_⟩
  · intro φ hφdiff hφcont hφ'cont
    have heq := hibp φ hφdiff hφcont hφ'cont
    refine ⟨heq, ?_⟩
    rw [heq, neg_sq]
    exact OMA.P_mo_63377.cauchy_schwarz_ab hab hFcont.continuousOn hφ'cont
  · let φ : ℝ → ℝ := fun x => -antideriv a (antideriv a f) x
    have hφderiv : ∀ x : ℝ, HasDerivAt φ (-antideriv a f x) x := fun x =>
      (OMA.P_mo_63377.hasDerivAt_antideriv a hFcont x).neg
    have hφ'eq : deriv φ = fun x => -antideriv a f x := by
      funext x
      exact (hφderiv x).deriv
    have hφcont : Continuous φ :=
      continuous_iff_continuousAt.mpr fun x => (hφderiv x).continuousAt
    refine ⟨φ, hφderiv, by simp [hφ'eq, hFa], by simp [hφ'eq, hFb], ?_, ?_⟩
    · have heq := hibp φ (fun x _ => (hφderiv x).differentiableAt) hφcont.continuousOn
        (by rw [hφ'eq]; exact hFcont.neg.continuousOn)
      rw [heq, hφ'eq]
      have hfun : (fun x => antideriv a f x * -antideriv a f x) =
          fun x => -((antideriv a f x) ^ 2) := by funext x; ring
      rw [hfun, intervalIntegral.integral_neg, neg_neg]
    · rw [hφ'eq]
      refine intervalIntegral.integral_congr fun x _ => by ring
