-- Credit: @longvvy
import OMAReductions.R_RiemannZetaValues_transcendental_three_R1
import Mathlib.RingTheory.Algebraic.Basic

open Polynomial

theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R1.H1 := by
  constructor
  · rw [Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)]
    congr 1
    funext n
    have hthree : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
    rw [hthree, Complex.cpow_natCast]
    push_cast
    ring
  · intro x _ hpoly
    change ¬ IsAlgebraic ℚ (algebraMap ℝ ℂ x)
    intro hx
    have hxReal : IsAlgebraic ℚ x :=
      (isAlgebraic_algebraMap_iff Complex.ofReal_injective).mp hx
    obtain ⟨P, hP, hxP⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hxReal
    have hX : (X : ℤ[X]) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero
    apply hpoly (P * X ^ 2) (mul_ne_zero hP hX)
    · rw [natDegree_mul hP hX, natDegree_X_pow]
      omega
    · change aeval x (P * X ^ 2) = 0
      simp [hxP]
