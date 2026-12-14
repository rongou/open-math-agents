import OMAStatements.S_mo_245575
import Mathlib
open OMA.S_mo_245575 Polynomial

/-- Characteristic-2 identities checked as rational-function identities up to explicit multiples
of 2; the degree bound from the X^9 coefficient; non-isomorphism of twists by comparing
coefficients of the Weierstrass change of variables. -/
theorem OMA.solution : type_of% @OMA.S_mo_245575.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ h2 s hs
    refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
    · obtain ⟨x, y⟩ := p
      simp only [moPhi, moPhiInv, Prod.mk.injEq]
      constructor
      · linear_combination (norm := skip) (1 / s ^ 3) * h2
        field_simp; ring
      · linear_combination (norm := skip)
          ((s^10 + s^6*x^2 + s^6 + 2*s^3*x + 2)/s^5) * h2
        field_simp; ring
    · obtain ⟨x, y⟩ := p
      simp only [moPhi, moPhiInv, Prod.mk.injEq]
      constructor
      · linear_combination (norm := skip) s * h2
        field_simp; ring
      · linear_combination (norm := skip) ((s^12 + s^8 + s^2 + 2*s*x + x^2)/s^3) * h2
        field_simp; ring
    · obtain ⟨x, y⟩ := p
      simp only [moSurfaceX, moSurfaceJ, moPhi]
      constructor
      · intro h
        linear_combination (norm := skip) s ^ 8 * h +
          ((-s^17 - s^13 - s^12*y - s^11 - s^10*x - s^9*x^2 - s^8*y - s^7 - s^6*x - s^5*x^2 +
            s^4*x^2 - s^2*y - 2*s*x*y - x^2*y)/s^3) * h2
        field_simp; ring
      · intro h
        linear_combination (norm := skip) (1 / s ^ 8) * h -
          ((-s^17 - s^13 - s^12*y - s^11 - s^10*x - s^9*x^2 - s^8*y - s^7 - s^6*x - s^5*x^2 +
            s^4*x^2 - s^2*y - 2*s*x*y - x^2*y)/s^3/s^8) * h2
        field_simp; ring
  · intro K _ h2
    refine ⟨fun t x y2 => ?_, fun w hw => ?_⟩
    · simp only [moSurfaceJ, moSurfaceJReduced]
      constructor
      · intro h
        linear_combination h - (-t^9 - 4*t^7 - 3*t^6*x - 4*t^5 - 5*t^4*x - t^4 - 2*t^3*x^2 -
          t^3 - 2*t^2*x - t^2 - 2*t*x^2) * h2
      · intro h
        linear_combination h + (-t^9 - 4*t^7 - 3*t^6*x - 4*t^5 - 5*t^4*x - t^4 - 2*t^3*x^2 -
          t^3 - 2*t^2*x - t^2 - 2*t*x^2) * h2
    · apply le_natDegree_of_ne_zero
      have c1 : (w ^ 2).coeff 9 = 0 :=
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_pow_le (by omega))
      have c2 : (X ^ 2 * w).coeff 9 = 0 := by
        rw [coeff_X_pow_mul']
        simp only [show 2 ≤ 9 by norm_num, if_true]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      simp [coeff_add, c1, c2, coeff_X_pow]
  · intro K _ h2 h3 a b d ha hb hd hiso
    obtain ⟨u, r, s, w, hu, hI⟩ := hiso
    have h4 : (2 : K) * 2 ≠ 0 := mul_ne_zero h2 h2
    have hu3 : u ^ 3 ≠ 0 := pow_ne_zero _ hu
    have e1 := hI 0 1
    have e2 := hI 0 (-1)
    have hw : w = 0 := by
      have : (2 * 2) * u ^ 3 * w = 0 := by linear_combination e1 - e2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (mul_ne_zero h4 hu3)
      · exact h
    subst hw
    have e3 := hI 1 1
    have e4 := hI 1 (-1)
    have hs : s = 0 := by
      have : (2 * 2) * u ^ 5 * s = 0 := by linear_combination e3 - e4
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (mul_ne_zero h4 (pow_ne_zero _ hu))
      · exact h
    subst hs
    have e5 := hI 0 0
    have e6 := hI 1 0
    have e7 := hI (-1) 0
    have hr : r = 0 := by
      have : (2 * 3) * u ^ 4 * r = 0 := by linear_combination -(e6 + e7 - 2 * e5)
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (mul_ne_zero (mul_ne_zero h2 h3) (pow_ne_zero _ hu))
      · exact h
    subst hr
    have ha2 : u ^ 2 * (a * d ^ 2 - u ^ 4 * a) = 0 := by
      have : 2 * (u ^ 2 * (a * d ^ 2 - u ^ 4 * a)) = 0 := by linear_combination -(e6 - e7)
      exact (mul_eq_zero.mp this).resolve_left h2
    have hb2 : b * d ^ 3 = u ^ 6 * b := by linear_combination -e5
    have hd2 : d ^ 2 = u ^ 4 := by
      have := (mul_eq_zero.mp ha2).resolve_left (pow_ne_zero _ hu)
      have : a * (d ^ 2 - u ^ 4) = 0 := by linear_combination this
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha)
    have hd3 : d ^ 3 = u ^ 6 := by
      have : b * (d ^ 3 - u ^ 6) = 0 := by linear_combination hb2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
    apply hd u
    have : u ^ 4 * (d - u ^ 2) = 0 := by linear_combination hd3 - d * hd2
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hu))).symm
  · intro L _ a b s hs x y
    simp only [weierstrassCurve]
    constructor
    · intro h; linear_combination s ^ 6 * h
    · intro h
      have h6 : s ^ 6 ≠ 0 := pow_ne_zero _ hs
      apply mul_left_cancel₀ h6
      linear_combination h
  · intro K _ a b d
    simp only [weierstrassDisc]
    constructor <;> ring
