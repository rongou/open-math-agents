import OMAStatements.S_mo_498169
import Mathlib

-- The Fermat quartic x^4 + y^4 + z^4 = 0 (genus 3) has the 3 > g - 1 automorphisms 1,
-- diag(i, -1, 1), diag(-1, i, 1): each ratio of two has distinct eigenvalues, so two of them
-- agree only at coordinate points, and no coordinate point lies on the curve.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_498169
open OMA.S_mo_498169 MvPolynomial Complex

/-- The Fermat quartic. -/
noncomputable def fermat : MvPolynomial (Fin 3) ℂ := X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4

lemma eval_fermat (v : Fin 3 → ℂ) : eval v fermat = v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 := by
  simp [fermat]

lemma hom_fermat : fermat.IsHomogeneous 4 :=
  ((isHomogeneous_X_pow 0 4).add (isHomogeneous_X_pow 1 4)).add (isHomogeneous_X_pow 2 4)

lemma pderiv_fermat (i : Fin 3) (v : Fin 3 → ℂ) : eval v (pderiv i fermat) = 4 * v i ^ 3 := by
  fin_cases i <;> simp [fermat, pderiv_X]

lemma smooth_fermat : IsSmoothPlaneCurve fermat := by
  intro v hv
  by_contra h
  simp only [not_exists, not_not] at h
  apply hv
  funext i
  have := h i
  rw [pderiv_fermat] at this
  simpa using this

lemma point_fermat : ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ eval v fermat = 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by norm_num : 0 < 4)
  refine ⟨![1, z, 0], fun h => by simpa using congrFun h 0, ?_⟩
  rw [eval_fermat]
  simp [hz]

/-- The three pairwise products and the Fermat form vanish only at the origin. -/
lemma key (x y z : ℂ) (hxy : x * y = 0) (hxz : x * z = 0) (hyz : y * z = 0)
    (hF : x ^ 4 + y ^ 4 + z ^ 4 = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  rcases eq_or_ne x 0 with hx | hx
  · subst hx
    rcases eq_or_ne y 0 with hy | hy
    · subst hy
      simp at hF
      exact ⟨rfl, rfl, hF⟩
    · have hz : z = 0 := (mul_eq_zero.1 hyz).resolve_left hy
      subst hz
      simp at hF
      exact absurd hF hy
  · have hy : y = 0 := (mul_eq_zero.1 hxy).resolve_left hx
    have hz : z = 0 := (mul_eq_zero.1 hxz).resolve_left hx
    subst hy hz
    simp at hF
    exact absurd hF hx

/-- Two diagonal maps whose ratio has three distinct eigenvalues never agree at a point of the
Fermat quartic: an agreement point would be a fixed point of the ratio, hence a coordinate
point, and no coordinate point lies on the curve. -/
lemma no_meet (p q : Fin 3 → ℂ) (h01 : p 0 * q 1 ≠ p 1 * q 0) (h02 : p 0 * q 2 ≠ p 2 * q 0)
    (h12 : p 1 * q 2 ≠ p 2 * q 1) (v : Fin 3 → ℂ) (hv : v ≠ 0)
    (hF : v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 = 0) (c : ℂ) :
    (Matrix.diagonal p).mulVec v ≠ c • (Matrix.diagonal q).mulVec v := by
  intro h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at e0 e1 e2
  have m01 : v 0 * v 1 = 0 := by
    have : v 0 * v 1 * (p 0 * q 1 - p 1 * q 0) = 0 := by
      linear_combination (q 1 * v 1) * e0 - (q 0 * v 0) * e1
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h01)
  have m02 : v 0 * v 2 = 0 := by
    have : v 0 * v 2 * (p 0 * q 2 - p 2 * q 0) = 0 := by
      linear_combination (q 2 * v 2) * e0 - (q 0 * v 0) * e2
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h02)
  have m12 : v 1 * v 2 = 0 := by
    have : v 1 * v 2 * (p 1 * q 2 - p 2 * q 1) = 0 := by
      linear_combination (q 2 * v 2) * e1 - (q 1 * v 1) * e2
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h12)
  obtain ⟨a, b, d⟩ := key _ _ _ m01 m02 m12 hF
  apply hv
  funext i
  fin_cases i <;> simp [a, b, d]

/-- Diagonals of the three automorphisms: the identity, `diag(i, -1, 1)` and `diag(-1, i, 1)`. -/
noncomputable def D : Fin 3 → Fin 3 → ℂ := ![![1, 1, 1], ![I, -1, 1], ![-1, I, 1]]

lemma D_pow (k i : Fin 3) : D k i ^ 4 = 1 := by
  fin_cases k <;> fin_cases i <;> simp [D] <;> norm_num [I_pow_four]

end OMA.P_mo_498169

open OMA.S_mo_498169 MvPolynomial Complex OMA.P_mo_498169 in
theorem OMA.solution : type_of% @OMA.S_mo_498169.main := by
  refine ⟨4, fermat, le_refl _, hom_fermat, smooth_fermat, point_fermat, 3,
    fun k => Matrix.diagonal (D k), by norm_num, fun k => ⟨?_, fun v => ?_⟩,
    fun k l hkl v hv hF c => ?_⟩
  · rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    fin_cases k <;> simp [D, Fin.prod_univ_three]
  · rw [eval_fermat, eval_fermat]
    simp only [Matrix.mulVec_diagonal, mul_pow, D_pow, one_mul]
  · rw [eval_fermat] at hF
    fin_cases k <;> fin_cases l <;> simp at hkl <;>
      exact no_meet _ _ (by simp [D]; norm_num [Complex.ext_iff])
        (by simp [D]; norm_num [Complex.ext_iff]) (by simp [D]; norm_num [Complex.ext_iff])
        v hv hF c
