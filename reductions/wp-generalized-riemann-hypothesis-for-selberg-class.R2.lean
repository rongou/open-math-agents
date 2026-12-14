import OMAStatements.S_wp_generalized_riemann_hypothesis_for_selberg_class

-- Reduction wp-generalized-riemann-hypothesis-for-selberg-class.R2 of wp-generalized-riemann-hypothesis-for-selberg-class
-- Credit: @bigdegenenergy

/-!
# Selberg-Degree Dichotomy and Functional-Equation Reflection for Selberg-Class GRH

Decomposes Selberg's Generalized Riemann Hypothesis by the Selberg degree
`d_F = 2 * ∑ i, lam i` of the functional equation datum `(k, Q, lam, mu, ω)` and combines
both regimes with functional-equation reflection across the critical line `Re s = 1 / 2`:

* `H1` (Degree-zero / Conrey-Ghosh regime, `d_F = 0`): Any function in the Selberg class
  satisfying a Gamma-free functional equation
  `Q ^ s * F s = ω * conj (Q ^ (1 - conj s) * F (1 - conj s))` is zero-free on the
  half-closed right critical strip `1 / 2 ≤ s.re < 1`.
* `H2` (Positive-degree open regime, `d_F = 2 * ∑ i, lam i > 0`): Any function in the
  Selberg class admitting a functional equation of strictly positive Selberg degree
  `0 < 2 * ∑ i, lam i` is zero-free on the open right critical strip `1 / 2 < s.re < 1`.

In `main`, we prove:
1. Every `(a, F)` in `InSelbergClass` is zero-free on `1 / 2 < s.re < 1`: if its functional
   equation has `k = 0` Gamma factors, the empty Gamma product is `1` and `H1` applies; if
   `k ≥ 1`, positivity of each `lam i` yields `0 < 2 * ∑ i, lam i` and `H2` applies.
2. Any zero in `0 < s.re < 1 / 2` reflects via `w = 1 - conj s` to a zero in
   `1 / 2 < w.re < 1`, since `Q ^ w ≠ 0` for `Q > 0` and `Complex.Gamma (lam i * w + mu i) ≠ 0`
   when `Re (lam i * w + mu i) = lam i * (1 - s.re) + (mu i).re > 0`.
3. Consequently, every zero of `F` in `0 < s.re < 1` satisfies `s.re = 1 / 2`.
-/

namespace OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R2

open OMA.S_wp_generalized_riemann_hypothesis_for_selberg_class

/-- Degree-zero Selberg class zero-freeness (Conrey-Ghosh theorem): any Selberg class
function admitting a Gamma-free functional equation has no zeros in `1 / 2 ≤ Re s < 1`. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℂ) (F : ℂ → ℂ), InSelbergClass a F →
    (∃ (Q : ℝ) (ω : ℂ), 0 < Q ∧ ‖ω‖ = 1 ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 →
        (Q : ℂ) ^ s * F s =
          ω * starRingEnd ℂ ((Q : ℂ) ^ (1 - starRingEnd ℂ s) * F (1 - starRingEnd ℂ s))) →
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → F s ≠ 0

/-- Positive-degree Selberg class zero-freeness in the open right critical strip: any Selberg
class function with Selberg degree `2 * ∑ i, lam i > 0` has no zeros in `1 / 2 < Re s < 1`. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℂ) (F : ℂ → ℂ), InSelbergClass a F →
    (∃ (k : ℕ) (Q : ℝ) (lam : Fin k → ℝ) (mu : Fin k → ℂ) (ω : ℂ),
      0 < Q ∧ (∀ i, 0 < lam i) ∧ (∀ i, 0 ≤ (mu i).re) ∧ ‖ω‖ = 1 ∧
      0 < 2 * ∑ i, lam i ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 →
        (Q : ℂ) ^ s * (∏ i, Complex.Gamma (lam i * s + mu i)) * F s =
          ω * starRingEnd ℂ
            ((Q : ℂ) ^ (1 - starRingEnd ℂ s) *
              (∏ i, Complex.Gamma (lam i * (1 - starRingEnd ℂ s) + mu i)) *
              F (1 - starRingEnd ℂ s))) →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → F s ≠ 0

/-- Combining `H1` (degree zero, `k = 0`) and `H2` (positive degree, `k ≥ 1`) shows that
every function in the Selberg class has no zeros in the open right half-strip `1 / 2 < Re s < 1`. -/
lemma right_half_strip_ne_zero (h1 : H1) (h2 : H2) (a : ℕ → ℂ) (F : ℂ → ℂ)
    (hS : InSelbergClass a F) {s : ℂ} (hs_lo : 1 / 2 < s.re) (hs_hi : s.re < 1) :
    F s ≠ 0 := by
  have ⟨_, _, _, ⟨k, Q, lam, mu, ω, hQ, hlam, hmu, hω, hFE⟩, _, _⟩ := hS
  dsimp only at hFE
  cases k with
  | zero =>
    apply h1 a F hS ⟨Q, ω, hQ, hω, ?_⟩ s (le_of_lt hs_lo) hs_hi
    intro z hz_lo hz_hi
    have h := hFE z hz_lo hz_hi
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
    exact h
  | succ n =>
    apply h2 a F hS ⟨n + 1, Q, lam, mu, ω, hQ, hlam, hmu, hω, ?_, hFE⟩ s hs_lo hs_hi
    have hsum_pos : 0 < ∑ i : Fin (n + 1), lam i :=
      Finset.sum_pos (fun i _ => hlam i) Finset.univ_nonempty
    linarith

/-- Functional-equation reflection across `Re s = 1 / 2`: any zero of `F` in the open strip
`0 < Re s < 1` reflects to a zero at `1 - conj s`, using nonvanishing of `Q ^ w` (`Q > 0`)
and of Euler's `Complex.Gamma` on the right half-plane `Re z > 0`. -/
lemma reflect_zero (a : ℕ → ℂ) (F : ℂ → ℂ) (hS : InSelbergClass a F)
    {s : ℂ} (hs_lo : 0 < s.re) (hs_hi : s.re < 1) (hFs : F s = 0) :
    F (1 - starRingEnd ℂ s) = 0 := by
  have ⟨_, _, _, ⟨k, Q, lam, mu, ω, hQ, hlam, hmu, _, hFE⟩, _, _⟩ := hS
  dsimp only at hFE
  set w : ℂ := 1 - starRingEnd ℂ s
  have hw_lo : 0 < w.re := by
    simp only [w, Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  have hw_hi : w.re < 1 := by
    simp only [w, Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  have hw_inv : 1 - starRingEnd ℂ w = s := by
    simp only [w, map_sub, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply, sub_sub_cancel]
  have hFE_w := hFE w hw_lo hw_hi
  rw [hw_inv, hFs, mul_zero, map_zero, mul_zero] at hFE_w
  have hQw_ne : (Q : ℂ) ^ w ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]
    left
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hQ)
  have hGamma_ne : (∏ i : Fin k, Complex.Gamma (lam i * w + mu i)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    apply Complex.Gamma_ne_zero_of_re_pos
    have hre : ((lam i : ℂ) * w + mu i).re = lam i * w.re + (mu i).re := by
      simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre]
    exact add_pos_of_pos_of_nonneg (mul_pos (hlam i) hw_lo) (hmu i)
  have hpref_ne : (Q : ℂ) ^ w * (∏ i : Fin k, Complex.Gamma (lam i * w + mu i)) ≠ 0 :=
    mul_ne_zero hQw_ne hGamma_ne
  exact (mul_eq_zero.mp hFE_w).resolve_left hpref_ne

theorem main : H1 → H2 → type_of% @OMA.S_wp_generalized_riemann_hypothesis_for_selberg_class.main := by
  intro h1 h2 a F hS s hs_lo hs_hi hFs
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · have hw_lo : 1 / 2 < (1 - starRingEnd ℂ s).re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
      linarith
    have hw_hi : (1 - starRingEnd ℂ s).re < 1 := by
      simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
      linarith
    exact False.elim
      (right_half_strip_ne_zero h1 h2 a F hS hw_lo hw_hi (reflect_zero a F hS hs_lo hs_hi hFs))
  · exact heq
  · exact False.elim (right_half_strip_ne_zero h1 h2 a F hS hgt hs_hi hFs)

end OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R2
