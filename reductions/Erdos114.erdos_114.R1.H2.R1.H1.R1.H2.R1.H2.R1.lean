import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Structural Reduction of Erdős Problem 114 Step R1.H2.R1.H1.R1.H2.R1.H2
(Affine Second-Coefficient Identity and Universal Exterior Parseval Bound, `n ≥ 3`)

Splits `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1.H2` for `3 ≤ n` and `0 < r` into:
- `H1` (`lem:affine-second-coefficient`): contour integral shift identity under rescaling
  `p(z) = c + r * Q(r^(-1/n) * z)`.
- `H2` (`lem:exterior-parseval` + `cor:universal-length-bound`): universal exterior coefficient
  bound `|h_n(Q)| ≤ sqrt(-Γ(-1/n) / Γ((1 - 1/n)/2)²)` for centered monic degree-`n` polynomials
  `Q` whose critical values all lie in `closedBall 0 1`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Polynomial MeasureTheory Set

section Helpers

private lemma comp_monic_scale {n : ℕ} (hn : 3 ≤ n) {q : ℂ[X]}
    (hq : q.Monic) (hdq : q.natDegree = n) (hcq : q.coeff (n - 1) = 0) (m : ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    let s : ℝ := δ ^ (1 / (n : ℝ))
    let Q : ℂ[X] := C ((δ : ℂ)⁻¹) * (q.comp (C (s : ℂ) * X) - C m)
    Q.Monic ∧ Q.natDegree = n ∧ Q.coeff (n - 1) = 0 ∧
    q = C m + C (δ : ℂ) * Q.comp (C ((δ ^ (-(1 / (n : ℝ))) : ℝ) : ℂ) * X) ∧
    ∀ x : ℂ, Q.derivative.IsRoot x → q.derivative.IsRoot ((s : ℂ) * x) ∧
      Q.eval x = (δ : ℂ)⁻¹ * (q.eval ((s : ℂ) * x) - m) := by
  intro s Q
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hδ _
  have hs_pow : s ^ n = δ := by
    rw [show s = δ ^ (1 / (n : ℝ)) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_div_mul_cancel hn0, Real.rpow_one]
  have hs_pow_c : (s : ℂ) ^ n = (δ : ℂ) := by
    exact_mod_cast hs_pow
  have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hlin_deg : (C (s : ℂ) * X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul hs_ne, Polynomial.natDegree_X]
  have hlin_lc : (C (s : ℂ) * X).leadingCoeff = (s : ℂ) := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
  have hcomp_deg : (q.comp (C (s : ℂ) * X)).natDegree = n := by
    rw [Polynomial.natDegree_comp, hdq, hlin_deg, mul_one]
  have hcomp_lc : (q.comp (C (s : ℂ) * X)).leadingCoeff = (δ : ℂ) := by
    rw [Polynomial.leadingCoeff_comp (by rw [hlin_deg]; omega), hq.leadingCoeff, one_mul,
      hlin_lc, hdq, hs_pow_c]
  have hsub_deg : (q.comp (C (s : ℂ) * X) - C m).natDegree = n := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact hcomp_deg
    · rw [Polynomial.natDegree_C, hcomp_deg]; omega
  have hsub_lc : (q.comp (C (s : ℂ) * X) - C m).leadingCoeff = (δ : ℂ) := by
    rw [Polynomial.leadingCoeff, hsub_deg, Polynomial.coeff_sub, Polynomial.coeff_C,
      if_neg (by omega : n ≠ 0), sub_zero, ← hcomp_deg]
    exact hcomp_lc
  have hQ_deg : Q.natDegree = n := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hδ_ne), hsub_deg]
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      hsub_lc, inv_mul_cancel₀ hδ_ne]
  have hQ_coeff : Q.coeff (n - 1) = 0 := by
    have hq_sum : q = ∑ k ∈ Finset.range (n + 1), C (q.coeff k) * X ^ k := by
      rw [← hdq]
      exact q.as_sum_range_C_mul_X_pow
    have hcomp_coeff : (q.comp (C (s : ℂ) * X)).coeff (n - 1) = 0 := by
      conv_lhs => rw [hq_sum]
      simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro k _
      rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul_X_pow]
      split_ifs with hkn
      · rw [← hkn, hcq, zero_mul]
      · rfl
    simp only [Q, Polynomial.coeff_C_mul, Polynomial.coeff_sub, hcomp_coeff,
      Polynomial.coeff_C, if_neg (by omega : n - 1 ≠ 0), sub_zero, mul_zero]
  have hs_inv : δ ^ (-(1 / (n : ℝ))) = s⁻¹ := by
    rw [Real.rpow_neg hδ.le]
  have hq_eq : q = C m + C (δ : ℂ) * Q.comp (C ((δ ^ (-(1 / (n : ℝ))) : ℝ) : ℂ) * X) := by
    have hmul_id : (C (s : ℂ) * X).comp (C ((δ ^ (-(1 / (n : ℝ))) : ℝ) : ℂ) * X) = X := by
      rw [hs_inv, Complex.ofReal_inv, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hs_ne, map_one, one_mul]
    simp only [Q, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp,
      Polynomial.comp_assoc, hmul_id, Polynomial.comp_X]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hδ_ne, map_one, one_mul]
    ring
  refine ⟨hQ_monic, hQ_deg, hQ_coeff, hq_eq, ?_⟩
  intro x hx
  have hQ_deriv : Q.derivative = C ((δ : ℂ)⁻¹ * (s : ℂ)) * q.derivative.comp (C (s : ℂ) * X) := by
    simp only [Q, Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_C,
      sub_zero, Polynomial.derivative_comp, Polynomial.derivative_X, mul_one]
    rw [Polynomial.C_mul]
    ring
  have hroot : q.derivative.IsRoot ((s : ℂ) * x) := by
    rw [Polynomial.IsRoot, hQ_deriv, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hx
    exact (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (inv_ne_zero hδ_ne) hs_ne)
  refine ⟨hroot, ?_⟩
  simp [Q, Polynomial.eval_comp]

private lemma lower_bound_from_affine {n : ℕ} (hn : 3 ≤ n) {m Iq IQ : ℂ} {δ H : ℝ}
    (hδ : 0 < δ)
    (haff : Iq = 2 * Real.pi * Complex.I * (((1 - 1 / (n : ℂ)) / 2) * m) + (δ : ℂ) * IQ)
    (hub : ‖IQ‖ / (2 * Real.pi) ≤ H) :
    (1 - 1 / (n : ℝ)) / 2 * ‖m‖ - δ * H ≤ ‖Iq‖ / (2 * Real.pi) := by
  set A : ℂ := 2 * Real.pi * Complex.I * (((1 - 1 / (n : ℂ)) / 2) * m)
  have htri : ‖A‖ - ‖(δ : ℂ) * IQ‖ ≤ ‖Iq‖ := by
    have hle : ‖A‖ ≤ ‖Iq‖ + ‖(δ : ℂ) * IQ‖ := by
      have : A = Iq + -((δ : ℂ) * IQ) := by
        rw [haff]; ring
      calc ‖A‖ = ‖Iq + -((δ : ℂ) * IQ)‖ := by rw [this]
        _ ≤ ‖Iq‖ + ‖-((δ : ℂ) * IQ)‖ := norm_add_le _ _
        _ = ‖Iq‖ + ‖(δ : ℂ) * IQ‖ := by rw [norm_neg]
    linarith
  have hb_nonneg : 0 ≤ (1 - 1 / (n : ℝ)) / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
    linarith
  have hA_norm : ‖A‖ = 2 * Real.pi * ((1 - 1 / (n : ℝ)) / 2 * ‖m‖) := by
    have hb_cast : (((1 - 1 / (n : ℝ)) / 2 : ℝ) : ℂ) = (1 - 1 / (n : ℂ)) / 2 := by
      push_cast; rfl
    have hA_eq : A = ((2 * Real.pi : ℝ) : ℂ) * Complex.I *
        ((((1 - 1 / (n : ℝ)) / 2 : ℝ) : ℂ) * m) := by
      simp only [A, hb_cast]; push_cast; ring
    rw [hA_eq, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg hb_nonneg]
  have hδIQ : ‖(δ : ℂ) * IQ‖ = δ * ‖IQ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [hA_norm, hδIQ] at htri
  have hdiv : (1 - 1 / (n : ℝ)) / 2 * ‖m‖ - δ * (‖IQ‖ / (2 * Real.pi)) ≤ ‖Iq‖ / (2 * Real.pi) := by
    have h1 := div_le_div_of_nonneg_right htri h2pi_pos.le
    have h2 : (2 * Real.pi * ((1 - 1 / (n : ℝ)) / 2 * ‖m‖) - δ * ‖IQ‖) / (2 * Real.pi) =
        (1 - 1 / (n : ℝ)) / 2 * ‖m‖ - δ * (‖IQ‖ / (2 * Real.pi)) := by
      field_simp [h2pi_pos.ne']
    linarith
  nlinarith

end Helpers

/-- Affine shift identity (`lem:affine-second-coefficient`) for `3 ≤ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ q Q : ℂ[X], q.Monic → q.natDegree = n → Q.Monic → Q.natDegree = n →
    ∀ (m : ℂ) (δ : ℝ), 0 < δ →
      q = C m + C (δ : ℂ) * Q.comp (C ((δ ^ (-(1 / (n : ℝ))) : ℝ) : ℂ) * X) →
      circleIntegral (fun z : ℂ => z ^ (n - 1) *
        (q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
        (q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
        (∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖ + 1) =
      2 * Real.pi * Complex.I * (((1 - 1 / (n : ℂ)) / 2) * m) +
      (δ : ℂ) * circleIntegral (fun z : ℂ => z ^ (n - 1) *
        (Q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
        (Q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
        (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1)

/-- Universal exterior coefficient bound (`lem:exterior-parseval`, `cor:universal-length-bound`)
for centered monic degree-`n` (`3 ≤ n`) polynomials with critical values in the closed unit disk. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n → Q.coeff (n - 1) = 0 →
    (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
    ‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
      (Q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (Q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
      (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1)‖ / (2 * Real.pi) ≤
    Real.sqrt (-(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn p hp hdp hcp _ c r hr hball
  obtain ⟨hQ_monic, hQ_deg, hQ_coeff, hp_eq, hQ_crit⟩ := comp_monic_scale hn hp hdp hcp c hr
  set s : ℝ := r ^ (1 / (n : ℝ))
  set Q : ℂ[X] := C ((r : ℂ)⁻¹) * (p.comp (C (s : ℂ) * X) - C c)
  have hQ_bound : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1 := by
    intro x hx
    obtain ⟨hroot, heval⟩ := hQ_crit x hx
    rw [heval, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
    calc r⁻¹ * ‖p.eval ((s : ℂ) * x) - c‖
        ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left (hball _ hroot) (inv_nonneg.mpr hr.le)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have haff := h1 n hn p Q hp hdp hQ_monic hQ_deg c r hr hp_eq
  have hub := h2 n hn Q hQ_monic hQ_deg hQ_coeff hQ_bound
  have hres := lower_bound_from_affine hn hr haff hub
  simpa only [one_div] using hres

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1
