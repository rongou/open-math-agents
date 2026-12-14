import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
Reduction of Erdős Problem 114 step `H4.R2.H3.R1.H1.R1.H3.R1.H3.R1.H2`
(affine second-coefficient identity and Cauchy derivative bound, Zhang arXiv:2611.12830,
`lem:affine-second-coefficient` and Step 2 of `prop:small-circle-transfer`), `5 ≤ n ≤ 7`.

Notation: `Cn g` and `C2 g` are the `n`-th and `2n`-th Taylor coefficients of `g` at `0`
(`h_n` and `h_{2n}`), `E q r φ g` is the exterior data of the parent step on the ball of radius `r`,
and `Fl q F φF gF ρ r` says that `F` is a Möbius flow (`∂_β F = F^2 mod F'`) starting at `q` on the
ball of radius `ρ`, with exterior data of radius `r` along it.

* `H1` (`lem:affine-second-coefficient`, eq. `affine-inverse` and `affine-second-coefficients`):
  for `p = α + d Q(m z)` with `d m^n = 1`,
  `h_n(p) = b α + d h_n(Q)`, `h_{2n}(p) = s_b α² + (b+1) d α h_n(Q) + d² h_{2n}(Q)`, and
  `[β] h_n(F^p_β) = b α² + 2 d α h_n(Q) + d² [β] h_n(F^Q_β)`.
* `H2` (short-arc geometry): unit vectors `v, w` with `‖v - w‖ = 2δ`, `0 < δ ≤ 173/200`; every unit
  vector within `2δ` of both lies in the closed disk of radius `δ` about the chord midpoint, whose
  norm is `√(1-δ²)`.
* `H3` (existence): a centered monic `Q` with critical values in the closed unit disk has exterior
  data on the unit disk and a Möbius flow on the disk of radius `1/2` with exterior data of radius
  `1/2` (`exists_global_mobius_polynomial_flow`, `exists_exterior_multiplier_on_unitDisk`).
* `H4` (Cauchy bound, Step 2 of `prop:small-circle-transfer`): with the scaled remainder bound,
  `Re [β] h_n(F^Q_β) ≥ -((n-1)/(2n) + 8κ/3)`.

The main theorem chooses `μ` with `μ^n = δ u`, sets `Q(z) = (δu)⁻¹ (p(μ z) - c u)`, so that
`p = c u + δ u Q(z/μ)`, and combines `H1`–`H4` with `s_b^2 - b^2 = t_b` and
`s_b (b+1) - 2b = 2 t_b / b`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1

open Polynomial MeasureTheory Set Complex Metric Erdos114
open scoped ENNReal Real InnerProductSpace

/-- Affine identities for `h_n`, `h_{2n}` and the flow derivative of `h_n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  let b : ℂ := ((n:ℂ)-1)/(2*n)
  let Cn (g : ℂ → ℂ) := iteratedDeriv n g 0 / (n.factorial:ℂ)
  let C2 (g : ℂ → ℂ) := iteratedDeriv (2*n) g 0 / ((2*n).factorial:ℂ)
  let M (q : ℂ[X]) := q.Monic ∧ q.natDegree = n ∧ q.coeff (n-1) = 0
  let E (q : ℂ[X]) (r : ℝ) (φ g : ℂ → ℂ) :=
    DifferentiableOn ℂ φ (ball 0 r) ∧ φ 0 = 1 ∧ (∀ u ∈ ball 0 r, u ≠ 0 → u^n*q.eval (φ u/u) = 1) ∧
    DifferentiableOn ℂ g (ball 0 r) ∧ g 0 = 1 ∧ (∀ u ∈ ball 0 r, g u^2 = φ u - u*deriv φ u)
  let Fl (q : ℂ[X]) (F : ℂ → ℂ[X]) (φF gF : ℂ → ℂ → ℂ) (ρ r : ℝ) := F 0 = q ∧
    ∀ β ∈ ball (0:ℂ) ρ, M (F β) ∧
      (∀ j, HasDerivAt (fun t => (F t).coeff j) (((F β)^2 % (F β).derivative).coeff j) β) ∧
      E (F β) r (φF β) (gF β)
  ∀ (Q : ℂ[X]) (α d m : ℂ), M Q → d * m^n = 1 →
  ∀ (rp rQ : ℝ) (φ g φQ gQ : ℂ → ℂ), 0 < rp → 0 < rQ →
    E (C α + C d * Q.comp (C m * X)) rp φ g → E Q rQ φQ gQ →
    Cn g = b*α + d*Cn gQ ∧ C2 g = b*(b+1)/2*α^2 + (b+1)*d*α*Cn gQ + d^2*C2 gQ ∧
    ∀ (F FQ : ℂ → ℂ[X]) (φF gF φFQ gFQ : ℂ → ℂ → ℂ) (ρ r ρQ rQ' : ℝ), 0 < ρ → 0 < r → 0 < ρQ → 0 < rQ' →
      Fl (C α + C d * Q.comp (C m * X)) F φF gF ρ r → Fl Q FQ φFQ gFQ ρQ rQ' →
      deriv (fun β => Cn (gF β)) 0 = b*α^2 + 2*d*α*Cn gQ + d^2*deriv (fun β => Cn (gFQ β)) 0

/-- Short-arc geometry on the unit circle. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 173/200 → ∀ v w z : ℂ, ‖v‖ = 1 → ‖w‖ = 1 → ‖z‖ = 1 →
    ‖v - w‖ = 2*δ → ‖z - v‖ ≤ 2*δ → ‖z - w‖ ≤ 2*δ →
    ‖(v + w)/2‖ = Real.sqrt (1 - δ^2) ∧ ‖z - (v + w)/2‖ ≤ δ

/-- Existence of exterior data on the unit disk and of a Möbius flow with exterior data. -/
def H3 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  let M (q : ℂ[X]) := q.Monic ∧ q.natDegree = n ∧ q.coeff (n-1) = 0
  let E (q : ℂ[X]) (r : ℝ) (φ g : ℂ → ℂ) :=
    DifferentiableOn ℂ φ (ball 0 r) ∧ φ 0 = 1 ∧ (∀ u ∈ ball 0 r, u ≠ 0 → u^n*q.eval (φ u/u) = 1) ∧
    DifferentiableOn ℂ g (ball 0 r) ∧ g 0 = 1 ∧ (∀ u ∈ ball 0 r, g u^2 = φ u - u*deriv φ u)
  ∀ Q : ℂ[X], M Q → (∀ x, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
    (∃ φ g : ℂ → ℂ, E Q 1 φ g) ∧
    ∃ (FQ : ℂ → ℂ[X]) (φFQ gFQ : ℂ → ℂ → ℂ), FQ 0 = Q ∧ ∀ β ∈ ball (0:ℂ) (1/2), M (FQ β) ∧
      (∀ j, HasDerivAt (fun t => (FQ t).coeff j) (((FQ β)^2 % (FQ β).derivative).coeff j) β) ∧
      E (FQ β) (1/2) (φFQ β) (gFQ β)

/-- Cauchy bound for the derivative of `h_n` along the Möbius flow. -/
def H4 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  let κ : ℝ := if n=5 then 9/50 else if n=6 then 27/100 else 9/25
  let Cn (g : ℂ → ℂ) := iteratedDeriv n g 0 / (n.factorial:ℂ)
  let M (q : ℂ[X]) := q.Monic ∧ q.natDegree = n ∧ q.coeff (n-1) = 0
  let E (q : ℂ[X]) (r : ℝ) (φ g : ℂ → ℂ) :=
    DifferentiableOn ℂ φ (ball 0 r) ∧ φ 0 = 1 ∧ (∀ u ∈ ball 0 r, u ≠ 0 → u^n*q.eval (φ u/u) = 1) ∧
    DifferentiableOn ℂ g (ball 0 r) ∧ g 0 = 1 ∧ (∀ u ∈ ball 0 r, g u^2 = φ u - u*deriv φ u)
  (∀ (q : ℂ[X]) (c₀ : ℂ) (r ε : ℝ), M q → 0 < r → 0 < ε →
    (∀ x, q.derivative.IsRoot x → ‖q.eval x - c₀‖ ≤ r) → ∀ φ g, E q ε φ g →
    ‖Cn g - (1/(2*(n:ℝ))) • (q.derivative.roots.map q.eval).sum‖ ≤ κ*r) →
  ∀ Q : ℂ[X], M Q → (∀ x, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
  ∀ (FQ : ℂ → ℂ[X]) (φFQ gFQ : ℂ → ℂ → ℂ) (ρ r : ℝ), 0 < ρ → 0 < r → FQ 0 = Q →
    (∀ β ∈ ball (0:ℂ) ρ, M (FQ β) ∧
      (∀ j, HasDerivAt (fun t => (FQ t).coeff j) (((FQ β)^2 % (FQ β).derivative).coeff j) β) ∧
      E (FQ β) r (φFQ β) (gFQ β)) →
    -((n-1:ℝ)/(2*n) + 8*κ/3) ≤ (deriv (fun β => Cn (gFQ β)) 0).re

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro hJ hG hX hη n hn5 hn7 b κ H Cf M E hPars hRem p hpM hunit δ hδ hδle x₀ y₀ hx₀ hy₀ hxy hdiam
    φ g F φF gF hE hF0 hFall c gr u hdir h2 γ2
  obtain ⟨hpm, hpd, hpc⟩ := hpM
  have hn0 : n ≠ 0 := by omega
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn0
  -- geometry
  set v := p.eval x₀ with hvdef
  set w := p.eval y₀ with hwdef
  have hv := hunit x₀ hx₀
  have hw := hunit y₀ hy₀
  have hδ2 : 2*δ ≥ 0 := by linarith
  obtain ⟨hmid, -⟩ := hG δ hδ hδle v w v hv hw hv hxy (by simpa using hδ2) (by rw [hxy])
  have hcrit : ∀ x, p.derivative.IsRoot x → ‖p.eval x - (v + w)/2‖ ≤ δ := fun x hx =>
    (hG δ hδ hδle v w (p.eval x) hv hw (hunit x hx) hxy (hdiam x x₀ hx hx₀) (hdiam x y₀ hx hy₀)).2
  have hc_def : c = Real.sqrt (1 - δ^2) := rfl
  have hcpos : 0 < c := Real.sqrt_pos.2 (by nlinarith)
  have hcC : (c:ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
  have hu_def : u = ((v + w)/2) / (c:ℂ) := rfl
  have hu1 : ‖u‖ = 1 := by
    rw [hu_def, norm_div, hmid, Complex.norm_real, Real.norm_of_nonneg hcpos.le, ← hc_def,
      div_self hcpos.ne']
  have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu1; exact zero_ne_one hu1
  have hα : (c:ℂ) * u = (v + w)/2 := by rw [hu_def, mul_div_cancel₀ _ hcC]
  -- normalization `p = α + d Q(μ⁻¹ z)`
  set α : ℂ := (c:ℂ) * u with hαdef
  set d : ℂ := (δ:ℂ) * u with hddef
  have hδC : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hd0 : d ≠ 0 := mul_ne_zero hδC hu0
  have hdnorm : ‖d‖ = δ := by
    rw [hddef, norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq u (show 0 < n by omega)
  set μ : ℂ := ω * ((δ ^ ((n:ℝ)⁻¹) : ℝ) : ℂ) with hμdef
  have hμ : μ^n = d := by
    rw [hμdef, mul_pow, hω, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow hδ.le hn0, hddef, mul_comm]
  have hμ0 : μ ≠ 0 := by rintro h0; rw [h0, zero_pow hn0] at hμ; exact hd0 hμ.symm
  set Q : ℂ[X] := C d⁻¹ * (p.comp (C μ * X) - C α) with hQdef
  have hcoefQ : ∀ j, Q.coeff j = d⁻¹ * (p.coeff j * μ^j - if j = 0 then α else 0) := by
    intro j; simp only [hQdef, coeff_C_mul, coeff_sub, comp_C_mul_X_coeff, coeff_C]
  have htop : p.coeff n = 1 := hpd ▸ hpm.coeff_natDegree
  have hQn : Q.coeff n = 1 := by
    rw [hcoefQ, htop, if_neg hn0, sub_zero, one_mul, hμ, inv_mul_cancel₀ hd0]
  have hQle : Q.natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]; intro j hj
    have hj' : n < j := by exact_mod_cast hj
    rw [hcoefQ, p.coeff_eq_zero_of_natDegree_lt (by omega), if_neg (by omega)]; ring
  have hQd : Q.natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hQle (by rw [hQn]; exact one_ne_zero)
  have hQm : Q.Monic := by rw [Monic, leadingCoeff, hQd, hQn]
  have hQc : Q.coeff (n-1) = 0 := by rw [hcoefQ, hpc, if_neg (by omega)]; ring
  have hpQ : p = C α + C d * Q.comp (C μ⁻¹ * X) := by
    ext j
    simp only [coeff_add, coeff_C, coeff_C_mul, comp_C_mul_X_coeff, hcoefQ]
    by_cases hj : j = 0
    · subst hj; simp only [if_true, pow_zero, mul_one]; rw [mul_inv_cancel_left₀ hd0]; ring
    · simp only [hj, if_false, sub_zero, zero_add]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hμ0, one_pow, mul_one]
  have hQcv : ∀ y, Q.derivative.IsRoot y → ‖Q.eval y‖ ≤ 1 := by
    intro y hy
    have hQ' : Q.derivative = C d⁻¹ * (C μ * p.derivative.comp (C μ * X)) := by
      simp only [hQdef, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
        derivative_comp, derivative_X, mul_one, sub_zero]
    rw [IsRoot, hQ', eval_mul, eval_mul, eval_C, eval_C, eval_comp, eval_mul, eval_C, eval_X] at hy
    have hr : p.derivative.IsRoot (μ*y) := by
      rcases mul_eq_zero.1 hy with h | h
      · exact absurd h (inv_ne_zero hd0)
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h hμ0
        · exact h
    have he : Q.eval y = d⁻¹ * (p.eval (μ*y) - α) := by
      simp only [hQdef, eval_mul, eval_C, eval_sub, eval_comp, eval_X]
    rw [he, norm_mul, norm_inv, hdnorm, hα, inv_mul_le_iff₀ hδ, mul_one]
    exact hcrit (μ*y) hr
  have hdm : d * μ⁻¹^n = 1 := by rw [inv_pow, hμ, mul_inv_cancel₀ hd0]
  -- existence for `Q`, and the three affine identities
  obtain ⟨⟨φQ, gQ, hEQ⟩, FQ, φFQ, gFQ, hFQ0, hFQ⟩ := hX n hn5 hn7 Q ⟨hQm, hQd, hQc⟩ hQcv
  have hE' := hE
  rw [hpQ] at hE'
  have hF0' : F 0 = C α + C d * Q.comp (C μ⁻¹ * X) := hF0.trans hpQ
  obtain ⟨hA, hB, hD⟩ := hJ n hn5 hn7 Q α d μ⁻¹ ⟨hQm, hQd, hQc⟩ hdm 1 1 φ g φQ gQ one_pos one_pos hE' hEQ
  have hDer := hD F FQ φF gF φFQ gFQ (1/2) (1/2) (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ⟨hF0', fun β hβ => hFall β hβ⟩
    ⟨hFQ0, hFQ⟩
  -- the Parseval bound and the Cauchy bound for `Q`
  have hParsQ : ‖iteratedDeriv (2*n) gQ 0 / ((2*n).factorial:ℂ)‖ ≤ H :=
    hPars Q ⟨hQm, hQd, hQc⟩ hQcv φQ gQ hEQ
  have hηQ := hη n hn5 hn7 hRem Q ⟨hQm, hQd, hQc⟩ hQcv FQ φFQ gFQ (1/2) (1/2) (by norm_num)
    (by norm_num) hFQ0 hFQ
  set AQ : ℂ := iteratedDeriv n gQ 0 / (n.factorial:ℂ) with hAQ
  set BQ : ℂ := iteratedDeriv (2*n) gQ 0 / ((2*n).factorial:ℂ) with hBQdef
  set ηQ : ℂ := deriv (fun β => iteratedDeriv n (gFQ β) 0 / (n.factorial:ℂ)) 0 with hηQdef
  have hb_def : b = (1 - 1/(n:ℝ))/2 := rfl
  have hbC : ((b:ℝ):ℂ) = ((n:ℂ)-1)/(2*n) := by rw [hb_def]; push_cast; field_simp
  have hbpos : 0 < b := by
    rw [hb_def]; have : (1:ℝ)/n ≤ 1/5 := by
      apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast hn5
    linarith
  -- first coefficient: the directional bound gives `Re h_n(Q) ≥ -κ gr`
  have hCg : Cf g = u * ((b:ℂ)*c + (δ:ℂ)*AQ) := by
    show iteratedDeriv n g 0 / (n.factorial:ℂ) = _
    have hA' : iteratedDeriv n g 0 / (n.factorial:ℂ) = ((n:ℂ)-1)/(2*n)*α + d*AQ := hA
    rw [hA', hbC, hαdef, hddef]; ring
  have hinner : ⟪Cf g, u⟫_ℝ = b*c + δ*AQ.re := by
    rw [Complex.inner, hCg, map_mul, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu1]
    simp [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have hReA : -(κ*gr) ≤ AQ.re := by
    have h := hdir; rw [hinner] at h
    have : δ * (-(κ*gr)) ≤ δ * AQ.re := by nlinarith
    exact le_of_mul_le_mul_left this hδ
  -- second coefficient
  set tb : ℝ := b^2*(b-1)*(b+3)/4 with htb
  set sb : ℝ := b*(b+1)/2 with hsb
  set Xc : ℂ := ((tb*c^2 : ℝ) : ℂ) + ((2*tb/b*δ*c : ℝ) : ℂ) * AQ + ((δ^2*sb : ℝ) : ℂ) * BQ -
    ((δ^2*b : ℝ) : ℂ) * ηQ with hXc
  have hγ : γ2 = u^2 * Xc := by
    show ((b*(b+1)/2:ℝ):ℂ)*(iteratedDeriv (2*n) g 0 / ((2*n).factorial:ℂ)) -
      (b:ℂ)*deriv (fun β => Cf (gF β)) 0 = _
    have hDer' : deriv (fun β => Cf (gF β)) 0 = ((n:ℂ)-1)/(2*n)*α^2 + 2*d*α*AQ + d^2*ηQ := hDer
    have hB' : iteratedDeriv (2*n) g 0 / ((2*n).factorial:ℂ) = ((n:ℂ)-1)/(2*n)*(((n:ℂ)-1)/(2*n)+1)/2*α^2 +
        (((n:ℂ)-1)/(2*n)+1)*d*α*AQ + d^2*BQ := hB
    rw [hB', hDer', hXc, htb, hsb]
    have hb0 : (b:ℂ) ≠ 0 := by exact_mod_cast hbpos.ne'
    rw [← hbC]
    push_cast
    field_simp
    ring
  have hnorm : ‖γ2‖ = ‖Xc‖ := by rw [hγ, norm_mul, norm_pow, hu1, one_pow, one_mul]
  have hXre : Xc.re = tb*c^2 + 2*tb/b*δ*c*AQ.re + δ^2*sb*BQ.re - δ^2*b*ηQ.re := by
    rw [hXc]; simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hlow : -Xc.re ≤ ‖γ2‖ := by
    rw [hnorm, ← Complex.neg_re, ← norm_neg Xc]; exact Complex.re_le_norm _
  have hBre : BQ.re ≤ H := (Complex.re_le_norm _).trans hParsQ
  -- signs
  have hb1 : b < 1 := by
    rw [hb_def]; have : (0:ℝ) < 1/n := by positivity
    linarith
  have htbneg : tb ≤ 0 := by
    rw [htb]; have : b - 1 < 0 := by linarith
    have : 0 ≤ b^2*(b+3) := by positivity
    nlinarith
  have hsbpos : 0 ≤ sb := by rw [hsb]; positivity
  have hdc : 0 ≤ δ*c := mul_nonneg hδ.le hcpos.le
  have h1 : (2*tb/b)*(δ*c*AQ.re) ≤ (2*tb/b)*(δ*c*(-(κ*gr))) := by
    apply mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hReA hdc)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hbpos.le
  have h2' : sb*(δ^2*BQ.re) ≤ sb*(δ^2*H) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBre (sq_nonneg δ)) hsbpos
  have h3 : b*(δ^2*(-((n-1:ℝ)/(2*n) + 8*κ/3))) ≤ b*(δ^2*ηQ.re) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hηQ (sq_nonneg δ)) hbpos.le
  have hgoal : -(b^2*(b-1)*(b+3)/4)*(c^2 - 2*κ*gr*δ*c/b) -
      δ^2*(b*((n-1:ℝ)/(2*n)+8*κ/3) + b*(b+1)/2*H) ≤ -Xc.re := by
    rw [hXre]
    have e1 : -(b^2*(b-1)*(b+3)/4)*(c^2 - 2*κ*gr*δ*c/b) = -tb*c^2 + (2*tb/b)*(δ*c*(κ*gr)) := by
      rw [htb]; field_simp; ring
    rw [e1]
    have e2 : 2*tb/b*δ*c*AQ.re = (2*tb/b)*(δ*c*AQ.re) := by ring
    rw [e2]
    linear_combination h1 + h2' + h3
  exact hgoal.trans hlow

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
