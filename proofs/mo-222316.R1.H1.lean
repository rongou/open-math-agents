import OMAReductions.R_mo_222316_R1

/-!
# Proof of H1 for MathOverflow 222316 (Radially Symmetric Case)

Credit: @bigdegenenergy

We prove `OMA.R_mo_222316_R1.H1`: for smooth even convex radially symmetric functions
`F, G : ℝⁿ → ℝ` with `f = exp (-F)` and `g = exp (-G)` satisfying the four integrability
hypotheses,
`(∫ ⟨∇f(x), x⟩ g(x) dx) * (∫ ⟨∇g(x), x⟩ f(x) dx) ≤ (∫ ⟨∇f(x), x⟩ ⟨∇g(x), x⟩ dx) * (∫ f(x) g(x) dx)`.

Proof outline:
1. By the chain rule, `⟨∇(exp (-F))(x), x⟩ = -⟨∇F(x), x⟩ * exp (-F(x))`. Setting
   `a(x) = fderiv ℝ F x x`, `b(x) = fderiv ℝ G x x`, and `w(x) = exp (-F(x)) * exp (-G(x))`,
   the inequality reduces to Chebyshev's covariance inequality
   `(∫ a w) * (∫ b w) ≤ (∫ a b w) * (∫ w)`.
2. For `n ≥ 1` and a unit vector `e`, the radial profile `φ(t) = F(t • e)` is smooth, even,
   and convex, so `deriv φ` is monotone with `deriv φ 0 = 0`, and `a(x) = deriv φ ‖x‖ * ‖x‖`
   is non-decreasing in `‖x‖` (for `n = 0` it is constant). Thus `(a(x) - a(y)) * (b(x) - b(y)) ≥ 0`
   for all `x, y`.
3. Integrating `(a(x) - a(y)) * (b(x) - b(y)) * w(x) * w(y) ≥ 0` in `y` and then in `x` via
   linearity of the Bochner integral yields `2 * ((∫ a b w) * (∫ w) - (∫ a w) * (∫ b w)) ≥ 0`.
-/

namespace OMA.R_mo_222316_R1_H1_Proof

open MeasureTheory

/-- Chain rule for the radial derivative of `lc F = exp (-F)`. -/
private lemma rad_lc_eq {n : ℕ} {F : OMA.S_mo_222316.E n → ℝ} {x : OMA.S_mo_222316.E n}
    (hDiff : DifferentiableAt ℝ F x) :
    OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x =
      -(fderiv ℝ F x x * OMA.S_mo_222316.lc F x) := by
  have hExp : HasFDerivAt (OMA.S_mo_222316.lc F)
      (Real.exp (-F x) • (-(fderiv ℝ F x))) x :=
    hDiff.hasFDerivAt.neg.exp
  rw [OMA.S_mo_222316.rad, inner_gradient_left, hExp.fderiv]
  simp [OMA.S_mo_222316.lc, mul_comm]

/-- For a smooth even convex radially symmetric function `F` on `ℝⁿ`, the radial derivative
`x ↦ fderiv ℝ F x x` is non-decreasing in `‖x‖`. -/
private lemma radial_fderiv_mono {n : ℕ} {F : OMA.S_mo_222316.E n → ℝ}
    (hC : ConvexOn ℝ Set.univ F) (hEven : ∀ x, F (-x) = F x)
    (hDiff : Differentiable ℝ F) (hRad : ∀ x y, ‖x‖ = ‖y‖ → F x = F y)
    {x y : OMA.S_mo_222316.E n} (hnorm : ‖x‖ ≤ ‖y‖) :
    fderiv ℝ F x x ≤ fderiv ℝ F y y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hxy : x = y := by
      ext i
      exact Fin.elim0 i
    rw [hxy]
  · let e : OMA.S_mo_222316.E n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have he : ‖e‖ = 1 := by
      simp [e]
    let φ : ℝ → ℝ := fun t => F (t • e)
    have hφ_diff : Differentiable ℝ φ := fun t =>
      (hDiff (t • e)).comp t (differentiableAt_id.smul_const e)
    have hφ_conv : ConvexOn ℝ Set.univ φ :=
      ⟨convex_univ, fun s _ t _ a b ha hb hab => by
        simpa [φ, add_smul, smul_smul, smul_eq_mul] using
          hC.2 (Set.mem_univ (s • e)) (Set.mem_univ (t • e)) ha hb hab⟩
    have hφ_even : ∀ t, φ (-t) = φ t := fun t => by
      simp [φ, neg_smul, hEven]
    have hφ'_zero : deriv φ 0 = 0 := by
      have h1 : HasDerivAt φ (deriv φ 0) (0 : ℝ) := (hφ_diff 0).hasDerivAt
      have h1' : HasDerivAt φ (deriv φ 0) (-(0 : ℝ)) := by simpa using h1
      have h2 : HasDerivAt (fun t => φ (-t)) (deriv φ 0 * (-1)) (0 : ℝ) :=
        h1'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      have hEq : (fun t => φ (-t)) = φ := funext hφ_even
      rw [hEq] at h2
      have h3 := h1.unique h2
      linarith
    have hφ'_mono : MonotoneOn (deriv φ) Set.univ :=
      hφ_conv.monotoneOn_deriv (fun t _ => hφ_diff t)
    have h_eval : ∀ z : OMA.S_mo_222316.E n, fderiv ℝ F z z = deriv φ ‖z‖ * ‖z‖ := by
      intro z
      have hline : (fun s : ℝ => F (s • z)) = fun s : ℝ => φ (s * ‖z‖) := by
        ext s
        apply hRad
        rw [norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg (norm_nonneg z)]
      have hLHS : HasDerivAt (fun s : ℝ => F (s • z)) (fderiv ℝ F z z) 1 := by
        have hsmul : HasDerivAt (fun s : ℝ => s • z) z (1 : ℝ) := by
          simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
        have hF1 : HasFDerivAt F (fderiv ℝ F z) ((1 : ℝ) • z) := by
          simpa [one_smul] using (hDiff z).hasFDerivAt
        exact hF1.comp_hasDerivAt (1 : ℝ) hsmul
      have hRHS : HasDerivAt (fun s : ℝ => φ (s * ‖z‖)) (deriv φ ‖z‖ * ‖z‖) 1 := by
        have hmul : HasDerivAt (fun s : ℝ => s * ‖z‖) ‖z‖ (1 : ℝ) := by
          simpa using (hasDerivAt_id (1 : ℝ)).mul_const ‖z‖
        have hφ1 : HasDerivAt φ (deriv φ ‖z‖) ((1 : ℝ) * ‖z‖) := by
          simpa [one_mul] using (hφ_diff ‖z‖).hasDerivAt
        exact hφ1.comp (1 : ℝ) hmul
      rw [hline] at hLHS
      exact hLHS.unique hRHS
    rw [h_eval x, h_eval y]
    have hx0 : 0 ≤ deriv φ ‖x‖ := by
      rw [← hφ'_zero]
      exact hφ'_mono (Set.mem_univ 0) (Set.mem_univ ‖x‖) (norm_nonneg x)
    have hxy' : deriv φ ‖x‖ ≤ deriv φ ‖y‖ :=
      hφ'_mono (Set.mem_univ ‖x‖) (Set.mem_univ ‖y‖) hnorm
    exact mul_le_mul hxy' hnorm (norm_nonneg x) (le_trans hx0 hxy')

/-- Chebyshev's covariance inequality via iterated Bochner integration. -/
private lemma chebyshev_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hpair : ∀ x y, 0 ≤ (a x - a y) * (b x - b y))
    (hIw : Integrable w μ)
    (hIa : Integrable (fun x => a x * w x) μ)
    (hIb : Integrable (fun x => b x * w x) μ)
    (hIab : Integrable (fun x => a x * b x * w x) μ) :
    (∫ x, a x * w x ∂μ) * (∫ x, b x * w x ∂μ) ≤
      (∫ x, a x * b x * w x ∂μ) * (∫ x, w x ∂μ) := by
  set I0 : ℝ := ∫ x, w x ∂μ
  set IA : ℝ := ∫ x, a x * w x ∂μ
  set IB : ℝ := ∫ x, b x * w x ∂μ
  set IAB : ℝ := ∫ x, a x * b x * w x ∂μ
  let J : α → ℝ := fun x =>
    (a x * b x * w x) * I0 - (a x * w x) * IB - (b x * w x) * IA + w x * IAB
  have hJ_nonneg : ∀ x, 0 ≤ J x := by
    intro x
    let K : α → ℝ := fun y => (a x - a y) * (b x - b y) * w x * w y
    have hK_nonneg : ∀ y, 0 ≤ K y := fun y =>
      mul_nonneg (mul_nonneg (hpair x y) (hw x)) (hw y)
    have hK_eq : K = fun y =>
        ((a x * b x * w x) * w y - (a x * w x) * (b y * w y) -
          (b x * w x) * (a y * w y)) + w x * (a y * b y * w y) := by
      ext y
      simp only [K]
      ring
    have h1 : Integrable (fun y => (a x * b x * w x) * w y) μ := hIw.const_mul _
    have h2 : Integrable (fun y => (a x * w x) * (b y * w y)) μ := hIb.const_mul _
    have h3 : Integrable (fun y => (b x * w x) * (a y * w y)) μ := hIa.const_mul _
    have h4 : Integrable (fun y => w x * (a y * b y * w y)) μ := hIab.const_mul _
    have h12 : Integrable (fun y => (a x * b x * w x) * w y - (a x * w x) * (b y * w y)) μ :=
      h1.sub h2
    have h123 : Integrable (fun y =>
        (a x * b x * w x) * w y - (a x * w x) * (b y * w y) -
          (b x * w x) * (a y * w y)) μ :=
      h12.sub h3
    have hIntK : ∫ y, K y ∂μ = J x := by
      rw [hK_eq]
      dsimp only
      rw [integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [← hIntK]
    exact integral_nonneg hK_nonneg
  have hIntJ_nonneg : 0 ≤ ∫ x, J x ∂μ := integral_nonneg hJ_nonneg
  have h1 : Integrable (fun x => (a x * b x * w x) * I0) μ := hIab.mul_const _
  have h2 : Integrable (fun x => (a x * w x) * IB) μ := hIa.mul_const _
  have h3 : Integrable (fun x => (b x * w x) * IA) μ := hIb.mul_const _
  have h4 : Integrable (fun x => w x * IAB) μ := hIw.mul_const _
  have h12 : Integrable (fun x => (a x * b x * w x) * I0 - (a x * w x) * IB) μ :=
    h1.sub h2
  have h123 : Integrable (fun x =>
      (a x * b x * w x) * I0 - (a x * w x) * IB - (b x * w x) * IA) μ :=
    h12.sub h3
  have hIntJ : ∫ x, J x ∂μ = 2 * (IAB * I0 - IA * IB) := by
    change ∫ x, (((a x * b x * w x) * I0 - (a x * w x) * IB -
      (b x * w x) * IA) + w x * IAB) ∂μ = 2 * (IAB * I0 - IA * IB)
    rw [integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
      integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const]
    ring
  linarith

end OMA.R_mo_222316_R1_H1_Proof

theorem OMA.solution : OMA.R_mo_222316_R1.H1 := by
  intro n F G hCF hCG hEF hEG hSF hSG hRadF hRadG hI1 hI2 hI3 hI4
  have hDF : Differentiable ℝ F := hSF.differentiable (by simp)
  have hDG : Differentiable ℝ G := hSG.differentiable (by simp)
  let a : OMA.S_mo_222316.E n → ℝ := fun x => fderiv ℝ F x x
  let b : OMA.S_mo_222316.E n → ℝ := fun x => fderiv ℝ G x x
  let w : OMA.S_mo_222316.E n → ℝ := fun x =>
    OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x =>
    mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have ha_mono : ∀ x y, ‖x‖ ≤ ‖y‖ → a x ≤ a y := fun x y hxy =>
    OMA.R_mo_222316_R1_H1_Proof.radial_fderiv_mono hCF hEF hDF hRadF hxy
  have hb_mono : ∀ x y, ‖x‖ ≤ ‖y‖ → b x ≤ b y := fun x y hxy =>
    OMA.R_mo_222316_R1_H1_Proof.radial_fderiv_mono hCG hEG hDG hRadG hxy
  have hpair : ∀ x y, 0 ≤ (a x - a y) * (b x - b y) := by
    intro x y
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · have ha := ha_mono x y hxy
      have hb := hb_mono x y hxy
      have : 0 ≤ (a y - a x) * (b y - b x) := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      linarith
    · have ha := ha_mono y x hyx
      have hb := hb_mono y x hyx
      exact mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  have hEq2 : (fun x =>
      OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.lc G x) =
      fun x => -(a x * w x) := by
    ext x
    rw [OMA.R_mo_222316_R1_H1_Proof.rad_lc_eq (hDF x)]
    simp only [a, w]
    ring
  have hEq3 : (fun x =>
      OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x * OMA.S_mo_222316.lc F x) =
      fun x => -(b x * w x) := by
    ext x
    rw [OMA.R_mo_222316_R1_H1_Proof.rad_lc_eq (hDG x)]
    simp only [b, w]
    ring
  have hEq4 : (fun x =>
      OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x *
        OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x) =
      fun x => a x * b x * w x := by
    ext x
    rw [OMA.R_mo_222316_R1_H1_Proof.rad_lc_eq (hDF x),
      OMA.R_mo_222316_R1_H1_Proof.rad_lc_eq (hDG x)]
    simp only [a, b, w]
    ring
  have hIa : MeasureTheory.Integrable (fun x => a x * w x) := by
    have hneg : MeasureTheory.Integrable (fun x => -(a x * w x)) := hEq2 ▸ hI2
    simpa using hneg.neg
  have hIb : MeasureTheory.Integrable (fun x => b x * w x) := by
    have hneg : MeasureTheory.Integrable (fun x => -(b x * w x)) := hEq3 ▸ hI3
    simpa using hneg.neg
  have hIab : MeasureTheory.Integrable (fun x => a x * b x * w x) := hEq4 ▸ hI4
  have hCheb := OMA.R_mo_222316_R1_H1_Proof.chebyshev_integral
    hw_nonneg hpair hI1 hIa hIb hIab
  rw [hEq2, hEq3, hEq4, MeasureTheory.integral_neg, MeasureTheory.integral_neg, neg_mul_neg]
  exact hCheb
