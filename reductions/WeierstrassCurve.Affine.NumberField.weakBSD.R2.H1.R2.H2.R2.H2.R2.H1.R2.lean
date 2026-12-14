import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2.R2.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2.R2.H1
-- Credit: @brennanmceachran

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H1_R2

open MeasureTheory Filter Asymptotics
open scoped Topology

theorem orbitBound (f : ℝ → ℂ) {c C δ : ℝ} (hc : 0<c) (hC : 0≤C)
    (step : ∀ x, 0<x → x<δ → ‖f x-f (x/4)‖ ≤ C*Real.exp (-c/Real.sqrt x)) :
    ∀ (n : ℕ) (x : ℝ), 0<x → x < min δ (c^2) →
      ‖f x-f (x/4^n)‖ ≤ 2*C*Real.exp (-c/Real.sqrt x) := by
  intro n
  induction n with
  | zero => intro x hx hδ; simp; positivity
  | succ n ih =>
    intro x hx hδ
    have h4 : x/4 < min δ (c^2) := lt_trans (by linarith) hδ
    have h := ih (x/4) (by positivity) h4
    have hs := step x hx (lt_of_lt_of_le hδ (min_le_left ..))
    have hpos := Real.sqrt_pos.mpr hx
    have hr : Real.sqrt x ≤ c := (Real.sqrt_le_iff).mpr ⟨hc.le,(le_of_lt hδ).trans (min_le_right ..)⟩
    have h1 : Real.exp (-c/Real.sqrt x) ≤ 1/2 := by
      have hh : -c/Real.sqrt x ≤ -1 := (div_le_iff₀ hpos).mpr (by linarith)
      refine (Real.exp_le_exp.mpr hh).trans ?_
      rw [Real.exp_neg, inv_eq_one_div]
      gcongr
      linarith [Real.add_one_le_exp (1:ℝ)]
    have he : Real.exp (-c/Real.sqrt (x/4)) = Real.exp (-c/Real.sqrt x)^2 := by
      rw [Real.sqrt_div hx.le]
      norm_num
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have he2 : 2 * Real.exp (-c/Real.sqrt (x/4)) ≤ Real.exp (-c/Real.sqrt x) := by
      rw [he]; nlinarith [mul_nonneg (Real.exp_pos (-c/Real.sqrt x)).le (sub_nonneg.mpr h1)]
    have hi : x/4^(n+1)=(x/4)/4^n := by rw [div_div,pow_succ']
    rw [hi]
    calc
      _ ≤ ‖f x-f (x/4)‖ + ‖f (x/4)-f ((x/4)/4^n)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (f x) (f (x/4)) (f ((x/4)/4^n))
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left he2 hC]

-- Size of the change from x to x/4. This is insensitive to an arbitrary
-- function periodic under multiplication by 4.
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 2 →
    let θ := fun (x : ℝ) ↦ ∑' n : ℕ, (E.LFunction n : ℂ) *
      ((∫ y : ℝ, Real.exp (-((n*x) * Real.exp (-y) + Real.exp y))) : ℝ)
    ∃ c C δ : ℝ, 0<c ∧ 0≤C ∧ 0<δ ∧ ∀ x, 0<x → x<δ →
      ‖θ x - θ (x/4)‖ ≤ C * Real.exp (-c / Real.sqrt x)

-- One common cluster value on every shrinking geometric orbit. No rate
-- or uniform choice of the index is required.
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 2 →
    let θ := fun (x : ℝ) ↦ ∑' n : ℕ, (E.LFunction n : ℂ) *
      ((∫ y : ℝ, Real.exp (-((n*x) * Real.exp (-y) + Real.exp y))) : ℝ)
    ∃ b : ℂ, ∀ x : ℝ, 0<x → ∀ η : ℝ, 0<η →
      ∃ n : ℕ, ‖θ (x/4^n)-b‖ < η

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2.H1 := by
  intro hs hb K _ _ _ E _ deg
  let θ := fun (x : ℝ) ↦ ∑' n : ℕ, (E.LFunction n : ℂ) *
      ((∫ y : ℝ, Real.exp (-((n*x) * Real.exp (-y) + Real.exp y))) : ℝ)
  obtain ⟨c,C,δ,hc,hC,hδ,step⟩ := hs K E deg
  obtain ⟨b,hb⟩ := hb K E deg
  change ∀ x, 0<x → x<δ → ‖θ x-θ (x/4)‖ ≤ C*Real.exp (-c/Real.sqrt x) at step
  change ∀ x : ℝ, 0<x → ∀ η : ℝ, 0<η → ∃ n : ℕ, ‖θ (x/4^n)-b‖ < η at hb
  refine ⟨1,fun _ ↦ b,fun _ ↦ 0,c,1/2,by norm_num,hc,by norm_num,?_⟩
  apply Asymptotics.IsBigO.of_bound (2*C)
  have hd : 0 < min δ (c^2) := lt_min hδ (sq_pos_of_pos hc)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with x hx hxδ
  change 0<x at hx
  change x < min δ (c^2) at hxδ
  have htarget : ‖θ x-b‖ ≤ 2*C*Real.exp (-c/Real.sqrt x) := by
    by_contra! hbad
    obtain ⟨n,hn⟩ := hb x hx _ (sub_pos.mpr hbad)
    have h := orbitBound (θ) hc hC step n x hx hxδ
    have ht := dist_triangle (θ x) (θ (x/4^n)) b
    simp only [dist_eq_norm] at ht
    linarith
  simpa [θ, Complex.cpow_zero, Real.rpow_neg hx.le, Real.sqrt_eq_rpow,
    div_eq_mul_inv,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using htarget

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H1_R2
