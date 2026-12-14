import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
Füredi's finite-field graphs and Brown's sphere graphs give the lower bounds for
`K_{2,t}` and `K_{3,3}`. The prime number theorem in arithmetic progressions
supplies field orders close to the desired square and cube roots.

See Z. Füredi, *New asymptotics for bipartite Turán numbers* (1996), and
W. G. Brown, *On graphs that do not contain a Thomsen graph* (1966).

The orbit construction follows Williamnowak's proof in
`proofs/Erdos713.erdos_713.parts.i.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.lean`.
-/

/-
The proof of prime approximation follows the merged proof in
`proofs/Erdos713.erdos_713.parts.i.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.lean`.
It uses the fixed-modulus prime number theorem from commit
184a5d8aaacd7fa429aca4e7a73ace8caac66634 and the comparison of prime powers
in the proof of `Erdos980.erdos_980.variants.erdos_two`.
-/

section PrimeNumberTheorem
/-
Newman's analytic theorem in Mellin form, with a rectangular contour, yields the prime number
theorem in fixed arithmetic progressions.

The rectangle Cauchy formula gives `∮ H(z)/z dz = 2πi H(0)` on `[-a,c]×[-b,b]`
when the origin is in the interior.
If `a` is bounded measurable on `[1,∞)` and `∫_1^∞ a(x)x^{-z-1} dx` extends
holomorphically across `Re z = 0`, Newman's theorem gives convergence of
`∫_1^X a(x)/x dx`. For monotone `S` and positive `c`, convergence of
`∫_1^X (S(x)/x - c)/x dx` implies `S(x)/x → c`. Taking `S` to be the
summatory von Mangoldt function in a reduced residue class gives
`ψ(x;q,b)/x → 1/φ(q)`.
-/

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace E713H3.PNT

/- ## Rectangle integrals -/

/-- Boundary integral of `f` over the rectangle `[x0,x1] × [y0,y1]` (counterclockwise). -/
noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring

theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring

theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

/-- Integrability of `f` on the four sides of a rectangle. -/
def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)

theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]

theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [RI_split (m := a) (ii_inv_horiz (by simp; linarith) _ _) (ii_inv_horiz (by simp; linarith) _ _)
    (ii_inv_horiz hb.ne' _ _) (ii_inv_horiz hb.ne' _ _), RI_inv_sym ha hb, RI_eq_zero, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]

theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have hcongr : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply RI_congr _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [hcongr, RI_add (RIable_of_contOn hgc hx0 hx1 hy0 hy1) (RIable_of_contOn hic hx0 hx1 hy0 hy1),
    RI_const_mul, RI_inv ha hb hac, RI_eq_zero (hg.mono hR)]
  ring

/- ## Newman's analytic theorem, Mellin form -/

/-- Truncated Mellin transform `∫_1^X a(x) x^{-z-1} dx`. -/
noncomputable def GX (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)

/-- Mellin transform `∫_1^∞ a(x) x^{-z-1} dx`. -/
noncomputable def Gint (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)

section analytic

variable {a : ℝ → ℝ} {B : ℝ}

theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)

theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)

theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (aesm_integrand hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact norm_integrand_le hbd z (le_trans hc (le_of_lt hx))

theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_integrand hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (integrableOn_integrand hmeas hbd hz hX)]
  ring

theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [tail_eq hmeas hbd hz hX]
  have hint := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact norm_integrand_le hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]

theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => norm_integrand_le hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith

theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring

theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (tail_bound hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (head_bound hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ → ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [hsub]
  have hfeq : GX a X = fun z => mellin f (-z) := funext hfe
  rw [hfeq]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp

  exact hm.comp z differentiableAt_id.neg

end analytic

/- ## Kernel estimates -/

/-- Newman's kernel numerator `X^z (1 + z^2/R^2)` with `L = log X`. -/
noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)

theorem KN_zero (L R : ℝ) : KN L R 0 = 1 := by simp [KN]

theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop

theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [norm_PK]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz

theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]

theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring

theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith

/- ## Newman's contour estimate -/

theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this

theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith

section core

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hK0U : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU hK0U
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact hK0U (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ → ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ → ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := RI_pole (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (KN_differentiable L R).differentiableOn)
    rw [KN_zero, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := RI_pole (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((GX_differentiable hmeas hbd hX1).mul (KN_differentiable L R)).differentiableOn
    rw [KN_zero, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((GX_differentiable hmeas hbd hX1).continuous.continuousOn.mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have hmR0 : (-R) ≠ 0 := by linarith
  have hmRm : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have hRmD : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith
  -- integrability
  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hfc (fun y hy => memv hRmD hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hgc (fun y hy => memv hRm hy hR0)
  -- decomposition
  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring
  -- pointwise bounds
  have hRpos2 : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re → z.re ≤ R → |z.im| = R → ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1 hX1) (q_top hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R → |z.im| ≤ R → ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1' hX1) (q_box hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
        (head_bound_exp hbd h2 hX1) (q_top hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (q_top hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R → |z.im| ≤ R → ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
      (head_bound_exp hbd h1' hX1) (q_box hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP (q_top hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := abs_mul_exp_le h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ → |z.im| ≤ R → ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP
      (q_box hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring
  -- integral bounds
  have habsR : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using habsR))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have hnorm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← hnorm, key]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith

end core

section newmanthm

variable {a : ℝ → ℝ} {B : ℝ}

/-- **Newman's analytic theorem** (Mellin form): if `a` is bounded and measurable on `[1,∞)` and
its Mellin transform `∫_1^∞ a(x) x^{-z-1} dx` extends holomorphically to an open set containing
`Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges to the value at `0`. -/
theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := newman_core hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]

/-- Real form of Newman's theorem. -/
theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (newman hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]

end newmanthm

/- ## Tauberian step: convergence of `∫ (S(x)/x - c)/x` forces `S(x)/x → c` -/

section tauberian

theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ → ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ → ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p → 0 < q → IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (hmono.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have hdiff : ∀ p q : ℝ, 1 ≤ p → 1 ≤ q → I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ → Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this
  -- upper bound
  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have hdpos : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have hxle : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on hxle
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (hmono ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := hdiff x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith
  -- lower bound
  have lo : ∀ ε > 0, ε < c → ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have hdpos : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have hxle : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on hxle (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (hmono ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        simp only [hF]
        linarith
    have := hdiff x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith

end tauberian

/- ## Primes in arithmetic progressions and the Prime Number Theorem -/

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

/-- Chebyshev's `ψ` restricted to the residue class `b` mod `q`. -/
noncomputable def psiAP (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k

theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k

theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k

theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, Icc_one_eq_Ioc_zero]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k

theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor

theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (psiAP_nonneg b x) hx0.le), div_le_iff₀ hx0]
  exact psiAP_le b hx0.le

theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := psiAP_div_bound b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith

theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((psiAP_measurable b).div measurable_id).sub measurable_const

variable [NeZero q]

/-- The open set on which the auxiliary function is holomorphic (shifted by one). -/
def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}

theorem Uq_open : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const

theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)

theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

/-- The shifted auxiliary function `(Aux(z+1) - 1/φ(q)) / (z+1)`. -/
noncomputable def Gq (b : ZMod q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)

theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _

theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((aux_differentiableAt b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1

theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    integrableOn_integrand ((psiAP_measurable b).div measurable_id)
      (fun x hx => psiAP_div_bound b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiAP_nonneg b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact psiAP_le b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring

/-- **Prime number theorem in arithmetic progressions**: `ψ(x; q, b) / x → 1/φ(q)`. -/
theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))

end application

end E713H3.PNT

end PrimeNumberTheorem

namespace E713H3.Primes

open Filter Finset
open scoped Topology

/-- The sum of the logarithms of primes up to x in the class b modulo m. -/
noncomputable def thetaAP {m : ℕ} (b : ZMod m) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if n.Prime ∧ (n : ZMod m) = b then Real.log n else 0

/-- Prime powers omitted in one residue class contribute at most their total
contribution across all residue classes. -/
theorem prime_power_error {m : ℕ} (b : ZMod m) (x : ℝ) :
    0 ≤ E713H3.PNT.psiAP b x - thetaAP b x ∧
      E713H3.PNT.psiAP b x - thetaAP b x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  classical
  open ArithmeticFunction in
  have point (n : ℕ) :
      0 ≤ vonMangoldt.residueClass b n -
        (if n.Prime ∧ (n : ZMod m) = b then Real.log n else 0) ∧
      vonMangoldt.residueClass b n -
        (if n.Prime ∧ (n : ZMod m) = b then Real.log n else 0) ≤
        vonMangoldt n - (if n.Prime then Real.log n else 0) := by
    by_cases hp : n.Prime <;> by_cases hr : (n : ZMod m) = b <;>
      simp [vonMangoldt.residueClass, hp, hr,
        vonMangoldt_apply_prime, vonMangoldt_nonneg]
  simp only [E713H3.PNT.psiAP, thetaAP, E713H3.PNT.Icc_one_eq_Ioc_zero, Chebyshev.psi,
    Chebyshev.theta, Finset.sum_filter, ← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_nonneg (fun n _ => (point n).1), Finset.sum_le_sum (fun n _ => (point n).2)⟩

/-- The prime-only form of the prime number theorem in arithmetic progressions. -/
theorem tendsto_thetaAP {m : ℕ} [NeZero m] (b : ZMod m) (hb : IsUnit b) :
    Tendsto (fun x : ℝ => thetaAP b x / x) atTop (𝓝 (m.totient : ℝ)⁻¹) := by
  have global : Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    have hlim : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * Real.sqrt x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have error : Tendsto (fun x : ℝ => (E713H3.PNT.psiAP b x - thetaAP b x) / x) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ global
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (prime_power_error b x).1 hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_le_div_of_nonneg_right (prime_power_error b x).2 hx.le
  simpa only [sub_div, sub_sub_cancel, sub_zero] using (E713H3.PNT.tendsto_psiAP b hb).sub error

/-- Positive relative density of the prime logarithms puts a prime in each
fixed relative interval below every sufficiently large integer. -/
theorem interval_from_density {m : ℕ} (F : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (form : ∀ x : ℝ, F x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      if n.Prime ∧ (n : ZMod m) = 1 then Real.log n else 0)
    (density : Tendsto (fun x : ℝ => F x / x) atTop (𝓝 L))
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ k : ℕ in atTop, ∃ p : ℕ, (p.Prime ∧ m ∣ p - 1) ∧ p ≤ k ∧ c * (k : ℝ) < (p : ℝ) := by
  have castTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have scaleTop : Tendsto (fun k : ℕ => c * (k : ℝ)) atTop atTop :=
    castTop.const_mul_atTop hc
  have small : Tendsto (fun k : ℕ => F (c * k) / (k : ℝ)) atTop (𝓝 (L*c)) := by
    apply ((density.comp scaleTop).mul_const c).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    change (F (c*k) / (c*k)) * c = F (c*k) / k
    field_simp [hc.ne', hkR]
  have large : Tendsto (fun k : ℕ => F k / (k : ℝ)) atTop (𝓝 L) := density.comp castTop
  have gap : L*c < L := by nlinarith
  filter_upwards [small.eventually_lt large gap, eventually_gt_atTop (0 : ℕ)] with k hg hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have grow : F (c*k) < F k := (div_lt_div_iff_of_pos_right hkR).mp hg
  by_contra missing
  apply grow.ne
  rw [form, form, Nat.floor_natCast]
  have below : ⌊c * (k : ℝ)⌋₊ ≤ k := by
    have h : c * (k : ℝ) ≤ (k : ℝ) := by nlinarith
    simpa only [Nat.floor_natCast] using Nat.floor_le_floor h
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl below) ?_
  intro n hn hout
  by_cases good : n.Prime ∧ (n : ZMod m) = 1
  · have inFull := Finset.mem_Icc.mp hn
    have hlt : ⌊c*(k:ℝ)⌋₊ < n := lt_of_not_ge fun h => hout (Finset.mem_Icc.mpr ⟨inFull.1,h⟩)
    have hd : m ∣ n - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub good.1.one_le, Nat.cast_one, good.2, sub_self]
    exact (missing ⟨n,⟨good.1,hd⟩,inFull.2,Nat.lt_of_floor_lt hlt⟩).elim
  · simp only [if_neg good]

/-- The greatest witness below each bound has relative size tending to one. -/
theorem select_near (P : ℕ → Prop)
    (interval : ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ k : ℕ in atTop,
      ∃ p : ℕ, P p ∧ p ≤ k ∧ c * (k : ℝ) < (p : ℝ)) :
    ∃ p : ℕ → ℕ, (∀ᶠ k : ℕ in atTop, P (p k) ∧ p k ≤ k) ∧
      Tendsto (fun k : ℕ => (p k : ℝ) / k) atTop (𝓝 1) := by
  classical
  refine ⟨Nat.findGreatest P, ?_, tendsto_order.2 ⟨?_, ?_⟩⟩
  · filter_upwards [interval (1/2) (by norm_num) (by norm_num)] with k hk
    obtain ⟨q, hq, hle, _⟩ := hk
    exact ⟨Nat.findGreatest_spec hle hq, Nat.findGreatest_le k⟩
  · intro x hx
    let c := max x (1/2 : ℝ)
    have hc : 0 < c := (by norm_num : (0:ℝ) < 1/2).trans_le (le_max_right ..)
    have hc' : c < 1 := max_lt hx (by norm_num)
    filter_upwards [interval c hc hc', eventually_gt_atTop (0 : ℕ)] with k hk hk0
    obtain ⟨q, hq, hle, hnear⟩ := hk
    apply (lt_div_iff₀ (by exact_mod_cast hk0 : (0:ℝ) < k)).2
    calc
      x * (k:ℝ) ≤ c * k := mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)
      _ < (q:ℝ) := hnear
      _ ≤ _ := by exact_mod_cast Nat.le_findGreatest hle hq
  · intro x hx
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    apply lt_of_le_of_lt _ hx
    apply (div_le_one (by exact_mod_cast hk : (0:ℝ) < k)).2
    exact_mod_cast (Nat.findGreatest_le (P := P) k)

/-- Primes in the class of one can be selected with vanishing relative gaps. -/
theorem near (m : ℕ) (hm : 1 ≤ m) :
    ∃ p : ℕ → ℕ, (∀ᶠ k : ℕ in atTop, (p k).Prime ∧ p k ≤ k ∧ m ∣ p k - 1) ∧
      Tendsto (fun k : ℕ => (p k : ℝ) / k) atTop (𝓝 1) := by
  have : NeZero m := ⟨by omega⟩
  have positive : 0 < (m.totient : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (Nat.totient_pos.mpr hm))
  have intervals := interval_from_density (m := m) (thetaAP (1 : ZMod m))
    _ positive (fun _ => rfl) (tendsto_thetaAP (1 : ZMod m) isUnit_one)
  obtain ⟨p, hp, hlim⟩ := select_near (fun p => p.Prime ∧ m ∣ p - 1) intervals
  refine ⟨p, ?_, hlim⟩
  filter_upwards [hp] with k hk
  exact ⟨hk.1.1, hk.2, hk.1.2⟩

end E713H3.Primes

open SimpleGraph Filter
open scoped Topology Classical

/-
Füredi's graph without a complete bipartite graph `K_{2,t}`.

Let `H` be a subgroup of the units of a finite field `F`. The vertices are the orbits of `H`
acting by scaling on the nonzero vectors of `F × F`. Two different orbits are joined when
`a * x + b * y ∈ H` for representatives `(a, b)` and `(x, y)`.

* Every orbit has `|H|` elements, so there are `(|F| ^ 2 - 1) / |H|` vertices.
* The `|F|` points of the line `a * x + b * y = 1` lie in different orbits, each equal or adjacent
  to the orbit of `(a, b)`. Every degree is therefore at least `|F| - 1`.
* If two different orbits had more than `|H|` common neighbours, then, in the independent case,
  the linear map `v ↦ (a * x + b * y, a' * x + b' * y)` would inject more than `|H| ^ 2` vectors
  into `H × H`. In the dependent case a single common neighbour already forces equal orbits.
-/

namespace E713H3.Furedi

open Finset

variable {F : Type*} [Field F]

/-- Nonzero vectors of the plane. -/
abbrev V (F : Type*) [Field F] := {v : F × F // v ≠ 0}

/-- Scaling a nonzero vector by a unit. -/
def sc (h : Fˣ) (v : V F) : V F :=
  ⟨((h : F) * v.1.1, (h : F) * v.1.2), by
    intro e
    apply v.2
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, Units.ne_zero, false_or] at h1 h2
    exact Prod.ext h1 h2⟩

lemma sc_one (v : V F) : sc 1 v = v := by
  apply Subtype.ext
  simp [sc]

lemma sc_sc (h k : Fˣ) (v : V F) : sc h (sc k v) = sc (h * k) v := by
  apply Subtype.ext
  simp [sc, mul_assoc]

lemma sc_inj {h k : Fˣ} {v : V F} (e : sc h v = sc k v) : h = k := by
  have e1 := congrArg (fun x : V F => x.1.1) e
  have e2 := congrArg (fun x : V F => x.1.2) e
  simp only [sc] at e1 e2
  apply Units.ext
  by_cases h1 : v.1.1 = 0
  · have h2 : v.1.2 ≠ 0 := fun h2 => v.2 (Prod.ext h1 h2)
    exact mul_right_cancel₀ h2 e2
  · exact mul_right_cancel₀ h1 e1

/-- The bilinear form. -/
def B (u v : V F) : F := u.1.1 * v.1.1 + u.1.2 * v.1.2

lemma B_comm (u v : V F) : B u v = B v u := by
  simp only [B]
  ring

lemma B_sc_left (h : Fˣ) (u v : V F) : B (sc h u) v = h * B u v := by
  simp only [B, sc]
  ring

lemma B_sc_right (h : Fˣ) (u v : V F) : B u (sc h v) = h * B u v := by
  simp only [B, sc]
  ring

lemma lin_inj {u₀ u₁ x y : V F} (hD : u₀.1.1 * u₁.1.2 - u₀.1.2 * u₁.1.1 ≠ 0)
    (e0 : B u₀ x = B u₀ y) (e1 : B u₁ x = B u₁ y) : x = y := by
  simp only [B] at e0 e1
  refine Subtype.ext (Prod.ext (mul_left_cancel₀ hD ?_) (mul_left_cancel₀ hD ?_))
  · linear_combination u₁.1.2 * e0 - u₀.1.2 * e1
  · linear_combination u₀.1.1 * e1 - u₁.1.1 * e0

variable (H : Subgroup Fˣ)

/-- Two nonzero vectors are equivalent when they differ by a factor in `H`. -/
def rel : Setoid (V F) where
  r u v := ∃ h ∈ H, sc h u = v
  iseqv :=
    ⟨fun u => ⟨1, H.one_mem, sc_one u⟩,
      fun ⟨h, hh, e⟩ => ⟨h⁻¹, H.inv_mem hh, by rw [← e, sc_sc, inv_mul_cancel, sc_one]⟩,
      fun ⟨h, hh, e⟩ ⟨k, hk, e'⟩ => ⟨k * h, H.mul_mem hk hh, by rw [← e', ← e, sc_sc]⟩⟩

/-- The orbit of a nonzero vector. -/
def cls (u : V F) : Quotient (rel H) := Quotient.mk (rel H) u

lemma cls_eq {u v : V F} : cls H u = cls H v ↔ ∃ h ∈ H, sc h u = v :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

lemma cls_surj (w : Quotient (rel H)) : ∃ u, cls H u = w := Quotient.exists_rep w

/-- Füredi's graph on the orbits. -/
def X : SimpleGraph (Quotient (rel H)) :=
  SimpleGraph.fromRel fun w w' => ∃ u v, cls H u = w ∧ cls H v = w' ∧ ∃ h ∈ H, B u v = (h : F)

lemma adj_rep {u v : V F} (hadj : (X H).Adj (cls H u) (cls H v)) : ∃ h ∈ H, B u v = (h : F) := by
  have key : ∀ u' v' : V F, cls H u' = cls H u → cls H v' = cls H v →
      (∃ h ∈ H, B u' v' = (h : F)) → ∃ h ∈ H, B u v = (h : F) := by
    rintro u' v' hu hv ⟨h, hh, e⟩
    obtain ⟨k, hk, rfl⟩ := (cls_eq H).1 hu
    obtain ⟨k', hk', rfl⟩ := (cls_eq H).1 hv
    refine ⟨k * (k' * h), H.mul_mem hk (H.mul_mem hk' hh), ?_⟩
    rw [B_sc_left, B_sc_right, e]
    push_cast
    ring
  rw [X, SimpleGraph.fromRel_adj] at hadj
  rcases hadj.2 with ⟨u', v', hu, hv, he⟩ | ⟨v', u', hv, hu, h, hh, e⟩
  · exact key u' v' hu hv he
  · exact key u' v' hu hv ⟨h, hh, by rw [B_comm, e]⟩

lemma adj_of {u v : V F} (hne : cls H u ≠ cls H v) {h : Fˣ} (hh : h ∈ H) (e : B u v = (h : F)) :
    (X H).Adj (cls H u) (cls H v) := by
  rw [X, SimpleGraph.fromRel_adj]
  exact ⟨hne, Or.inl ⟨u, v, rfl, rfl, h, hh, e⟩⟩

/-- Every orbit has as many elements as `H`. -/
lemma card_orbits [Finite F] : Nat.card H * Nat.card (Quotient (rel H)) = Nat.card (V F) := by
  classical
  have : Fintype (Quotient (rel H)) := Fintype.ofFinite _
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (cls H)).symm, Nat.card_sigma]
  have hf : ∀ w : Quotient (rel H), Nat.card {u : V F // cls H u = w} = Nat.card H := by
    intro w
    obtain ⟨v, rfl⟩ := cls_surj H w
    symm
    refine Nat.card_congr (Equiv.ofBijective
      (fun h : H => (⟨sc h v, (cls_eq H).2 ⟨h⁻¹, H.inv_mem h.2, by
        rw [sc_sc, inv_mul_cancel, sc_one]⟩⟩ : {u : V F // cls H u = cls H v})) ⟨?_, ?_⟩)
    · intro h k e
      exact Subtype.ext (sc_inj (congrArg Subtype.val e))
    · rintro ⟨u, hu⟩
      obtain ⟨h, hh, e⟩ := (cls_eq H).1 hu.symm
      exact ⟨⟨h, hh⟩, Subtype.ext e⟩
  simp only [hf, sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

/-- No two vertices have more than `|H|` common neighbours. -/
lemma no_copy [Finite F] (t : ℕ) (hm : Nat.card H < t) :
    (completeBipartiteGraph (Fin 2) (Fin t)).Free (X H) := by
  rintro ⟨f⟩
  have hinj := f.injective
  have hpos : 0 < Nat.card H := Nat.card_pos
  obtain ⟨u₀, hu₀⟩ := cls_surj H (f.toHom (Sum.inl 0))
  obtain ⟨u₁, hu₁⟩ := cls_surj H (f.toHom (Sum.inl 1))
  have hne : cls H u₀ ≠ cls H u₁ := by
    rw [hu₀, hu₁]
    intro e
    have := hinj e
    simp at this
  choose v hv using fun j : Fin t => cls_surj H (f.toHom (Sum.inr j))
  have a₀ : ∀ j, ∃ h ∈ H, B u₀ (v j) = (h : F) := fun j => adj_rep H (by
    rw [hu₀, hv]
    exact f.toHom.map_adj (by simp [completeBipartiteGraph]))
  have a₁ : ∀ j, ∃ h ∈ H, B u₁ (v j) = (h : F) := fun j => adj_rep H (by
    rw [hu₁, hv]
    exact f.toHom.map_adj (by simp [completeBipartiteGraph]))
  choose h₀ hh₀ e₀ using a₀
  choose h₁ hh₁ e₁ using a₁
  by_cases hD : u₀.1.1 * u₁.1.2 - u₀.1.2 * u₁.1.1 = 0
  · -- dependent representatives: one common neighbour forces equal orbits
    let j : Fin t := ⟨0, by omega⟩
    apply hne
    refine (cls_eq H).2 ⟨h₁ j * (h₀ j)⁻¹, H.mul_mem (hh₁ j) (H.inv_mem (hh₀ j)), ?_⟩
    have f0 := e₀ j
    have f1 := e₁ j
    simp only [B] at f0 f1
    have g1 : (h₁ j : F) * u₀.1.1 = h₀ j * u₁.1.1 := by
      linear_combination u₁.1.1 * f0 - u₀.1.1 * f1 + (v j).1.2 * hD
    have g2 : (h₁ j : F) * u₀.1.2 = h₀ j * u₁.1.2 := by
      linear_combination u₁.1.2 * f0 - u₀.1.2 * f1 - (v j).1.1 * hD
    have hne0 : (h₀ j : F) ≠ 0 := Units.ne_zero _
    apply Subtype.ext
    simp only [sc, Units.val_mul, Units.val_inv_eq_inv_val]
    refine Prod.ext ?_ ?_
    · change (h₁ j : F) * (h₀ j : F)⁻¹ * u₀.1.1 = u₁.1.1
      rw [mul_right_comm, g1, mul_right_comm, mul_inv_cancel₀ hne0, one_mul]
    · change (h₁ j : F) * (h₀ j : F)⁻¹ * u₀.1.2 = u₁.1.2
      rw [mul_right_comm, g2, mul_right_comm, mul_inv_cancel₀ hne0, one_mul]
  · -- independent representatives: count
    let φ : Fin t × H → H × H := fun p =>
      (p.2 * ⟨h₀ p.1, hh₀ p.1⟩, p.2 * ⟨h₁ p.1, hh₁ p.1⟩)
    have hφ : Function.Injective φ := by
      rintro ⟨j, k⟩ ⟨j', k'⟩ e
      have q0 : (k : Fˣ) * h₀ j = k' * h₀ j' := congrArg (fun p : H × H => (p.1 : Fˣ)) e
      have q1 : (k : Fˣ) * h₁ j = k' * h₁ j' := congrArg (fun p : H × H => (p.2 : Fˣ)) e
      have r0 : B u₀ (sc k (v j)) = B u₀ (sc k' (v j')) := by
        rw [B_sc_right, B_sc_right, e₀, e₀, ← Units.val_mul, ← Units.val_mul, q0]
      have r1 : B u₁ (sc k (v j)) = B u₁ (sc k' (v j')) := by
        rw [B_sc_right, B_sc_right, e₁, e₁, ← Units.val_mul, ← Units.val_mul, q1]
      have hs := lin_inj hD r0 r1
      have hc : cls H (v j) = cls H (v j') :=
        (cls_eq H).2 ⟨(k' : Fˣ)⁻¹ * k, H.mul_mem (H.inv_mem k'.2) k.2, by
          rw [← sc_sc, hs, sc_sc, inv_mul_cancel, sc_one]⟩
      rw [hv, hv] at hc
      have hj : j = j' := Sum.inr.inj (hinj hc)
      subst hj
      have hk : k = k' := Subtype.ext (sc_inj hs)
      rw [hk]
    have hcard := Nat.card_le_card_of_injective φ hφ
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fin] at hcard
    exact absurd (Nat.le_of_mul_le_mul_right hcard hpos) (not_le.2 hm)

/-- Every degree is at least `|F| - 1`. -/
lemma deg [Fintype F] (w : Quotient (rel H)) [Fintype ((X H).neighborSet w)] :
    Fintype.card F ≤ (X H).degree w + 1 := by
  classical
  obtain ⟨u, rfl⟩ := cls_surj H w
  have hz : ∀ x : F × F, u.1.1 * x.1 + u.1.2 * x.2 = 1 → x ≠ 0 := by
    rintro x hx rfl
    simp at hx
  -- the line `B u = 1`
  obtain ⟨p, hp, hB⟩ : ∃ p : F → V F, Function.Injective p ∧ ∀ s, B u (p s) = 1 := by
    by_cases ha : u.1.1 = 0
    · have hb : u.1.2 ≠ 0 := fun hb => u.2 (Prod.ext ha hb)
      have hl : ∀ s : F, u.1.1 * s + u.1.2 * ((1 - u.1.1 * s) / u.1.2) = 1 := by
        intro s
        field_simp
        ring
      exact ⟨fun s => ⟨(s, (1 - u.1.1 * s) / u.1.2), hz _ (hl s)⟩,
        fun s s' e => congrArg (fun x : V F => x.1.1) e, hl⟩
    · have hl : ∀ s : F, u.1.1 * ((1 - u.1.2 * s) / u.1.1) + u.1.2 * s = 1 := by
        intro s
        field_simp
        ring
      exact ⟨fun s => ⟨((1 - u.1.2 * s) / u.1.1, s), hz _ (hl s)⟩,
        fun s s' e => congrArg (fun x : V F => x.1.2) e, hl⟩
  have hφ : Function.Injective fun s => cls H (p s) := by
    intro s s' e
    obtain ⟨h, hh, e'⟩ := (cls_eq H).1 e
    have h1 : (h : F) = 1 := by
      have := hB s'
      rw [← e', B_sc_right, hB s, mul_one] at this
      exact this
    have h2 : h = 1 := Units.ext h1
    rw [h2, sc_one] at e'
    exact hp e'
  have hsub : (univ.image fun s => cls H (p s)) ⊆
      insert (cls H u) ((X H).neighborFinset (cls H u)) := by
    intro w hw
    obtain ⟨s, -, rfl⟩ := mem_image.1 hw
    by_cases hc : cls H u = cls H (p s)
    · rw [← hc]
      exact mem_insert_self _ _
    · refine mem_insert_of_mem ?_
      rw [SimpleGraph.mem_neighborFinset]
      exact adj_of H hc H.one_mem (by rw [hB s, Units.val_one])
  have h3 := card_le_card hsub
  rw [card_image_of_injective _ hφ, card_univ] at h3
  refine h3.trans ((card_insert_le _ _).trans ?_)
  rw [SimpleGraph.card_neighborFinset_eq_degree]

theorem witness (t q : ℕ) (ht : 2 ≤ t) (hq : q.Prime) (hdvd : t - 1 ∣ q - 1) :
    ∃ (W : Type) (_ : Fintype W) (X : SimpleGraph W),
      (t - 1) * Fintype.card W = q ^ 2 - 1 ∧
        (completeBipartiteGraph (Fin 2) (Fin t)).Free X ∧
        Fintype.card W * (q - 1) ≤ 2 * X.edgeFinset.card := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨s, hs⟩ := hdvd
  have hq2 := hq.two_le
  have hs0 : s ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = (t - 1) * s := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units, hs]
  let H : Subgroup (ZMod q)ˣ := Subgroup.zpowers (g ^ s)
  have hH : Nat.card H = t - 1 := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd hs0 (hord ▸ Dvd.intro_left _ rfl), hord,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hs0)]
  have hV : Nat.card (V (ZMod q)) = q ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card,
      Fintype.card_unique, sq]
  refine ⟨Quotient (rel H), inferInstance, X H, ?_, no_copy H t (by omega), ?_⟩
  · rw [← hH, ← hV, ← card_orbits H]
    simp only [Nat.card_eq_fintype_card]
  · rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    calc Fintype.card (Quotient (rel H)) * (q - 1)
        = ∑ _w : Quotient (rel H), (q - 1) := by simp
      _ ≤ ∑ w, (X H).degree w := by
          refine Finset.sum_le_sum fun w _ => ?_
          have := deg H w
          rw [ZMod.card] at this
          omega

end E713H3.Furedi

/-
Brown's sphere construction follows sanchan's formalization in
`reductions/Erdos713.erdos_713.parts.ii.R1.H2.R1.H2.R1.H2.R1.lean`.
For a radius parameter `d` with `-d` nonsquare, no three distinct centers
have three distinct common neighbors at squared distance `d`.
-/

namespace E713H3.Brown

lemma two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

lemma exists_neg_nonsquare (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∃ d : ZMod p, d ≠ 0 ∧ ∀ x : ZMod p, x ^ 2 ≠ -d := by
  let S : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp3
  have hne : (1 : ZMod p) ≠ -1 := by
    intro h
    apply h2ne
    linear_combination h
  have hlt : S.card < (Finset.univ : Finset (ZMod p)).card := by
    refine lt_of_le_of_ne Finset.card_image_le ?_
    intro heq
    have hinj := (Finset.card_image_iff (f := fun x : ZMod p => x ^ 2) (s := Finset.univ)).mp heq
    have h1 := hinj (Finset.mem_univ (1 : ZMod p)) (Finset.mem_univ (-1 : ZMod p)) (by ring)
    exact hne h1
  obtain ⟨c, _, hcS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hcS (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by ring⟩)
  refine ⟨-c, neg_ne_zero.mpr hc0, fun x hx => hcS ?_⟩
  rw [neg_neg] at hx
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩

lemma no_isotropic_orth {K : Type*} [Field K] {d : K} (hnd : ∀ t : K, t ^ 2 ≠ -d)
    (a b c x y z : K) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (h0 : a ^ 2 + b ^ 2 + c ^ 2 = 0)
    (horth : a * x + b * y + c * z = 0)
    (hsph : x ^ 2 + y ^ 2 + z ^ 2 = d) : False := by
  rcases hne with ha | hb | hc
  · apply hnd ((b * z - c * y) / a)
    field_simp
    linear_combination (y ^ 2 + z ^ 2) * h0 - (b * y + c * z - a * x) * horth - a ^ 2 * hsph
  · apply hnd ((c * x - a * z) / b)
    field_simp
    linear_combination (z ^ 2 + x ^ 2) * h0 - (c * z + a * x - b * y) * horth - b ^ 2 * hsph
  · apply hnd ((a * y - b * x) / c)
    field_simp
    linear_combination (x ^ 2 + y ^ 2) * h0 - (a * x + b * y - c * z) * horth - c ^ 2 * hsph

lemma collinear_of_cross_zero {K : Type*} [Field K]
    (p₁ p₂ p₃ q₁ q₂ q₃ : K) (hp : p₁ ≠ 0 ∨ p₂ ≠ 0 ∨ p₃ ≠ 0)
    (hc1 : p₂ * q₃ - p₃ * q₂ = 0)
    (hc2 : p₃ * q₁ - p₁ * q₃ = 0)
    (hc3 : p₁ * q₂ - p₂ * q₁ = 0) :
    ∃ c : K, q₁ = c * p₁ ∧ q₂ = c * p₂ ∧ q₃ = c * p₃ := by
  rcases hp with h1 | h2 | h3
  · refine ⟨q₁ / p₁, by field_simp, ?_, ?_⟩
    · field_simp; linear_combination hc3
    · field_simp; linear_combination -hc2
  · refine ⟨q₂ / p₂, ?_, by field_simp, ?_⟩
    · field_simp; linear_combination -hc3
    · field_simp; linear_combination hc1
  · refine ⟨q₃ / p₃, ?_, ?_, by field_simp⟩
    · field_simp; linear_combination hc2
    · field_simp; linear_combination -hc1

lemma cross_orth_zero {K : Type*} [Field K]
    (v1x v1y v1z v2x v2y v2z ux uy uz : K)
    (h1 : ux * v1x + uy * v1y + uz * v1z = 0)
    (h2 : ux * v2x + uy * v2y + uz * v2z = 0) :
    (v1z * v2x - v1x * v2z) * uz - (v1x * v2y - v1y * v2x) * uy = 0 ∧
    (v1x * v2y - v1y * v2x) * ux - (v1y * v2z - v1z * v2y) * uz = 0 ∧
    (v1y * v2z - v1z * v2y) * uy - (v1z * v2x - v1x * v2z) * ux = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination v2x * h1 - v1x * h2
  · linear_combination v2y * h1 - v1y * h2
  · linear_combination v2z * h1 - v1z * h2

/-- Brown's sphere graph over `K³` (`char K ≠ 2`, `-d` nonsquare) is `K_{3,3}`-free. -/
theorem sphere_k33_free {K : Type*} [Field K] (h2ne : (2 : K) ≠ 0)
    {d : K} (hnd : ∀ t : K, t ^ 2 ≠ -d)
    (G : SimpleGraph (K × K × K))
    (hadj : ∀ u v : K × K × K, G.Adj u v →
      (u.1 - v.1) ^ 2 + (u.2.1 - v.2.1) ^ 2 + (u.2.2 - v.2.2) ^ 2 = d) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free G := by
  rintro ⟨e⟩
  have hedge : ∀ (i j : Fin 3),
      ((e (Sum.inl i)).1 - (e (Sum.inr j)).1) ^ 2 +
      ((e (Sum.inl i)).2.1 - (e (Sum.inr j)).2.1) ^ 2 +
      ((e (Sum.inl i)).2.2 - (e (Sum.inr j)).2.2) ^ 2 = d := fun i j =>
    hadj _ _ (e.toHom.map_rel' (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
      (Sum.inl i) (Sum.inr j) from Or.inl ⟨rfl, rfl⟩))
  let a0 := e (Sum.inl 0); let a1 := e (Sum.inl 1); let a2 := e (Sum.inl 2)
  let b0 := e (Sum.inr 0); let b1 := e (Sum.inr 1); let b2 := e (Sum.inr 2)
  have ha01 : a0 ≠ a1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (Sum.inl.inj (e.injective h))
  have ha02 : a0 ≠ a2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (Sum.inl.inj (e.injective h))
  have ha12 : a1 ≠ a2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (Sum.inl.inj (e.injective h))
  have hb01 : b0 ≠ b1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (Sum.inr.inj (e.injective h))
  have hb02 : b0 ≠ b2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (Sum.inr.inj (e.injective h))
  have hb12 : b1 ≠ b2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (Sum.inr.inj (e.injective h))
  -- Translate by `a0`
  let u1x := a1.1 - a0.1; let u1y := a1.2.1 - a0.2.1; let u1z := a1.2.2 - a0.2.2
  let u2x := a2.1 - a0.1; let u2y := a2.2.1 - a0.2.1; let u2z := a2.2.2 - a0.2.2
  let w0x := b0.1 - a0.1; let w0y := b0.2.1 - a0.2.1; let w0z := b0.2.2 - a0.2.2
  let w1x := b1.1 - a0.1; let w1y := b1.2.1 - a0.2.1; let w1z := b1.2.2 - a0.2.2
  let w2x := b2.1 - a0.1; let w2y := b2.2.1 - a0.2.1; let w2z := b2.2.2 - a0.2.2
  let v1x := w1x - w0x; let v1y := w1y - w0y; let v1z := w1z - w0z
  let v2x := w2x - w0x; let v2y := w2y - w0y; let v2z := w2z - w0z
  have hw0 : w0x ^ 2 + w0y ^ 2 + w0z ^ 2 = d := by linear_combination hedge 0 0
  have hw1 : w1x ^ 2 + w1y ^ 2 + w1z ^ 2 = d := by linear_combination hedge 0 1
  have hw2 : w2x ^ 2 + w2y ^ 2 + w2z ^ 2 = d := by linear_combination hedge 0 2
  have h10 : (u1x - w0x) ^ 2 + (u1y - w0y) ^ 2 + (u1z - w0z) ^ 2 = d := by
    have := hedge 1 0; linear_combination this
  have h11 : (u1x - w1x) ^ 2 + (u1y - w1y) ^ 2 + (u1z - w1z) ^ 2 = d := by
    have := hedge 1 1; linear_combination this
  have h12 : (u1x - w2x) ^ 2 + (u1y - w2y) ^ 2 + (u1z - w2z) ^ 2 = d := by
    have := hedge 1 2; linear_combination this
  have h20 : (u2x - w0x) ^ 2 + (u2y - w0y) ^ 2 + (u2z - w0z) ^ 2 = d := by
    have := hedge 2 0; linear_combination this
  have h21 : (u2x - w1x) ^ 2 + (u2y - w1y) ^ 2 + (u2z - w1z) ^ 2 = d := by
    have := hedge 2 1; linear_combination this
  have h22 : (u2x - w2x) ^ 2 + (u2y - w2y) ^ 2 + (u2z - w2z) ^ 2 = d := by
    have := hedge 2 2; linear_combination this
  have hd_u1w0 : 2 * (u1x * w0x + u1y * w0y + u1z * w0z) = u1x ^ 2 + u1y ^ 2 + u1z ^ 2 := by
    linear_combination hw0 - h10
  have hd_u2w0 : 2 * (u2x * w0x + u2y * w0y + u2z * w0z) = u2x ^ 2 + u2y ^ 2 + u2z ^ 2 := by
    linear_combination hw0 - h20
  have ho11 : u1x * v1x + u1y * v1y + u1z * v1z = 0 := by
    apply (mul_eq_zero.mp (show 2 * (u1x * v1x + u1y * v1y + u1z * v1z) = 0 by
      linear_combination hw1 - h11 - (hw0 - h10))).resolve_left h2ne
  have ho12 : u1x * v2x + u1y * v2y + u1z * v2z = 0 := by
    apply (mul_eq_zero.mp (show 2 * (u1x * v2x + u1y * v2y + u1z * v2z) = 0 by
      linear_combination hw2 - h12 - (hw0 - h10))).resolve_left h2ne
  have ho21 : u2x * v1x + u2y * v1y + u2z * v1z = 0 := by
    apply (mul_eq_zero.mp (show 2 * (u2x * v1x + u2y * v1y + u2z * v1z) = 0 by
      linear_combination hw1 - h21 - (hw0 - h20))).resolve_left h2ne
  have ho22 : u2x * v2x + u2y * v2y + u2z * v2z = 0 := by
    apply (mul_eq_zero.mp (show 2 * (u2x * v2x + u2y * v2y + u2z * v2z) = 0 by
      linear_combination hw2 - h22 - (hw0 - h20))).resolve_left h2ne
  have hv1_eq : v1x ^ 2 + v1y ^ 2 + v1z ^ 2 + 2 * (w0x * v1x + w0y * v1y + w0z * v1z) = 0 := by
    linear_combination hw1 - hw0
  have hv2_eq : v2x ^ 2 + v2y ^ 2 + v2z ^ 2 + 2 * (w0x * v2x + w0y * v2y + w0z * v2z) = 0 := by
    linear_combination hw2 - hw0
  have hv1_ne : v1x ≠ 0 ∨ v1y ≠ 0 ∨ v1z ≠ 0 := by
    by_contra h; push Not at h
    apply hb01
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · linear_combination -h.1
    · linear_combination -h.2.1
    · linear_combination -h.2.2
  have hu1_ne : u1x ≠ 0 ∨ u1y ≠ 0 ∨ u1z ≠ 0 := by
    by_contra h; push Not at h
    apply ha01
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · linear_combination -h.1
    · linear_combination -h.2.1
    · linear_combination -h.2.2
  let nx := v1y * v2z - v1z * v2y
  let ny := v1z * v2x - v1x * v2z
  let nz := v1x * v2y - v1y * v2x
  by_cases hn : nx = 0 ∧ ny = 0 ∧ nz = 0
  · -- Subcase A: v1, v2 collinear
    obtain ⟨c, hc1, hc2, hc3⟩ := collinear_of_cross_zero v1x v1y v1z v2x v2y v2z hv1_ne hn.1 hn.2.1 hn.2.2
    have hc0 : c ≠ 0 := by
      rintro rfl; apply hb02
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · linear_combination -hc1
      · linear_combination -hc2
      · linear_combination -hc3
    have hc1' : c ≠ 1 := by
      rintro rfl; apply hb12
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · linear_combination -hc1
      · linear_combination -hc2
      · linear_combination -hc3
    have hprod : c * (c - 1) * (v1x ^ 2 + v1y ^ 2 + v1z ^ 2) = 0 := by
      linear_combination hv2_eq - c * hv1_eq - (v2x + c * v1x + 2 * w0x) * hc1 -
        (v2y + c * v1y + 2 * w0y) * hc2 - (v2z + c * v1z + 2 * w0z) * hc3
    have hv1_iso : v1x ^ 2 + v1y ^ 2 + v1z ^ 2 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hc0 (sub_ne_zero.mpr hc1'))
    have hv1_orth : v1x * w0x + v1y * w0y + v1z * w0z = 0 :=
      (mul_eq_zero.mp (show 2 * (v1x * w0x + v1y * w0y + v1z * w0z) = 0 by
        linear_combination hv1_eq - hv1_iso)).resolve_left h2ne
    exact no_isotropic_orth hnd v1x v1y v1z w0x w0y w0z hv1_ne hv1_iso hv1_orth hw0
  · -- Subcase B: n = v1 × v2 ≠ 0, so u1 and u2 are both scalar multiples of n
    have hn_ne : nx ≠ 0 ∨ ny ≠ 0 ∨ nz ≠ 0 := by
      by_contra h
      push Not at h
      exact hn ⟨h.1, h.2.1, h.2.2⟩
    have hu1_cross : ny * u1z - nz * u1y = 0 ∧ nz * u1x - nx * u1z = 0 ∧ nx * u1y - ny * u1x = 0 :=
      cross_orth_zero v1x v1y v1z v2x v2y v2z u1x u1y u1z ho11 ho12
    have hu2_cross : ny * u2z - nz * u2y = 0 ∧ nz * u2x - nx * u2z = 0 ∧ nx * u2y - ny * u2x = 0 :=
      cross_orth_zero v1x v1y v1z v2x v2y v2z u2x u2y u2z ho21 ho22
    obtain ⟨α, hα1, hα2, hα3⟩ := collinear_of_cross_zero nx ny nz u1x u1y u1z hn_ne
      hu1_cross.1 hu1_cross.2.1 hu1_cross.2.2
    obtain ⟨β, hβ1, hβ2, hβ3⟩ := collinear_of_cross_zero nx ny nz u2x u2y u2z hn_ne
      hu2_cross.1 hu2_cross.2.1 hu2_cross.2.2
    have hα0 : α ≠ 0 := by
      rintro rfl; apply ha01
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · linear_combination -hα1
      · linear_combination -hα2
      · linear_combination -hα3
    have hβ0 : β ≠ 0 := by
      rintro rfl; apply ha02
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · linear_combination -hβ1
      · linear_combination -hβ2
      · linear_combination -hβ3
    have hαβ : α ≠ β := by
      rintro rfl; apply ha12
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · linear_combination hα1 - hβ1
      · linear_combination hα2 - hβ2
      · linear_combination hα3 - hβ3
    let c := β / α
    have hc0 : c ≠ 0 := div_ne_zero hβ0 hα0
    have hc1' : c ≠ 1 := fun h => hαβ ((div_eq_one_iff_eq hα0).mp h).symm
    have hcu1 : u2x = c * u1x := by dsimp [c]; field_simp; linear_combination α * hβ1 - β * hα1
    have hcu2 : u2y = c * u1y := by dsimp [c]; field_simp; linear_combination α * hβ2 - β * hα2
    have hcu3 : u2z = c * u1z := by dsimp [c]; field_simp; linear_combination α * hβ3 - β * hα3
    have hprod : c * (c - 1) * (u1x ^ 2 + u1y ^ 2 + u1z ^ 2) = 0 := by
      rw [hcu1, hcu2, hcu3] at hd_u2w0
      linear_combination c * hd_u1w0 - hd_u2w0
    have hu1_iso : u1x ^ 2 + u1y ^ 2 + u1z ^ 2 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hc0 (sub_ne_zero.mpr hc1'))
    have hu1_orth : u1x * w0x + u1y * w0y + u1z * w0z = 0 :=
      (mul_eq_zero.mp (show 2 * (u1x * w0x + u1y * w0y + u1z * w0z) = 0 by
        linear_combination hd_u1w0 + hu1_iso)).resolve_left h2ne
    exact no_isotropic_orth hnd u1x u1y u1z w0x w0y w0z hu1_ne hu1_iso hu1_orth hw0

/-- Brown's `K_{3,3}`-free graph on `(ZMod p)³` has at least `p³ (p² - 3p) / 2` edges. -/
theorem brown_witness (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ G : SimpleGraph (ZMod p × ZMod p × ZMod p),
      (completeBipartiteGraph (Fin 3) (Fin 3)).Free G ∧
      p ^ 3 * (p ^ 2 - 3 * p) ≤ 2 * G.edgeFinset.card := by
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p (by omega)
  obtain ⟨d, hd0, hnd⟩ := exists_neg_nonsquare p (by omega)
  obtain ⟨x₀, y₀, hxy0⟩ := ZMod.sq_add_sq p d
  have hxy_ne : x₀ ≠ 0 ∨ y₀ ≠ 0 := by
    by_contra h; push Not at h
    apply hd0
    linear_combination -hxy0 + x₀ * h.1 + y₀ * h.2
  let G : SimpleGraph (ZMod p × ZMod p × ZMod p) := {
    Adj u v := u ≠ v ∧ (u.1 - v.1) ^ 2 + (u.2.1 - v.2.1) ^ 2 + (u.2.2 - v.2.2) ^ 2 = d
    symm := ⟨fun u v h => ⟨h.1.symm, by linear_combination h.2⟩⟩
    loopless := ⟨fun u h => h.1 rfl⟩ }
  refine ⟨G, sphere_k33_free h2ne hnd G (fun _ _ h => h.2), ?_⟩
  let S : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun ab => ab.1 ^ 2 + ab.2 ^ 2 + 1 ≠ 0 ∧ x₀ * ab.1 + y₀ * ab.2 ≠ 0)
  have hScard : p ^ 2 - 3 * p ≤ S.card := by
    let B1 : Finset (ZMod p × ZMod p) := Finset.univ.filter (fun ab => x₀ * ab.1 + y₀ * ab.2 = 0)
    let B2 : Finset (ZMod p × ZMod p) := Finset.univ.filter (fun ab => ab.1 ^ 2 + ab.2 ^ 2 + 1 = 0)
    have hB1 : B1.card ≤ p := by
      rcases hxy_ne with hx0 | hy0
      · have hinj : Set.InjOn Prod.snd (B1 : Set (ZMod p × ZMod p)) := by
          intro u hu v hv hEq
          have hu' : x₀ * u.1 + y₀ * u.2 = 0 := (Finset.mem_filter.mp hu).2
          have hv' : x₀ * v.1 + y₀ * v.2 = 0 := (Finset.mem_filter.mp hv).2
          have hx : u.1 = v.1 := by
            apply sub_eq_zero.mp
            apply (mul_eq_zero.mp (show x₀ * (u.1 - v.1) = 0 by
              linear_combination hu' - hv' - y₀ * hEq)).resolve_left hx0
          exact Prod.ext hx hEq
        calc B1.card = (B1.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
          _ = p := by rw [Finset.card_univ, ZMod.card p]
      · have hinj : Set.InjOn Prod.fst (B1 : Set (ZMod p × ZMod p)) := by
          intro u hu v hv hEq
          have hu' : x₀ * u.1 + y₀ * u.2 = 0 := (Finset.mem_filter.mp hu).2
          have hv' : x₀ * v.1 + y₀ * v.2 = 0 := (Finset.mem_filter.mp hv).2
          have hy : u.2 = v.2 := by
            apply sub_eq_zero.mp
            apply (mul_eq_zero.mp (show y₀ * (u.2 - v.2) = 0 by
              linear_combination hu' - hv' - x₀ * hEq)).resolve_left hy0
          exact Prod.ext hEq hy
        calc B1.card = (B1.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
          _ = p := by rw [Finset.card_univ, ZMod.card p]
    have hB2 : B2.card ≤ 2 * p := by
      have hfib : B2.card = ∑ a : ZMod p, (B2.filter (fun ab => ab.1 = a)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      have hper : ∀ a : ZMod p, (B2.filter (fun ab => ab.1 = a)).card ≤ 2 := by
        intro a
        by_cases hne : (B2.filter (fun ab => ab.1 = a)).Nonempty
        · obtain ⟨⟨a0, b0⟩, hmem⟩ := hne
          have ha0 : a0 = a := (Finset.mem_filter.mp hmem).2
          have hb0 : a ^ 2 + b0 ^ 2 + 1 = 0 := by
            rw [← ha0]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
          have hsub : B2.filter (fun ab => ab.1 = a) ⊆ ({(a, b0), (a, -b0)} : Finset (ZMod p × ZMod p)) := by
            intro ⟨a', b'⟩ hm
            have ha' : a' = a := (Finset.mem_filter.mp hm).2
            have hb' : a ^ 2 + b' ^ 2 + 1 = 0 := by
              rw [← ha']; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
            have hmul : (b' - b0) * (b' + b0) = 0 := by linear_combination hb' - hb0
            rcases mul_eq_zero.mp hmul with h1 | h2
            · exact Finset.mem_insert.mpr (Or.inl (Prod.ext ha' (sub_eq_zero.mp h1)))
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
                (Prod.ext ha' (eq_neg_of_add_eq_zero_left h2))))
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
      calc ∑ a : ZMod p, (B2.filter (fun ab => ab.1 = a)).card
          ≤ ∑ _a : ZMod p, 2 := Finset.sum_le_sum (fun a _ => hper a)
        _ = 2 * p := by rw [Finset.sum_const, Finset.card_univ, ZMod.card p, smul_eq_mul, mul_comm]
    have hcov : (Finset.univ : Finset (ZMod p × ZMod p)) ⊆ S ∪ B1 ∪ B2 := by
      intro ab _
      by_cases h1 : ab.1 ^ 2 + ab.2 ^ 2 + 1 = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · by_cases h2 : x₀ * ab.1 + y₀ * ab.2 = 0
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩))
    have htot := Finset.card_le_card hcov
    have hu1 := Finset.card_union_le (S ∪ B1) B2
    have hu2 := Finset.card_union_le S B1
    have huniv : (Finset.univ : Finset (ZMod p × ZMod p)).card = p ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card p, sq]
    omega
  have hdeg : ∀ u : ZMod p × ZMod p × ZMod p, p ^ 2 - 3 * p ≤ G.degree u := by
    intro u
    let φ : ZMod p × ZMod p → ZMod p × ZMod p × ZMod p := fun ab =>
      let t := -(2 * (x₀ * ab.1 + y₀ * ab.2)) / (ab.1 ^ 2 + ab.2 ^ 2 + 1)
      (u.1 + x₀ + t * ab.1, u.2.1 + y₀ + t * ab.2, u.2.2 + t)
    have hinj : Set.InjOn φ (S : Set (ZMod p × ZMod p)) := by
      intro ab1 hab1 ab2 hab2 hEq
      have h1 := (Finset.mem_filter.mp hab1).2
      have h2 := (Finset.mem_filter.mp hab2).2
      let t1 := -(2 * (x₀ * ab1.1 + y₀ * ab1.2)) / (ab1.1 ^ 2 + ab1.2 ^ 2 + 1)
      let t2 := -(2 * (x₀ * ab2.1 + y₀ * ab2.2)) / (ab2.1 ^ 2 + ab2.2 ^ 2 + 1)
      have ht1_ne : t1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h2ne h1.2)) h1.1
      have hEq1 : u.1 + x₀ + t1 * ab1.1 = u.1 + x₀ + t2 * ab2.1 := congrArg Prod.fst hEq
      have hEq2 : u.2.1 + y₀ + t1 * ab1.2 = u.2.1 + y₀ + t2 * ab2.2 := congrArg (fun q => q.2.1) hEq
      have hEq3 : u.2.2 + t1 = u.2.2 + t2 := congrArg (fun q => q.2.2) hEq
      have ht_eq : t1 = t2 := add_left_cancel hEq3
      rw [← ht_eq] at hEq1 hEq2
      have ha_eq : ab1.1 = ab2.1 := mul_left_cancel₀ ht1_ne (add_left_cancel hEq1)
      have hb_eq : ab1.2 = ab2.2 := mul_left_cancel₀ ht1_ne (add_left_cancel hEq2)
      exact Prod.ext ha_eq hb_eq
    have hsub : S.image φ ⊆ G.neighborFinset u := by
      intro w hw
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hw
      have hcond := (Finset.mem_filter.mp hab).2
      let t := -(2 * (x₀ * ab.1 + y₀ * ab.2)) / (ab.1 ^ 2 + ab.2 ^ 2 + 1)
      have ht_ne : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h2ne hcond.2)) hcond.1
      rw [G.mem_neighborFinset]
      refine ⟨?_, ?_⟩
      · intro hEq
        have h3 : u.2.2 = u.2.2 + t := congrArg (fun q => q.2.2) hEq
        exact ht_ne (by linear_combination -h3)
      · change (u.1 - (u.1 + x₀ + t * ab.1)) ^ 2 +
               (u.2.1 - (u.2.1 + y₀ + t * ab.2)) ^ 2 +
               (u.2.2 - (u.2.2 + t)) ^ 2 = d
        have hden : ab.1 ^ 2 + ab.2 ^ 2 + 1 ≠ 0 := hcond.1
        dsimp only [t]
        field_simp
        linear_combination (ab.1 ^ 2 + ab.2 ^ 2 + 1) ^ 2 * hxy0
    calc p ^ 2 - 3 * p ≤ S.card := hScard
      _ = (S.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
      _ = G.degree u := G.card_neighborFinset_eq_degree u
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hdeg u)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      ZMod.card p, smul_eq_mul, G.sum_degrees_eq_twice_card_edges] at hsum
  have hp3 : p * (p * p) = p ^ 3 := by ring
  rw [hp3] at hsum
  convert! hsum using 2
  congr!

end E713H3.Brown

namespace E713H3

/-- Select primes under a real scale tending to infinity. -/
private theorem primes_at_scale (m : ℕ) (hm : 1 ≤ m) (r : ℕ → ℝ)
    (hr : Tendsto r atTop atTop) :
    ∃ q : ℕ → ℕ,
      (∀ᶠ n in atTop, (q n).Prime ∧ m ∣ q n - 1 ∧ (q n : ℝ) ≤ r n) ∧
      Tendsto (fun n => (q n : ℝ) / r n) atTop (𝓝 1) := by
  obtain ⟨p, hp, dense⟩ := Primes.near m hm
  let k (n : ℕ) := ⌊r n⌋₊
  let q (n : ℕ) := p (k n)
  have hk : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp hr
  refine ⟨q, ?_, ?_⟩
  · filter_upwards [hk.eventually hp, hr.eventually (eventually_ge_atTop (0 : ℝ))]
      with n h hn
    rcases h with ⟨prime, le, dvd⟩
    exact ⟨prime, dvd, (Nat.cast_le.mpr le).trans (Nat.floor_le hn)⟩
  · have hfloor : Tendsto (fun n => (k n : ℝ) / r n) atTop (𝓝 1) :=
      tendsto_nat_floor_div_atTop.comp hr
    have prod := (dense.comp hk).mul hfloor
    rw [one_mul] at prod
    refine prod.congr' ?_
    filter_upwards [hk.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
    exact div_mul_div_cancel₀ (by exact_mod_cast hn.ne' : (k n : ℝ) ≠ 0)

/-- Changing the field order by a vanishing relative error preserves the leading term. -/
private theorem eventual_power_lower
    (q r f : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (near : Tendsto (fun n => q n / r n) atTop (𝓝 1)) (d : ℕ) (C : ℝ)
    (bound : ∀ᶠ n in atTop, q n ^ (d + 1) - C * q n ^ d ≤ f n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (1 - ε) * r n ^ (d + 1) ≤ f n := by
  have inv : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hr
  have hlim : Tendsto (fun n => (q n / r n) ^ (d + 1) -
      C * (q n / r n) ^ d * (r n)⁻¹) atTop (𝓝 1) := by
    simpa using (near.pow (d + 1)).sub (((near.pow d).const_mul C).mul inv)
  filter_upwards [hlim.eventually (eventually_ge_nhds (show 1 - ε < 1 by linarith)),
    hr.eventually (eventually_gt_atTop (0 : ℝ)), bound] with n hn hrn hbound
  calc
    (1 - ε) * r n ^ (d + 1) ≤
        ((q n / r n) ^ (d + 1) - C * (q n / r n) ^ d * (r n)⁻¹) * r n ^ (d + 1) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = q n ^ (d + 1) - C * q n ^ d := by
      simp only [pow_succ, div_pow]
      field_simp [hrn.ne']
    _ ≤ f n := hbound

private theorem bipartite_active (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (v : Fin a ⊕ Fin b) :
    ¬ (completeBipartiteGraph (Fin a) (Fin b)).IsIsolated v := by
  apply exists_adj_iff_not_isIsolated.mp
  cases v with
  | inl i => exact ⟨Sum.inr ⟨0, hb⟩, Or.inl ⟨rfl, rfl⟩⟩
  | inr j => exact ⟨Sum.inl ⟨0, ha⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- The orbit count and minimum degree give a cubic bound on twice the edge count times
the subgroup order, with a quadratic error term, as in the reduction
`Erdos713.erdos_713.parts.i.R1.H1.R1.H2.R1.H1.R1.H2.R1`. -/
private theorem furedi_count (m w q e : ℕ) (hq : 1 ≤ q)
    (size : m * w = q ^ 2 - 1) (degree : w * (q - 1) ≤ 2 * e) :
    q ^ 3 ≤ 2 * m * e + 2 * q ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  have sq : m * w + 1 = (d + 1) ^ 2 := by
    have : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  simp only [Nat.add_sub_cancel] at degree
  have h := Nat.mul_le_mul_left m degree
  nlinarith

private theorem furedi_lower (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 - ε) * (Real.sqrt (m : ℝ) / 2) * (n : ℝ) ^ (3 / 2 : ℝ) ≤
      (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin (m + 1))) : ℝ) := by
  let K := completeBipartiteGraph (Fin 2) (Fin (m + 1))
  let r (n : ℕ) := Real.sqrt ((m : ℝ) * n)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr : Tendsto r atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hmR)
  obtain ⟨q, hq, near⟩ := primes_at_scale m hm r hr
  have bound : ∀ᶠ n in atTop,
      (q n : ℝ) ^ 3 - 2 * (q n : ℝ) ^ 2 ≤ 2 * (m : ℝ) * (extremalNumber n K : ℝ) := by
    filter_upwards [hq] with n hn
    obtain ⟨hp, hdvd, hle⟩ := hn
    obtain ⟨W, _, X, size, free, edges⟩ := Furedi.witness (m + 1) (q n) (by omega) hp
      (by simpa only [Nat.add_sub_cancel] using hdvd)
    simp only [Nat.add_sub_cancel] at size
    have hsq : r n ^ 2 = (m : ℝ) * n := Real.sq_sqrt (by positivity)
    have fit_pow : (q n) ^ 2 ≤ m * n := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg (q n)) hle 2
      rw [hsq] at h
      exact_mod_cast h
    have fit : Fintype.card W ≤ n := Nat.le_of_mul_le_mul_left (by omega) hm
    have pad := E713Amplify.padding K (bipartite_active 2 (m + 1) (by omega) (by omega))
      X free n fit
    have hnat : (q n) ^ 3 ≤ 2 * m * extremalNumber n K + 2 * (q n) ^ 2 :=
      (furedi_count m _ _ _ hp.one_le size edges).trans (by gcongr)
    have hreal : (q n : ℝ) ^ 3 ≤ 2 * (m : ℝ) * (extremalNumber n K : ℝ) +
        2 * (q n : ℝ) ^ 2 := by exact_mod_cast hnat
    exact sub_le_iff_le_add.mpr hreal
  filter_upwards [eventual_power_lower (fun n => (q n : ℝ)) r _ hr near 2 2 bound ε hε]
    with n hn
  have hpow : Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have cube : r n ^ 3 = (m : ℝ) * Real.sqrt m * (n : ℝ) ^ (3 / 2 : ℝ) := by
    change Real.sqrt ((m : ℝ) * n) ^ 3 = _
    rw [Real.sqrt_mul hmR.le, mul_pow, hpow, pow_succ, Real.sq_sqrt hmR.le]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 * (m : ℝ) by positivity)
  calc
    _ = (1 - ε) * r n ^ 3 := by rw [cube]; ring
    _ ≤ 2 * (m : ℝ) * (extremalNumber n K : ℝ) := hn

private theorem brown_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 - ε) * (1 / 2) * (n : ℝ) ^ (5 / 3 : ℝ) ≤
      (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) := by
  let K := completeBipartiteGraph (Fin 3) (Fin 3)
  let r (n : ℕ) := (n : ℝ) ^ (1 / 3 : ℝ)
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have root_power (n d : ℕ) : r n ^ d = (n : ℝ) ^ ((d : ℝ) / 3) := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    congr 1
    ring
  obtain ⟨q, hq, near⟩ := primes_at_scale 1 (by decide) r hr
  have large : ∀ᶠ n in atTop, 5 ≤ q n := by
    filter_upwards [near.eventually (eventually_gt_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
      hr.eventually (eventually_ge_atTop (10 : ℝ))] with n hn hrn
    have h := (lt_div_iff₀ (show 0 < r n by linarith)).mp hn
    exact_mod_cast (show (5 : ℝ) ≤ (q n : ℝ) by linarith)
  have bound : ∀ᶠ n in atTop,
      (q n : ℝ) ^ 5 - 3 * (q n : ℝ) ^ 4 ≤ 2 * (extremalNumber n K : ℝ) := by
    filter_upwards [hq, large] with n hn hp5
    obtain ⟨hp, _, hle⟩ := hn
    let p := q n
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨G, free, edges⟩ := Brown.brown_witness p hp5
    have card : Fintype.card (ZMod p × ZMod p × ZMod p) = p ^ 3 := by
      rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
      ring
    have r_cube : r n ^ 3 = (n : ℝ) := by rw [root_power]; norm_num
    have fit : p ^ 3 ≤ n := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg p) hle 3
      rw [r_cube] at h
      exact_mod_cast h
    have pad := E713Amplify.padding K (bipartite_active 3 3 (by decide) (by decide))
      G free n (card.le.trans fit)
    have hnat := edges.trans (Nat.mul_le_mul_left 2 pad)
    have hsub : 3 * p ≤ p ^ 2 := by nlinarith
    have hreal := Nat.cast_le (α := ℝ) |>.mpr hnat
    push_cast [Nat.cast_sub hsub] at hreal
    change (p : ℝ) ^ 5 - 3 * (p : ℝ) ^ 4 ≤ _
    calc
      _ = (p : ℝ) ^ 3 * ((p : ℝ) ^ 2 - 3 * (p : ℝ)) := by ring
      _ ≤ _ := hreal
  filter_upwards [eventual_power_lower (fun n => (q n : ℝ)) r _ hr near 4 3 bound ε hε]
    with n hn
  have hpow : r n ^ 5 = (n : ℝ) ^ (5 / 3 : ℝ) := by simpa using root_power n 5
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  calc
    _ = (1 - ε) * r n ^ 5 := by rw [hpow]; ring
    _ ≤ 2 * (extremalNumber n K : ℝ) := hn

end E713H3

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  constructor
  · intro t ht ε hε
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = m + 1 := ⟨t - 1, by omega⟩
    simpa using E713H3.furedi_lower m (by omega) ε hε
  · exact E713H3.brown_lower
