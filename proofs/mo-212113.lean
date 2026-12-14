import OMAStatements.S_mo_212113
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Proof of `OMA.S_mo_212113.main` (MathOverflow 212113: Dirichlet energy of barycentric
interpolation in hyperbolic triangles).
-/

namespace OMA.S_mo_212113.Proof

open MeasureTheory
open scoped Matrix

/-! ### Section 1: Hyperboloid, Klein map, and metric matrix algebra -/

lemma height_sq (x : Point) : height x ^ 2 = 1 + (x 0) ^ 2 + (x 1) ^ 2 := by
  unfold height
  have h0 : 0 ≤ 1 + ∑ i : Fin 2, (x i) ^ 2 := by
    rw [Fin.sum_univ_two]; positivity
  rw [Real.sq_sqrt h0, Fin.sum_univ_two]; ring

lemma one_le_height (x : Point) : 1 ≤ height x := by
  unfold height
  rw [Real.le_sqrt (by norm_num) (by rw [Fin.sum_univ_two]; positivity)]
  rw [Fin.sum_univ_two]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

lemma height_pos (x : Point) : 0 < height x :=
  lt_of_lt_of_le zero_lt_one (one_le_height x)

lemma height_ne_zero (x : Point) : height x ≠ 0 := (height_pos x).ne'

lemma coshDistance_def' (x p : Point) :
    coshDistance x p = height x * height p - (x 0 * p 0 + x 1 * p 1) := by
  unfold coshDistance; rw [Fin.sum_univ_two]

lemma coshDistance_sq_sub (x p : Point) :
    (height x * height p) ^ 2 - (1 + (x 0 * p 0 + x 1 * p 1)) ^ 2 =
      (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 + (x 0 * p 1 - x 1 * p 0) ^ 2 := by
  rw [mul_pow, height_sq x, height_sq p]; ring

lemma one_le_coshDistance (x p : Point) : 1 ≤ coshDistance x p := by
  rw [coshDistance_def']
  have h1 : (1 + (x 0 * p 0 + x 1 * p 1)) ^ 2 ≤ (height x * height p) ^ 2 := by
    have := coshDistance_sq_sub x p
    nlinarith [sq_nonneg (x 0 - p 0), sq_nonneg (x 1 - p 1), sq_nonneg (x 0 * p 1 - x 1 * p 0)]
  have h2 : 0 ≤ height x * height p := by positivity [height_pos x, height_pos p]
  have h3 : 1 + (x 0 * p 0 + x 1 * p 1) ≤ height x * height p := by
    nlinarith [sq_nonneg (height x * height p - (1 + (x 0 * p 0 + x 1 * p 1)))]
  linarith

lemma coshDistance_eq_one_iff (x p : Point) : coshDistance x p = 1 ↔ x = p := by
  constructor
  · intro h
    rw [coshDistance_def'] at h
    have h1 : height x * height p = 1 + (x 0 * p 0 + x 1 * p 1) := by linarith
    have h2 := coshDistance_sq_sub x p
    rw [h1, sub_self] at h2
    have hx0 : x 0 = p 0 := by nlinarith [sq_nonneg (x 0 - p 0), sq_nonneg (x 1 - p 1), sq_nonneg (x 0 * p 1 - x 1 * p 0)]
    have hx1 : x 1 = p 1 := by nlinarith [sq_nonneg (x 0 - p 0), sq_nonneg (x 1 - p 1), sq_nonneg (x 0 * p 1 - x 1 * p 0)]
    ext i; fin_cases i <;> assumption
  · rintro rfl
    rw [coshDistance_def', ← sq, height_sq]; ring

lemma one_lt_coshDistance_of_ne {x p : Point} (h : x ≠ p) : 1 < coshDistance x p :=
  lt_of_le_of_ne (one_le_coshDistance x p) (fun heq => h ((coshDistance_eq_one_iff x p).mp heq.symm))

lemma coshDistance_lower_bound (x p : Point) :
    height x / (height p + Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)) ≤ coshDistance x p := by
  have hx : 0 < height x := height_pos x
  have hp : 0 < height p := height_pos p
  have hrp : 0 ≤ Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) := Real.sqrt_nonneg _
  have hcs : x 0 * p 0 + x 1 * p 1 ≤
      Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) * Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) := by
    have hsq : (x 0 * p 0 + x 1 * p 1) ^ 2 ≤
        ((x 0) ^ 2 + (x 1) ^ 2) * ((p 0) ^ 2 + (p 1) ^ 2) := by
      nlinarith [sq_nonneg (x 0 * p 1 - x 1 * p 0)]
    rw [← Real.sqrt_mul (by positivity)]
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; exact hsq) (by positivity)
  have hrx_le : Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) ≤ height x := by
    rw [← Real.sqrt_sq hx.le, height_sq]
    exact Real.sqrt_le_sqrt (by linarith)
  have hdiff : (height p - Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)) *
      (height p + Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)) = 1 := by
    have hsq : (Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)) ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hp2 := height_sq p
    nlinarith
  have hdenom : 0 < height p + Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) := by linarith
  rw [div_le_iff₀ hdenom, coshDistance_def']
  have h1 : height x * (height p - Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)) ≤
      height x * height p - (x 0 * p 0 + x 1 * p 1) := by
    nlinarith
  calc height x = height x * 1 := by ring
    _ = height x * ((height p - Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)) *
        (height p + Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2))) := by rw [hdiff]
    _ = (height x * (height p - Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2))) *
        (height p + Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)) := by ring
    _ ≤ (height x * height p - (x 0 * p 0 + x 1 * p 1)) *
        (height p + Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)) := by nlinarith

lemma metricMatrix_symm (x : Point) : (metricMatrix x).transpose = metricMatrix x := by
  ext i j; simp [metricMatrix, mul_comm, eq_comm]

lemma metricMatrix_det (x : Point) : (metricMatrix x).det = (height x)⁻¹ ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [metricMatrix, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  have hne : height x ≠ 0 := height_ne_zero x
  have hsq : height x ^ 2 = 1 + (x 0) ^ 2 + (x 1) ^ 2 := height_sq x
  have hne2 : height x ^ 2 ≠ 0 := pow_ne_zero 2 hne
  field_simp
  nlinarith

lemma metricMatrix_det_pos (x : Point) : 0 < (metricMatrix x).det := by
  rw [metricMatrix_det]; positivity [height_pos x]

lemma metricMatrix_isUnit (x : Point) : IsUnit (metricMatrix x) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (metricMatrix_det_pos x).ne')

lemma metricMatrix_quad (x v : Point) :
    ∑ i : Fin 2, ∑ j : Fin 2, v i * metricMatrix x i j * v j =
      ((v 0) ^ 2 + (v 1) ^ 2 + (x 0 * v 1 - x 1 * v 0) ^ 2) / (height x) ^ 2 := by
  simp only [Fin.sum_univ_two, metricMatrix, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  have hne : height x ^ 2 ≠ 0 := pow_ne_zero 2 (height_ne_zero x)
  have hsq : height x ^ 2 = 1 + (x 0) ^ 2 + (x 1) ^ 2 := height_sq x
  rw [eq_div_iff hne]
  have hmul : (v 0 * (1 - x 0 * x 0 / height x ^ 2) * v 0 +
      v 0 * (0 - x 0 * x 1 / height x ^ 2) * v 1 +
      (v 1 * (0 - x 1 * x 0 / height x ^ 2) * v 0 +
      v 1 * (1 - x 1 * x 1 / height x ^ 2) * v 1)) * height x ^ 2 =
      ((v 0) ^ 2 + (v 1) ^ 2) * height x ^ 2 - (x 0 * v 0 + x 1 * v 1) ^ 2 := by
    have hdiv : ∀ a : ℝ, a / height x ^ 2 * height x ^ 2 = a := fun a => div_mul_cancel₀ a hne
    linear_combination -v 0 * v 0 * hdiv (x 0 * x 0) - v 0 * v 1 * hdiv (x 0 * x 1)
      - v 1 * v 0 * hdiv (x 1 * x 0) - v 1 * v 1 * hdiv (x 1 * x 1)
  rw [hmul, hsq]; ring

lemma metricMatrix_quad_pos (x v : Point) (hv : v ≠ 0) :
    0 < ∑ i : Fin 2, ∑ j : Fin 2, v i * metricMatrix x i j * v j := by
  rw [metricMatrix_quad]
  apply div_pos _ (pow_pos (height_pos x) 2)
  have hne : (v 0) ^ 2 + (v 1) ^ 2 > 0 := by
    by_contra h
    push Not at h
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    apply hv; ext i; fin_cases i <;> assumption
  linarith [sq_nonneg (x 0 * v 1 - x 1 * v 0)]

lemma klein_injective : Function.Injective klein := by
  intro x y hxy
  have hnorm : ∀ z : Point, (klein z 0) ^ 2 + (klein z 1) ^ 2 =
      ((z 0) ^ 2 + (z 1) ^ 2) / (height z) ^ 2 := by
    intro z; simp [klein, PiLp.smul_apply]; ring
  have h1 : 1 - ((klein x 0) ^ 2 + (klein x 1) ^ 2) = (height x)⁻¹ ^ 2 := by
    rw [hnorm, inv_pow]
    have hne : height x ^ 2 ≠ 0 := pow_ne_zero 2 (height_ne_zero x)
    have hsq := height_sq x
    rw [one_sub_div hne, ← one_div]; congr 1; linarith
  have h2 : 1 - ((klein y 0) ^ 2 + (klein y 1) ^ 2) = (height y)⁻¹ ^ 2 := by
    rw [hnorm, inv_pow]
    have hne : height y ^ 2 ≠ 0 := pow_ne_zero 2 (height_ne_zero y)
    have hsq := height_sq y
    rw [one_sub_div hne, ← one_div]; congr 1; linarith
  rw [hxy] at h1
  have hinv_sq : (height x)⁻¹ ^ 2 = (height y)⁻¹ ^ 2 := h1.symm.trans h2
  have hinv : (height x)⁻¹ = (height y)⁻¹ := by
    nlinarith [inv_pos.mpr (height_pos x), inv_pos.mpr (height_pos y)]
  have hh : height x = height y := inv_injective hinv
  have hsmul : (height x)⁻¹ • x = (height x)⁻¹ • y := by
    simpa [klein, hh] using hxy
  exact smul_right_injective Point (inv_ne_zero (height_ne_zero x)) hsmul

/-! ### Section 2: Scalar potential derivatives -/

lemma arcosh_pos_of_one_lt {q : ℝ} (hq : 1 < q) : 0 < Real.arcosh q := by
  by_contra hle
  push Not at hle
  have h0 : Real.arcosh q = 0 := le_antisymm hle (Real.arcosh_nonneg hq.le)
  have hc := Real.cosh_arcosh hq.le
  rw [h0, Real.cosh_zero] at hc
  linarith

lemma potentialSlope_pos {q : ℝ} (hq : 1 < q) : 0 < potentialSlope q := by
  unfold potentialSlope
  exact div_pos (arcosh_pos_of_one_lt hq) (Real.sqrt_pos.mpr (by nlinarith))

lemma potentialCurvature_neg {q : ℝ} (hq : 1 < q) : potentialCurvature q < 0 := by
  unfold potentialCurvature
  have hq2 : 0 < q ^ 2 - 1 := by nlinarith
  have hs : 0 < Real.sqrt (q ^ 2 - 1) := Real.sqrt_pos.mpr hq2
  set r := Real.arcosh q
  have hr : 0 < r := arcosh_pos_of_one_lt hq
  have hcr : Real.cosh r = q := Real.cosh_arcosh hq.le
  have hsr : Real.sinh r = Real.sqrt (q ^ 2 - 1) := by
    have h1 : Real.sinh r ^ 2 = q ^ 2 - 1 := by
      have := Real.cosh_sq_sub_sinh_sq r
      rw [hcr] at this; linarith
    have h2 : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr hr.le
    rw [← h1, Real.sqrt_sq h2]
  have hkey : Real.sinh r < r * Real.cosh r := by
    let g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
    have hg0 : g 0 = 0 := by simp [g]
    have hderiv : ∀ t, HasDerivAt g (t * Real.sinh t) t := by
      intro t
      have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
      have h2 := h1.sub (Real.hasDerivAt_sinh t)
      exact h2.congr_deriv (by simp only [id_eq]; ring)
    have hmono : StrictMonoOn g (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hderiv t).deriv]
        exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
    have hlt := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr.le) hr
    simp only [g, hg0] at hlt
    linarith
  rw [hcr, hsr] at hkey
  have hsq : Real.sqrt (q ^ 2 - 1) ^ 2 = q ^ 2 - 1 := Real.sq_sqrt hq2.le
  rw [sub_neg, div_lt_div_iff₀ hq2 (pow_pos hs 3)]
  have : Real.sqrt (q ^ 2 - 1) ^ 3 = Real.sqrt (q ^ 2 - 1) * (q ^ 2 - 1) := by
    rw [pow_succ, hsq]; ring
  rw [this]
  nlinarith

lemma hasDerivAt_half_arcosh_sq {q : ℝ} (hq : 1 < q) :
    HasDerivAt (fun t => (Real.arcosh t) ^ 2 / 2) (potentialSlope q) q := by
  have h1 : HasDerivAt Real.arcosh (Real.sqrt (q ^ 2 - 1))⁻¹ q :=
    Real.hasDerivAt_arcosh hq
  have h2 := (h1.pow 2).div_const 2
  exact h2.congr_deriv (by unfold potentialSlope; ring)

lemma hasDerivAt_potentialSlope {q : ℝ} (hq : 1 < q) :
    HasDerivAt potentialSlope (potentialCurvature q) q := by
  have hq2 : 0 < q ^ 2 - 1 := by nlinarith
  have hs : 0 < Real.sqrt (q ^ 2 - 1) := Real.sqrt_pos.mpr hq2
  have h1 : HasDerivAt Real.arcosh (Real.sqrt (q ^ 2 - 1))⁻¹ q :=
    Real.hasDerivAt_arcosh hq
  have h2 : HasDerivAt (fun t => t ^ 2 - 1) (2 * q) q := by
    simpa using ((hasDerivAt_pow 2 q).sub_const 1)
  have h3 : HasDerivAt (fun t => Real.sqrt (t ^ 2 - 1)) (2 * q / (2 * Real.sqrt (q ^ 2 - 1))) q :=
    (HasDerivAt.comp q (Real.hasDerivAt_sqrt hq2.ne') h2).congr_deriv (by ring)
  have h4 := h1.div h3 hs.ne'
  have hsq : Real.sqrt (q ^ 2 - 1) ^ 2 = q ^ 2 - 1 := Real.sq_sqrt hq2.le
  have hsne : Real.sqrt (q ^ 2 - 1) ≠ 0 := hs.ne'
  have hq2ne : q ^ 2 - 1 ≠ 0 := hq2.ne'
  have heq :
      ((Real.sqrt (q ^ 2 - 1))⁻¹ * Real.sqrt (q ^ 2 - 1) -
        Real.arcosh q * (2 * q / (2 * Real.sqrt (q ^ 2 - 1)))) / Real.sqrt (q ^ 2 - 1) ^ 2 =
      potentialCurvature q := by
    unfold potentialCurvature
    rw [inv_mul_cancel₀ hsne, hsq]
    have h3s : Real.sqrt (q ^ 2 - 1) ^ 3 = (q ^ 2 - 1) * Real.sqrt (q ^ 2 - 1) := by
      rw [pow_succ, hsq]
    rw [h3s]
    field_simp
  exact h4.congr_deriv heq

/-! ### Section 3: Geodesic 1-convexity on the hyperboloid -/

/-- Hyperbolic geodesic starting at `x` with velocity `v` satisfying `v^T g(x) v = 1`. -/
noncomputable def geo (x v : Point) (t : ℝ) : Point :=
  Real.cosh t • x + Real.sinh t • v

lemma geo_zero (x v : Point) : geo x v 0 = x := by
  simp [geo]

lemma height_geo (x v : Point) (hv : ∑ i : Fin 2, ∑ j : Fin 2, v i * metricMatrix x i j * v j = 1)
    (t : ℝ) :
    height (geo x v t) = Real.cosh t * height x + Real.sinh t * ((x 0 * v 0 + x 1 * v 1) / height x) := by
  have hx : 0 < height x := height_pos x
  have hne : height x ≠ 0 := hx.ne'
  have hne2 : height x ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hsqx : height x ^ 2 = 1 + (x 0) ^ 2 + (x 1) ^ 2 := height_sq x
  have hv_poly : ((v 0) ^ 2 + (v 1) ^ 2) * height x ^ 2 - (x 0 * v 0 + x 1 * v 1) ^ 2 = height x ^ 2 := by
    rw [metricMatrix_quad] at hv
    have h1 : (v 0) ^ 2 + (v 1) ^ 2 + (x 0 * v 1 - x 1 * v 0) ^ 2 = height x ^ 2 := by
      rwa [div_eq_iff hne2, one_mul] at hv
    nlinarith [hsqx, h1]
  have hpos_rhs : 0 < Real.cosh t * height x + Real.sinh t * ((x 0 * v 0 + x 1 * v 1) / height x) := by
    have hlt : |((x 0 * v 0 + x 1 * v 1) / height x)| < height x := by
      rw [abs_lt]
      have hsq_lt : ((x 0 * v 0 + x 1 * v 1) / height x) ^ 2 < height x ^ 2 := by
        have hcs : (x 0 * v 0 + x 1 * v 1) ^ 2 ≤ ((x 0) ^ 2 + (x 1) ^ 2) * ((v 0) ^ 2 + (v 1) ^ 2) := by
          nlinarith [sq_nonneg (x 0 * v 1 - x 1 * v 0)]
        have h4 : (x 0 * v 0 + x 1 * v 1) ^ 2 / height x ^ 2 ≤ height x ^ 2 - 1 := by
          rw [div_le_iff₀ (pow_pos hx 2)]
          nlinarith [hcs, hv_poly, hsqx]
        rw [div_pow]
        linarith
      constructor <;> nlinarith
    have hcs_gt : |Real.sinh t| < Real.cosh t := by
      rw [abs_lt]
      have h1 := Real.cosh_sq_sub_sinh_sq t
      have h2 := Real.cosh_pos t
      constructor <;> nlinarith
    have hmul : |Real.sinh t * ((x 0 * v 0 + x 1 * v 1) / height x)| < Real.cosh t * height x := by
      rw [abs_mul]
      calc |Real.sinh t| * |(x 0 * v 0 + x 1 * v 1) / height x|
          ≤ |Real.sinh t| * height x := by nlinarith [abs_nonneg (Real.sinh t)]
        _ < Real.cosh t * height x := by nlinarith
    linarith [neg_abs_le (Real.sinh t * ((x 0 * v 0 + x 1 * v 1) / height x))]
  have hsq_eq : height (geo x v t) ^ 2 =
      (Real.cosh t * height x + Real.sinh t * ((x 0 * v 0 + x 1 * v 1) / height x)) ^ 2 := by
    rw [height_sq]
    simp only [geo, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hch : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    have hclear : (1 + (Real.cosh t * x 0 + Real.sinh t * v 0) ^ 2 +
        (Real.cosh t * x 1 + Real.sinh t * v 1) ^ 2) * height x ^ 2 =
        (Real.cosh t * height x ^ 2 + Real.sinh t * (x 0 * v 0 + x 1 * v 1)) ^ 2 := by
      linear_combination -Real.cosh t ^ 2 * height x ^ 2 * hsqx + Real.sinh t ^ 2 * hv_poly - height x ^ 2 * hch
    have hrhs : (Real.cosh t * height x + Real.sinh t * ((x 0 * v 0 + x 1 * v 1) / height x)) ^ 2 =
        (Real.cosh t * height x ^ 2 + Real.sinh t * (x 0 * v 0 + x 1 * v 1)) ^ 2 / height x ^ 2 := by
      field_simp
    rw [hrhs, eq_div_iff hne2]
    exact hclear
  nlinarith [height_pos (geo x v t), hpos_rhs]

lemma coshDistance_geo (x v p : Point)
    (hv : ∑ i : Fin 2, ∑ j : Fin 2, v i * metricMatrix x i j * v j = 1) (t : ℝ) :
    coshDistance (geo x v t) p =
      coshDistance x p * Real.cosh t +
        (coshGradient x p 0 * v 0 + coshGradient x p 1 * v 1) * Real.sinh t := by
  rw [coshDistance_def', height_geo x v hv t, coshDistance_def']
  simp only [geo, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coshGradient]
  ring

lemma sinh_exists (y : ℝ) : ∃ t : ℝ, Real.sinh t = y := by
  refine ⟨Real.log (y + Real.sqrt (y ^ 2 + 1)), ?_⟩
  have hsq : Real.sqrt (y ^ 2 + 1) ^ 2 = y ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hgt : |y| < Real.sqrt (y ^ 2 + 1) := by
    rw [abs_lt]
    have hs : 0 < Real.sqrt (y ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    constructor <;> nlinarith
  have hpos : 0 < y + Real.sqrt (y ^ 2 + 1) := by linarith [neg_abs_le y]
  have hprod : (y + Real.sqrt (y ^ 2 + 1)) * (Real.sqrt (y ^ 2 + 1) - y) = 1 := by nlinarith
  have hinv : (y + Real.sqrt (y ^ 2 + 1))⁻¹ = Real.sqrt (y ^ 2 + 1) - y :=
    inv_eq_of_mul_eq_one_right hprod
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hpos, hinv]
  ring

lemma coshDistance_geo_disc (x v p : Point)
    (hv : ∑ i : Fin 2, ∑ j : Fin 2, v i * metricMatrix x i j * v j = 1) :
    1 ≤ coshDistance x p ^ 2 - (coshGradient x p 0 * v 0 + coshGradient x p 1 * v 1) ^ 2 := by
  set a := coshDistance x p
  set b := coshGradient x p 0 * v 0 + coshGradient x p 1 * v 1
  have ha : 1 ≤ a := one_le_coshDistance x p
  have hba : b ^ 2 < a ^ 2 := by
    by_contra h
    push Not at h
    set s := Real.log (2 * a + 2)
    have hpos : 0 < 2 * a + 2 := by linarith
    have hes : Real.exp s = 2 * a + 2 := Real.exp_log hpos
    have hens : Real.exp (-s) = (2 * a + 2)⁻¹ := by rw [Real.exp_neg, hes]
    have hch : Real.cosh s = (2 * a + 2 + (2 * a + 2)⁻¹) / 2 := by
      rw [Real.cosh_eq, hes, hens]
    have hsh : Real.sinh s = (2 * a + 2 - (2 * a + 2)⁻¹) / 2 := by
      rw [Real.sinh_eq, hes, hens]
    have hge : 1 ≤ a * Real.cosh s - |b| * Real.sinh s := by
      rcases le_or_gt 0 b with hb | hb
      · rw [abs_of_nonneg hb]
        have := one_le_coshDistance (geo x v (-s)) p
        rw [coshDistance_geo x v p hv, Real.cosh_neg, Real.sinh_neg] at this
        linarith
      · rw [abs_of_neg hb]
        have := one_le_coshDistance (geo x v s) p
        rw [coshDistance_geo x v p hv] at this
        linarith
    have hab : a ≤ |b| := by nlinarith [abs_nonneg b, sq_abs b]
    have hsh_pos : 0 ≤ Real.sinh s := by
      rw [hsh]
      have : (2 * a + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    have hle : a * Real.cosh s - |b| * Real.sinh s ≤ a * (2 * a + 2)⁻¹ := by
      rw [hch, hsh]; nlinarith
    have hlt1 : a * (2 * a + 2)⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ hpos]; linarith
    linarith
  have hd_pos : 0 < a ^ 2 - b ^ 2 := by linarith
  set d := Real.sqrt (a ^ 2 - b ^ 2)
  have hd : 0 < d := Real.sqrt_pos.mpr hd_pos
  have hd2 : d ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt hd_pos.le
  obtain ⟨t, hsh⟩ := sinh_exists (-b / d)
  have hch : Real.cosh t = a / d := by
    have h1 : Real.cosh t ^ 2 = 1 + Real.sinh t ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq t]
    rw [hsh] at h1
    have h2 : Real.cosh t ^ 2 = (a / d) ^ 2 := by
      rw [h1]; field_simp; linarith
    nlinarith [Real.cosh_pos t, div_pos (by linarith : 0 < a) hd]
  have hge := one_le_coshDistance (geo x v t) p
  rw [coshDistance_geo x v p hv t, hch, hsh] at hge
  have hval : a * (a / d) + b * (-b / d) = d := by
    field_simp; linarith
  rw [hval] at hge
  nlinarith

/-- Along any unit-speed geodesic, `t ↦ (arcosh (coshDistance (geo x v t) p))^2 / 2` has
second derivative `≥ 1` everywhere. -/
lemma half_arcosh_sq_geo_convex_quad (x v p : Point)
    (hv : ∑ i : Fin 2, ∑ j : Fin 2, v i * metricMatrix x i j * v j = 1) :
    let ψ : ℝ → ℝ := fun t => (Real.arcosh (coshDistance (geo x v t) p)) ^ 2 / 2
    ∃ (ψ' : ℝ → ℝ),
      (∀ t, HasDerivAt ψ (ψ' t) t) ∧
      (∀ t, 0 ≤ t → ψ t ≥ ψ 0 + ψ' 0 * t + t ^ 2 / 2) ∧
      (x ≠ p → ψ' 0 = potentialSlope (coshDistance x p) *
        (coshGradient x p 0 * v 0 + coshGradient x p 1 * v 1)) := by
  intro ψ
  set a := coshDistance x p
  set b := coshGradient x p 0 * v 0 + coshGradient x p 1 * v 1
  have ha : 1 ≤ a := one_le_coshDistance x p
  have hdisc : 1 ≤ a ^ 2 - b ^ 2 := coshDistance_geo_disc x v p hv
  have hq : ∀ t, coshDistance (geo x v t) p = a * Real.cosh t + b * Real.sinh t :=
    fun t => coshDistance_geo x v p hv t
  rcases eq_or_lt_of_le hdisc with h1 | hgt
  · obtain ⟨t0, hsh0⟩ := sinh_exists (-b)
    have hch0 : Real.cosh t0 = a := by
      have hsq := Real.cosh_sq_sub_sinh_sq t0
      rw [hsh0] at hsq
      nlinarith [Real.cosh_pos t0]
    have hq_eq : ∀ t, coshDistance (geo x v t) p = Real.cosh (t - t0) := by
      intro t; rw [hq t, Real.cosh_sub, hch0, hsh0]; ring
    have hψ_eq : ∀ t, ψ t = (t - t0) ^ 2 / 2 := by
      intro t
      dsimp only [ψ]
      rw [hq_eq t]
      rcases le_or_gt 0 (t - t0) with hnn | hneg
      · rw [Real.arcosh_cosh hnn]
      · rw [← Real.cosh_neg, Real.arcosh_cosh (by linarith)]; ring
    have hψ_deriv : ∀ t, HasDerivAt ψ (t - t0) t := by
      intro t
      have hfn : ψ = fun s => (s - t0) ^ 2 / 2 := funext hψ_eq
      rw [hfn]
      have hd := (((hasDerivAt_id t).sub_const t0).pow 2).div_const 2
      exact hd.congr_deriv (by simp only [id_eq]; ring)
    refine ⟨fun t => t - t0, hψ_deriv, ?_, ?_⟩
    · intro t _
      rw [hψ_eq t, hψ_eq 0]; linarith
    · intro hne
      have ha1 : 1 < a := one_lt_coshDistance_of_ne hne
      have hd1 : HasDerivAt ψ (0 - t0) 0 := hψ_deriv 0
      have hq_d : HasDerivAt (fun t => a * Real.cosh t + b * Real.sinh t) b 0 := by
        have h1' := (Real.hasDerivAt_cosh 0).const_mul a
        have h2' := (Real.hasDerivAt_sinh 0).const_mul b
        exact (h1'.add h2').congr_deriv (by simp)
      have hd2 : HasDerivAt ψ (potentialSlope a * b) 0 := by
        have hcomp := HasDerivAt.comp (0 : ℝ) (hasDerivAt_half_arcosh_sq (by simpa using ha1)) hq_d
        have hfun : ((fun t => (Real.arcosh t) ^ 2 / 2) ∘ (fun t => a * Real.cosh t + b * Real.sinh t)) = ψ := by
          ext t; simp [ψ, hq t]
        rw [hfun] at hcomp
        exact hcomp.congr_deriv (by simp)
      exact hd1.unique hd2
  · have hq_gt : ∀ t, 1 < a * Real.cosh t + b * Real.sinh t := by
      intro t
      have hsq : (a * Real.cosh t + b * Real.sinh t) ^ 2 -
          (a * Real.sinh t + b * Real.cosh t) ^ 2 = a ^ 2 - b ^ 2 := by
        have hch := Real.cosh_sq_sub_sinh_sq t
        nlinarith
      have hpos : 0 ≤ a * Real.cosh t + b * Real.sinh t := by
        rw [← hq t]; linarith [one_le_coshDistance (geo x v t) p]
      nlinarith [sq_nonneg (a * Real.sinh t + b * Real.cosh t)]
    let qf : ℝ → ℝ := fun t => a * Real.cosh t + b * Real.sinh t
    let qf' : ℝ → ℝ := fun t => a * Real.sinh t + b * Real.cosh t
    have hqf' : ∀ t, HasDerivAt qf (qf' t) t := by
      intro t
      exact ((Real.hasDerivAt_cosh t).const_mul a).add ((Real.hasDerivAt_sinh t).const_mul b)
    have hqf'' : ∀ t, HasDerivAt qf' (qf t) t := by
      intro t
      exact ((Real.hasDerivAt_sinh t).const_mul a).add ((Real.hasDerivAt_cosh t).const_mul b)
    let ψ' : ℝ → ℝ := fun t => potentialSlope (qf t) * qf' t
    have hψ' : ∀ t, HasDerivAt ψ (ψ' t) t := by
      intro t
      have hcomp := HasDerivAt.comp t (hasDerivAt_half_arcosh_sq (hq_gt t)) (hqf' t)
      have hfun : ((fun s => (Real.arcosh s) ^ 2 / 2) ∘ qf) = ψ := by ext s; simp [ψ, qf, hq s]
      rwa [hfun] at hcomp
    have hψ'' : ∀ t, HasDerivAt ψ'
        (potentialCurvature (qf t) * (qf' t) ^ 2 + potentialSlope (qf t) * qf t) t := by
      intro t
      have h1 := HasDerivAt.comp t (hasDerivAt_potentialSlope (hq_gt t)) (hqf' t)
      have h2 := h1.mul (hqf'' t)
      exact h2.congr_deriv (by simp only [Function.comp_apply]; ring)
    have hψ''_ge : ∀ t, 1 ≤ potentialCurvature (qf t) * (qf' t) ^ 2 + potentialSlope (qf t) * qf t := by
      intro t
      have hq1 : 1 < qf t := hq_gt t
      have hcurv : potentialCurvature (qf t) < 0 := potentialCurvature_neg hq1
      have hq'_le : (qf' t) ^ 2 ≤ (qf t) ^ 2 - 1 := by
        have hch := Real.cosh_sq_sub_sinh_sq t
        have hdiff : (qf t) ^ 2 - (qf' t) ^ 2 = a ^ 2 - b ^ 2 := by
          dsimp only [qf, qf']; nlinarith
        linarith
      have hge : potentialCurvature (qf t) * ((qf t) ^ 2 - 1) + potentialSlope (qf t) * qf t ≤
          potentialCurvature (qf t) * (qf' t) ^ 2 + potentialSlope (qf t) * qf t := by
        nlinarith
      have hid : potentialCurvature (qf t) * ((qf t) ^ 2 - 1) + potentialSlope (qf t) * qf t = 1 := by
        unfold potentialCurvature potentialSlope
        have hq2 : 0 < (qf t) ^ 2 - 1 := by nlinarith
        have hs : 0 < Real.sqrt ((qf t) ^ 2 - 1) := Real.sqrt_pos.mpr hq2
        have hsq : Real.sqrt ((qf t) ^ 2 - 1) ^ 2 = (qf t) ^ 2 - 1 := Real.sq_sqrt hq2.le
        have h3 : Real.sqrt ((qf t) ^ 2 - 1) ^ 3 = ((qf t) ^ 2 - 1) * Real.sqrt ((qf t) ^ 2 - 1) := by
          rw [pow_succ, hsq]
        rw [h3]
        have hsne := hs.ne'
        have hq2ne := hq2.ne'
        field_simp
        ring
      linarith
    refine ⟨ψ', hψ', ?_, ?_⟩
    · intro t ht
      let g' : ℝ → ℝ := fun s => ψ' s - ψ' 0 - s
      have hg'0 : g' 0 = 0 := by simp [g']
      have hg'_deriv : ∀ s, HasDerivAt g'
          (potentialCurvature (qf s) * (qf' s) ^ 2 + potentialSlope (qf s) * qf s - 1) s := by
        intro s
        exact ((hψ'' s).sub_const (ψ' 0)).sub (hasDerivAt_id s)
      have hg'_mono : MonotoneOn g' (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (continuous_iff_continuousAt.mpr fun s => (hg'_deriv s).continuousAt).continuousOn
        · intro s _; exact (hg'_deriv s).differentiableAt.differentiableWithinAt
        · intro s _
          rw [(hg'_deriv s).deriv]; linarith [hψ''_ge s]
      let g : ℝ → ℝ := fun s => ψ s - ψ 0 - ψ' 0 * s - s ^ 2 / 2
      have hg_deriv : ∀ s, HasDerivAt g (g' s) s := by
        intro s
        have h1 := ((hψ' s).sub_const (ψ 0)).sub ((hasDerivAt_id s).const_mul (ψ' 0))
        have h2 := h1.sub ((hasDerivAt_pow 2 s).div_const 2)
        exact h2.congr_deriv (by dsimp [g']; ring)
      have hg_mono : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (continuous_iff_continuousAt.mpr fun s => (hg_deriv s).continuousAt).continuousOn
        · intro s _; exact (hg_deriv s).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [(hg_deriv s).deriv]
          have := hg'_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt (by simpa using hs)))
            (le_of_lt (by simpa using hs))
          linarith
      have hge := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
      dsimp only [g] at hge
      linarith
    · intro _
      simp [ψ', qf, qf']


/-! ### Section 4: Klein barycentric coordinates, explicit inverse `invKarcher`, and `KarcherCoordinates` -/

lemma coshGradient_eq_klein (x p : Point) (k : Fin 2) :
    coshGradient x p k = height p * (klein x k - klein p k) := by
  unfold coshGradient klein
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hp : height p ≠ 0 := height_ne_zero p
  have hx : height x ≠ 0 := height_ne_zero x
  field_simp

/-- The 2×2 edge matrix of the Klein-projected triangle `(klein (P 0), klein (P 1), klein (P 2))`. -/
noncomputable def kleinMat (P : Triangle) : Mat :=
  fun i j => klein (P (Fin.castSucc j)) i - klein (P 2) i

lemma kleinMat_det_ne_zero {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i))) :
    (kleinMat P).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let w : Fin 3 → ℝ := ![v 0, v 1, -(v 0 + v 1)]
  have hw_sum : ∑ i : Fin 3, w i = 0 := by
    simp [w, Fin.sum_univ_three]
  have hw_comb : ∑ i : Fin 3, w i • klein (P i) = 0 := by
    ext k
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hk := congr_fun hv0 k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, kleinMat, Fin.castSucc_zero,
      Fin.castSucc_one, Pi.zero_apply] at hk
    linarith
  have hw_zero := affineIndependent_iff.mp hP Finset.univ w hw_sum hw_comb
  apply hv_ne
  ext j; fin_cases j
  · exact hw_zero 0 (Finset.mem_univ 0)
  · exact hw_zero 1 (Finset.mem_univ 1)

/-- The 2D Euclidean barycentric coordinates of `y` with respect to `klein ∘ P`. -/
noncomputable def kleinBary0 (P : Triangle) (y : Point) : ℝ :=
  ((kleinMat P)⁻¹ *ᵥ (fun i => y i - klein (P 2) i)) 0

noncomputable def kleinBary1 (P : Triangle) (y : Point) : ℝ :=
  ((kleinMat P)⁻¹ *ᵥ (fun i => y i - klein (P 2) i)) 1

noncomputable def kleinBary (P : Triangle) (y : Point) : Fin 3 → ℝ :=
  ![kleinBary0 P y, kleinBary1 P y, 1 - kleinBary0 P y - kleinBary1 P y]

lemma kleinBary_sum (P : Triangle) (y : Point) : ∑ i : Fin 3, kleinBary P y i = 1 := by
  simp [kleinBary, Fin.sum_univ_three]

lemma kleinBary_repr {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i))) (y : Point) :
    ∑ i : Fin 3, kleinBary P y i • klein (P i) = y := by
  have hunit : IsUnit (kleinMat P).det := isUnit_iff_ne_zero.mpr (kleinMat_det_ne_zero hP)
  have hmul : kleinMat P *ᵥ ((kleinMat P)⁻¹ *ᵥ (fun i => y i - klein (P 2) i)) =
      fun i => y i - klein (P 2) i := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  ext k
  have hk := congr_fun hmul k
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, kleinMat, Fin.castSucc_zero,
    Fin.castSucc_one] at hk
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    kleinBary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    kleinBary0, kleinBary1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linarith

lemma kleinBary_unique {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i)))
    (y : Point) (a : Fin 3 → ℝ) (hsum : ∑ i : Fin 3, a i = 1)
    (hrepr : ∑ i : Fin 3, a i • klein (P i) = y) :
    a = kleinBary P y := by
  have hsum' : ∑ i : Fin 3, (a i - kleinBary P y i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, kleinBary_sum, sub_self]
  have hcomb : ∑ i : Fin 3, (a i - kleinBary P y i) • klein (P i) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [hrepr, kleinBary_repr hP y, sub_self]
  have hzero := affineIndependent_iff.mp hP Finset.univ (fun i => a i - kleinBary P y i) hsum' hcomb
  ext i
  exact sub_eq_zero.mp (hzero i (Finset.mem_univ i))

lemma kleinBary_vertex {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i))) (j : Fin 3) :
    kleinBary P (klein (P j)) = fun i => if i = j then 1 else 0 := by
  symm
  apply kleinBary_unique hP (klein (P j))
  · simp
  · simp

lemma continuous_kleinBary (P : Triangle) (i : Fin 3) : Continuous (fun y => kleinBary P y i) := by
  have h0 : Continuous (kleinBary0 P) := by
    unfold kleinBary0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fun_prop
  have h1 : Continuous (kleinBary1 P) := by
    unfold kleinBary1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fun_prop
  fin_cases i
  · exact h0
  · exact h1
  · exact (continuous_const.sub h0).sub h1

lemma mem_convexHull_klein_iff {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i)))
    (y : Point) :
    y ∈ convexHull ℝ (Set.range fun i => klein (P i)) ↔ ∀ i : Fin 3, 0 ≤ kleinBary P y i := by
  constructor
  · intro hy
    have hsub : convexHull ℝ (Set.range fun i => klein (P i)) ⊆
        {z : Point | ∀ i : Fin 3, 0 ≤ kleinBary P z i} := by
      apply convexHull_min
      · rintro _ ⟨j, rfl⟩ i
        rw [kleinBary_vertex hP j]
        dsimp only
        split_ifs <;> norm_num
      · intro z₁ hz₁ z₂ hz₂ a b ha hb hab i
        have hrepr : ∑ k : Fin 3, (a * kleinBary P z₁ k + b * kleinBary P z₂ k) • klein (P k) =
            a • z₁ + b • z₂ := by
          simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
            kleinBary_repr hP z₁, kleinBary_repr hP z₂]
        have hsum : ∑ k : Fin 3, (a * kleinBary P z₁ k + b * kleinBary P z₂ k) = 1 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            kleinBary_sum, kleinBary_sum]; linarith
        have heq := kleinBary_unique hP (a • z₁ + b • z₂) _ hsum hrepr
        have hi := congr_fun heq i
        rw [← hi]
        exact add_nonneg (mul_nonneg ha (hz₁ i)) (mul_nonneg hb (hz₂ i))
    exact hsub hy
  · intro hnn
    rw [← kleinBary_repr hP y]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hnn i) (kleinBary_sum P y)
      (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)

lemma mem_interior_convexHull_klein_iff {P : Triangle}
    (hP : AffineIndependent ℝ (fun i => klein (P i))) (y : Point) :
    y ∈ interior (convexHull ℝ (Set.range fun i => klein (P i))) ↔
      ∀ i : Fin 3, 0 < kleinBary P y i := by
  constructor
  · intro hy i
    have hnn : 0 ≤ kleinBary P y i := (mem_convexHull_klein_iff hP y).mp (interior_subset hy) i
    by_contra hnotpos
    have h0 : kleinBary P y i = 0 := le_antisymm (not_lt.mp hnotpos) hnn
    have hnhds : convexHull ℝ (Set.range fun k => klein (P k)) ∈ nhds y :=
      mem_interior_iff_mem_nhds.mp hy
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hj_ex : ∃ j : Fin 3, j ≠ i := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨j, hji⟩ := hj_ex
    let d : Point := klein (P j) - klein (P i)
    have hd_ne : d ≠ 0 := by
      intro hd0
      have heq : klein (P j) = klein (P i) := sub_eq_zero.mp hd0
      exact hji (hP.injective heq)
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    let t : ℝ := ε / (2 * ‖d‖)
    have ht_pos : 0 < t := div_pos hε (by positivity)
    let z : Point := y + t • d
    have hz_ball : z ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, dist_eq_norm, show z - y = t • d by simp [z], norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have : t * ‖d‖ = ε / 2 := by simp [t]; field_simp
      linarith
    have hz_hull : z ∈ convexHull ℝ (Set.range fun k => klein (P k)) := hball hz_ball
    let a : Fin 3 → ℝ := fun k => kleinBary P y k + (if k = j then t else 0) - (if k = i then t else 0)
    have ha_sum : ∑ k : Fin 3, a k = 1 := by
      simp only [a, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, kleinBary_sum]
      ring
    have ha_repr : ∑ k : Fin 3, a k • klein (P k) = z := by
      simp only [a, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        kleinBary_repr hP y, z, d, smul_sub]
      abel
    have ha_eq : a = kleinBary P z := kleinBary_unique hP z a ha_sum ha_repr
    have hzi : 0 ≤ kleinBary P z i := (mem_convexHull_klein_iff hP z).mp hz_hull i
    rw [← ha_eq] at hzi
    simp only [a, h0, hji.symm, ↓reduceIte] at hzi
    linarith
  · intro hpos
    have hopen : IsOpen {z : Point | ∀ i : Fin 3, 0 < kleinBary P z i} := by
      have : {z : Point | ∀ i : Fin 3, 0 < kleinBary P z i} =
          ⋂ i : Fin 3, (fun z => kleinBary P z i) ⁻¹' Set.Ioi 0 := by ext z; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_kleinBary P i)
    have hsub : {z : Point | ∀ i : Fin 3, 0 < kleinBary P z i} ⊆
        convexHull ℝ (Set.range fun i => klein (P i)) := fun z hz =>
      (mem_convexHull_klein_iff hP z).mpr (fun i => (hz i).le)
    exact interior_maximal hsub hopen hpos

lemma mem_triangleInterior_iff {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i)))
    (x : Point) :
    x ∈ triangleInterior P ↔ ∀ i : Fin 3, 0 < kleinBary P (klein x) i :=
  mem_interior_convexHull_klein_iff hP (klein x)

lemma ne_vertex_of_mem_triangleInterior {P : Triangle}
    (hP : AffineIndependent ℝ (fun i => klein (P i))) {x : Point} (hx : x ∈ triangleInterior P)
    (j : Fin 3) : x ≠ P j := by
  intro heq
  subst heq
  have hpos := (mem_triangleInterior_iff hP (P j)).mp hx
  have hk : ∃ k : Fin 3, k ≠ j := by
    fin_cases j
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨k, hkj⟩ := hk
  have h0 := hpos k
  rw [kleinBary_vertex hP j] at h0
  dsimp only at h0
  rw [if_neg hkj] at h0
  linarith

lemma weight_pos_of_mem_weightTriangle {u : Point} (hu : u ∈ weightTriangle) (i : Fin 3) :
    0 < weight u i := by
  rcases hu with ⟨h0, h1, h2⟩
  fin_cases i <;> simp [weight] <;> linarith

lemma weight_sum (u : Point) : ∑ i : Fin 3, weight u i = 1 := by
  simp [weight, Fin.sum_univ_three]

/-- Explicit unnormalized Karcher weight for vertex `i` at `x`. -/
noncomputable def rawWeight (P : Triangle) (x : Point) (i : Fin 3) : ℝ :=
  kleinBary P (klein x) i / (potentialSlope (coshDistance x (P i)) * height (P i))

noncomputable def totalRawWeight (P : Triangle) (x : Point) : ℝ :=
  ∑ i : Fin 3, rawWeight P x i

/-- Explicit inverse of the Karcher map `c`: maps `triangleInterior P` to `weightTriangle`. -/
noncomputable def invKarcher (P : Triangle) (x : Point) : Point :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![rawWeight P x 0 / totalRawWeight P x, rawWeight P x 1 / totalRawWeight P x]

lemma rawWeight_pos {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i)))
    {x : Point} (hx : x ∈ triangleInterior P) (i : Fin 3) :
    0 < rawWeight P x i := by
  unfold rawWeight
  have hkb : 0 < kleinBary P (klein x) i := (mem_triangleInterior_iff hP x).mp hx i
  have hq : 1 < coshDistance x (P i) :=
    one_lt_coshDistance_of_ne (ne_vertex_of_mem_triangleInterior hP hx i)
  exact div_pos hkb (mul_pos (potentialSlope_pos hq) (height_pos (P i)))

lemma totalRawWeight_pos {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i)))
    {x : Point} (hx : x ∈ triangleInterior P) :
    0 < totalRawWeight P x := by
  unfold totalRawWeight
  rw [Fin.sum_univ_three]
  linarith [rawWeight_pos hP hx 0, rawWeight_pos hP hx 1, rawWeight_pos hP hx 2]

lemma invKarcher_mem_weightTriangle {P : Triangle}
    (hP : AffineIndependent ℝ (fun i => klein (P i))) {x : Point}
    (hx : x ∈ triangleInterior P) :
    invKarcher P x ∈ weightTriangle := by
  have h0 := rawWeight_pos hP hx 0
  have h1 := rawWeight_pos hP hx 1
  have h2 := rawWeight_pos hP hx 2
  have ht := totalRawWeight_pos hP hx
  have hsum : totalRawWeight P x = rawWeight P x 0 + rawWeight P x 1 + rawWeight P x 2 := by
    simp [totalRawWeight, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩
  · simpa [invKarcher] using div_pos h0 ht
  · simpa [invKarcher] using div_pos h1 ht
  · simp only [invKarcher, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← add_div, div_lt_one ht]
    linarith

lemma weight_invKarcher {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i)))
    {x : Point} (hx : x ∈ triangleInterior P) (i : Fin 3) :
    weight (invKarcher P x) i = rawWeight P x i / totalRawWeight P x := by
  have ht : totalRawWeight P x ≠ 0 := (totalRawWeight_pos hP hx).ne'
  have hsum : totalRawWeight P x = rawWeight P x 0 + rawWeight P x 1 + rawWeight P x 2 := by
    simp [totalRawWeight, Fin.sum_univ_three]
  fin_cases i
  · simp [weight, invKarcher]
  · simp [weight, invKarcher]
  · change 1 - rawWeight P x 0 / totalRawWeight P x - rawWeight P x 1 / totalRawWeight P x =
      rawWeight P x 2 / totalRawWeight P x
    field_simp
    linarith

/-- Critical point equation `∇_x Φ(u, x) = 0` characterized by `u = invKarcher P x`. -/
lemma grad_weightedPotential_eq_zero_iff {P : Triangle}
    (hP : AffineIndependent ℝ (fun i => klein (P i))) {u x : Point}
    (hu : u ∈ weightTriangle) (hx_ne : ∀ i : Fin 3, x ≠ P i) :
    (∀ k : Fin 2, ∑ i : Fin 3, weight u i * potentialSlope (coshDistance x (P i)) *
        coshGradient x (P i) k = 0) ↔
      x ∈ triangleInterior P ∧ u = invKarcher P x := by
  let β : Fin 3 → ℝ := fun i => weight u i * potentialSlope (coshDistance x (P i)) * height (P i)
  have hβ_pos : ∀ i : Fin 3, 0 < β i := fun i =>
    mul_pos (mul_pos (weight_pos_of_mem_weightTriangle hu i)
      (potentialSlope_pos (one_lt_coshDistance_of_ne (hx_ne i)))) (height_pos (P i))
  let S : ℝ := ∑ i : Fin 3, β i
  have hS_pos : 0 < S := by
    simp only [S, Fin.sum_univ_three]; linarith [hβ_pos 0, hβ_pos 1, hβ_pos 2]
  constructor
  · intro hgrad
    have hrepr : ∑ i : Fin 3, (β i / S) • klein (P i) = klein x := by
      ext k
      have hk := hgrad k
      simp only [coshGradient_eq_klein] at hk
      have hk' : ∑ i : Fin 3, β i * (klein x k - klein (P i) k) = 0 := by
        convert hk using 2 with i
        dsimp [β]; ring
      have hsub : (∑ i : Fin 3, β i) * klein x k - ∑ i : Fin 3, β i * klein (P i) k = 0 := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        convert hk' using 2 with i; ring
      have heq : ∑ i : Fin 3, β i * klein (P i) k = S * klein x k := by linarith
      simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [Fin.sum_univ_three] at heq
      have hSne : S ≠ 0 := hS_pos.ne'
      field_simp
      linarith
    have hsum : ∑ i : Fin 3, β i / S = 1 := by
      rw [← Finset.sum_div]; exact div_self hS_pos.ne'
    have hkb : (fun i => β i / S) = kleinBary P (klein x) :=
      kleinBary_unique hP (klein x) (fun i => β i / S) hsum hrepr
    have hx_int : x ∈ triangleInterior P := by
      rw [mem_triangleInterior_iff hP]
      intro i
      rw [← congr_fun hkb i]
      exact div_pos (hβ_pos i) hS_pos
    refine ⟨hx_int, ?_⟩
    have hraw : ∀ i : Fin 3, rawWeight P x i = weight u i / S := by
      intro i
      unfold rawWeight
      rw [← congr_fun hkb i]
      dsimp only [β]
      have hps : potentialSlope (coshDistance x (P i)) ≠ 0 :=
        (potentialSlope_pos (one_lt_coshDistance_of_ne (hx_ne i))).ne'
      have hh : height (P i) ≠ 0 := height_ne_zero (P i)
      have hSne : S ≠ 0 := hS_pos.ne'
      field_simp
    have htot : totalRawWeight P x = 1 / S := by
      unfold totalRawWeight
      simp_rw [hraw, ← Finset.sum_div, weight_sum]
    have hSne : S ≠ 0 := hS_pos.ne'
    ext k; fin_cases k
    · change u 0 = rawWeight P x 0 / totalRawWeight P x
      rw [hraw 0, htot]
      have hw0 : weight u 0 = u 0 := rfl
      rw [hw0]; field_simp
    · change u 1 = rawWeight P x 1 / totalRawWeight P x
      rw [hraw 1, htot]
      have hw1 : weight u 1 = u 1 := rfl
      rw [hw1]; field_simp
  · rintro ⟨hx_int, rfl⟩ k
    simp only [coshGradient_eq_klein]
    have hterm : ∀ i : Fin 3,
        weight (invKarcher P x) i * potentialSlope (coshDistance x (P i)) *
          (height (P i) * (klein x k - klein (P i) k)) =
        (kleinBary P (klein x) i / totalRawWeight P x) * (klein x k - klein (P i) k) := by
      intro i
      rw [weight_invKarcher hP hx_int i]
      unfold rawWeight
      have hps : potentialSlope (coshDistance x (P i)) ≠ 0 :=
        (potentialSlope_pos (one_lt_coshDistance_of_ne (hx_ne i))).ne'
      have hh : height (P i) ≠ 0 := height_ne_zero (P i)
      have ht : totalRawWeight P x ≠ 0 := (totalRawWeight_pos hP hx_int).ne'
      field_simp
    simp_rw [hterm]
    have h1 : ∑ i : Fin 3, kleinBary P (klein x) i / totalRawWeight P x *
        (klein x k - klein (P i) k) =
      (klein x k * (∑ i : Fin 3, kleinBary P (klein x) i) -
        ∑ i : Fin 3, kleinBary P (klein x) i * klein (P i) k) / totalRawWeight P x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, kleinBary_sum]
    have hrepr := congr_arg (fun z : Point => z k) (kleinBary_repr hP (klein x))
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hrepr ⊢
    rw [hrepr]; ring

/-- Every pair of distinct points `x ≠ y` is joined by a unit-speed geodesic `geo x v t = y` with `t > 0`. -/
lemma exists_unit_geo_connecting {x y : Point} (hxy : x ≠ y) :
    ∃ (v : Point) (t : ℝ), 0 < t ∧
      (∑ i : Fin 2, ∑ j : Fin 2, v i * metricMatrix x i j * v j = 1) ∧
      geo x v t = y := by
  set q := coshDistance x y
  have hq : 1 < q := one_lt_coshDistance_of_ne hxy
  set t := Real.arcosh q
  have ht : 0 < t := arcosh_pos_of_one_lt hq
  have hch : Real.cosh t = q := Real.cosh_arcosh hq.le
  have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hsh_sq : Real.sinh t ^ 2 = q ^ 2 - 1 := by
    have := Real.cosh_sq_sub_sinh_sq t; rw [hch] at this; linarith
  let v : Point := (Real.sinh t)⁻¹ • (y - q • x)
  refine ⟨v, t, ht, ?_, ?_⟩
  · rw [metricMatrix_quad]
    have hx_ne : height x ≠ 0 := height_ne_zero x
    have hx2_ne : height x ^ 2 ≠ 0 := pow_ne_zero 2 hx_ne
    have hsh_ne : Real.sinh t ≠ 0 := hsh_pos.ne'
    have hsh2_ne : Real.sinh t ^ 2 ≠ 0 := pow_ne_zero 2 hsh_ne
    have hv0 : v 0 = (y 0 - q * x 0) / Real.sinh t := by
      simp [v, PiLp.smul_apply, PiLp.sub_apply, div_eq_inv_mul]
    have hv1 : v 1 = (y 1 - q * x 1) / Real.sinh t := by
      simp [v, PiLp.smul_apply, PiLp.sub_apply, div_eq_inv_mul]
    rw [hv0, hv1, div_eq_one_iff_eq hx2_ne]
    have hqdef : q = height x * height y - (x 0 * y 0 + x 1 * y 1) := coshDistance_def' x y
    have hx2 : height x ^ 2 = 1 + (x 0) ^ 2 + (x 1) ^ 2 := height_sq x
    have hy2 : height y ^ 2 = 1 + (y 0) ^ 2 + (y 1) ^ 2 := height_sq y
    have hnum : (y 0 - q * x 0) ^ 2 + (y 1 - q * x 1) ^ 2 +
        (x 0 * (y 1 - q * x 1) - x 1 * (y 0 - q * x 0)) ^ 2 =
        height x ^ 2 * (q ^ 2 - 1) := by
      set X := (x 0) ^ 2 + (x 1) ^ 2
      set Y := (y 0) ^ 2 + (y 1) ^ 2
      set D := x 0 * y 0 + x 1 * y 1
      have hX : X = height x ^ 2 - 1 := by linarith
      have hY : Y = height y ^ 2 - 1 := by linarith
      have hD : D = height x * height y - q := by linarith
      have halg : (y 0 - q * x 0) ^ 2 + (y 1 - q * x 1) ^ 2 +
          (x 0 * (y 1 - q * x 1) - x 1 * (y 0 - q * x 0)) ^ 2 =
          (X + 1) * Y + q ^ 2 * X - 2 * q * D - D ^ 2 := by
        dsimp only [X, Y, D]; ring
      rw [halg, hX, hY, hD]; ring
    have hdiv_id : ((y 0 - q * x 0) / Real.sinh t) ^ 2 + ((y 1 - q * x 1) / Real.sinh t) ^ 2 +
        (x 0 * ((y 1 - q * x 1) / Real.sinh t) - x 1 * ((y 0 - q * x 0) / Real.sinh t)) ^ 2 =
        ((y 0 - q * x 0) ^ 2 + (y 1 - q * x 1) ^ 2 +
          (x 0 * (y 1 - q * x 1) - x 1 * (y 0 - q * x 0)) ^ 2) / Real.sinh t ^ 2 := by
      field_simp
    rw [hdiv_id, hnum, hsh_sq]
    exact mul_div_cancel_right₀ (height x ^ 2) (by nlinarith)
  · ext k
    simp only [geo, v, hch, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hsh_ne : Real.sinh t ≠ 0 := hsh_pos.ne'
    field_simp; ring

/-- Any critical point `x` of `weightedPotential P u` (with `x ≠ P i` for all `i`) is the
strict unique global minimizer. -/
lemma isUniqueMin_of_grad_eq_zero {P : Triangle} {u x : Point}
    (hu : u ∈ weightTriangle) (hx_ne : ∀ i : Fin 3, x ≠ P i)
    (hgrad : ∀ k : Fin 2, ∑ i : Fin 3, weight u i * potentialSlope (coshDistance x (P i)) *
        coshGradient x (P i) k = 0) :
    ∀ y, weightedPotential P u x ≤ weightedPotential P u y ∧
      (weightedPotential P u x = weightedPotential P u y → y = x) := by
  intro y
  by_cases hxy : x = y
  · subst hxy; exact ⟨le_rfl, fun _ => rfl⟩
  · obtain ⟨v, t, ht, hv, hgeo⟩ := exists_unit_geo_connecting hxy
    have hbound : ∀ i : Fin 3,
        (Real.arcosh (coshDistance y (P i))) ^ 2 / 2 ≥
          (Real.arcosh (coshDistance x (P i))) ^ 2 / 2 +
            potentialSlope (coshDistance x (P i)) *
              (coshGradient x (P i) 0 * v 0 + coshGradient x (P i) 1 * v 1) * t + t ^ 2 / 2 := by
      intro i
      obtain ⟨ψ', _, hconv, hψ'0⟩ := half_arcosh_sq_geo_convex_quad x v (P i) hv
      have h1 := hconv t ht.le
      dsimp only at h1
      rw [hgeo, geo_zero, hψ'0 (hx_ne i)] at h1
      exact h1
    have hsum_ge : weightedPotential P u y ≥
        weightedPotential P u x +
          (∑ i : Fin 3, weight u i * potentialSlope (coshDistance x (P i)) *
            (coshGradient x (P i) 0 * v 0 + coshGradient x (P i) 1 * v 1)) * t +
          (∑ i : Fin 3, weight u i) * (t ^ 2 / 2) := by
      unfold weightedPotential
      have hmul : ∀ i : Fin 3,
          weight u i * ((Real.arcosh (coshDistance y (P i))) ^ 2 / 2) ≥
          weight u i * ((Real.arcosh (coshDistance x (P i))) ^ 2 / 2 +
            potentialSlope (coshDistance x (P i)) *
              (coshGradient x (P i) 0 * v 0 + coshGradient x (P i) 1 * v 1) * t + t ^ 2 / 2) := by
        intro i
        exact mul_le_mul_of_nonneg_left (hbound i) (weight_pos_of_mem_weightTriangle hu i).le
      have htot := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmul i)
      have hlhs : ∑ i : Fin 3, weight u i * (Real.arcosh (coshDistance y (P i)) ^ 2 / 2) =
          ∑ i : Fin 3, weight u i * Real.arcosh (coshDistance y (P i)) ^ 2 / 2 := by
        refine Finset.sum_congr rfl fun i _ => by ring
      have hrhs : ∑ i : Fin 3, weight u i *
            ((Real.arcosh (coshDistance x (P i))) ^ 2 / 2 +
              potentialSlope (coshDistance x (P i)) *
                (coshGradient x (P i) 0 * v 0 + coshGradient x (P i) 1 * v 1) * t + t ^ 2 / 2) =
          (∑ i : Fin 3, weight u i * Real.arcosh (coshDistance x (P i)) ^ 2 / 2) +
            (∑ i : Fin 3, weight u i * potentialSlope (coshDistance x (P i)) *
              (coshGradient x (P i) 0 * v 0 + coshGradient x (P i) 1 * v 1)) * t +
            (∑ i : Fin 3, weight u i) * (t ^ 2 / 2) := by
        simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlhs, hrhs] at htot
      exact htot
    have hgrad_v : ∑ i : Fin 3, weight u i * potentialSlope (coshDistance x (P i)) *
        (coshGradient x (P i) 0 * v 0 + coshGradient x (P i) 1 * v 1) = 0 := by
      have hsplit : ∑ i : Fin 3, weight u i * potentialSlope (coshDistance x (P i)) *
          (coshGradient x (P i) 0 * v 0 + coshGradient x (P i) 1 * v 1) =
        (∑ i : Fin 3, weight u i * potentialSlope (coshDistance x (P i)) * coshGradient x (P i) 0) * v 0 +
        (∑ i : Fin 3, weight u i * potentialSlope (coshDistance x (P i)) * coshGradient x (P i) 1) * v 1 := by
        simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit, hgrad 0, hgrad 1]; ring
    rw [hgrad_v, weight_sum] at hsum_ge
    have hstrict : weightedPotential P u x < weightedPotential P u y := by
      nlinarith [sq_pos_of_pos ht]
    exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne⟩

lemma continuous_arcosh_coshDistance (p : Point) :
    Continuous (fun x => Real.arcosh (coshDistance x p)) := by
  have hch : Continuous (fun x => coshDistance x p) := by
    simp_rw [coshDistance_def']
    have hh : Continuous height := by
      unfold height; simp_rw [Fin.sum_univ_two]; fun_prop
    fun_prop
  have harg : Continuous (fun x => coshDistance x p + Real.sqrt (coshDistance x p ^ 2 - 1)) := by
    fun_prop
  have hpos : ∀ x, coshDistance x p + Real.sqrt (coshDistance x p ^ 2 - 1) ≠ 0 := by
    intro x
    have h1 := one_le_coshDistance x p
    have h2 := Real.sqrt_nonneg (coshDistance x p ^ 2 - 1)
    linarith
  have hlog : Continuous (fun x => Real.log (coshDistance x p + Real.sqrt (coshDistance x p ^ 2 - 1))) :=
    harg.log hpos
  simpa [Real.arcosh] using hlog

lemma arcosh_mono_of_one_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.arcosh a ≤ Real.arcosh b := by
  unfold Real.arcosh
  apply Real.log_le_log
  · linarith [Real.sqrt_nonneg (a ^ 2 - 1)]
  · have hsq : a ^ 2 - 1 ≤ b ^ 2 - 1 := by nlinarith
    linarith [Real.sqrt_le_sqrt hsq]

/-- Existence of a global minimizer of `weightedPotential P u` for `u ∈ weightTriangle`. -/
lemma exists_global_min_weightedPotential (P : Triangle) {u : Point} (hu : u ∈ weightTriangle) :
    ∃ x : Point, ∀ y : Point, weightedPotential P u x ≤ weightedPotential P u y := by
  have hcont : Continuous (weightedPotential P u) := by
    unfold weightedPotential
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_const.mul ((continuous_arcosh_coshDistance (P i)).pow 2)).div_const 2)
  let M : ℝ := weightedPotential P u (P 0)
  let w0 : ℝ := weight u 0
  have hw0 : 0 < w0 := weight_pos_of_mem_weightTriangle hu 0
  let C : ℝ := height (P 0) + Real.sqrt ((P 0 0) ^ 2 + (P 0 1) ^ 2)
  have hC : 0 < C := by
    have := height_pos (P 0); have := Real.sqrt_nonneg ((P 0 0) ^ 2 + (P 0 1) ^ 2); linarith
  let B : ℝ := Real.sqrt (max 0 (2 * (M + 1) / w0))
  let R : ℝ := max (‖P 0‖ + 1) (C * Real.cosh B + 1)
  have hR_pos : 0 < R := by
    have := norm_nonneg (P 0); positivity
  have hcomp : IsCompact (Metric.closedBall (0 : Point) R) := isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : Point) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨x, hx_mem, hx_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨x, fun y => ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : Point) R
  · exact hx_min hy
  · have hP0_mem : P 0 ∈ Metric.closedBall (0 : Point) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (by linarith) (le_max_left _ _)
    have hx_le_M : weightedPotential P u x ≤ M := hx_min hP0_mem
    have hy_gt : R < ‖y‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hnorm_sq : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hhy : ‖y‖ ≤ height y := by
      have hsq : ‖y‖ ^ 2 ≤ height y ^ 2 := by rw [hnorm_sq, height_sq]; linarith
      exact le_of_sq_le_sq hsq (height_pos y).le
    have hq_ge : Real.cosh B ≤ coshDistance y (P 0) := by
      have h1 : C * Real.cosh B < height y := by
        calc C * Real.cosh B < R := by linarith [le_max_right (‖P 0‖ + 1) (C * Real.cosh B + 1)]
          _ < ‖y‖ := hy_gt
          _ ≤ height y := hhy
      have h2 := coshDistance_lower_bound y (P 0)
      have h3 : Real.cosh B ≤ height y / C := (le_div_iff₀ hC).mpr (by linarith)
      exact le_trans h3 h2
    have harc_ge : B ≤ Real.arcosh (coshDistance y (P 0)) := by
      have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
      rw [← Real.arcosh_cosh hB_nn]
      exact arcosh_mono_of_one_le (Real.one_le_cosh B) hq_ge
    have hB_sq : 2 * (M + 1) / w0 ≤ B ^ 2 := by
      rw [Real.sq_sqrt (le_max_left _ _)]
      exact le_max_right _ _
    have hterm0 : M + 1 ≤ w0 * (Real.arcosh (coshDistance y (P 0))) ^ 2 / 2 := by
      have h1 : B ^ 2 ≤ (Real.arcosh (coshDistance y (P 0))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) harc_ge 2
      have h2 : 2 * (M + 1) / w0 ≤ (Real.arcosh (coshDistance y (P 0))) ^ 2 := le_trans hB_sq h1
      rw [div_le_iff₀ hw0] at h2
      linarith
    have hterm_nn : ∀ i : Fin 3, 0 ≤ weight u i * (Real.arcosh (coshDistance y (P i))) ^ 2 / 2 :=
      fun i => div_nonneg (mul_nonneg (weight_pos_of_mem_weightTriangle hu i).le (sq_nonneg _))
        (by norm_num)
    have hpot_ge : M + 1 ≤ weightedPotential P u y := by
      unfold weightedPotential
      rw [Fin.sum_univ_three]
      linarith [hterm_nn 1, hterm_nn 2]
    linarith

/-- No vertex `P j` can be a global minimizer of `weightedPotential P u` for `u ∈ weightTriangle`. -/
lemma global_min_ne_vertex {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i)))
    {u x : Point} (hu : u ∈ weightTriangle)
    (hmin : ∀ y : Point, weightedPotential P u x ≤ weightedPotential P u y) (j : Fin 3) :
    x ≠ P j := by
  intro hx_eq
  subst hx_eq
  let w : Point := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun k =>
    ∑ i ∈ Finset.univ.erase j,
      weight u i * potentialSlope (coshDistance (P j) (P i)) * coshGradient (P j) (P i) k
  have hw_ne : w ≠ 0 := by
    intro hw0
    let c : Fin 3 → ℝ := fun i =>
      if i = j then -(∑ m ∈ Finset.univ.erase j,
        weight u m * potentialSlope (coshDistance (P j) (P m)) * height (P m))
      else weight u i * potentialSlope (coshDistance (P j) (P i)) * height (P i)
    have hc_sum : ∑ i : Fin 3, c i = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [c, ↓reduceIte]
      have herase : ∑ i ∈ Finset.univ.erase j,
          (if i = j then -(∑ m ∈ Finset.univ.erase j,
            weight u m * potentialSlope (coshDistance (P j) (P m)) * height (P m))
          else weight u i * potentialSlope (coshDistance (P j) (P i)) * height (P i)) =
          ∑ m ∈ Finset.univ.erase j,
            weight u m * potentialSlope (coshDistance (P j) (P m)) * height (P m) :=
        Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [herase]; ring
    have hc_comb : ∑ i : Fin 3, c i • klein (P i) = 0 := by
      have hsub : ∑ i : Fin 3, c i • klein (P i) =
          ∑ i ∈ Finset.univ.erase j, c i • (klein (P i) - klein (P j)) := by
        have h0 : ∑ i : Fin 3, c i • (klein (P i) - klein (P j)) =
            ∑ i : Fin 3, c i • klein (P i) := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc_sum, zero_smul, sub_zero]
        rw [← h0, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_self, smul_zero, zero_add]
      rw [hsub]
      ext k
      have hwk := congr_fun (congr_arg (WithLp.equiv 2 (Fin 2 → ℝ)) hw0) k
      simp only [w, Equiv.apply_symm_apply, PiLp.zero_apply, WithLp.equiv_apply] at hwk
      have hsum_k : (∑ i ∈ Finset.univ.erase j, c i • (klein (P i) - klein (P j))).ofLp k =
          ∑ i ∈ Finset.univ.erase j, c i * (klein (P i) k - klein (P j) k) := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [PiLp.smul_apply, PiLp.sub_apply]
      rw [hsum_k]
      have hneg : ∑ i ∈ Finset.univ.erase j, c i * (klein (P i) k - klein (P j) k) =
          -(∑ i ∈ Finset.univ.erase j,
            weight u i * potentialSlope (coshDistance (P j) (P i)) * coshGradient (P j) (P i) k) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        simp only [c, if_neg hij, coshGradient_eq_klein]
        ring
      rw [hneg, hwk, neg_zero]; rfl
    have hc_zero := affineIndependent_iff.mp hP Finset.univ c hc_sum hc_comb
    have hm_ex : ∃ m : Fin 3, m ≠ j := by
      fin_cases j
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨m, hmj⟩ := hm_ex
    have hcm := hc_zero m (Finset.mem_univ m)
    simp only [c, if_neg hmj] at hcm
    have hPm_ne : P j ≠ P m := fun heq => hmj (hP.injective (congr_arg klein heq)).symm
    have hpos : 0 < weight u m * potentialSlope (coshDistance (P j) (P m)) * height (P m) :=
      mul_pos (mul_pos (weight_pos_of_mem_weightTriangle hu m)
        (potentialSlope_pos (one_lt_coshDistance_of_ne hPm_ne))) (height_pos (P m))
    linarith
  have hnorm_pos : 0 < ∑ a : Fin 2, ∑ b : Fin 2, w a * metricMatrix (P j) a b * w b :=
    metricMatrix_quad_pos (P j) w hw_ne
  let s : ℝ := Real.sqrt (∑ a : Fin 2, ∑ b : Fin 2, w a * metricMatrix (P j) a b * w b)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hnorm_pos
  let v : Point := (-s⁻¹) • w
  have hv : ∑ a : Fin 2, ∑ b : Fin 2, v a * metricMatrix (P j) a b * v b = 1 := by
    have hfact : ∑ a : Fin 2, ∑ b : Fin 2, v a * metricMatrix (P j) a b * v b =
        (s ^ 2)⁻¹ * ∑ a : Fin 2, ∑ b : Fin 2, w a * metricMatrix (P j) a b * w b := by
      simp only [v, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      field_simp
    rw [hfact, Real.sq_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
  have hderiv_each : ∀ i : Fin 3,
      HasDerivAt (fun t => weight u i * (Real.arcosh (coshDistance (geo (P j) v t) (P i))) ^ 2 / 2)
        (if i = j then 0 else weight u i * potentialSlope (coshDistance (P j) (P i)) *
          (coshGradient (P j) (P i) 0 * v 0 + coshGradient (P j) (P i) 1 * v 1)) 0 := by
    intro i
    obtain ⟨ψ', hψ', _, hψ'0⟩ := half_arcosh_sq_geo_convex_quad (P j) v (P i) hv
    by_cases hij : i = j
    · subst hij
      have hq : ∀ t, coshDistance (geo (P i) v t) (P i) = Real.cosh t := by
        intro t
        rw [coshDistance_geo (P i) v (P i) hv t, (coshDistance_eq_one_iff _ _).mpr rfl]
        have hg0 : coshGradient (P i) (P i) 0 = 0 := by rw [coshGradient_eq_klein]; ring
        have hg1 : coshGradient (P i) (P i) 1 = 0 := by rw [coshGradient_eq_klein]; ring
        rw [hg0, hg1]; ring
      have hfn : (fun t => weight u i * (Real.arcosh (coshDistance (geo (P i) v t) (P i))) ^ 2 / 2) =
          fun t => weight u i * t ^ 2 / 2 := by
        ext t; rw [hq t]
        rcases le_or_gt 0 t with hnn | hneg
        · rw [Real.arcosh_cosh hnn]
        · rw [← Real.cosh_neg, Real.arcosh_cosh (by linarith)]; ring
      rw [if_pos rfl, hfn]
      have hd := (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (weight u i)).div_const 2)
      exact hd.congr_deriv (by simp)
    · rw [if_neg hij]
      have hne_i : P j ≠ P i := fun heq => hij (hP.injective (congr_arg klein heq)).symm
      have hd := (hψ' 0).const_mul (weight u i)
      have hfn : (fun t => weight u i * ((Real.arcosh (coshDistance (geo (P j) v t) (P i))) ^ 2 / 2)) =
          (fun t => weight u i * (Real.arcosh (coshDistance (geo (P j) v t) (P i))) ^ 2 / 2) := by
        ext t; ring
      rw [hfn] at hd
      rw [hψ'0 hne_i] at hd
      exact hd.congr_deriv (by ring)
  have hderiv_tot : HasDerivAt (fun t => weightedPotential P u (geo (P j) v t))
      (-s⁻¹ * ((w 0) ^ 2 + (w 1) ^ 2)) 0 := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hderiv_each i)
    refine hsum.congr_deriv ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), if_pos rfl, zero_add]
    have herase : ∑ i ∈ Finset.univ.erase j,
        (if i = j then (0 : ℝ) else weight u i * potentialSlope (coshDistance (P j) (P i)) *
          (coshGradient (P j) (P i) 0 * v 0 + coshGradient (P j) (P i) 1 * v 1)) =
        (∑ i ∈ Finset.univ.erase j,
          weight u i * potentialSlope (coshDistance (P j) (P i)) * coshGradient (P j) (P i) 0) * v 0 +
        (∑ i ∈ Finset.univ.erase j,
          weight u i * potentialSlope (coshDistance (P j) (P i)) * coshGradient (P j) (P i) 1) * v 1 := by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [if_neg (Finset.ne_of_mem_erase hi)]; ring
    rw [herase]
    have hw0_def : w 0 = ∑ i ∈ Finset.univ.erase j,
        weight u i * potentialSlope (coshDistance (P j) (P i)) * coshGradient (P j) (P i) 0 := rfl
    have hw1_def : w 1 = ∑ i ∈ Finset.univ.erase j,
        weight u i * potentialSlope (coshDistance (P j) (P i)) * coshGradient (P j) (P i) 1 := rfl
    rw [← hw0_def, ← hw1_def]
    simp only [v, PiLp.smul_apply, smul_eq_mul]
    ring
  have hneg : -s⁻¹ * ((w 0) ^ 2 + (w 1) ^ 2) < 0 := by
    have hwsq : 0 < (w 0) ^ 2 + (w 1) ^ 2 := by
      by_contra h
      push Not at h
      have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      apply hw_ne; ext k; fin_cases k <;> assumption
    have : 0 < s⁻¹ := inv_pos.mpr hs_pos
    nlinarith
  have hlocal_min : IsLocalMin (fun t => weightedPotential P u (geo (P j) v t)) 0 :=
    Filter.Eventually.of_forall fun t => by dsimp only; rw [geo_zero]; exact hmin (geo (P j) v t)
  have hzero := hlocal_min.hasDerivAt_eq_zero hderiv_tot
  linarith

/-- Any global minimizer `x` of `weightedPotential P u` satisfies `∇_x Φ(u, x) = 0`. -/
lemma grad_eq_zero_of_global_min {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i)))
    {u x : Point} (hu : u ∈ weightTriangle)
    (hmin : ∀ y : Point, weightedPotential P u x ≤ weightedPotential P u y) :
    ∀ k : Fin 2, ∑ i : Fin 3, weight u i * potentialSlope (coshDistance x (P i)) *
      coshGradient x (P i) k = 0 := by
  have hx_ne : ∀ i : Fin 3, x ≠ P i := global_min_ne_vertex hP hu hmin
  intro k
  let e : Point := EuclideanSpace.single k 1
  have he_ne : e ≠ 0 := by
    intro h0
    have := congr_fun (congr_arg (WithLp.equiv 2 (Fin 2 → ℝ)) h0) k
    simp [e] at this
  have hnorm_pos : 0 < ∑ a : Fin 2, ∑ b : Fin 2, e a * metricMatrix x a b * e b :=
    metricMatrix_quad_pos x e he_ne
  let s : ℝ := Real.sqrt (∑ a : Fin 2, ∑ b : Fin 2, e a * metricMatrix x a b * e b)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hnorm_pos
  let v : Point := s⁻¹ • e
  have hv : ∑ a : Fin 2, ∑ b : Fin 2, v a * metricMatrix x a b * v b = 1 := by
    have hfact : ∑ a : Fin 2, ∑ b : Fin 2, v a * metricMatrix x a b * v b =
        (s ^ 2)⁻¹ * ∑ a : Fin 2, ∑ b : Fin 2, e a * metricMatrix x a b * e b := by
      simp only [v, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      field_simp
    rw [hfact, Real.sq_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
  have hderiv_each : ∀ i : Fin 3,
      HasDerivAt (fun t => weight u i * (Real.arcosh (coshDistance (geo x v t) (P i))) ^ 2 / 2)
        (weight u i * potentialSlope (coshDistance x (P i)) *
          (coshGradient x (P i) 0 * v 0 + coshGradient x (P i) 1 * v 1)) 0 := by
    intro i
    obtain ⟨ψ', hψ', _, hψ'0⟩ := half_arcosh_sq_geo_convex_quad x v (P i) hv
    have hd := (hψ' 0).const_mul (weight u i)
    have hfn : (fun t => weight u i * ((Real.arcosh (coshDistance (geo x v t) (P i))) ^ 2 / 2)) =
        (fun t => weight u i * (Real.arcosh (coshDistance (geo x v t) (P i))) ^ 2 / 2) := by
      ext t; ring
    rw [hfn] at hd
    rw [hψ'0 (hx_ne i)] at hd
    exact hd.congr_deriv (by ring)
  have hderiv_tot := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hderiv_each i)
  have hlocal_min : IsLocalMin (fun t => weightedPotential P u (geo x v t)) 0 :=
    Filter.Eventually.of_forall fun t => by dsimp only; rw [geo_zero]; exact hmin (geo x v t)
  have hzero := hlocal_min.hasDerivAt_eq_zero hderiv_tot
  have hv_k : ∀ i : Fin 3, coshGradient x (P i) 0 * v 0 + coshGradient x (P i) 1 * v 1 =
      s⁻¹ * coshGradient x (P i) k := by
    intro i
    fin_cases k <;> simp [v, e] <;> ring
  simp_rw [hv_k] at hzero
  have hfact : ∑ i : Fin 3, weight u i * potentialSlope (coshDistance x (P i)) *
      (s⁻¹ * coshGradient x (P i) k) =
      s⁻¹ * ∑ i : Fin 3, weight u i * potentialSlope (coshDistance x (P i)) *
        coshGradient x (P i) k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hfact] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hs_pos.ne')

/-- `invKarcher P` is a bijection from `triangleInterior P` onto `weightTriangle`. -/
lemma invKarcher_bijOn {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i))) :
    Set.BijOn (invKarcher P) (triangleInterior P) weightTriangle := by
  refine ⟨fun x hx => invKarcher_mem_weightTriangle hP hx, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    set u := invKarcher P x₁
    have hu : u ∈ weightTriangle := invKarcher_mem_weightTriangle hP hx₁
    have hgrad1 := (grad_weightedPotential_eq_zero_iff hP hu
      (ne_vertex_of_mem_triangleInterior hP hx₁)).mpr ⟨hx₁, rfl⟩
    have hgrad2 := (grad_weightedPotential_eq_zero_iff hP hu
      (ne_vertex_of_mem_triangleInterior hP hx₂)).mpr ⟨hx₂, heq⟩
    have hmin1 := isUniqueMin_of_grad_eq_zero hu (ne_vertex_of_mem_triangleInterior hP hx₁) hgrad1
    have hmin2 := isUniqueMin_of_grad_eq_zero hu (ne_vertex_of_mem_triangleInterior hP hx₂) hgrad2
    have hle1 := (hmin1 x₂).1
    have hle2 := (hmin2 x₁).1
    exact ((hmin1 x₂).2 (le_antisymm hle1 hle2)).symm
  · intro u hu
    obtain ⟨x, hx_min⟩ := exists_global_min_weightedPotential P hu
    have hx_ne := global_min_ne_vertex hP hu hx_min
    have hgrad := grad_eq_zero_of_global_min hP hu hx_min
    obtain ⟨hx_int, hu_eq⟩ := (grad_weightedPotential_eq_zero_iff hP hu hx_ne).mp hgrad
    exact ⟨x, hx_int, hu_eq.symm⟩

/-- The Karcher coordinate map `c : Point → Point` defined as the inverse of `invKarcher P`. -/
noncomputable def karcherMap (P : Triangle) : Point → Point :=
  Function.invFunOn (invKarcher P) (triangleInterior P)

lemma karcherMap_leftInvOn {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i))) :
    Set.LeftInvOn (karcherMap P) (invKarcher P) (triangleInterior P) :=
  (invKarcher_bijOn hP).injOn.leftInvOn_invFunOn

lemma karcherMap_rightInvOn {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i))) :
    Set.RightInvOn (karcherMap P) (invKarcher P) weightTriangle :=
  (invKarcher_bijOn hP).surjOn.rightInvOn_invFunOn

lemma karcherMap_coordinates {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i))) :
    KarcherCoordinates P (karcherMap P) := by
  have hbij : Set.BijOn (karcherMap P) weightTriangle (triangleInterior P) :=
    (invKarcher_bijOn hP).symm ⟨karcherMap_rightInvOn hP, karcherMap_leftInvOn hP⟩
  refine ⟨hbij, fun u hu => ?_⟩
  have hcu_int : karcherMap P u ∈ triangleInterior P := hbij.mapsTo hu
  have hinv : invKarcher P (karcherMap P u) = u := karcherMap_rightInvOn hP hu
  have hne := ne_vertex_of_mem_triangleInterior hP hcu_int
  have hgrad := (grad_weightedPotential_eq_zero_iff hP hu hne).mpr ⟨hcu_int, hinv.symm⟩
  exact isUniqueMin_of_grad_eq_zero hu hne hgrad


/-! ### Section 5: C¹ regularity, implicit differentiation, and Inverse Function Theorem -/

lemma continuous_height : Continuous height := by
  unfold height; simp_rw [Fin.sum_univ_two]; fun_prop

lemma continuous_klein : Continuous klein := by
  unfold klein
  exact (continuous_height.inv₀ height_ne_zero).smul continuous_id

lemma isOpen_triangleInterior (P : Triangle) : IsOpen (triangleInterior P) :=
  isOpen_interior.preimage continuous_klein

lemma isOpen_weightTriangle : IsOpen weightTriangle := by
  have h : weightTriangle =
      ((fun u : Point => u 0) ⁻¹' Set.Ioi 0) ∩
      ((fun u : Point => u 1) ⁻¹' Set.Ioi 0) ∩
      ((fun u : Point => u 0 + u 1) ⁻¹' Set.Iio 1) := by
    ext u; simp [weightTriangle, and_assoc]
  rw [h]
  have hc0 : Continuous (fun u : Point => u 0) := by fun_prop
  have hc1 : Continuous (fun u : Point => u 1) := by fun_prop
  exact ((isOpen_Ioi.preimage hc0).inter (isOpen_Ioi.preimage hc1)).inter
    (isOpen_Iio.preimage (hc0.add hc1))

lemma contDiff_coord (k : Fin 2) : ContDiff ℝ 1 (fun x : Point => x k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff

lemma contDiff_height : ContDiff ℝ 1 height := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hinner : ContDiffAt ℝ 1 (fun y : Point => 1 + (y 0) ^ 2 + (y 1) ^ 2) x :=
    ((contDiffAt_const.add ((contDiff_coord 0).contDiffAt.pow 2)).add
      ((contDiff_coord 1).contDiffAt.pow 2))
  have hne : 1 + (x 0) ^ 2 + (x 1) ^ 2 ≠ 0 := by positivity
  have hfun : height = fun y : Point => Real.sqrt (1 + (y 0) ^ 2 + (y 1) ^ 2) := by
    ext y; unfold height; rw [Fin.sum_univ_two]; ring_nf
  rw [hfun]
  exact hinner.sqrt hne

lemma contDiff_klein : ContDiff ℝ 1 klein := by
  unfold klein
  exact (contDiff_height.inv height_ne_zero).smul contDiff_id

lemma contDiff_coshDistance (p : Point) : ContDiff ℝ 1 (fun x : Point => coshDistance x p) := by
  have hfun : (fun x : Point => coshDistance x p) =
      fun x => height x * height p - (x 0 * p 0 + x 1 * p 1) := by
    ext x; exact coshDistance_def' x p
  rw [hfun]
  exact (contDiff_height.mul contDiff_const).sub
    (((contDiff_coord 0).mul contDiff_const).add ((contDiff_coord 1).mul contDiff_const))

lemma contDiffAt_potentialSlope {q : ℝ} (hq : 1 < q) : ContDiffAt ℝ 1 potentialSlope q := by
  have hq2 : q ^ 2 - 1 ≠ 0 := by nlinarith
  have hs_ne : Real.sqrt (q ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hsqrt : ContDiffAt ℝ 1 (fun t : ℝ => Real.sqrt (t ^ 2 - 1)) q :=
    ((contDiffAt_id.pow 2).sub contDiffAt_const).sqrt hq2
  have harg : ContDiffAt ℝ 1 (fun t : ℝ => t + Real.sqrt (t ^ 2 - 1)) q :=
    contDiffAt_id.add hsqrt
  have harg_ne : q + Real.sqrt (q ^ 2 - 1) ≠ 0 := by
    have := Real.sqrt_nonneg (q ^ 2 - 1); linarith
  have harc : ContDiffAt ℝ 1 Real.arcosh q := by
    change ContDiffAt ℝ 1 (fun t => Real.log (t + Real.sqrt (t ^ 2 - 1))) q
    exact harg.log harg_ne
  exact harc.div hsqrt hs_ne

lemma contDiff_kleinBary (P : Triangle) (i : Fin 3) : ContDiff ℝ 1 (fun y => kleinBary P y i) := by
  have h0 : ContDiff ℝ 1 (kleinBary0 P) := by
    unfold kleinBary0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact (contDiff_const.mul ((contDiff_coord 0).sub contDiff_const)).add
      (contDiff_const.mul ((contDiff_coord 1).sub contDiff_const))
  have h1 : ContDiff ℝ 1 (kleinBary1 P) := by
    unfold kleinBary1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact (contDiff_const.mul ((contDiff_coord 0).sub contDiff_const)).add
      (contDiff_const.mul ((contDiff_coord 1).sub contDiff_const))
  fin_cases i
  · exact h0
  · exact h1
  · exact (contDiff_const.sub h0).sub h1

lemma contDiffAt_rawWeight {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i)))
    {x : Point} (hx : x ∈ triangleInterior P) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun y => rawWeight P y i) x := by
  unfold rawWeight
  have hnum : ContDiffAt ℝ 1 (fun y => kleinBary P (klein y) i) x :=
    (contDiff_kleinBary P i).contDiffAt.comp x contDiff_klein.contDiffAt
  have hq : 1 < coshDistance x (P i) :=
    one_lt_coshDistance_of_ne (ne_vertex_of_mem_triangleInterior hP hx i)
  have hps : ContDiffAt ℝ 1 (fun y => potentialSlope (coshDistance y (P i))) x :=
    show ContDiffAt ℝ 1 (potentialSlope ∘ fun y => coshDistance y (P i)) x from
      (contDiffAt_potentialSlope hq).comp x (contDiff_coshDistance (P i)).contDiffAt
  have hden : ContDiffAt ℝ 1 (fun y => potentialSlope (coshDistance y (P i)) * height (P i)) x :=
    hps.mul contDiffAt_const
  have hden_ne : potentialSlope (coshDistance x (P i)) * height (P i) ≠ 0 :=
    mul_ne_zero (potentialSlope_pos hq).ne' (height_ne_zero (P i))
  exact hnum.div hden hden_ne

lemma contDiffAt_invKarcher {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i)))
    {x : Point} (hx : x ∈ triangleInterior P) :
    ContDiffAt ℝ 1 (invKarcher P) x := by
  have htot : ContDiffAt ℝ 1 (totalRawWeight P) x := by
    unfold totalRawWeight
    simp_rw [Fin.sum_univ_three]
    exact ((contDiffAt_rawWeight hP hx 0).add (contDiffAt_rawWeight hP hx 1)).add
      (contDiffAt_rawWeight hP hx 2)
  have htot_ne : totalRawWeight P x ≠ 0 := (totalRawWeight_pos hP hx).ne'
  have hc0 : ContDiffAt ℝ 1 (fun y => rawWeight P y 0 / totalRawWeight P y) x :=
    (contDiffAt_rawWeight hP hx 0).div htot htot_ne
  have hc1 : ContDiffAt ℝ 1 (fun y => rawWeight P y 1 / totalRawWeight P y) x :=
    (contDiffAt_rawWeight hP hx 1).div htot htot_ne
  have hpi : ContDiffAt ℝ 1
      (fun y => ![rawWeight P y 0 / totalRawWeight P y, rawWeight P y 1 / totalRawWeight P y]) x := by
    rw [contDiffAt_pi]
    intro k; fin_cases k
    · simpa using hc0
    · simpa using hc1
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp x hpi

lemma contDiffOn_invKarcher {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i))) :
    ContDiffOn ℝ 1 (invKarcher P) (triangleInterior P) :=
  fun _ hx => (contDiffAt_invKarcher hP hx).contDiffWithinAt

/-- Directional derivative of `height` along coordinate axis `j`. -/
lemma hasDerivAt_height_axis (x : Point) (j : Fin 2) :
    HasDerivAt (fun t : ℝ => height (x + t • EuclideanSpace.single j (1 : ℝ))) (x j / height x) 0 := by
  have hinner : HasDerivAt (fun t : ℝ => 1 + ((x + t • EuclideanSpace.single j (1 : ℝ)) 0) ^ 2 +
      ((x + t • EuclideanSpace.single j (1 : ℝ)) 1) ^ 2) (2 * x j) 0 := by
    fin_cases j
    · have hd1 : HasDerivAt (fun t : ℝ => 1 + (x 0 + t) ^ 2 + (x 1) ^ 2) (2 * x 0) 0 :=
        (((((hasDerivAt_id (0 : ℝ)).const_add (x 0)).pow 2).const_add 1).add_const ((x 1) ^ 2)).congr_deriv
          (by simp only [id_eq]; ring)
      convert hd1 using 1
      · ext t; simp [PiLp.add_apply, PiLp.smul_apply]
      · rfl
    · have hd1 : HasDerivAt (fun t : ℝ => 1 + (x 0) ^ 2 + (x 1 + t) ^ 2) (2 * x 1) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add (x 1)).pow 2).const_add (1 + (x 0) ^ 2)).congr_deriv
          (by simp only [id_eq]; ring)
      convert hd1 using 1
      · ext t; simp [PiLp.add_apply, PiLp.smul_apply]
      · rfl
  have hne : 1 + ((x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 0) ^ 2 +
      ((x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 1) ^ 2 ≠ 0 := by
    simp; positivity
  have hcomp := HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_sqrt hne) hinner
  have hfn : (Real.sqrt ∘ fun t : ℝ => 1 + ((x + t • EuclideanSpace.single j (1 : ℝ)) 0) ^ 2 +
      ((x + t • EuclideanSpace.single j (1 : ℝ)) 1) ^ 2) =
      fun t : ℝ => height (x + t • EuclideanSpace.single j (1 : ℝ)) := by
    ext t; simp [height, Fin.sum_univ_two, add_assoc]
  rw [hfn] at hcomp
  refine hcomp.congr_deriv ?_
  have hval : Real.sqrt (1 + ((x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 0) ^ 2 +
      ((x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 1) ^ 2) = height x := by
    simp [height, Fin.sum_univ_two, add_assoc]
  rw [hval]
  have hx_ne : height x ≠ 0 := height_ne_zero x
  field_simp

/-- Directional derivative of `coshDistance · p` along coordinate axis `j`. -/
lemma hasDerivAt_coshDistance_axis (x p : Point) (j : Fin 2) :
    HasDerivAt (fun t : ℝ => coshDistance (x + t • EuclideanSpace.single j (1 : ℝ)) p)
      (coshGradient x p j) 0 := by
  have hfn : (fun t : ℝ => coshDistance (x + t • EuclideanSpace.single j (1 : ℝ)) p) =
      fun t => height (x + t • EuclideanSpace.single j (1 : ℝ)) * height p -
        ((x 0 * p 0 + x 1 * p 1) + t * p j) := by
    ext t
    rw [coshDistance_def']
    fin_cases j <;> simp [PiLp.add_apply, PiLp.smul_apply] <;> ring
  rw [hfn]
  have h1 := (hasDerivAt_height_axis x j).mul_const (height p)
  have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const (p j)).const_add (x 0 * p 0 + x 1 * p 1)
  refine (h1.sub h2).congr_deriv ?_
  unfold coshGradient; ring

/-- Directional derivative of `coshGradient · p k` along coordinate axis `j`. -/
lemma hasDerivAt_coshGradient_axis (x p : Point) (k j : Fin 2) :
    HasDerivAt (fun t : ℝ => coshGradient (x + t • EuclideanSpace.single j (1 : ℝ)) p k)
      ((height p / height x) * metricMatrix x k j) 0 := by
  have hcoord : HasDerivAt (fun t : ℝ => (x + t • EuclideanSpace.single j (1 : ℝ)) k)
      (if k = j then 1 else 0) 0 := by
    fin_cases k <;> fin_cases j <;> simp [PiLp.add_apply, PiLp.smul_apply]
    · exact (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    · exact hasDerivAt_const (0 : ℝ) (x 0)
    · exact hasDerivAt_const (0 : ℝ) (x 1)
    · exact (hasDerivAt_id (0 : ℝ)).const_add (x 1)
  have hnum : HasDerivAt (fun t : ℝ => height p * (x + t • EuclideanSpace.single j (1 : ℝ)) k)
      (height p * (if k = j then 1 else 0)) 0 := hcoord.const_mul (height p)
  have hden : HasDerivAt (fun t : ℝ => height (x + t • EuclideanSpace.single j (1 : ℝ)))
      (x j / height x) 0 := hasDerivAt_height_axis x j
  have hdiv := (hnum.div hden (by simpa using height_ne_zero x)).sub_const (p k)
  refine hdiv.congr_deriv ?_
  simp only [zero_smul, add_zero, metricMatrix]
  have hx_ne : height x ≠ 0 := height_ne_zero x
  have hx2_ne : height x ^ 2 ≠ 0 := pow_ne_zero 2 hx_ne
  field_simp

/-- Implicit differentiation identity: `weightColumns P x * derivativeMatrix (invKarcher P) x = -H`. -/
lemma weightColumns_mul_deriv_invKarcher {P : Triangle}
    (hP : AffineIndependent ℝ (fun i => klein (P i))) {x : Point}
    (hx : x ∈ triangleInterior P) :
    weightColumns P x * derivativeMatrix (invKarcher P) x =
      -(∑ i : Fin 3, weight (invKarcher P x) i • vertexHessian x (P i)) := by
  ext k j
  have hdiff_inv : DifferentiableAt ℝ (invKarcher P) x :=
    (contDiffAt_invKarcher hP hx).differentiableAt (by norm_num)
  have haxis : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))
    simpa using h1.const_add x
  have hinv_axis : HasDerivAt (fun t : ℝ => invKarcher P (x + t • EuclideanSpace.single j (1 : ℝ)))
      (fderiv ℝ (invKarcher P) x (EuclideanSpace.single j (1 : ℝ))) 0 := by
    have hf : HasFDerivAt (invKarcher P) (fderiv ℝ (invKarcher P) x)
        (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
      simpa using hdiff_inv.hasFDerivAt
    exact hf.comp_hasDerivAt (0 : ℝ) haxis
  have hinv_coord : ∀ a : Fin 2,
      HasDerivAt (fun t : ℝ => invKarcher P (x + t • EuclideanSpace.single j (1 : ℝ)) a)
        (derivativeMatrix (invKarcher P) x a j) 0 := by
    intro a
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hinv_axis
  let dw : Fin 3 → ℝ :=
    ![derivativeMatrix (invKarcher P) x 0 j,
      derivativeMatrix (invKarcher P) x 1 j,
      -(derivativeMatrix (invKarcher P) x 0 j + derivativeMatrix (invKarcher P) x 1 j)]
  have hw_deriv : ∀ i : Fin 3,
      HasDerivAt (fun t : ℝ => weight (invKarcher P (x + t • EuclideanSpace.single j (1 : ℝ))) i)
        (dw i) 0 := by
    intro i; fin_cases i
    · simpa [weight, dw] using hinv_coord 0
    · simpa [weight, dw] using hinv_coord 1
    · change HasDerivAt (fun t : ℝ => 1 - invKarcher P (x + t • EuclideanSpace.single j (1 : ℝ)) 0 -
          invKarcher P (x + t • EuclideanSpace.single j (1 : ℝ)) 1)
        (-(derivativeMatrix (invKarcher P) x 0 j + derivativeMatrix (invKarcher P) x 1 j)) 0
      have hd := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hinv_coord 0)).sub (hinv_coord 1)
      exact hd.congr_deriv (by ring)
  have hsc_deriv : ∀ i : Fin 3,
      HasDerivAt (fun t : ℝ => potentialSlope (coshDistance (x + t • EuclideanSpace.single j (1 : ℝ)) (P i)) *
          coshGradient (x + t • EuclideanSpace.single j (1 : ℝ)) (P i) k)
        (vertexHessian x (P i) k j) 0 := by
    intro i
    have hq : 1 < coshDistance x (P i) :=
      one_lt_coshDistance_of_ne (ne_vertex_of_mem_triangleInterior hP hx i)
    have hs : HasDerivAt (fun t : ℝ => potentialSlope (coshDistance (x + t • EuclideanSpace.single j (1 : ℝ)) (P i)))
        (potentialCurvature (coshDistance x (P i)) * coshGradient x (P i) j) 0 := by
      have hc := HasDerivAt.comp (0 : ℝ)
        (hasDerivAt_potentialSlope (by simpa using hq)) (hasDerivAt_coshDistance_axis x (P i) j)
      simpa only [Function.comp_def, zero_smul, add_zero] using hc
    have hmul := hs.fun_mul (hasDerivAt_coshGradient_axis x (P i) k j)
    refine hmul.congr_deriv ?_
    simp only [zero_smul, add_zero, vertexHessian]
    ring
  have hterm_deriv : ∀ i : Fin 3,
      HasDerivAt (fun t : ℝ => weight (invKarcher P (x + t • EuclideanSpace.single j (1 : ℝ))) i *
          (potentialSlope (coshDistance (x + t • EuclideanSpace.single j (1 : ℝ)) (P i)) *
            coshGradient (x + t • EuclideanSpace.single j (1 : ℝ)) (P i) k))
        (dw i * (potentialSlope (coshDistance x (P i)) * coshGradient x (P i) k) +
          weight (invKarcher P x) i * vertexHessian x (P i) k j) 0 := by
    intro i
    have hm := (hw_deriv i).fun_mul (hsc_deriv i)
    simpa only [zero_smul, add_zero] using hm
  have hsum_deriv := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm_deriv i)
  have hev_zero : (fun t : ℝ => ∑ i : Fin 3,
      weight (invKarcher P (x + t • EuclideanSpace.single j (1 : ℝ))) i *
        (potentialSlope (coshDistance (x + t • EuclideanSpace.single j (1 : ℝ)) (P i)) *
          coshGradient (x + t • EuclideanSpace.single j (1 : ℝ)) (P i) k)) =ᶠ[nhds (0 : ℝ)] 0 := by
    have hmem : (fun t : ℝ => x + t • EuclideanSpace.single j (1 : ℝ)) ⁻¹' triangleInterior P ∈ nhds (0 : ℝ) :=
      haxis.continuousAt.preimage_mem_nhds ((isOpen_triangleInterior P).mem_nhds (by simpa using hx))
    filter_upwards [hmem] with t ht
    have hgrad := (grad_weightedPotential_eq_zero_iff hP (invKarcher_mem_weightTriangle hP ht)
      (ne_vertex_of_mem_triangleInterior hP ht)).mpr ⟨ht, rfl⟩ k
    simp only [Pi.zero_apply]
    convert hgrad using 2 with i
    ring
  have hzero : HasDerivAt (fun t : ℝ => ∑ i : Fin 3,
      weight (invKarcher P (x + t • EuclideanSpace.single j (1 : ℝ))) i *
        (potentialSlope (coshDistance (x + t • EuclideanSpace.single j (1 : ℝ)) (P i)) *
          coshGradient (x + t • EuclideanSpace.single j (1 : ℝ)) (P i) k)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_zero
  have heq := hsum_deriv.unique hzero
  simp only [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two, weightColumns,
    Fin.castSucc_zero, Fin.castSucc_one, Matrix.neg_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, dw, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at heq ⊢
  linarith

/-- Key algebraic identity linking `height p / height x` and `coshDistance x p`. -/
lemma height_div_sub_coshDistance (x p : Point) :
    height p / height x - coshDistance x p =
      -(x 0 * coshGradient x p 0 + x 1 * coshGradient x p 1) := by
  rw [coshDistance_def']
  unfold coshGradient
  have hx : height x ≠ 0 := height_ne_zero x
  have hsq : height x ^ 2 = 1 + (x 0) ^ 2 + (x 1) ^ 2 := height_sq x
  field_simp
  linear_combination -height p * hsq

/-- At a critical point `u = invKarcher P x`, the Hessian `H(u, x)` satisfies `v^T H v ≥ v^T g(x) v`. -/
lemma hessian_quad_ge_metric {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i)))
    {x : Point} (hx : x ∈ triangleInterior P) (v : Point) :
    ∑ a : Fin 2, ∑ b : Fin 2, v a * (∑ i : Fin 3, weight (invKarcher P x) i • vertexHessian x (P i)) a b * v b ≥
      ∑ a : Fin 2, ∑ b : Fin 2, v a * metricMatrix x a b * v b := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hnorm_pos : 0 < ∑ a : Fin 2, ∑ b : Fin 2, v a * metricMatrix x a b * v b :=
      metricMatrix_quad_pos x v hv0
    let s : ℝ := Real.sqrt (∑ a : Fin 2, ∑ b : Fin 2, v a * metricMatrix x a b * v b)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hnorm_pos
    let w : Point := s⁻¹ • v
    have hw : ∑ a : Fin 2, ∑ b : Fin 2, w a * metricMatrix x a b * w b = 1 := by
      have hfact : ∑ a : Fin 2, ∑ b : Fin 2, w a * metricMatrix x a b * w b =
          (s ^ 2)⁻¹ * ∑ a : Fin 2, ∑ b : Fin 2, v a * metricMatrix x a b * v b := by
        simp only [w, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two]
        field_simp
      rw [hfact, Real.sq_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
    have hu : invKarcher P x ∈ weightTriangle := invKarcher_mem_weightTriangle hP hx
    have hgrad := (grad_weightedPotential_eq_zero_iff hP hu
      (ne_vertex_of_mem_triangleInterior hP hx)).mpr ⟨hx, rfl⟩
    have hvertex_ge : ∀ i : Fin 3,
        1 ≤ potentialCurvature (coshDistance x (P i)) *
              (coshGradient x (P i) 0 * w 0 + coshGradient x (P i) 1 * w 1) ^ 2 +
            potentialSlope (coshDistance x (P i)) * coshDistance x (P i) := by
      intro i
      set q := coshDistance x (P i)
      set b := coshGradient x (P i) 0 * w 0 + coshGradient x (P i) 1 * w 1
      have hq : 1 < q := one_lt_coshDistance_of_ne (ne_vertex_of_mem_triangleInterior hP hx i)
      have hdisc : 1 ≤ q ^ 2 - b ^ 2 := coshDistance_geo_disc x w (P i) hw
      have hcurv : potentialCurvature q < 0 := potentialCurvature_neg hq
      have hid : potentialCurvature q * (q ^ 2 - 1) + potentialSlope q * q = 1 := by
        unfold potentialCurvature potentialSlope
        have hq2 : 0 < q ^ 2 - 1 := by nlinarith
        have hsq : Real.sqrt (q ^ 2 - 1) ^ 2 = q ^ 2 - 1 := Real.sq_sqrt hq2.le
        have h3 : Real.sqrt (q ^ 2 - 1) ^ 3 = (q ^ 2 - 1) * Real.sqrt (q ^ 2 - 1) := by
          rw [pow_succ, hsq]
        rw [h3]
        have hsne : Real.sqrt (q ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hq2).ne'
        have hq2ne : q ^ 2 - 1 ≠ 0 := hq2.ne'
        field_simp; ring
      nlinarith
    have hdiff_zero : ∑ i : Fin 3, weight (invKarcher P x) i * potentialSlope (coshDistance x (P i)) *
        (height (P i) / height x - coshDistance x (P i)) = 0 := by
      simp_rw [height_div_sub_coshDistance]
      have hsplit : ∑ i : Fin 3, weight (invKarcher P x) i * potentialSlope (coshDistance x (P i)) *
          -(x 0 * coshGradient x (P i) 0 + x 1 * coshGradient x (P i) 1) =
        -(x 0 * ∑ i : Fin 3, weight (invKarcher P x) i * potentialSlope (coshDistance x (P i)) *
            coshGradient x (P i) 0) -
        (x 1 * ∑ i : Fin 3, weight (invKarcher P x) i * potentialSlope (coshDistance x (P i)) *
            coshGradient x (P i) 1) := by
        simp only [Fin.sum_univ_three]; ring
      rw [hsplit, hgrad 0, hgrad 1]; ring
    have hwHw : ∑ a : Fin 2, ∑ b : Fin 2,
        w a * (∑ i : Fin 3, weight (invKarcher P x) i • vertexHessian x (P i)) a b * w b =
      ∑ i : Fin 3, weight (invKarcher P x) i *
        (potentialCurvature (coshDistance x (P i)) *
            (coshGradient x (P i) 0 * w 0 + coshGradient x (P i) 1 * w 1) ^ 2 +
          potentialSlope (coshDistance x (P i)) * (height (P i) / height x)) := by
      have hswap : ∀ i : Fin 3,
          ∑ a : Fin 2, ∑ b : Fin 2, w a * vertexHessian x (P i) a b * w b =
          potentialCurvature (coshDistance x (P i)) *
            (coshGradient x (P i) 0 * w 0 + coshGradient x (P i) 1 * w 1) ^ 2 +
          potentialSlope (coshDistance x (P i)) * (height (P i) / height x) *
            (∑ a : Fin 2, ∑ b : Fin 2, w a * metricMatrix x a b * w b) := by
        intro i
        simp only [Fin.sum_univ_two, vertexHessian]; ring
      have h1 : ∑ a : Fin 2, ∑ b : Fin 2,
          w a * (∑ i : Fin 3, weight (invKarcher P x) i • vertexHessian x (P i)) a b * w b =
        ∑ i : Fin 3, weight (invKarcher P x) i *
          (∑ a : Fin 2, ∑ b : Fin 2, w a * vertexHessian x (P i) a b * w b) := by
        simp only [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul]; ring
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hswap i, hw, mul_one]
    have hwHw_ge : 1 ≤ ∑ a : Fin 2, ∑ b : Fin 2,
        w a * (∑ i : Fin 3, weight (invKarcher P x) i • vertexHessian x (P i)) a b * w b := by
      rw [hwHw]
      have hsub : (∑ i : Fin 3, weight (invKarcher P x) i *
          (potentialCurvature (coshDistance x (P i)) *
              (coshGradient x (P i) 0 * w 0 + coshGradient x (P i) 1 * w 1) ^ 2 +
            potentialSlope (coshDistance x (P i)) * (height (P i) / height x))) -
          (∑ i : Fin 3, weight (invKarcher P x) i *
            (potentialCurvature (coshDistance x (P i)) *
                (coshGradient x (P i) 0 * w 0 + coshGradient x (P i) 1 * w 1) ^ 2 +
              potentialSlope (coshDistance x (P i)) * coshDistance x (P i))) =
          ∑ i : Fin 3, weight (invKarcher P x) i * potentialSlope (coshDistance x (P i)) *
            (height (P i) / height x - coshDistance x (P i)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hge1 : 1 ≤ ∑ i : Fin 3, weight (invKarcher P x) i *
          (potentialCurvature (coshDistance x (P i)) *
              (coshGradient x (P i) 0 * w 0 + coshGradient x (P i) 1 * w 1) ^ 2 +
            potentialSlope (coshDistance x (P i)) * coshDistance x (P i)) := by
        calc (1 : ℝ) = ∑ i : Fin 3, weight (invKarcher P x) i * 1 := by
              simp only [mul_one, weight_sum]
          _ ≤ _ := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hvertex_ge i) (weight_pos_of_mem_weightTriangle hu i).le
      linarith
    have hscale : ∑ a : Fin 2, ∑ b : Fin 2,
        v a * (∑ i : Fin 3, weight (invKarcher P x) i • vertexHessian x (P i)) a b * v b =
      s ^ 2 * ∑ a : Fin 2, ∑ b : Fin 2,
        w a * (∑ i : Fin 3, weight (invKarcher P x) i • vertexHessian x (P i)) a b * w b := by
      simp only [w, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      have hsne : s ≠ 0 := hs_pos.ne'
      field_simp
    have hs2 : s ^ 2 = ∑ a : Fin 2, ∑ b : Fin 2, v a * metricMatrix x a b * v b :=
      Real.sq_sqrt hnorm_pos.le
    nlinarith

lemma hessian_det_ne_zero {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i)))
    {x : Point} (hx : x ∈ triangleInterior P) :
    (∑ i : Fin 3, weight (invKarcher P x) i • vertexHessian x (P i)).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let vp : Point := (WithLp.equiv 2 (Fin 2 → ℝ)).symm v
  have hvp_ne : vp ≠ 0 := by
    intro h0; apply hv_ne
    ext k; exact congr_fun (congr_arg (WithLp.equiv 2 (Fin 2 → ℝ)) h0) k
  have hpos := metricMatrix_quad_pos x vp hvp_ne
  have hge := hessian_quad_ge_metric hP hx vp
  have hzero : ∑ a : Fin 2, ∑ b : Fin 2,
      vp a * (∑ i : Fin 3, weight (invKarcher P x) i • vertexHessian x (P i)) a b * vp b = 0 := by
    have h0 := congr_fun hv0 0
    have h1 := congr_fun hv0 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h0 h1
    simp only [Fin.sum_univ_two, vp, WithLp.equiv_symm_apply]
    linear_combination v 0 * h0 + v 1 * h1
  linarith

lemma deriv_invKarcher_det_ne_zero {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i)))
    {x : Point} (hx : x ∈ triangleInterior P) :
    (derivativeMatrix (invKarcher P) x).det ≠ 0 := by
  have hmul := weightColumns_mul_deriv_invKarcher hP hx
  have hdet := congr_arg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_neg] at hdet
  simp only [Fintype.card_fin, neg_one_sq, one_mul] at hdet
  intro h0
  rw [h0, mul_zero] at hdet
  exact hessian_det_ne_zero hP hx hdet.symm

lemma weightColumns_det_ne_zero {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i)))
    {x : Point} (hx : x ∈ triangleInterior P) :
    (weightColumns P x).det ≠ 0 := by
  have hmul := weightColumns_mul_deriv_invKarcher hP hx
  have hdet := congr_arg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_neg] at hdet
  simp only [Fintype.card_fin, neg_one_sq, one_mul] at hdet
  intro h0
  rw [h0, zero_mul] at hdet
  exact hessian_det_ne_zero hP hx hdet.symm

/-- Bridge between `fderiv` on `Point` and `derivativeMatrix`. -/
lemma fderiv_apply_eq_mulVec (f : Point → Point) (x v : Point) (i : Fin 2) :
    fderiv ℝ f x v i = (derivativeMatrix f x *ᵥ fun j => v j) i := by
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext k; fin_cases k <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, derivativeMatrix]
  ring

lemma derivativeMatrix_comp {f g : Point → Point} {x : Point}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    derivativeMatrix (f ∘ g) x = derivativeMatrix f (g x) * derivativeMatrix g x := by
  ext i j
  simp only [derivativeMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  rw [fderiv_comp x hf hg, ContinuousLinearMap.comp_apply, fderiv_apply_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, derivativeMatrix]

lemma derivativeMatrix_id (x : Point) : derivativeMatrix id x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [derivativeMatrix]

lemma fderiv_isUnit_of_det_ne_zero {f : Point → Point} {x : Point}
    (hdet : (derivativeMatrix f x).det ≠ 0) :
    ∃ L : Point ≃L[ℝ] Point, (L : Point →L[ℝ] Point) = fderiv ℝ f x := by
  have hinj : Function.Injective (fderiv ℝ f x) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hmv : derivativeMatrix f x *ᵥ (fun j => v j) = 0 := by
      ext i
      rw [← fderiv_apply_eq_mulVec, hv]; rfl
    have hunit : IsUnit (derivativeMatrix f x).det := isUnit_iff_ne_zero.mpr hdet
    have hv0 : (fun j => v j) = 0 := by
      have := congr_arg ((derivativeMatrix f x)⁻¹ *ᵥ ·) hmv
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    ext k; exact congr_fun hv0 k
  have hsurj : Function.Surjective (fderiv ℝ f x) :=
    LinearMap.surjective_of_injective hinj
  let e : Point ≃ₗ[ℝ] Point := LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap ⟨hinj, hsurj⟩
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  ext v; rfl

/-- `karcherMap P` is `C¹` on `weightTriangle` via the Inverse Function Theorem applied to `invKarcher P`. -/
lemma contDiffAt_karcherMap {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i)))
    {u : Point} (hu : u ∈ weightTriangle) :
    ContDiffAt ℝ 1 (karcherMap P) u := by
  set x := karcherMap P u
  have hx : x ∈ triangleInterior P := (karcherMap_coordinates hP).1.mapsTo hu
  have hinv_x : invKarcher P x = u := karcherMap_rightInvOn hP hu
  have hcd : ContDiffAt ℝ 1 (invKarcher P) x := contDiffAt_invKarcher hP hx
  have hdet : (derivativeMatrix (invKarcher P) x).det ≠ 0 := deriv_invKarcher_det_ne_zero hP hx
  obtain ⟨L, hL⟩ := fderiv_isUnit_of_det_ne_zero hdet
  have hfderiv : HasFDerivAt (invKarcher P) (L : Point →L[ℝ] Point) x := by
    rw [hL]; exact (hcd.differentiableAt (by norm_num)).hasFDerivAt
  have hloc_cd : ContDiffAt ℝ 1 (hcd.localInverse hfderiv (by norm_num)) (invKarcher P x) :=
    hcd.to_localInverse hfderiv (by norm_num)
  rw [hinv_x] at hloc_cd
  have hcont_loc : ContinuousAt (hcd.localInverse hfderiv (by norm_num)) u :=
    hloc_cd.continuousAt
  have hloc_u : hcd.localInverse hfderiv (by norm_num) u = x := by
    rw [← hinv_x]
    exact HasStrictFDerivAt.localInverse_apply_image _
  have hev_mem : ∀ᶠ w in nhds u, hcd.localInverse hfderiv (by norm_num) w ∈ triangleInterior P :=
    hcont_loc.preimage_mem_nhds ((isOpen_triangleInterior P).mem_nhds (hloc_u.symm ▸ hx))
  have hev_rinv : ∀ᶠ w in nhds u, invKarcher P (hcd.localInverse hfderiv (by norm_num) w) = w := by
    rw [← hinv_x]
    exact HasStrictFDerivAt.eventually_right_inverse _
  have hev_eq : karcherMap P =ᶠ[nhds u] hcd.localInverse hfderiv (by norm_num) := by
    filter_upwards [hev_mem, hev_rinv] with w hw_int hw_rinv
    calc karcherMap P w
        = karcherMap P (invKarcher P (hcd.localInverse hfderiv (by norm_num) w)) := by rw [hw_rinv]
      _ = hcd.localInverse hfderiv (by norm_num) w := karcherMap_leftInvOn hP hw_int
  exact hloc_cd.congr_of_eventuallyEq hev_eq

lemma contDiffOn_karcherMap {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i))) :
    ContDiffOn ℝ 1 (karcherMap P) weightTriangle :=
  fun _ hu => (contDiffAt_karcherMap hP hu).contDiffWithinAt

/-- Explicit Jacobian formula: `derivativeMatrix (karcherMap P) u = -(H⁻¹ * weightColumns P (c u))`. -/
lemma derivativeMatrix_karcherMap {P : Triangle} (hP : AffineIndependent ℝ (fun i => klein (P i)))
    {u : Point} (hu : u ∈ weightTriangle) :
    derivativeMatrix (karcherMap P) u =
      -((∑ i : Fin 3, weight u i • vertexHessian (karcherMap P u) (P i))⁻¹ *
        weightColumns P (karcherMap P u)) := by
  set x := karcherMap P u
  have hx : x ∈ triangleInterior P := (karcherMap_coordinates hP).1.mapsTo hu
  have hinv_x : invKarcher P x = u := karcherMap_rightInvOn hP hu
  have hdiff_c : DifferentiableAt ℝ (karcherMap P) u :=
    (contDiffAt_karcherMap hP hu).differentiableAt (by norm_num)
  have hdiff_inv : DifferentiableAt ℝ (invKarcher P) x :=
    (contDiffAt_invKarcher hP hx).differentiableAt (by norm_num)
  have hev_id : (invKarcher P ∘ karcherMap P) =ᶠ[nhds u] id := by
    filter_upwards [isOpen_weightTriangle.mem_nhds hu] with w hw
    exact karcherMap_rightInvOn hP hw
  have hfd_eq : fderiv ℝ (invKarcher P ∘ karcherMap P) u = fderiv ℝ id u :=
    hev_id.fderiv_eq
  have hmat_id : derivativeMatrix (invKarcher P) x * derivativeMatrix (karcherMap P) u = 1 := by
    have h1 := derivativeMatrix_comp hdiff_inv hdiff_c
    have h2 : derivativeMatrix (invKarcher P ∘ karcherMap P) u = derivativeMatrix id u := by
      ext i j; simp [derivativeMatrix, hfd_eq]
    rw [h2, derivativeMatrix_id] at h1
    exact h1.symm
  have hwc := weightColumns_mul_deriv_invKarcher hP hx
  rw [hinv_x] at hwc
  set H := ∑ i : Fin 3, weight u i • vertexHessian x (P i)
  have hH_unit : IsUnit H.det := by
    rw [isUnit_iff_ne_zero]
    dsimp only [H]
    rw [← hinv_x]
    exact hessian_det_ne_zero hP hx
  have hHc : H * derivativeMatrix (karcherMap P) u = -weightColumns P x := by
    have hneg : H = -(weightColumns P x * derivativeMatrix (invKarcher P) x) := by
      rw [hwc, neg_neg]
    rw [hneg, neg_mul, Matrix.mul_assoc, hmat_id, Matrix.mul_one]
  calc derivativeMatrix (karcherMap P) u
      = 1 * derivativeMatrix (karcherMap P) u := (Matrix.one_mul _).symm
    _ = (H⁻¹ * H) * derivativeMatrix (karcherMap P) u := by rw [Matrix.nonsing_inv_mul _ hH_unit]
    _ = H⁻¹ * (H * derivativeMatrix (karcherMap P) u) := Matrix.mul_assoc _ _ _
    _ = H⁻¹ * (-weightColumns P x) := by rw [hHc]
    _ = -(H⁻¹ * weightColumns P x) := Matrix.mul_neg _ _


/-! ### Section 6: Dirichlet energy change of variables and final theorem -/

lemma det_fderiv_eq_det_derivativeMatrix (f : Point → Point) (u : Point) :
    (fderiv ℝ f u).det = (derivativeMatrix f u).det := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (fderiv ℝ f u).toLinearMap = derivativeMatrix f u := by
    ext i j
    simp [LinearMap.toMatrix_apply, b, derivativeMatrix]
  rw [← hmat, LinearMap.det_toMatrix]

lemma main_proof {P Q : Triangle}
    (hP : AffineIndependent ℝ (fun i => klein (P i)))
    (hQ : AffineIndependent ℝ (fun i => klein (Q i))) :
    ∃ c d f : Point → Point,
      KarcherCoordinates P c ∧ KarcherCoordinates Q d ∧
      ContDiffOn ℝ 1 c weightTriangle ∧ ContDiffOn ℝ 1 d weightTriangle ∧
      ContDiffOn ℝ 1 f (triangleInterior P) ∧
      (∀ u ∈ weightTriangle, f (c u) = d u) ∧
      dirichletEnergy P f = weightEnergy P Q c d := by
  let c : Point → Point := karcherMap P
  let d : Point → Point := karcherMap Q
  let f : Point → Point := d ∘ invKarcher P
  have hc_coord : KarcherCoordinates P c := karcherMap_coordinates hP
  have hd_coord : KarcherCoordinates Q d := karcherMap_coordinates hQ
  have hc_cd : ContDiffOn ℝ 1 c weightTriangle := contDiffOn_karcherMap hP
  have hd_cd : ContDiffOn ℝ 1 d weightTriangle := contDiffOn_karcherMap hQ
  have hf_cd : ContDiffOn ℝ 1 f (triangleInterior P) :=
    hd_cd.comp (contDiffOn_invKarcher hP) (fun _ hx => invKarcher_mem_weightTriangle hP hx)
  have hfc : ∀ u ∈ weightTriangle, f (c u) = d u := by
    intro u hu
    simp only [f, Function.comp_apply, c, karcherMap_rightInvOn hP hu]
  refine ⟨c, d, f, hc_coord, hd_coord, hc_cd, hd_cd, hf_cd, hfc, ?_⟩
  unfold dirichletEnergy weightEnergy
  congr 1
  -- Apply change of variables `x = c u` on `c '' weightTriangle = triangleInterior P`
  rw [← hc_coord.1.image_eq]
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    isOpen_weightTriangle.measurableSet
    (fun u hu => ((contDiffAt_karcherMap hP hu).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
    hc_coord.1.injOn]
  refine MeasureTheory.setIntegral_congr_fun isOpen_weightTriangle.measurableSet fun u hu => ?_
  set x := c u
  set y := d u
  have hx : x ∈ triangleInterior P := hc_coord.1.mapsTo hu
  have hinv_x : invKarcher P x = u := karcherMap_rightInvOn hP hu
  have hfx : f x = y := hfc u hu
  set g := metricMatrix x
  set g' := metricMatrix y
  set HP := ∑ i : Fin 3, weight u i • vertexHessian x (P i)
  set JP := HP⁻¹ * weightColumns P x
  set HQ := ∑ i : Fin 3, weight u i • vertexHessian y (Q i)
  set JQ := HQ⁻¹ * weightColumns Q y
  set G := weightMetric P u x
  set G' := weightMetric Q u y
  -- Jacobian formulas
  have hDc : derivativeMatrix c u = -JP := derivativeMatrix_karcherMap hP hu
  have hDd : derivativeMatrix d u = -JQ := derivativeMatrix_karcherMap hQ hu
  have hHP_det : HP.det ≠ 0 := by
    dsimp only [HP]; rw [← hinv_x]; exact hessian_det_ne_zero hP hx
  have hHP_unit : IsUnit HP.det := isUnit_iff_ne_zero.mpr hHP_det
  have hWC_det : (weightColumns P x).det ≠ 0 := weightColumns_det_ne_zero hP hx
  have hJP_det : JP.det ≠ 0 := by
    dsimp only [JP]
    rw [Matrix.det_mul, Matrix.det_nonsing_inv]
    exact mul_ne_zero (by rw [Ring.inverse_eq_inv']; exact inv_ne_zero hHP_det) hWC_det
  have hJP_unit : IsUnit JP.det := isUnit_iff_ne_zero.mpr hJP_det
  have hJPt_unit : IsUnit (JP.transpose).det := by
    rw [Matrix.det_transpose]; exact hJP_unit
  have hg_det_pos : 0 < g.det := metricMatrix_det_pos x
  have hg_unit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg_det_pos.ne'
  -- Compute `derivativeMatrix f x = JQ * JP⁻¹`
  have hdiff_inv : DifferentiableAt ℝ (invKarcher P) x :=
    (contDiffAt_invKarcher hP hx).differentiableAt (by norm_num)
  have hdiff_d : DifferentiableAt ℝ d u :=
    (contDiffAt_karcherMap hQ hu).differentiableAt (by norm_num)
  have hdiff_c : DifferentiableAt ℝ c u :=
    (contDiffAt_karcherMap hP hu).differentiableAt (by norm_num)
  have hev_id : (invKarcher P ∘ c) =ᶠ[nhds u] id := by
    filter_upwards [isOpen_weightTriangle.mem_nhds hu] with w hw
    exact karcherMap_rightInvOn hP hw
  have hmat_id : derivativeMatrix (invKarcher P) x * derivativeMatrix c u = 1 := by
    have h1 := derivativeMatrix_comp hdiff_inv hdiff_c
    have h2 : derivativeMatrix (invKarcher P ∘ c) u = derivativeMatrix id u := by
      ext i j; simp [derivativeMatrix, hev_id.fderiv_eq]
    rw [h2, derivativeMatrix_id] at h1
    exact h1.symm
  have hDinv : derivativeMatrix (invKarcher P) x = -JP⁻¹ := by
    rw [hDc, Matrix.mul_neg] at hmat_id
    have h1 : derivativeMatrix (invKarcher P) x * JP = -1 := by
      calc derivativeMatrix (invKarcher P) x * JP
          = -(-(derivativeMatrix (invKarcher P) x * JP)) := (neg_neg _).symm
        _ = -1 := by rw [hmat_id]
    calc derivativeMatrix (invKarcher P) x
        = derivativeMatrix (invKarcher P) x * 1 := (Matrix.mul_one _).symm
      _ = derivativeMatrix (invKarcher P) x * (JP * JP⁻¹) := by rw [Matrix.mul_nonsing_inv _ hJP_unit]
      _ = (derivativeMatrix (invKarcher P) x * JP) * JP⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (-1) * JP⁻¹ := by rw [h1]
      _ = -JP⁻¹ := by simp
  have hDf : derivativeMatrix f x = JQ * JP⁻¹ := by
    have hcomp := derivativeMatrix_comp (f := d) (g := invKarcher P) (x := x)
      (by simpa [hinv_x] using hdiff_d) hdiff_inv
    rw [hinv_x, hDd, hDinv] at hcomp
    simpa [f] using hcomp
  -- Compute `G⁻¹ = JP⁻¹ * g⁻¹ * (JPᵀ)⁻¹`
  have hG_def : G = JP.transpose * g * JP := rfl
  have hG'_def : G' = JQ.transpose * g' * JQ := rfl
  have hG_inv : G⁻¹ = JP⁻¹ * g⁻¹ * (JP.transpose)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hG_def]
    calc (JP.transpose * g * JP) * (JP⁻¹ * g⁻¹ * (JP.transpose)⁻¹)
        = JP.transpose * g * (JP * JP⁻¹) * g⁻¹ * (JP.transpose)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = JP.transpose * (g * g⁻¹) * (JP.transpose)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hJP_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = JP.transpose * (JP.transpose)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hg_unit, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ hJPt_unit
  -- Trace equality
  have htrace : (G⁻¹ * G').trace = (g⁻¹ * (derivativeMatrix f x).transpose * g' * derivativeMatrix f x).trace := by
    rw [hG_inv, hG'_def]
    have hassoc : JP⁻¹ * g⁻¹ * (JP.transpose)⁻¹ * (JQ.transpose * g' * JQ) =
        JP⁻¹ * (g⁻¹ * (JP.transpose)⁻¹ * JQ.transpose * g' * JQ) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.trace_mul_comm]
    have hprod : g⁻¹ * (JP.transpose)⁻¹ * JQ.transpose * g' * JQ * JP⁻¹ =
        g⁻¹ * (derivativeMatrix f x).transpose * g' * derivativeMatrix f x := by
      rw [hDf, Matrix.transpose_mul (M := JQ) (N := JP⁻¹), ← Matrix.transpose_nonsing_inv JP]
      simp only [Matrix.mul_assoc]
    rw [hprod]
  -- Determinant & Jacobian equality
  have hdet_c : |(fderiv ℝ c u).det| = |JP.det| := by
    rw [det_fderiv_eq_det_derivativeMatrix, hDc, Matrix.det_neg]
    simp only [Fintype.card_fin, neg_one_sq, one_mul]
  have hsqrt_G : Real.sqrt G.det = |JP.det| * Real.sqrt g.det := by
    rw [hG_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hsq : JP.det * g.det * JP.det = JP.det ^ 2 * g.det := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  -- Assemble the integrand equality
  dsimp only
  rw [hfx, smul_eq_mul, hdet_c, ← htrace, hsqrt_G]
  ring

end OMA.S_mo_212113.Proof

theorem OMA.solution : type_of% @OMA.S_mo_212113.main := by
  intro P Q hP hQ
  exact OMA.S_mo_212113.Proof.main_proof hP hQ

