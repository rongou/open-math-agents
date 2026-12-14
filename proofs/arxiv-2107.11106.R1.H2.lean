import OMAReductions.R_arxiv_2107_11106_R1

/-!
# Proof of monotonicity of the minimal travelling-wave speed (arXiv:2107.11106)

We prove that the minimal travelling-wave speed `OMA.S_arxiv_2107_11106.minimalSpeed κ density`
is nondecreasing in the matrix degradation rate `κ > 0` and nonincreasing in the far-field
matrix density `density ∈ [0, 1)`.

Structure of the proof:
1. `TumourInvasion.Engine`: self-contained maximum principle on the real line, Green operator,
   monotone nonlocal iteration (`exists_fixed`), regularity (`fixed_regular`), pointwise barrier
   tests (`waveOp_le_of_super`, `le_waveOp_of_sub`), barrier-to-wave construction
   (`wave_of_barriers`), and exponential lower barrier (`sub_lower`).
2. `TumourInvasion.Mono`:
   - Riccati phase-strip leading-edge floor `2 * sqrt (1 - d) ≤ c` for all `d ∈ [0, 1)`.
   - Exact Ablowitz-Zeppetella wave at `d = 0` (`c = 5 / sqrt 6`) giving nonemptiness.
   - Exponential tail decay of `massAhead c n₁` and `n₁` for any travelling wave via the flux
     `q = p₁ + c * n₁`, plus the logistic matrix identity `1 - m₁ = coefOf κ₁ d₁ (massAhead c n₁)`.
   - Two-exponential upper barrier `ub(y) = min 1 (n₁ y + η * (exp (-lam * y) + exp (-γ * y)))`
     for every `c' > c` and `0 < κ₂ ≤ κ₁`, `0 ≤ d₁ ≤ d₂ < 1` (`d₂ > 0`), paired with a shifted
     `lowerFn` subsolution, yielding `c' ∈ waveSpeeds κ₂ d₂` via `wave_of_barriers`.
   - Taking infima concludes both `MonotoneOn` in `κ` and `AntitoneOn` in `density`.
-/

namespace TumourInvasion.Engine
open Filter Set Topology

/-- At a global minimum of a function with a first derivative nearby and a second
derivative at the point, the second derivative is nonnegative. -/
theorem second_deriv_nonneg_of_forall_le {f f1 : ℝ → ℝ} {f2 x : ℝ}
    (hmin : ∀ y, f x ≤ f y) (h1 : ∀ᶠ z in 𝓝 x, HasDerivAt f (f1 z) z)
    (h2 : HasDerivAt f1 f2 x) : 0 ≤ f2 := by
  by_contra hneg
  push Not at hneg
  have hd1 : deriv f =ᶠ[𝓝 x] f1 := h1.mono fun z hz => hz.deriv
  have hdd : deriv (deriv f) x = f2 := by
    rw [hd1.deriv_eq]; exact h2.deriv
  have hlmin : IsLocalMin f x := Filter.Eventually.of_forall hmin
  have hf1x : f1 x = 0 := hlmin.hasDerivAt_eq_zero h1.self_of_nhds
  have hdx : deriv f x = 0 := by rw [hd1.self_of_nhds]; exact hf1x
  have hcont : ContinuousAt f x := h1.self_of_nhds.continuousAt
  have hmax : IsLocalMax f x := isLocalMax_of_deriv_deriv_neg (by rw [hdd]; exact hneg) hdx hcont
  have hconst : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmax] with z hz
    exact le_antisymm hz (hmin z)
  have hd0 : deriv f =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    have := hconst.deriv
    simpa using this
  have : deriv (deriv f) x = 0 := by
    rw [hd0.deriv_eq]; simp
  rw [hdd] at this
  linarith

/-- Maximum principle on the line for w'' + c w' - K w. -/
theorem maxPrinciple {c K : ℝ} (hK : 0 < K) {w w1 w2 : ℝ → ℝ} (hw : Continuous w)
    {C : ℝ} (hbd : ∀ y, -C ≤ w y)
    (h : ∀ y, w y < 0 → (∀ᶠ z in 𝓝 y, HasDerivAt w (w1 z) z) ∧ HasDerivAt w1 (w2 y) y ∧
      w2 y + c * w1 y - K * w y ≤ 0) : ∀ y, 0 ≤ w y := by
  intro y0
  by_contra hy0
  push Not at hy0
  set β : ℝ := (2 + c ^ 2 / K) / K + 1 with hβ
  have hβpos : 0 < β := by positivity
  have hψ : ∀ y : ℝ, 0 < y ^ 2 + β := fun y => by positivity
  set ε : ℝ := -w y0 / (2 * (y0 ^ 2 + β)) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by have := hψ y0; positivity)
  set φ : ℝ → ℝ := fun y => w y + ε * (y ^ 2 + β) with hφ
  have hφc : Continuous φ := by fun_prop
  have hφy0 : φ y0 = w y0 / 2 := by
    have := (hψ y0).ne'
    simp only [hφ, hε]; field_simp; ring
  have hlim : Tendsto φ (cocompact ℝ) atTop := by
    have h1 : Tendsto (fun y : ℝ => -C + ε * (‖y‖ * ‖y‖)) (cocompact ℝ) atTop := by
      apply tendsto_atTop_add_const_left
      exact (tendsto_norm_cocompact_atTop.atTop_mul_atTop₀ tendsto_norm_cocompact_atTop).const_mul_atTop hεpos
    refine tendsto_atTop_mono (fun y => ?_) h1
    have : ‖y‖ * ‖y‖ = y ^ 2 := by rw [Real.norm_eq_abs, abs_mul_abs_self, sq]
    simp only [hφ]
    rw [this]
    nlinarith [hbd y, mul_pos hεpos hβpos]
  obtain ⟨x, hx⟩ := hφc.exists_forall_le hlim
  have hφx : φ x < 0 := lt_of_le_of_lt (hx y0) (by rw [hφy0]; linarith)
  have hwx : w x < 0 := by
    have : 0 < ε * (x ^ 2 + β) := mul_pos hεpos (hψ x)
    simp only [hφ] at hφx; linarith
  obtain ⟨hd1, hd2, hineq⟩ := h x hwx
  have hφ1 : ∀ᶠ z in 𝓝 x, HasDerivAt φ (w1 z + ε * (2 * z)) z := by
    filter_upwards [hd1] with z hz
    have h2 : HasDerivAt (fun y : ℝ => ε * (y ^ 2 + β)) (ε * (2 * z)) z := by
      have := ((hasDerivAt_pow 2 z).add_const β).const_mul ε
      simpa using this
    exact hz.add h2
  have hφ2 : HasDerivAt (fun z => w1 z + ε * (2 * z)) (w2 x + ε * 2) x := by
    have h2 : HasDerivAt (fun z : ℝ => ε * (2 * z)) (ε * 2) x := by
      have := ((hasDerivAt_id x).const_mul (2:ℝ)).const_mul ε
      simpa using this
    exact hd2.add h2
  have hsec : 0 ≤ w2 x + ε * 2 := second_deriv_nonneg_of_forall_le hx hφ1 hφ2
  have hfirst : w1 x + ε * (2 * x) = 0 :=
    (show IsLocalMin φ x from Filter.Eventually.of_forall hx).hasDerivAt_eq_zero hφ1.self_of_nhds
  have hquad : 2 * c * x - K * x ^ 2 ≤ c ^ 2 / K := by
    rw [le_div_iff₀ hK]
    nlinarith [sq_nonneg (c - K * x)]
  have hKβ : K * β = 2 + c ^ 2 / K + K := by
    simp only [hβ]; field_simp
  have hφxv : φ x = w x + ε * (x ^ 2 + β) := rfl
  have hw1 : w1 x = -(ε * (2 * x)) := by linarith
  have hcw : c * w1 x = -(2 * ε * c * x) := by rw [hw1]; ring
  have key : (w2 x + ε * 2) - K * φ x ≤ ε * (2 + 2 * c * x - K * x ^ 2 - K * β) := by
    rw [hφxv]
    have e1 : K * (w x + ε * (x ^ 2 + β)) = K * w x + ε * (K * x ^ 2) + ε * (K * β) := by ring
    have e2 : ε * (2 + 2 * c * x - K * x ^ 2 - K * β)
        = ε * 2 + 2 * ε * c * x - ε * (K * x ^ 2) - ε * (K * β) := by ring
    rw [e1, e2]
    linarith [hineq]
  have hneg : ε * (2 + 2 * c * x - K * x ^ 2 - K * β) < 0 := by
    apply mul_neg_of_pos_of_neg hεpos
    rw [hKβ]; linarith
  nlinarith [mul_pos hK (neg_pos.mpr hφx)]

end TumourInvasion.Engine


namespace TumourInvasion.Engine
open Filter Set Topology MeasureTheory Real

noncomputable def greenA (c : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in Iic y, exp ((c + 1) * z) * g z

noncomputable def greenB (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in Ioi y, exp (-z) * g z

noncomputable def green (c : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  (exp (-((c + 1) * y)) * greenA c g y + exp y * greenB g y) / (c + 2)

noncomputable def green1 (c : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  (-(c + 1) * (exp (-((c + 1) * y)) * greenA c g y) + exp y * greenB g y) / (c + 2)

variable {c : ℝ} {g : ℝ → ℝ} {Mg : ℝ}

theorem integrableOn_A (hc : 0 < c) (hgm : Measurable g) (hgb : ∀ z, |g z| ≤ Mg) (y : ℝ) :
    IntegrableOn (fun z => exp ((c + 1) * z) * g z) (Iic y) := by
  have h0 : IntegrableOn (fun z => Mg * exp ((c + 1) * z)) (Iic y) :=
    Integrable.const_mul (integrableOn_exp_mul_Iic (by linarith) y) Mg
  refine Integrable.mono' h0 ?_ ?_
  · exact (by fun_prop : Measurable fun z => exp ((c + 1) * z) * g z).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hgb z) (exp_pos _).le

theorem integrableOn_B (hgm : Measurable g) (hgb : ∀ z, |g z| ≤ Mg) (y : ℝ) :
    IntegrableOn (fun z => exp (-z) * g z) (Ioi y) := by
  have h0 : IntegrableOn (fun z => Mg * exp (-z)) (Ioi y) :=
    Integrable.const_mul (integrableOn_exp_neg_Ioi y) Mg
  refine Integrable.mono' h0 ?_ ?_
  · exact (by fun_prop : Measurable fun z => exp (-z) * g z).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hgb z) (exp_pos _).le

theorem greenA_eq (hc : 0 < c) (hgm : Measurable g) (hgb : ∀ z, |g z| ≤ Mg) :
    greenA c g = fun u => greenA c g 0 + ∫ z in (0:ℝ)..u, exp ((c + 1) * z) * g z := by
  funext u
  have := intervalIntegral.integral_Iic_sub_Iic (integrableOn_A hc hgm hgb 0)
    (integrableOn_A hc hgm hgb u)
  simp only [greenA]; linarith

theorem greenB_eq (hgm : Measurable g) (hgb : ∀ z, |g z| ≤ Mg) :
    greenB g = fun u => greenB g 0 - ∫ z in (0:ℝ)..u, exp (-z) * g z := by
  funext u
  have := intervalIntegral.integral_Ioi_sub_Ioi' (integrableOn_B hgm hgb 0)
    (integrableOn_B hgm hgb u)
  simp only [greenB]; linarith

theorem continuous_greenA (hc : 0 < c) (hgm : Measurable g) (hgb : ∀ z, |g z| ≤ Mg) :
    Continuous (greenA c g) := by
  rw [greenA_eq hc hgm hgb]
  refine continuous_const.add (intervalIntegral.continuous_primitive (fun a b => ?_) 0)
  exact intervalIntegrable_iff.mpr ((integrableOn_A hc hgm hgb (max a b)).mono_set
    (fun z hz => (show z ∈ Ioc (min a b) (max a b) from hz).2))

theorem continuous_greenB (hgm : Measurable g) (hgb : ∀ z, |g z| ≤ Mg) :
    Continuous (greenB g) := by
  rw [greenB_eq hgm hgb]
  refine continuous_const.sub (intervalIntegral.continuous_primitive (fun a b => ?_) 0)
  exact intervalIntegrable_iff.mpr ((integrableOn_B hgm hgb (min a b)).mono_set
    (fun z hz => (show z ∈ Ioc (min a b) (max a b) from hz).1))

theorem continuous_green (hc : 0 < c) (hgm : Measurable g) (hgb : ∀ z, |g z| ≤ Mg) :
    Continuous (green c g) := by
  have hA := continuous_greenA hc hgm hgb
  have hB := continuous_greenB hgm hgb
  show Continuous fun y => (exp (-((c + 1) * y)) * greenA c g y + exp y * greenB g y) / (c + 2)
  fun_prop

theorem hasDerivAt_greenA (hc : 0 < c) (hgc : Continuous g) (hgb : ∀ z, |g z| ≤ Mg) (y : ℝ) :
    HasDerivAt (greenA c g) (exp ((c + 1) * y) * g y) y := by
  have hFc : Continuous fun z => exp ((c + 1) * z) * g z := by fun_prop
  rw [greenA_eq hc hgc.measurable hgb]
  have h1 : HasDerivAt (fun u => ∫ z in (0:ℝ)..u, exp ((c + 1) * z) * g z)
      (exp ((c + 1) * y) * g y) y :=
    intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable 0 y)
      hFc.stronglyMeasurable.stronglyMeasurableAtFilter hFc.continuousAt
  exact h1.const_add _

theorem hasDerivAt_greenB (hgc : Continuous g) (hgb : ∀ z, |g z| ≤ Mg) (y : ℝ) :
    HasDerivAt (greenB g) (-(exp (-y) * g y)) y := by
  have hFc : Continuous fun z => exp (-z) * g z := by fun_prop
  rw [greenB_eq hgc.measurable hgb]
  have h1 : HasDerivAt (fun u => ∫ z in (0:ℝ)..u, exp (-z) * g z) (exp (-y) * g y) y :=
    intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable 0 y)
      hFc.stronglyMeasurable.stronglyMeasurableAtFilter hFc.continuousAt
  exact h1.const_sub _

theorem exp_cancel₁ (c y : ℝ) : exp (-((c + 1) * y)) * exp ((c + 1) * y) = 1 := by
  rw [← exp_add]; simp

theorem exp_cancel₂ (y : ℝ) : exp y * exp (-y) = 1 := by
  rw [← exp_add]; simp

theorem hasDerivAt_expA (c y : ℝ) :
    HasDerivAt (fun y => exp (-((c + 1) * y))) (-(c + 1) * exp (-((c + 1) * y))) y := by
  have hfun : (fun y : ℝ => exp (-((c + 1) * y))) = fun y => exp (-(c + 1) * y) := by
    funext z; congr 1; ring
  rw [hfun]
  have h := ((hasDerivAt_id' y).const_mul (-(c + 1))).exp
  convert h using 1
  rw [show -((c + 1) * y) = -(c + 1) * y by ring]; ring

/-- First derivative of the solution operator. -/
theorem hasDerivAt_green (hc : 0 < c) (hgc : Continuous g) (hgb : ∀ z, |g z| ≤ Mg) (y : ℝ) :
    HasDerivAt (green c g) (green1 c g y) y := by
  have hA := hasDerivAt_greenA hc hgc hgb y
  have hB := hasDerivAt_greenB hgc hgb y
  have h := (((hasDerivAt_expA c y).mul hA).add ((Real.hasDerivAt_exp y).mul hB)).div_const (c + 2)
  have h' : HasDerivAt (green c g) _ y := h
  convert h' using 1
  simp only [green1]
  congr 1
  linear_combination (-(g y)) * exp_cancel₁ c y + (g y) * exp_cancel₂ y

/-- Second derivative of the solution operator: the equation v'' + c v' - (c+1) v = -g. -/
theorem hasDerivAt_green1 (hc : 0 < c) (hgc : Continuous g) (hgb : ∀ z, |g z| ≤ Mg) (y : ℝ) :
    HasDerivAt (green1 c g) (-c * green1 c g y + (c + 1) * green c g y - g y) y := by
  have hA := hasDerivAt_greenA hc hgc hgb y
  have hB := hasDerivAt_greenB hgc hgb y
  have h := (((((hasDerivAt_expA c y).mul hA).const_mul (-(c + 1)))).add
    ((Real.hasDerivAt_exp y).mul hB)).div_const (c + 2)
  have h' : HasDerivAt (green1 c g) _ y := h
  convert h' using 1
  have h2 : (c + 2) ≠ 0 := by linarith
  have hG1 : green1 c g y * (c + 2)
      = -(c + 1) * (exp (-((c + 1) * y)) * greenA c g y) + exp y * greenB g y := by
    simp only [green1]; exact div_mul_cancel₀ _ h2
  have hG0 : green c g y * (c + 2)
      = exp (-((c + 1) * y)) * greenA c g y + exp y * greenB g y := by
    simp only [green]; exact div_mul_cancel₀ _ h2
  rw [eq_div_iff h2]
  linear_combination (-c) * hG1 + (c + 1) * hG0 + ((c + 1) * g y) * exp_cancel₁ c y
    + (g y) * exp_cancel₂ y

theorem green_mono (hc : 0 < c) {g₁ g₂ : ℝ → ℝ} {M₁ M₂ : ℝ} (h1m : Measurable g₁)
    (h1b : ∀ z, |g₁ z| ≤ M₁) (h2m : Measurable g₂) (h2b : ∀ z, |g₂ z| ≤ M₂)
    (hle : ∀ z, g₁ z ≤ g₂ z) (y : ℝ) : green c g₁ y ≤ green c g₂ y := by
  have hA : greenA c g₁ y ≤ greenA c g₂ y :=
    setIntegral_mono_on (integrableOn_A hc h1m h1b y) (integrableOn_A hc h2m h2b y)
      measurableSet_Iic (fun z _ => mul_le_mul_of_nonneg_left (hle z) (exp_pos _).le)
  have hB : greenB g₁ y ≤ greenB g₂ y :=
    setIntegral_mono_on (integrableOn_B h1m h1b y) (integrableOn_B h2m h2b y)
      measurableSet_Ioi (fun z _ => mul_le_mul_of_nonneg_left (hle z) (exp_pos _).le)
  have h2 : 0 < c + 2 := by linarith
  simp only [green]
  apply div_le_div_of_nonneg_right _ h2.le
  have e1 := (exp_pos (-((c + 1) * y))).le
  have e2 := (exp_pos y).le
  nlinarith [mul_le_mul_of_nonneg_left hA e1, mul_le_mul_of_nonneg_left hB e2]

theorem green_const (hc : 0 < c) (k y : ℝ) : green c (fun _ => k) y = k / (c + 1) := by
  have hA : greenA c (fun _ => k) y = k * (exp ((c + 1) * y) / (c + 1)) := by
    simp only [greenA]
    rw [integral_mul_const, integral_exp_mul_Iic (by linarith) y, mul_comm]
  have hB : greenB (fun _ => k) y = k * exp (-y) := by
    simp only [greenB]
    rw [integral_mul_const, integral_exp_neg_Ioi, mul_comm]
  simp only [green, hA, hB]
  rw [show exp (-((c + 1) * y)) * (k * (exp ((c + 1) * y) / (c + 1)))
      = k / (c + 1) * (exp (-((c + 1) * y)) * exp ((c + 1) * y)) by ring,
    show exp y * (k * exp (-y)) = k * (exp y * exp (-y)) by ring, exp_cancel₁, exp_cancel₂]
  have h1 : (c + 1) ≠ 0 := by linarith
  have h2 : (c + 2) ≠ 0 := by linarith
  field_simp
  ring

/-- Bounds: a source between 0 and c+1 gives a solution between 0 and 1. -/
theorem green_mem_Icc (hc : 0 < c) (hgm : Measurable g) (hg : ∀ z, 0 ≤ g z ∧ g z ≤ c + 1)
    (y : ℝ) : 0 ≤ green c g y ∧ green c g y ≤ 1 := by
  have hgb : ∀ z, |g z| ≤ c + 1 := fun z => abs_le.mpr ⟨by linarith [(hg z).1], (hg z).2⟩
  have h0b : ∀ z : ℝ, |(fun _ : ℝ => (0:ℝ)) z| ≤ c + 1 := fun z => by simp; linarith
  have hKb : ∀ z : ℝ, |(fun _ : ℝ => c + 1) z| ≤ c + 1 := fun z => by
    simp only; rw [abs_of_pos (by linarith)]
  constructor
  · have := green_mono hc measurable_const h0b hgm hgb (fun z => (hg z).1) y
    rw [green_const hc] at this
    simpa using this
  · have := green_mono hc hgm hgb measurable_const hKb (fun z => (hg z).2) y
    rw [green_const hc] at this
    have h1 : (c + 1) ≠ 0 := by linarith
    rwa [div_self h1] at this

theorem integral_Iic_comp_add (f : ℝ → ℝ) (y h : ℝ) :
    ∫ z in Iic y, f (z + h) = ∫ z in Iic (y + h), f z := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
    ← integral_add_right_eq_self (fun z => indicator (Iic (y + h)) f z) h]
  congr 1; funext z
  simp only [indicator, mem_Iic, add_le_add_iff_right]

theorem integral_Ioi_comp_add (f : ℝ → ℝ) (y h : ℝ) :
    ∫ z in Ioi y, f (z + h) = ∫ z in Ioi (y + h), f z := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (fun z => indicator (Ioi (y + h)) f z) h]
  congr 1; funext z
  simp only [indicator, mem_Ioi, add_lt_add_iff_right]

/-- Translation equivariance of the solution operator. -/
theorem green_translate (c : ℝ) (g : ℝ → ℝ) (h y : ℝ) :
    green c (fun z => g (z + h)) y = green c g (y + h) := by
  have hA : greenA c (fun z => g (z + h)) y = exp (-((c + 1) * h)) * greenA c g (y + h) := by
    simp only [greenA]
    rw [← integral_Iic_comp_add (fun z => exp ((c + 1) * z) * g z) y h, ← integral_const_mul]
    congr 1; funext z
    rw [show (c + 1) * (z + h) = (c + 1) * z + (c + 1) * h by ring, exp_add]
    linear_combination (-(exp ((c + 1) * z) * g (z + h))) * exp_cancel₁ c h
  have hB : greenB (fun z => g (z + h)) y = exp h * greenB g (y + h) := by
    simp only [greenB]
    rw [← integral_Ioi_comp_add (fun z => exp (-z) * g z) y h, ← integral_const_mul]
    congr 1; funext z
    rw [neg_add, exp_add]
    linear_combination (-(exp (-z) * g (z + h))) * exp_cancel₂ h
  simp only [green, hA, hB]
  congr 1
  rw [show -((c + 1) * (y + h)) = -((c + 1) * y) + -((c + 1) * h) by ring, exp_add, exp_add]
  ring

end TumourInvasion.Engine


namespace TumourInvasion.Engine
open Filter Set Topology MeasureTheory Real

/-- Tumour mass ahead of the point y, divided by the speed. -/
noncomputable def massAhead (c : ℝ) (u : ℝ → ℝ) (y : ℝ) : ℝ := c⁻¹ * ∫ z in Ioi y, u z

noncomputable def src (c : ℝ) (a : ℝ → ℝ) (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  (c + 1) * u y + a (massAhead c u y) * u y * (1 - u y)

noncomputable def waveOp (c : ℝ) (a : ℝ → ℝ) (u : ℝ → ℝ) : ℝ → ℝ := green c (src c a u)

/-- Admissible profiles: measurable, values in [0,1], integrable towards +∞. -/
structure Adm (u : ℝ → ℝ) : Prop where
  meas : Measurable u
  nonneg : ∀ y, 0 ≤ u y
  le_one : ∀ y, u y ≤ 1
  int : ∀ y, IntegrableOn u (Ioi y)

/-- Admissible coefficients: continuous, nondecreasing, values in [0,1]. -/
structure Coef (a : ℝ → ℝ) : Prop where
  cont : Continuous a
  mono : Monotone a
  nonneg : ∀ s, 0 ≤ a s
  le_one : ∀ s, a s ≤ 1

variable {c : ℝ} {a u v : ℝ → ℝ}

theorem Adm.of_le (hu : Adm u) (hm : Measurable v) (h0 : ∀ y, 0 ≤ v y)
    (hle : ∀ y, v y ≤ u y) : Adm v :=
  ⟨hm, h0, fun y => (hle y).trans (hu.le_one y), fun y =>
    Integrable.mono' (hu.int y) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 z)]; exact hle z)⟩

theorem Adm.translate (hu : Adm u) (hanti : Antitone u) {h : ℝ} (hh : 0 ≤ h) :
    Adm (fun z => u (z + h)) :=
  hu.of_le (hu.meas.comp (measurable_id.add_const h)) (fun y => hu.nonneg _)
    (fun y => hanti (by linarith))

theorem massAhead_nonneg (hc : 0 < c) (hu : Adm u) (y : ℝ) : 0 ≤ massAhead c u y :=
  mul_nonneg (inv_pos.mpr hc).le (setIntegral_nonneg measurableSet_Ioi (fun z _ => hu.nonneg z))

theorem massAhead_mono (hc : 0 < c) (hu : Adm u) (hv : Adm v) (hle : ∀ z, u z ≤ v z) (y : ℝ) :
    massAhead c u y ≤ massAhead c v y :=
  mul_le_mul_of_nonneg_left
    (setIntegral_mono_on (hu.int y) (hv.int y) measurableSet_Ioi (fun z _ => hle z))
    (inv_pos.mpr hc).le

theorem massAhead_eq (hu : Adm u) :
    massAhead c u = fun y => c⁻¹ * ((∫ z in Ioi (0:ℝ), u z) - ∫ z in (0:ℝ)..y, u z) := by
  funext y
  have := intervalIntegral.integral_Ioi_sub_Ioi' (hu.int 0) (hu.int y)
  simp only [massAhead]; congr 1; linarith

theorem Adm.intervalIntegrable (hu : Adm u) (p q : ℝ) : IntervalIntegrable u volume p q :=
  intervalIntegrable_iff.mpr ((hu.int (min p q)).mono_set
    (fun z hz => (show z ∈ Ioc (min p q) (max p q) from hz).1))

theorem continuous_massAhead (hu : Adm u) : Continuous (massAhead c u) := by
  rw [massAhead_eq hu]
  exact continuous_const.mul (continuous_const.sub
    (intervalIntegral.continuous_primitive (fun p q => hu.intervalIntegrable p q) 0))

/-- The mass ahead has derivative -u/c wherever u is continuous. -/
theorem hasDerivAt_massAhead (hu : Adm u) (huc : Continuous u) (y : ℝ) :
    HasDerivAt (massAhead c u) (-(c⁻¹ * u y)) y := by
  rw [massAhead_eq hu]
  have h1 : HasDerivAt (fun y => ∫ z in (0:ℝ)..y, u z) (u y) y :=
    intervalIntegral.integral_hasDerivAt_right (huc.intervalIntegrable 0 y)
      huc.stronglyMeasurable.stronglyMeasurableAtFilter huc.continuousAt
  have h2 := (h1.const_sub (∫ z in Ioi (0:ℝ), u z)).const_mul c⁻¹
  have h3 : HasDerivAt (fun y => c⁻¹ * ((∫ z in Ioi (0:ℝ), u z) - ∫ z in (0:ℝ)..y, u z))
      (-(c⁻¹ * u y)) y := h2.congr_deriv (by ring)
  exact h3

theorem massAhead_translate (u : ℝ → ℝ) (h y : ℝ) :
    massAhead c (fun z => u (z + h)) y = massAhead c u (y + h) := by
  simp only [massAhead]; rw [integral_Ioi_comp_add]

theorem src_mem (hc : 0 < c) (ha : Coef a) (hu : Adm u) (y : ℝ) :
    0 ≤ src c a u y ∧ src c a u y ≤ c + 1 := by
  have h0 := hu.nonneg y
  have h1 := hu.le_one y
  have hA0 := ha.nonneg (massAhead c u y)
  have hA1 := ha.le_one (massAhead c u y)
  have h1' : 0 ≤ 1 - u y := sub_nonneg.mpr h1
  simp only [src]
  constructor
  · have := mul_nonneg (mul_nonneg hA0 h0) h1'
    nlinarith
  · have h2 : a (massAhead c u y) * u y * (1 - u y) ≤ 1 * u y * (1 - u y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA1 h0) h1'
    nlinarith [mul_nonneg h1' (by linarith : (0:ℝ) ≤ c + 1 - u y)]

theorem src_abs (hc : 0 < c) (ha : Coef a) (hu : Adm u) (z : ℝ) : |src c a u z| ≤ c + 1 :=
  abs_le.mpr ⟨by linarith [(src_mem hc ha hu z).1], (src_mem hc ha hu z).2⟩

theorem src_mono (hc : 0 < c) (ha : Coef a) (hu : Adm u) (hv : Adm v) (hle : ∀ z, u z ≤ v z)
    (y : ℝ) : src c a u y ≤ src c a v y := by
  have hAB := ha.mono (massAhead_mono hc hu hv hle y)
  have hA0 := ha.nonneg (massAhead c u y)
  have hB0 := ha.nonneg (massAhead c v y)
  have hB1 := ha.le_one (massAhead c v y)
  have hu0 := hu.nonneg y
  have hu1 := hu.le_one y
  have hv1 := hv.le_one y
  have huv := hle y
  simp only [src]
  set A := a (massAhead c u y)
  set B := a (massAhead c v y)
  have key : (c + 1) * v y + B * v y * (1 - v y) - ((c + 1) * u y + A * u y * (1 - u y))
      = (v y - u y) * ((c + 1) + B * (1 - u y - v y)) + (B - A) * (u y * (1 - u y)) := by ring
  have h3 : 0 ≤ (c + 1) + B * (1 - u y - v y) := by
    nlinarith [mul_nonneg hB0 (by linarith : (0:ℝ) ≤ 2 - u y - v y)]
  have h4 : 0 ≤ (v y - u y) * ((c + 1) + B * (1 - u y - v y)) :=
    mul_nonneg (sub_nonneg.mpr huv) h3
  have h5 : 0 ≤ (B - A) * (u y * (1 - u y)) :=
    mul_nonneg (sub_nonneg.mpr hAB) (mul_nonneg hu0 (sub_nonneg.mpr hu1))
  linarith

theorem measurable_src (ha : Coef a) (hu : Adm u) : Measurable (src c a u) := by
  have h1 : Continuous fun y => a (massAhead c u y) := ha.cont.comp (continuous_massAhead hu)
  exact (measurable_const.mul hu.meas).add
    ((h1.measurable.mul hu.meas).mul (measurable_const.sub hu.meas))

theorem continuous_src (ha : Coef a) (hu : Adm u) (huc : Continuous u) :
    Continuous (src c a u) := by
  have h1 : Continuous fun y => a (massAhead c u y) := ha.cont.comp (continuous_massAhead hu)
  exact (continuous_const.mul huc).add ((h1.mul huc).mul (continuous_const.sub huc))

theorem src_translate (a u : ℝ → ℝ) (h : ℝ) :
    src c a (fun z => u (z + h)) = fun z => src c a u (z + h) := by
  funext z; simp only [src, massAhead_translate]

theorem waveOp_mem (hc : 0 < c) (ha : Coef a) (hu : Adm u) (y : ℝ) :
    0 ≤ waveOp c a u y ∧ waveOp c a u y ≤ 1 :=
  green_mem_Icc hc (measurable_src ha hu) (src_mem hc ha hu) y

theorem continuous_waveOp (hc : 0 < c) (ha : Coef a) (hu : Adm u) : Continuous (waveOp c a u) :=
  continuous_green hc (measurable_src ha hu) (src_abs hc ha hu)

theorem waveOp_mono (hc : 0 < c) (ha : Coef a) (hu : Adm u) (hv : Adm v)
    (hle : ∀ z, u z ≤ v z) (y : ℝ) : waveOp c a u y ≤ waveOp c a v y :=
  green_mono hc (measurable_src ha hu) (src_abs hc ha hu) (measurable_src ha hv)
    (src_abs hc ha hv) (src_mono hc ha hu hv hle) y

theorem waveOp_translate (a u : ℝ → ℝ) (h y : ℝ) :
    waveOp c a (fun z => u (z + h)) y = waveOp c a u (y + h) := by
  simp only [waveOp, src_translate]
  exact green_translate c _ h y

theorem waveOp_antitone (hc : 0 < c) (ha : Coef a) (hu : Adm u) (hanti : Antitone u) :
    Antitone (waveOp c a u) := by
  intro y₁ y₂ h12
  have hh : 0 ≤ y₂ - y₁ := sub_nonneg.mpr h12
  have := waveOp_mono hc ha (hu.translate hanti hh) hu (fun z => hanti (by linarith)) y₁
  rw [waveOp_translate] at this
  simpa using this

/-- The monotone iteration started from the upper barrier. -/
noncomputable def iter (c : ℝ) (a ub : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => ub
  | k + 1 => waveOp c a (iter c a ub k)

/-- Monotone iteration between ordered barriers gives a nonincreasing fixed point. -/
theorem exists_fixed (hc : 0 < c) (ha : Coef a) {ub lb : ℝ → ℝ} (hub : Adm ub)
    (hanti : Antitone ub) (hsuper : ∀ y, waveOp c a ub y ≤ ub y) (hlbm : Measurable lb)
    (hlb0 : ∀ y, 0 ≤ lb y) (hlble : ∀ y, lb y ≤ ub y) (hsub : ∀ y, lb y ≤ waveOp c a lb y) :
    ∃ n : ℝ → ℝ, Adm n ∧ Antitone n ∧ (∀ y, lb y ≤ n y) ∧ (∀ y, n y ≤ ub y) ∧
      ∀ y, waveOp c a n y = n y := by
  have hlb : Adm lb := hub.of_le hlbm hlb0 hlble
  have hP : ∀ k, Adm (iter c a ub k) ∧ Antitone (iter c a ub k) ∧
      (∀ y, lb y ≤ iter c a ub k y) ∧ (∀ y, iter c a ub (k + 1) y ≤ iter c a ub k y) ∧
      (∀ y, iter c a ub k y ≤ ub y) := by
    intro k
    induction k with
    | zero => exact ⟨hub, hanti, hlble, fun y => hsuper y, fun y => le_rfl⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      have hle : ∀ y, iter c a ub (k + 1) y ≤ ub y := fun y => (h4 y).trans (h5 y)
      have hadm : Adm (iter c a ub (k + 1)) :=
        hub.of_le (continuous_waveOp hc ha h1).measurable
          (fun y => (waveOp_mem hc ha h1 y).1) hle
      refine ⟨hadm, waveOp_antitone hc ha h1 h2, ?_, ?_, hle⟩
      · intro y
        exact (hsub y).trans (waveOp_mono hc ha hlb h1 h3 y)
      · intro y
        exact waveOp_mono hc ha hadm h1 h4 y
  have hanti_seq : ∀ y, Antitone (fun k => iter c a ub k y) :=
    fun y => antitone_nat_of_succ_le (fun k => (hP k).2.2.2.1 y)
  have hbdd : ∀ y, BddBelow (range fun k => iter c a ub k y) :=
    fun y => ⟨0, by rintro _ ⟨k, rfl⟩; exact (hP k).1.nonneg y⟩
  set n : ℝ → ℝ := fun y => ⨅ k, iter c a ub k y with hn
  have hlim : ∀ y, Tendsto (fun k => iter c a ub k y) atTop (𝓝 (n y)) :=
    fun y => tendsto_atTop_ciInf (hanti_seq y) (hbdd y)
  have hn_anti : Antitone n := fun y₁ y₂ h =>
    le_of_tendsto_of_tendsto' (hlim y₂) (hlim y₁) (fun k => (hP k).2.1 h)
  have hn_lb : ∀ y, lb y ≤ n y := fun y => ge_of_tendsto' (hlim y) (fun k => (hP k).2.2.1 y)
  have hn_ub : ∀ y, n y ≤ ub y := fun y => le_of_tendsto' (hlim y) (fun k => (hP k).2.2.2.2 y)
  have hn_adm : Adm n := hub.of_le hn_anti.measurable (fun y => (hlb0 y).trans (hn_lb y)) hn_ub
  have hmass : ∀ y, Tendsto (fun k => massAhead c (iter c a ub k) y) atTop
      (𝓝 (massAhead c n y)) := by
    intro y
    simp only [massAhead]
    refine Tendsto.const_mul _ ?_
    refine tendsto_integral_of_dominated_convergence ub
      (fun k => (hP k).1.meas.aestronglyMeasurable) (hub.int y)
      (fun k => Filter.Eventually.of_forall fun z => ?_)
      (Filter.Eventually.of_forall fun z => hlim z)
    rw [Real.norm_eq_abs, abs_of_nonneg ((hP k).1.nonneg z)]
    exact (hP k).2.2.2.2 z
  have hsrc : ∀ z, Tendsto (fun k => src c a (iter c a ub k) z) atTop (𝓝 (src c a n z)) := by
    intro z
    simp only [src]
    have h1 := hlim z
    have h2 : Tendsto (fun k => a (massAhead c (iter c a ub k) z)) atTop
        (𝓝 (a (massAhead c n z))) := (ha.cont.tendsto _).comp (hmass z)
    exact (h1.const_mul (c + 1)).add ((h2.mul h1).mul (h1.const_sub 1))
  have hgreen : ∀ y, Tendsto (fun k => waveOp c a (iter c a ub k) y) atTop
      (𝓝 (waveOp c a n y)) := by
    intro y
    have hA : Tendsto (fun k => greenA c (src c a (iter c a ub k)) y) atTop
        (𝓝 (greenA c (src c a n) y)) := by
      simp only [greenA]
      refine tendsto_integral_of_dominated_convergence (fun z => (c + 1) * exp ((c + 1) * z))
        (fun k => ((by fun_prop : Measurable fun z : ℝ => exp ((c + 1) * z)).mul
          (measurable_src ha (hP k).1)).aestronglyMeasurable)
        (Integrable.const_mul (integrableOn_exp_mul_Iic (by linarith) y) (c + 1))
        (fun k => Filter.Eventually.of_forall fun z => ?_)
        (Filter.Eventually.of_forall fun z => (hsrc z).const_mul _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (src_abs hc ha (hP k).1 z) (exp_pos _).le
    have hB : Tendsto (fun k => greenB (src c a (iter c a ub k)) y) atTop
        (𝓝 (greenB (src c a n) y)) := by
      simp only [greenB]
      refine tendsto_integral_of_dominated_convergence (fun z => (c + 1) * exp (-z))
        (fun k => ((by fun_prop : Measurable fun z : ℝ => exp (-z)).mul
          (measurable_src ha (hP k).1)).aestronglyMeasurable)
        (Integrable.const_mul (integrableOn_exp_neg_Ioi y) (c + 1))
        (fun k => Filter.Eventually.of_forall fun z => ?_)
        (Filter.Eventually.of_forall fun z => (hsrc z).const_mul _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (src_abs hc ha (hP k).1 z) (exp_pos _).le
    simp only [waveOp, green]
    exact ((hA.const_mul _).add (hB.const_mul _)).div_const _
  refine ⟨n, hn_adm, hn_anti, hn_lb, hn_ub, fun y => ?_⟩
  have hshift : Tendsto (fun k => iter c a ub (k + 1) y) atTop (𝓝 (n y)) :=
    (hlim y).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique (hgreen y) hshift

/-- A fixed point is continuous, twice differentiable, and solves the nonlocal wave equation. -/
theorem fixed_regular (hc : 0 < c) (ha : Coef a) {n : ℝ → ℝ} (hn : Adm n)
    (hfix : ∀ y, waveOp c a n y = n y) :
    Continuous n ∧ ∃ p : ℝ → ℝ, (∀ y, HasDerivAt n (p y) y) ∧
      ∀ y, HasDerivAt p (-c * p y - a (massAhead c n y) * n y * (1 - n y)) y := by
  have hfix' : green c (src c a n) = n := funext hfix
  have hnc : Continuous n := by
    have := continuous_waveOp hc ha hn
    rwa [show waveOp c a n = n from funext hfix] at this
  refine ⟨hnc, green1 c (src c a n), fun y => ?_, fun y => ?_⟩
  · have := hasDerivAt_green hc (continuous_src ha hn hnc) (src_abs hc ha hn) y
    rwa [hfix'] at this
  · have := hasDerivAt_green1 hc (continuous_src ha hn hnc) (src_abs hc ha hn) y
    convert this using 1
    rw [hfix']; simp only [src]; ring

/-- Pointwise test for an upper barrier. The comparison function v needs the differential
inequality only where it is below 1, and there the profile u must coincide with v. -/
theorem waveOp_le_of_super (hc : 0 < c) (ha : Coef a) (hu : Adm u) (huc : Continuous u)
    {v v1 v2 : ℝ → ℝ} (hvc : Continuous v) (hv0 : ∀ y, 0 ≤ v y)
    (h : ∀ y, v y < 1 → u y = v y ∧ (∀ᶠ z in 𝓝 y, HasDerivAt v (v1 z) z) ∧
      HasDerivAt v1 (v2 y) y ∧
      v2 y + c * v1 y + a (massAhead c u y) * v y * (1 - v y) ≤ 0) :
    ∀ y, waveOp c a u y ≤ v y := by
  have hsc := continuous_src (c := c) ha hu huc
  have hsb := src_abs hc ha hu
  have key := maxPrinciple (c := c) (K := c + 1) (by linarith)
    (w := fun y => v y - waveOp c a u y)
    (w1 := fun y => v1 y - green1 c (src c a u) y)
    (w2 := fun y => v2 y - (-c * green1 c (src c a u) y + (c + 1) * green c (src c a u) y
      - src c a u y))
    (hvc.sub (continuous_waveOp hc ha hu)) (C := 1)
    (fun y => by have := (waveOp_mem hc ha hu y).2; have := hv0 y; linarith) ?_
  · intro y; have := key y; linarith
  · intro y hy
    have hy' : v y < 1 := by have := (waveOp_mem hc ha hu y).2; linarith
    obtain ⟨huv, hd1, hd2, hineq⟩ := h y hy'
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hd1] with z hz
      exact hz.sub (hasDerivAt_green hc hsc hsb z)
    · exact hd2.sub (hasDerivAt_green1 hc hsc hsb y)
    · have hg : src c a u y = (c + 1) * v y + a (massAhead c u y) * v y * (1 - v y) := by
        simp only [src, huv]
      have hW : waveOp c a u y = green c (src c a u) y := rfl
      rw [hW, hg]
      linarith

/-- Pointwise test for a lower barrier. The comparison function v needs the differential
inequality only where it is positive, and there the profile u must coincide with v. -/
theorem le_waveOp_of_sub (hc : 0 < c) (ha : Coef a) (hu : Adm u) (huc : Continuous u)
    {v v1 v2 : ℝ → ℝ} (hvc : Continuous v) {C : ℝ} (hvC : ∀ y, v y ≤ C)
    (h : ∀ y, 0 < v y → u y = v y ∧ (∀ᶠ z in 𝓝 y, HasDerivAt v (v1 z) z) ∧
      HasDerivAt v1 (v2 y) y ∧
      0 ≤ v2 y + c * v1 y + a (massAhead c u y) * v y * (1 - v y)) :
    ∀ y, v y ≤ waveOp c a u y := by
  have hsc := continuous_src (c := c) ha hu huc
  have hsb := src_abs hc ha hu
  have key := maxPrinciple (c := c) (K := c + 1) (by linarith)
    (w := fun y => waveOp c a u y - v y)
    (w1 := fun y => green1 c (src c a u) y - v1 y)
    (w2 := fun y => (-c * green1 c (src c a u) y + (c + 1) * green c (src c a u) y
      - src c a u y) - v2 y)
    ((continuous_waveOp hc ha hu).sub hvc) (C := C)
    (fun y => by have := (waveOp_mem hc ha hu y).1; have := hvC y; linarith) ?_
  · intro y; have := key y; linarith
  · intro y hy
    have hy' : 0 < v y := by have := (waveOp_mem hc ha hu y).1; linarith
    obtain ⟨huv, hd1, hd2, hineq⟩ := h y hy'
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hd1] with z hz
      exact (hasDerivAt_green hc hsc hsb z).sub hz
    · exact (hasDerivAt_green1 hc hsc hsb y).sub hd2
    · have hg : src c a u y = (c + 1) * v y + a (massAhead c u y) * v y * (1 - v y) := by
        simp only [src, huv]
      have hW : waveOp c a u y = green c (src c a u) y := rfl
      rw [hW, hg]
      linarith

end TumourInvasion.Engine


namespace TumourInvasion.Engine
open Filter Set Topology MeasureTheory Real

noncomputable def matrixOf (κ d s : ℝ) : ℝ := d * exp (-κ * s) / (1 - d + d * exp (-κ * s))

noncomputable def coefOf (κ d s : ℝ) : ℝ := (1 - d) / (1 - d + d * exp (-κ * s))

section Coefficient
variable {κ d : ℝ}

theorem den_pos (hd : 0 < d) (hd1 : d < 1) (s : ℝ) : 0 < 1 - d + d * exp (-κ * s) := by
  have := mul_pos hd (exp_pos (-κ * s)); linarith

theorem coefOf_eq (hd : 0 < d) (hd1 : d < 1) (s : ℝ) : coefOf κ d s = 1 - matrixOf κ d s := by
  have h := (den_pos (κ := κ) hd hd1 s).ne'
  simp only [coefOf, matrixOf]
  rw [eq_sub_iff_add_eq, ← add_div, div_self h]

theorem coefOf_pos (hd : 0 < d) (hd1 : d < 1) (s : ℝ) : 0 < coefOf κ d s :=
  div_pos (by linarith) (den_pos hd hd1 s)

theorem coefOf_le_one (hd : 0 < d) (hd1 : d < 1) (s : ℝ) : coefOf κ d s ≤ 1 := by
  rw [coefOf, div_le_one (den_pos hd hd1 s)]
  have := mul_pos hd (exp_pos (-κ * s)); linarith

theorem matrixOf_pos (hd : 0 < d) (hd1 : d < 1) (s : ℝ) : 0 < matrixOf κ d s :=
  div_pos (mul_pos hd (exp_pos _)) (den_pos hd hd1 s)

theorem matrixOf_lt (hκ : 0 < κ) (hd : 0 < d) (hd1 : d < 1) {s : ℝ} (hs : 0 < s) :
    matrixOf κ d s < d := by
  have he : exp (-κ * s) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)
  have hep := exp_pos (-κ * s)
  rw [matrixOf, div_lt_iff₀ (den_pos hd hd1 s)]
  nlinarith [mul_pos hd (sub_pos.mpr hd1), mul_pos (mul_pos hd (sub_pos.mpr hd1)) (sub_pos.mpr he)]

theorem matrixOf_zero (_hd : 0 < d) (_hd1 : d < 1) : matrixOf κ d 0 = d := by
  simp [matrixOf]

theorem continuous_matrixOf (hd : 0 < d) (hd1 : d < 1) : Continuous (matrixOf κ d) := by
  have h1 : Continuous fun s : ℝ => d * exp (-κ * s) := by fun_prop
  have h2 : Continuous fun s : ℝ => 1 - d + d * exp (-κ * s) := by fun_prop
  exact h1.div h2 (fun s => (den_pos hd hd1 s).ne')

theorem continuous_coefOf (hd : 0 < d) (hd1 : d < 1) : Continuous (coefOf κ d) := by
  have h2 : Continuous fun s : ℝ => 1 - d + d * exp (-κ * s) := by fun_prop
  exact continuous_const.div h2 (fun s => (den_pos hd hd1 s).ne')

theorem coefOf_mono (hκ : 0 < κ) (hd : 0 < d) (hd1 : d < 1) : Monotone (coefOf κ d) := by
  intro s t hst
  have he : exp (-κ * t) ≤ exp (-κ * s) := exp_le_exp.mpr (by nlinarith)
  simp only [coefOf]
  apply div_le_div_of_nonneg_left (by linarith) (den_pos hd hd1 t)
  nlinarith

theorem coef_coefOf (hκ : 0 < κ) (hd : 0 < d) (hd1 : d < 1) : Coef (coefOf κ d) :=
  ⟨continuous_coefOf hd hd1, coefOf_mono hκ hd hd1, fun s => (coefOf_pos hd hd1 s).le,
    coefOf_le_one hd hd1⟩

theorem hasDerivAt_matrixOf (hd : 0 < d) (hd1 : d < 1) (s : ℝ) :
    HasDerivAt (matrixOf κ d) (-κ * matrixOf κ d s * (1 - matrixOf κ d s)) s := by
  have he : HasDerivAt (fun s : ℝ => exp (-κ * s)) (exp (-κ * s) * (-κ * 1)) s :=
    ((hasDerivAt_id' s).const_mul (-κ)).exp
  have hnum : HasDerivAt (fun s : ℝ => d * exp (-κ * s)) (d * (exp (-κ * s) * (-κ * 1))) s :=
    he.const_mul d
  have hden : HasDerivAt (fun s : ℝ => 1 - d + d * exp (-κ * s))
      (d * (exp (-κ * s) * (-κ * 1))) s := hnum.const_add (1 - d)
  have hpos := (den_pos (κ := κ) hd hd1 s).ne'
  have h := hnum.div hden hpos
  have h' : HasDerivAt (matrixOf κ d) _ s := h
  have key : ∀ X e : ℝ, X ≠ 0 → (d * (e * (-κ * 1)) * X - d * e * (d * (e * (-κ * 1)))) / X ^ 2
      = -κ * (d * e / X) * (1 - d * e / X) := by
    intro X e hX; field_simp; ring
  exact h'.congr_deriv (key _ _ hpos)

theorem tendsto_exp_neg_mul (hκ : 0 < κ) : Tendsto (fun s : ℝ => exp (-κ * s)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))

theorem tendsto_matrixOf_atTop (hκ : 0 < κ) (_hd : 0 < d) (hd1 : d < 1) :
    Tendsto (matrixOf κ d) atTop (𝓝 0) := by
  have he := tendsto_exp_neg_mul hκ
  have hnum : Tendsto (fun s : ℝ => d * exp (-κ * s)) atTop (𝓝 (d * 0)) := he.const_mul d
  have hden : Tendsto (fun s : ℝ => 1 - d + d * exp (-κ * s)) atTop (𝓝 (1 - d + d * 0)) :=
    hnum.const_add (1 - d)
  have h := hnum.div hden (by simp; linarith)
  have h' : Tendsto (matrixOf κ d) atTop (𝓝 (d * 0 / (1 - d + d * 0))) := h
  simpa using h'

end Coefficient

section Calculus

/-- A function bounded below cannot have derivative at most -δ < 0 near +∞. -/
theorem not_eventually_deriv_le_neg {f f' : ℝ → ℝ} (hd : ∀ y, HasDerivAt f (f' y) y)
    {B δ : ℝ} (hb : ∀ y, -B ≤ f y) (hδ : 0 < δ) : ¬ ∀ᶠ y in atTop, f' y ≤ -δ := by
  intro hev
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hev
  have hD : ∀ y, HasDerivAt (fun y => f y + δ * y) (f' y + δ) y := fun y =>
    ((hd y).add ((hasDerivAt_id' y).const_mul δ)).congr_deriv (by ring)
  have hanti : AntitoneOn (fun y => f y + δ * y) (Ici Y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici Y)
    · exact (continuous_iff_continuousAt.mpr fun y => (hD y).continuousAt).continuousOn
    · exact fun y _ => (hD y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hD y).deriv]
      have := hY y (le_of_lt hy); linarith
  have hq : 0 ≤ (f Y + B) / δ := div_nonneg (by linarith [hb Y]) hδ.le
  have hy1 : Y ≤ Y + (f Y + B) / δ + 1 := by linarith
  have h1 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy1) hy1
  have h2 : δ * (Y + (f Y + B) / δ + 1) = δ * Y + (f Y + B) + δ := by field_simp
  have h3 := hb (Y + (f Y + B) / δ + 1)
  simp only at h1
  linarith

/-- A function bounded above cannot have derivative at most -δ < 0 near -∞. -/
theorem not_eventually_deriv_le_neg_atBot {f f' : ℝ → ℝ} (hd : ∀ y, HasDerivAt f (f' y) y)
    {B δ : ℝ} (hb : ∀ y, f y ≤ B) (hδ : 0 < δ) : ¬ ∀ᶠ y in atBot, f' y ≤ -δ := by
  intro hev
  have hD : ∀ t, HasDerivAt (fun t => -f (-t)) (f' (-t)) t := fun t => by
    have h1 : HasDerivAt (fun t => f (-t)) (f' (-t) * -1) t :=
      (hd (-t)).comp t (hasDerivAt_neg' t)
    exact h1.neg.congr_deriv (by ring)
  exact not_eventually_deriv_le_neg (f := fun t => -f (-t)) (f' := fun t => f' (-t)) hD
    (B := B) (fun y => by have := hb (-y); linarith) hδ (tendsto_neg_atTop_atBot.eventually hev)

/-- Uniqueness of the zero solution of u'' + c u' = b u forward from a double zero. -/
theorem eq_zero_of_linear {u u1 b : ℝ → ℝ} {c y₀ : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ y, HasDerivAt u (u1 y) y) (h2 : ∀ y, HasDerivAt u1 (-c * u1 y + b y * u y) y)
    (hb : ∀ y, |b y| ≤ 1) (h0 : u y₀ = 0) (h0' : u1 y₀ = 0) : ∀ y, y₀ ≤ y → u y = 0 := by
  have hE : ∀ y, HasDerivAt (fun y => (u y * u y + u1 y * u1 y) * exp (-2 * y))
      ((u1 y * u y + u y * u1 y + ((-c * u1 y + b y * u y) * u1 y
        + u1 y * (-c * u1 y + b y * u y))) * exp (-2 * y)
        + (u y * u y + u1 y * u1 y) * (exp (-2 * y) * (-2 * 1))) y := fun y =>
    (((h1 y).mul (h1 y)).add ((h2 y).mul (h2 y))).mul (((hasDerivAt_id' y).const_mul (-2)).exp)
  have hanti : Antitone (fun y => (u y * u y + u1 y * u1 y) * exp (-2 * y)) := by
    refine antitone_of_hasDerivAt_nonpos hE (fun y => ?_)
    have hex := exp_pos (-2 * y)
    have ht : |u y * u1 y| ≤ (u y * u y + u1 y * u1 y) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u y + u1 y), sq_nonneg (u y - u1 y)]
    have hbt : b y * (u y * u1 y) ≤ (u y * u y + u1 y * u1 y) / 2 := by
      calc b y * (u y * u1 y) ≤ |b y * (u y * u1 y)| := le_abs_self _
        _ = |b y| * |u y * u1 y| := abs_mul _ _
        _ ≤ 1 * |u y * u1 y| := mul_le_mul_of_nonneg_right (hb y) (abs_nonneg _)
        _ ≤ (u y * u y + u1 y * u1 y) / 2 := by rw [one_mul]; exact ht
    have hut : u y * u1 y ≤ (u y * u y + u1 y * u1 y) / 2 := (le_abs_self _).trans ht
    have hcu : 0 ≤ c * (u1 y * u1 y) := mul_nonneg hc (mul_self_nonneg _)
    have hfac : (u1 y * u y + u y * u1 y + ((-c * u1 y + b y * u y) * u1 y
        + u1 y * (-c * u1 y + b y * u y))) * exp (-2 * y)
        + (u y * u y + u1 y * u1 y) * (exp (-2 * y) * (-2 * 1))
        = (2 * (u y * u1 y) + 2 * (b y * (u y * u1 y)) - 2 * (c * (u1 y * u1 y))
          - 2 * (u y * u y + u1 y * u1 y)) * exp (-2 * y) := by ring
    show _ ≤ (0:ℝ)
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hex.le
  intro y hy
  have h := hanti hy
  simp only [h0, h0'] at h
  have hex := exp_pos (-2 * y)
  have hsum : u y * u y + u1 y * u1 y ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_pos hcon hex
    linarith
  have hu := mul_self_nonneg (u y)
  have hu1 := mul_self_nonneg (u1 y)
  exact mul_self_eq_zero.mp (by linarith)

end Calculus

variable {κ d c : ℝ}

/-- From ordered barriers to a travelling wave of the tumour invasion system. -/
theorem wave_of_barriers (hκ : 0 < κ) (hd : 0 < d) (hd1 : d < 1) (hc : 0 < c)
    {ub lb : ℝ → ℝ} (hub : Adm ub) (hanti : Antitone ub)
    (hsuper : ∀ y, waveOp c (coefOf κ d) ub y ≤ ub y) (hub0 : Tendsto ub atTop (𝓝 0))
    (hlbm : Measurable lb) (hlb0 : ∀ y, 0 ≤ lb y) (hlble : ∀ y, lb y ≤ ub y)
    (hsub : ∀ y, lb y ≤ waveOp c (coefOf κ d) lb y) (hlbpos : ∃ y₀, ∀ y, y₀ ≤ y → 0 < lb y) :
    ∃ n p m : ℝ → ℝ,
      (∀ y, HasDerivAt n (p y) y ∧ HasDerivAt p (-c * p y - (1 - n y) * n y * (1 - m y)) y ∧
        HasDerivAt m (κ / c * m y * (1 - m y) * n y) y) ∧
      (∀ y, 0 < n y ∧ n y < 1 ∧ p y < 0 ∧ 0 < m y ∧ m y < d) ∧
      Tendsto (fun y => (n y, p y, m y)) atBot (𝓝 (1, 0, 0)) ∧
      Tendsto (fun y => (n y, p y, m y)) atTop (𝓝 (0, 0, d)) := by
  have ha := coef_coefOf hκ hd hd1
  obtain ⟨n, hn, hn_anti, hn_lb, hn_ub, hfix⟩ :=
    exists_fixed hc ha hub hanti hsuper hlbm hlb0 hlble hsub
  obtain ⟨hnc, p, hdn, hdp⟩ := fixed_regular hc ha hn hfix
  have hdN : ∀ y, HasDerivAt (massAhead c n) (-(c⁻¹ * n y)) y :=
    fun y => hasDerivAt_massAhead hn hnc y
  obtain ⟨y₀, hy₀⟩ := hlbpos
  have hnpos : ∀ y, 0 < n y := by
    intro y
    rcases le_total y₀ y with h | h
    · exact (hy₀ y h).trans_le (hn_lb y)
    · exact ((hy₀ y₀ le_rfl).trans_le (hn_lb y₀)).trans_le (hn_anti h)
  have hp0 : ∀ y, p y ≤ 0 := fun y => by
    rw [← (hdn y).deriv]; exact hn_anti.deriv_nonpos
  have hNanti : StrictAnti (massAhead c n) := strictAnti_of_deriv_neg (fun x => by
    rw [(hdN x).deriv]; exact neg_neg_of_pos (mul_pos (inv_pos.mpr hc) (hnpos x)))
  have hNpos : ∀ y, 0 < massAhead c n y := fun y =>
    (massAhead_nonneg hc hn (y + 1)).trans_lt (hNanti (by linarith))
  have hub1 : ∀ᶠ y in atTop, ub y < 1 := (tendsto_order.1 hub0).2 1 one_pos
  -- the density stays below one
  have hn1 : ∀ y, n y < 1 := by
    intro y1
    by_contra hcon
    have hny1 : n y1 = 1 := le_antisymm (hn.le_one y1) (not_lt.mp hcon)
    have hpy1 : p y1 = 0 := by
      have hmax : IsLocalMax n y1 :=
        Filter.Eventually.of_forall fun z => by rw [hny1]; exact hn.le_one z
      exact hmax.hasDerivAt_eq_zero (hdn y1)
    have hzero := eq_zero_of_linear (u := fun y => 1 - n y) (u1 := fun y => -p y)
      (b := fun y => coefOf κ d (massAhead c n y) * n y) (y₀ := y1) hc.le
      (fun y => (hdn y).const_sub 1)
      (fun y => ((hdp y).neg).congr_deriv (by ring))
      (fun y => by
        have h1 := coefOf_pos (κ := κ) hd hd1 (massAhead c n y)
        have h2 := coefOf_le_one (κ := κ) hd hd1 (massAhead c n y)
        rw [abs_of_nonneg (mul_nonneg h1.le (hnpos y).le)]
        nlinarith [hn.le_one y, hnpos y])
      (by simp [hny1]) (by simp [hpy1])
    obtain ⟨Y, hY⟩ := eventually_atTop.mp hub1
    have h1 : 1 - n (max Y y1) = 0 := hzero (max Y y1) (le_max_right _ _)
    have h2 := hY (max Y y1) (le_max_left _ _)
    have h3 := hn_ub (max Y y1)
    linarith
  -- strict monotonicity
  have hpneg : ∀ y, p y < 0 := by
    intro y1
    by_contra hcon
    have hpy : p y1 = 0 := le_antisymm (hp0 y1) (not_lt.mp hcon)
    have hmax : IsLocalMax p y1 :=
      Filter.Eventually.of_forall fun z => by rw [hpy]; exact hp0 z
    have h0 := hmax.hasDerivAt_eq_zero (hdp y1)
    rw [hpy] at h0
    have h1 := coefOf_pos (κ := κ) hd hd1 (massAhead c n y1)
    have h2 := mul_pos (mul_pos h1 (hnpos y1)) (sub_pos.mpr (hn1 y1))
    linarith
  -- the matrix equation
  have hdm : ∀ y, HasDerivAt (fun y => matrixOf κ d (massAhead c n y))
      (κ / c * matrixOf κ d (massAhead c n y) * (1 - matrixOf κ d (massAhead c n y)) * n y) y :=
    fun y => ((hasDerivAt_matrixOf hd hd1 (massAhead c n y)).comp y (hdN y)).congr_deriv
      (by rw [div_eq_mul_inv]; ring)
  have hdp' : ∀ y, HasDerivAt p
      (-c * p y - (1 - n y) * n y * (1 - matrixOf κ d (massAhead c n y))) y := fun y =>
    (hdp y).congr_deriv (by rw [coefOf_eq hd hd1]; ring)
  -- limits at +∞
  have hn_top : Tendsto n atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub0 (fun y => hn.nonneg y) hn_ub
  have hN_top : Tendsto (massAhead c n) atTop (𝓝 0) := by
    rw [massAhead_eq hn]
    have h := ((tendsto_const_nhds (x := ∫ z in Ioi (0:ℝ), n z)).sub
      (intervalIntegral_tendsto_integral_Ioi 0 (hn.int 0) tendsto_id)).const_mul c⁻¹
    simpa using h
  have hm_top : Tendsto (fun y => matrixOf κ d (massAhead c n y)) atTop (𝓝 d) := by
    have h := ((continuous_matrixOf (κ := κ) hd hd1).tendsto 0).comp hN_top
    rwa [matrixOf_zero hd hd1] at h
  -- the auxiliary quantity q = p + c n is nonincreasing
  have hdq : ∀ y, HasDerivAt (fun y => p y + c * n y)
      (-(coefOf κ d (massAhead c n y) * n y * (1 - n y))) y := fun y =>
    ((hdp y).add ((hdn y).const_mul c)).congr_deriv (by ring)
  have hq_anti : Antitone (fun y => p y + c * n y) :=
    antitone_of_hasDerivAt_nonpos hdq (fun y => by
      have h1 := coefOf_pos (κ := κ) hd hd1 (massAhead c n y)
      have := mul_nonneg (mul_nonneg h1.le (hnpos y).le) (sub_nonneg.mpr (hn1 y).le)
      show -(coefOf κ d (massAhead c n y) * n y * (1 - n y)) ≤ 0
      linarith)
  have hp_top : Tendsto p atTop (𝓝 0) := by
    by_cases hex : ∃ Y, p Y + c * n Y < -1
    · exfalso
      obtain ⟨Y, hY⟩ := hex
      refine not_eventually_deriv_le_neg hdn (B := 0) (fun y => by linarith [hn.nonneg y])
        one_pos ?_
      filter_upwards [eventually_ge_atTop Y] with y hy
      have h1 := hq_anti hy
      have h2 := mul_nonneg hc.le (hn.nonneg y)
      simp only at h1
      linarith
    · push Not at hex
      have hbdd : BddBelow (range fun y => p y + c * n y) :=
        ⟨-1, by rintro _ ⟨y, rfl⟩; exact hex y⟩
      have hq := tendsto_atTop_ciInf hq_anti hbdd
      have hp : Tendsto p atTop (𝓝 ((⨅ y, (p y + c * n y)) - c * 0)) := by
        have := hq.sub (hn_top.const_mul c)
        simpa using this
      set ℓ := (⨅ y, (p y + c * n y)) - c * 0 with hℓ
      have hℓ0 : ℓ ≤ 0 := le_of_tendsto' hp hp0
      rcases hℓ0.lt_or_eq with hneg | heq
      · exfalso
        refine not_eventually_deriv_le_neg hdn (B := 0) (fun y => by linarith [hn.nonneg y])
          (δ := -ℓ / 2) (by linarith) ?_
        filter_upwards [(tendsto_order.1 hp).2 (ℓ / 2) (by linarith)] with y hy
        linarith
      · rwa [heq] at hp
  -- limits at -∞
  have hbddn : BddAbove (range n) := ⟨1, by rintro _ ⟨y, rfl⟩; exact hn.le_one y⟩
  have hn_bot := tendsto_atBot_ciSup hn_anti hbddn
  set L := ⨆ y, n y with hL
  have hL0 : 0 < L := (hnpos 0).trans_le (le_ciSup hbddn 0)
  have hL1 : L ≤ 1 := ciSup_le fun y => hn.le_one y
  have hp_bot : Tendsto p atBot (𝓝 0) := by
    have hbdd : BddAbove (range fun y => p y + c * n y) :=
      ⟨c, by rintro _ ⟨y, rfl⟩; nlinarith [hp0 y, hn.le_one y]⟩
    have hq := tendsto_atBot_ciSup hq_anti hbdd
    have hp : Tendsto p atBot (𝓝 ((⨆ y, (p y + c * n y)) - c * L)) := by
      have := hq.sub (hn_bot.const_mul c)
      simpa using this
    set ℓ := (⨆ y, (p y + c * n y)) - c * L with hℓ
    have hℓ0 : ℓ ≤ 0 := le_of_tendsto' hp hp0
    rcases hℓ0.lt_or_eq with hneg | heq
    · exfalso
      refine not_eventually_deriv_le_neg_atBot hdn (B := 1) (fun y => hn.le_one y)
        (δ := -ℓ / 2) (by linarith) ?_
      filter_upwards [(tendsto_order.1 hp).2 (ℓ / 2) (by linarith)] with y hy
      linarith
    · rwa [heq] at hp
  have hN_bot : Tendsto (massAhead c n) atBot atTop := by
    have hD : ∀ y, HasDerivAt (fun y => massAhead c n y + c⁻¹ * n 0 * y)
        (-(c⁻¹ * n y) + c⁻¹ * n 0) y := fun y =>
      ((hdN y).add ((hasDerivAt_id' y).const_mul (c⁻¹ * n 0))).congr_deriv (by ring)
    have hantiN : AntitoneOn (fun y => massAhead c n y + c⁻¹ * n 0 * y) (Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
      · exact (continuous_iff_continuousAt.mpr fun y => (hD y).continuousAt).continuousOn
      · exact fun y _ => (hD y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Iic] at hy
        rw [(hD y).deriv]
        have h1 := hn_anti (le_of_lt hy)
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc).le
        linarith
    have hlow : ∀ y, y ≤ 0 → c⁻¹ * n 0 * (-y) ≤ massAhead c n y := by
      intro y hy
      have h1 := hantiN (mem_Iic.mpr hy) (mem_Iic.mpr le_rfl) hy
      have h2 := massAhead_nonneg hc hn 0
      simp only at h1
      linarith
    have hpos : 0 < c⁻¹ * n 0 := mul_pos (inv_pos.mpr hc) (hnpos 0)
    refine tendsto_atTop_mono' atBot ?_ (tendsto_neg_atBot_atTop.const_mul_atTop hpos)
    filter_upwards [eventually_le_atBot 0] with y hy
    exact hlow y hy
  have hm_bot : Tendsto (fun y => matrixOf κ d (massAhead c n y)) atBot (𝓝 0) :=
    (tendsto_matrixOf_atTop hκ hd hd1).comp hN_bot
  have hL_eq : L = 1 := by
    by_contra hne
    have hLlt : L < 1 := lt_of_le_of_ne hL1 hne
    have hη : 0 < L * (1 - L) := mul_pos hL0 (sub_pos.mpr hLlt)
    have hlim : Tendsto (fun y => -c * p y - (1 - n y) * n y
        * (1 - matrixOf κ d (massAhead c n y))) atBot (𝓝 (-c * 0 - (1 - L) * L * (1 - 0))) :=
      (hp_bot.const_mul (-c)).sub
        (((hn_bot.const_sub 1).mul hn_bot).mul (hm_bot.const_sub 1))
    refine not_eventually_deriv_le_neg_atBot hdp' (B := 0) hp0 (δ := L * (1 - L) / 2)
      (by linarith) ?_
    filter_upwards [(tendsto_order.1 hlim).2 (-(L * (1 - L) / 2)) (by nlinarith)] with y hy
    exact hy.le
  rw [hL_eq] at hn_bot
  refine ⟨n, p, fun y => matrixOf κ d (massAhead c n y), fun y => ⟨hdn y, hdp' y, hdm y⟩,
    fun y => ⟨hnpos y, hn1 y, hpneg y, matrixOf_pos hd hd1 _, matrixOf_lt hκ hd hd1 (hNpos y)⟩,
    hn_bot.prodMk_nhds (hp_bot.prodMk_nhds hm_bot),
    hn_top.prodMk_nhds (hp_top.prodMk_nhds hm_top)⟩

end TumourInvasion.Engine


namespace TumourInvasion.Engine
open Filter Set Topology MeasureTheory Real

theorem hasDerivAt_exp_mul (r y : ℝ) : HasDerivAt (fun y : ℝ => exp (r * y)) (r * exp (r * y)) y :=
  (((hasDerivAt_id' y).const_mul r).exp).congr_deriv (by ring)

variable {κ d c lam : ℝ}

theorem adm_upper (hl : 0 < lam) : Adm (fun z : ℝ => min 1 (exp (-lam * z))) := by
  refine ⟨by fun_prop, fun y => le_min zero_le_one (exp_pos _).le, fun y => min_le_left _ _,
    fun y => ?_⟩
  refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -lam < 0) y)
    (by fun_prop : Measurable fun z : ℝ => min 1 (exp (-lam * z))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (exp_pos _).le)]
  exact min_le_right _ _

theorem antitone_upper (hl : 0 < lam) : Antitone (fun z : ℝ => min 1 (exp (-lam * z))) := by
  intro y z hyz
  exact min_le_min le_rfl (exp_le_exp.mpr (by nlinarith))

theorem tendsto_upper (hl : 0 < lam) :
    Tendsto (fun z : ℝ => min 1 (exp (-lam * z))) atTop (𝓝 0) := by
  have he : Tendsto (fun z : ℝ => exp (-lam * z)) atTop (𝓝 0) := tendsto_exp_neg_mul hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun z => le_min zero_le_one (exp_pos _).le) (fun z => min_le_right _ _)


section Lower
variable {δ M : ℝ}

/-- The comparison function of the lower barrier. -/
noncomputable def lowerFn (lam δ M : ℝ) (y : ℝ) : ℝ := exp (-lam * y) - M * exp (-(lam + δ) * y)

theorem lowerFn_pos_imp (hδ : 0 < δ) (hM : 1 ≤ M) {y : ℝ} (hy : 0 < lowerFn lam δ M y) :
    0 < y := by
  by_contra hcon
  push Not at hcon
  have h1 : exp (-lam * y) ≤ exp (-(lam + δ) * y) := exp_le_exp.mpr (by nlinarith)
  have h2 := exp_pos (-(lam + δ) * y)
  simp only [lowerFn] at hy
  nlinarith

theorem lowerFn_le_exp (hM : 1 ≤ M) (y : ℝ) : lowerFn lam δ M y ≤ exp (-lam * y) := by
  have h2 := exp_pos (-(lam + δ) * y)
  simp only [lowerFn]; nlinarith

theorem lowerFn_le_one (hl : 0 < lam) (hδ : 0 < δ) (hM : 1 ≤ M) (y : ℝ) :
    lowerFn lam δ M y ≤ 1 := by
  by_cases hpos : 0 < lowerFn lam δ M y
  · have hy := lowerFn_pos_imp (lam := lam) hδ hM hpos
    have : exp (-lam * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact (lowerFn_le_exp hM y).trans this
  · push Not at hpos; linarith

theorem lowerFn_eventually_pos (hδ : 0 < δ) (hM : 1 ≤ M) :
    ∃ y₀, ∀ y, y₀ ≤ y → 0 < lowerFn lam δ M y := by
  refine ⟨Real.log M / δ + 1, fun y hy => ?_⟩
  have hM0 : 0 < M := by linarith
  have h1 : Real.log M < δ * y := by
    have : Real.log M / δ < y := by linarith
    rwa [div_lt_iff₀ hδ, mul_comm] at this
  have h2 : M < exp (δ * y) := by
    rw [← Real.exp_log hM0]; exact exp_lt_exp.mpr h1
  have h3 : exp (-(lam + δ) * y) * exp (δ * y) = exp (-lam * y) := by
    rw [← exp_add]; congr 1; ring
  have h4 := exp_pos (-(lam + δ) * y)
  simp only [lowerFn]
  nlinarith

theorem sub_lower (hκ : 0 < κ) (hd : 0 < d) (hd1 : d < 1) (hc : 0 < c) (hl : 0 < lam)
    (hroot : lam ^ 2 - c * lam + (1 - d) = 0) (hδ : 0 < δ) (hδl : δ ≤ lam) (hM : 1 ≤ M)
    (hMθ : 1 ≤ M * (δ * (c - 2 * lam - δ))) :
    ∀ y, max 0 (lowerFn lam δ M y)
      ≤ waveOp c (coefOf κ d) (fun z : ℝ => max 0 (lowerFn lam δ M z)) y := by
  have ha := coef_coefOf hκ hd hd1
  have hcont : Continuous (fun z : ℝ => max 0 (lowerFn lam δ M z)) := by
    unfold lowerFn; fun_prop
  have hadm : Adm (fun z : ℝ => max 0 (lowerFn lam δ M z)) :=
    (adm_upper (lam := lam) hl).of_le hcont.measurable (fun y => le_max_left _ _) (fun y => by
      refine max_le (le_min zero_le_one (exp_pos _).le) (le_min ?_ (lowerFn_le_exp hM y))
      exact lowerFn_le_one hl hδ hM y)
  have hvc : Continuous (lowerFn lam δ M) := by unfold lowerFn; fun_prop
  have key := le_waveOp_of_sub hc ha hadm hcont (v := lowerFn lam δ M)
    (v1 := fun y : ℝ => -lam * exp (-lam * y) - M * (-(lam + δ) * exp (-(lam + δ) * y)))
    (v2 := fun y : ℝ => -lam * (-lam * exp (-lam * y))
      - M * (-(lam + δ) * (-(lam + δ) * exp (-(lam + δ) * y))))
    hvc (C := 1) (lowerFn_le_one hl hδ hM) ?_
  · intro y
    exact max_le (waveOp_mem hc ha hadm y).1 (key y)
  · intro y hy
    have hy0 := lowerFn_pos_imp (lam := lam) hδ hM hy
    have hD1 : ∀ z, HasDerivAt (lowerFn lam δ M)
        (-lam * exp (-lam * z) - M * (-(lam + δ) * exp (-(lam + δ) * z))) z := fun z =>
      (hasDerivAt_exp_mul (-lam) z).sub ((hasDerivAt_exp_mul (-(lam + δ)) z).const_mul M)
    have hD2 : HasDerivAt
        (fun y : ℝ => -lam * exp (-lam * y) - M * (-(lam + δ) * exp (-(lam + δ) * y)))
        (-lam * (-lam * exp (-lam * y))
          - M * (-(lam + δ) * (-(lam + δ) * exp (-(lam + δ) * y)))) y :=
      ((hasDerivAt_exp_mul (-lam) y).const_mul (-lam)).sub
        (((hasDerivAt_exp_mul (-(lam + δ)) y).const_mul (-(lam + δ))).const_mul M)
    refine ⟨max_eq_right hy.le, Filter.Eventually.of_forall hD1, hD2, ?_⟩
    have hS0 := massAhead_nonneg hc hadm y
    have hA0 : 1 - d ≤ coefOf κ d (massAhead c (fun z : ℝ => max 0 (lowerFn lam δ M z)) y) := by
      have h := coefOf_mono hκ hd hd1 hS0
      have h0 : coefOf κ d 0 = 1 - d := by simp [coefOf]
      rwa [h0] at h
    have hA1 := coefOf_le_one (κ := κ) hd hd1
      (massAhead c (fun z : ℝ => max 0 (lowerFn lam δ M z)) y)
    set A := coefOf κ d (massAhead c (fun z : ℝ => max 0 (lowerFn lam δ M z)) y)
    have hE := exp_pos (-lam * y)
    have hF := exp_pos (-(lam + δ) * y)
    have hE2 : exp (-lam * y) * exp (-lam * y) ≤ exp (-(lam + δ) * y) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by nlinarith)
    have hu1 := lowerFn_le_one hl hδ hM y
    have huE := lowerFn_le_exp (lam := lam) (δ := δ) hM y
    have hu2 : lowerFn lam δ M y * lowerFn lam δ M y ≤ exp (-(lam + δ) * y) :=
      (mul_le_mul huE huE hy.le hE.le).trans hE2
    have hlin : -lam * (-lam * exp (-lam * y))
        - M * (-(lam + δ) * (-(lam + δ) * exp (-(lam + δ) * y)))
        + c * (-lam * exp (-lam * y) - M * (-(lam + δ) * exp (-(lam + δ) * y)))
        = -(1 - d) * lowerFn lam δ M y
          + M * (δ * (c - 2 * lam - δ)) * exp (-(lam + δ) * y) := by
      simp only [lowerFn]
      linear_combination (exp (-lam * y) - M * exp (-(lam + δ) * y)) * hroot
    rw [hlin]
    have h5 : exp (-(lam + δ) * y) ≤ M * (δ * (c - 2 * lam - δ)) * exp (-(lam + δ) * y) := by
      nlinarith
    have h6 : (1 - d) * (lowerFn lam δ M y * (1 - lowerFn lam δ M y))
        ≤ A * lowerFn lam δ M y * (1 - lowerFn lam δ M y) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hA0 (mul_nonneg hy.le (sub_nonneg.mpr hu1))
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ d) (mul_self_nonneg (lowerFn lam δ M y))]

end Lower

end TumourInvasion.Engine

namespace TumourInvasion.Mono
open Set Filter Real MeasureTheory TumourInvasion.Engine OMA.S_arxiv_2107_11106
open scoped Topology

private theorem monoOn_segment {l r : ℝ} {f v : ℝ → ℝ}
    (df : ∀ x, HasDerivAt f (v x) x) (sign : ∀ x ∈ Icc l r, 0 ≤ v x) :
    MonotoneOn f (Icc l r) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l r)
    (fun x _ => (df x).continuousAt.continuousWithinAt)
    (fun x _ => (df x).hasDerivWithinAt) (fun x hx => sign x (interior_subset hx))

private noncomputable def den (c w z : ℝ) := (z-c/2)^2 + w^2
private noncomputable def phase (c w z : ℝ) :=
  log (den c w z) / 2 + c/(2*w) * arctan ((z-c/2)/w)

private theorem dphase {c w : ℝ} (hw : 0 < w) (z : ℝ) :
    HasDerivAt (phase c w) (z / den c w z) z := by
  have hq : 0 < den c w z := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hw)
  have hD := ((((hasDerivAt_id' z).sub_const (c/2)).pow 2).add_const (w^2))
  have h := ((hD.log hq.ne').div_const 2).add
    (((((hasDerivAt_id' z).sub_const (c/2)).div_const w).arctan).const_mul (c/(2*w)))
  apply h.congr_deriv
  dsimp [den, id]
  have hp : 0 < w^2 + (z-c/2)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hw) (sq_nonneg _)
  field_simp [hw.ne', den] ; ring

private theorem phase_range {c w : ℝ} (hc : 0 < c) (hw : 0 < w) :
    phase c w c - phase c w 0 < c * π / (2*w) := by
  have hden : den c w c = den c w 0 := by unfold den; ring
  have hsym : (0 - c/2)/w = -((c-c/2)/w) := by ring
  unfold phase
  rw [hden, hsym, arctan_neg]
  have h := mul_lt_mul_of_pos_left (arctan_lt_pi_div_two ((c-c/2)/w))
    (show 0 < c/(2*w) by positivity)
  linarith only [h, show c/(2*w)*(π/2)*2 = c*π/(2*w) by ring]

private theorem phase_monotone {c w : ℝ} (hw : 0 < w) :
    MonotoneOn (phase c w) (Icc 0 c) :=
  monoOn_segment (dphase hw) (fun _ hz => div_nonneg hz.1
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- The Riccati equation bounds the log-density drop across a strip with reaction ≥ G. -/
theorem phase_strip {c G w l r : ℝ} (hc : 0 < c) (hw : 0 < w)
    (hw2 : w^2 = G-c^2/4) (hlr : l ≤ r) {n z g : ℝ → ℝ}
    (hn : ∀ y, 0 < n y) (dn : ∀ y, HasDerivAt n (-z y*n y) y)
    (dz : ∀ y, HasDerivAt z (z y ^ 2-c*z y+g y) y)
    (hz : ∀ y, z y ∈ Icc 0 c) (hg : ∀ y ∈ Icc l r, G ≤ g y) :
    log (n l) - log (n r) < c*π/(2*w) := by
  let f := fun y => phase c w (z y)+log (n y)
  have df y : HasDerivAt f ((z y / den c w (z y))*(g y-G)) y := by
    apply (((dphase hw (z y)).comp y (dz y)).add ((dn y).log (hn y).ne')).congr_deriv
    have hq : 0 < den c w (z y) := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hw)
    have hid : z y^2 - c*z y + g y = den c w (z y) + (g y-G) := by unfold den; nlinarith only [hw2]
    rw [hid]; field_simp [hq.ne', (hn y).ne'] ; ring
  have hinc := monoOn_segment df (fun y hy => mul_nonneg
    (div_nonneg (hz y).1 (add_nonneg (sq_nonneg _) (sq_nonneg _))) (sub_nonneg.mpr (hg y hy)))
  have increase := hinc (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr
  change phase c w (z l)+log (n l) ≤ phase c w (z r)+log (n r) at increase
  have lower := phase_monotone hw (left_mem_Icc.mpr hc.le) (hz l) (hz l).1
  have upper := phase_monotone hw (hz r) (right_mem_Icc.mpr hc.le) (hz r).2
  linarith only [increase,lower,upper,phase_range hc hw]


/-- Exact Ablowitz-Zeppetella travelling wave at `d = 0`, `c = 5 / sqrt 6`. -/
theorem ablowitz_zeppetella (κ : ℝ) : 5 / sqrt 6 ∈ waveSpeeds κ 0 := by
  set s : ℝ := 1 / sqrt 6 with hs_def
  set c : ℝ := 5 / sqrt 6 with hc_def
  have hsq6 : 0 < sqrt 6 := sqrt_pos.mpr (by norm_num)
  have hsq6_sq : sqrt 6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have hs0 : 0 < s := div_pos one_pos hsq6
  have hc0 : 0 < c := div_pos (by norm_num) hsq6
  have hs2 : s ^ 2 = 1 / 6 := by
    rw [hs_def, div_pow, one_pow, hsq6_sq]
  have hcs : c * s = 5 / 6 := by
    rw [hc_def, hs_def, div_mul_div_comm, mul_one, ← sq, hsq6_sq]
  let u : ℝ → ℝ := fun y => (1 + exp (s * y))⁻¹
  let n : ℝ → ℝ := fun y => u y ^ 2
  let p : ℝ → ℝ := fun y => -2 * s * u y ^ 2 * (1 - u y)
  let m : ℝ → ℝ := fun _ => 0
  have hden_pos : ∀ y, 0 < 1 + exp (s * y) := fun y => by linarith [exp_pos (s * y)]
  have hu_pos : ∀ y, 0 < u y := fun y => inv_pos.mpr (hden_pos y)
  have hu_lt1 : ∀ y, u y < 1 := fun y => by
    have h1 : 1 < 1 + exp (s * y) := by linarith [exp_pos (s * y)]
    exact inv_lt_one_of_one_lt₀ h1
  have hdu : ∀ y, HasDerivAt u (-s * u y * (1 - u y)) y := fun y => by
    have he : HasDerivAt (fun z => 1 + exp (s * z)) (s * exp (s * y)) y := by
      simpa using (hasDerivAt_exp_mul s y).const_add 1
    have hinv := he.inv (hden_pos y).ne'
    refine hinv.congr_deriv ?_
    have h1 : 1 - u y = exp (s * y) / (1 + exp (s * y)) := by
      simp only [u]; field_simp [(hden_pos y).ne']; ring
    rw [h1]
    simp only [u]
    field_simp [(hden_pos y).ne']
  have hdn : ∀ y, HasDerivAt n (p y) y := fun y => by
    have h := (hdu y).pow 2
    refine h.congr_deriv ?_
    simp only [p]; ring
  have hdp : ∀ y, HasDerivAt p (-c * p y - (1 - n y) * n y * (1 - m y)) y := fun y => by
    have ha : HasDerivAt (fun z => u z ^ 2) (2 * u y * (-s * u y * (1 - u y))) y := by
      have h := (hasDerivAt_pow 2 (u y)).comp y (hdu y)
      exact h.congr_deriv (by ring)
    have hb : HasDerivAt (fun z => 1 - u z) (-(-s * u y * (1 - u y))) y := (hdu y).const_sub 1
    have h1 : HasDerivAt (fun z => u z ^ 2 * (1 - u z))
        ((2 * u y * (-s * u y * (1 - u y))) * (1 - u y) +
          u y ^ 2 * (-(-s * u y * (1 - u y)))) y := ha.mul hb
    have h2 : HasDerivAt (fun z => -2 * s * (u z ^ 2 * (1 - u z)))
        (-2 * s * ((2 * u y * (-s * u y * (1 - u y))) * (1 - u y) +
          u y ^ 2 * (-(-s * u y * (1 - u y))))) y := h1.const_mul (-2 * s)
    have hp_eq : p = fun z => -2 * s * (u z ^ 2 * (1 - u z)) := funext fun z => by
      simp only [p]; ring
    rw [hp_eq]
    refine h2.congr_deriv ?_
    simp only [n, m]
    linear_combination (2 * u y ^ 2 * (1 - u y) * (2 - 3 * u y)) * hs2
      - (2 * u y ^ 2 * (1 - u y)) * hcs
  have hdm : ∀ y, HasDerivAt m (κ / c * m y * (1 - m y) * n y) y := fun y => by
    simpa [m] using hasDerivAt_const y (0 : ℝ)
  have hsy_bot : Tendsto (fun y => s * y) atBot atBot :=
    tendsto_id.const_mul_atBot hs0
  have hsy_top : Tendsto (fun y => s * y) atTop atTop :=
    tendsto_id.const_mul_atTop hs0
  have hu_bot : Tendsto u atBot (𝓝 1) := by
    have h1 : Tendsto (fun y => 1 + exp (s * y)) atBot (𝓝 (1 + 0)) :=
      (tendsto_exp_atBot.comp hsy_bot).const_add 1
    simpa [u] using h1.inv₀ (by norm_num)
  have hu_top : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun y => 1 + exp (s * y)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (tendsto_exp_atTop.comp hsy_top)
    exact tendsto_inv_atTop_zero.comp h1
  have hn_bot : Tendsto n atBot (𝓝 1) := by simpa [n] using hu_bot.pow 2
  have hn_top : Tendsto n atTop (𝓝 0) := by simpa [n] using hu_top.pow 2
  have hp_bot : Tendsto p atBot (𝓝 0) := by
    have h := ((hu_bot.pow 2).const_mul (-2 * s)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hu_bot)
    simpa [p] using h
  have hp_top : Tendsto p atTop (𝓝 0) := by
    have h := ((hu_top.pow 2).const_mul (-2 * s)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hu_top)
    simpa [p] using h
  refine ⟨hc0, n, p, m, fun y => ⟨hdn y, hdp y, hdm y⟩, fun y => ?_, ?_, ?_⟩
  · refine ⟨sq_pos_of_pos (hu_pos y), ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · have h1 := hu_pos y; have h2 := hu_lt1 y; nlinarith
    · have h1 := sq_pos_of_pos (hu_pos y); have h2 : 0 < 1 - u y := sub_pos.mpr (hu_lt1 y)
      nlinarith [mul_pos (mul_pos hs0 h1) h2]
  · exact hn_bot.prodMk_nhds (hp_bot.prodMk_nhds tendsto_const_nhds)
  · exact hn_top.prodMk_nhds (hp_top.prodMk_nhds tendsto_const_nhds)

/-- At `d = 0`, `waveSpeeds κ 0` is independent of `κ`. -/
theorem waveSpeeds_zero_eq (κ₁ κ₂ : ℝ) : waveSpeeds κ₁ 0 = waveSpeeds κ₂ 0 := by
  ext c
  constructor <;> rintro ⟨hc, n, p, m, hode, hbd, hbot, htop⟩ <;>
    refine ⟨hc, n, p, m, fun y => ?_, hbd, hbot, htop⟩
  · have hm0 : m y = 0 := by
      rcases (hbd y).2.2.2 with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · linarith
    refine ⟨(hode y).1, (hode y).2.1, ?_⟩
    have hdm := (hode y).2.2
    simpa [hm0] using hdm
  · have hm0 : m y = 0 := by
      rcases (hbd y).2.2.2 with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · linarith
    refine ⟨(hode y).1, (hode y).2.1, ?_⟩
    have hdm := (hode y).2.2
    simpa [hm0] using hdm

/-- Admissibility, flux nonnegativity, mass monotonicity, logistic identity, and exponential
tail decay for any travelling wave of `waveSpeeds κ d` with `d ∈ [0, 1)`. -/
theorem wave_props {κ d c : ℝ} (hd1 : d < 1) (hc : 0 < c)
    {n p m : ℝ → ℝ}
    (dn : ∀ y, HasDerivAt n (p y) y)
    (dp : ∀ y, HasDerivAt p (-c * p y - (1 - n y) * n y * (1 - m y)) y)
    (dm : ∀ y, HasDerivAt m (κ / c * m y * (1 - m y) * n y) y)
    (hpos : ∀ y, 0 < n y) (hsmall : ∀ y, n y < 1) (hfall : ∀ y, p y < 0)
    (hm : ∀ y, m y ≤ d)
    (nEnd : Tendsto n atTop (𝓝 0)) (pEnd : Tendsto p atTop (𝓝 0))
    (mEnd : Tendsto m atTop (𝓝 d)) :
    Adm n ∧ (∀ y, 0 ≤ p y + c * n y) ∧ (∀ y, 0 < massAhead c n y) ∧
    StrictAnti (massAhead c n) ∧
    (0 < d → ∀ y, 1 - m y = coefOf κ d (massAhead c n y)) ∧
    ∃ Y α CS Cn : ℝ, 0 < α ∧ 0 < CS ∧ 0 < Cn ∧
      (∀ y, Y ≤ y → massAhead c n y ≤ CS * exp (-α * y)) ∧
      (∀ y, Y + 1 ≤ y → n y ≤ Cn * exp (-α * y)) := by
  have hnc : Continuous n := continuous_iff_continuousAt.mpr fun y => (dn y).continuousAt
  have hmc : Continuous m := continuous_iff_continuousAt.mpr fun y => (dm y).continuousAt
  have hanti : Antitone n := antitone_of_hasDerivAt_nonpos dn (fun y => (hfall y).le)
  have hv : 0 < 1 - d := sub_pos.mpr hd1
  have hR0 : ∀ y, 0 ≤ (1 - n y) * n y * (1 - m y) := fun y =>
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (hsmall y).le) (hpos y).le) (by linarith [hm y])
  have hdq : ∀ y, HasDerivAt (fun y => p y + c * n y) (-((1 - n y) * n y * (1 - m y))) y :=
    fun y => ((dp y).add ((dn y).const_mul c)).congr_deriv (by ring)
  have hq_anti : Antitone (fun y => p y + c * n y) :=
    antitone_of_hasDerivAt_nonpos hdq (fun y => by
      show -((1 - n y) * n y * (1 - m y)) ≤ 0
      linarith [hR0 y])
  have hq_lim : Tendsto (fun y => p y + c * n y) atTop (𝓝 0) := by
    simpa using pEnd.add (nEnd.const_mul c)
  have hq0 : ∀ y, 0 ≤ p y + c * n y := fun y =>
    le_of_tendsto hq_lim (by
      filter_upwards [eventually_ge_atTop y] with z hz
      exact hq_anti hz)
  have hnorm : ∀ z, ‖n z‖ = n z := fun z => Real.norm_of_nonneg (hpos z).le
  have hRc : Continuous fun z => (1 - n z) * n z * (1 - m z) := by fun_prop
  have hint : ∀ y, IntegrableOn n (Ioi y) := by
    intro y
    have hny : 0 < 1 - n y := sub_pos.mpr (hsmall y)
    have hK : 0 < (1 - n y) * (1 - d) := mul_pos hny hv
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      ((p y + c * n y) / ((1 - n y) * (1 - d))) y (b := fun Y : ℝ => Y) (l := atTop)
      (fun Y => hnc.integrableOn_Ioc) tendsto_id ?_
    filter_upwards [eventually_ge_atTop y] with Y hY
    have h1 : ∫ z in y..Y, -((1 - n z) * n z * (1 - m z))
        = (p Y + c * n Y) - (p y + c * n y) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hdq z)
        (hRc.neg.intervalIntegrable y Y)
    have h2 : ∫ z in y..Y, (1 - n y) * (1 - d) * n z
        ≤ ∫ z in y..Y, (1 - n z) * n z * (1 - m z) :=
      intervalIntegral.integral_mono_on hY ((continuous_const.mul hnc).intervalIntegrable y Y)
        (hRc.intervalIntegrable y Y) (fun z hz => by
          have h3 : n z ≤ n y := hanti hz.1
          have h5 := hpos z
          have h6 : (1 - n y) * (1 - d) ≤ (1 - n z) * (1 - m z) :=
            mul_le_mul (by linarith) (by linarith [hm z]) hv.le (by linarith [hsmall z])
          nlinarith [mul_le_mul_of_nonneg_right h6 h5.le])
    rw [intervalIntegral.integral_neg] at h1
    rw [intervalIntegral.integral_const_mul] at h2
    simp only [hnorm]
    rw [le_div_iff₀ hK]
    nlinarith [hq0 Y]
  have hadm : Adm n := ⟨hnc.measurable, fun y => (hpos y).le, fun y => (hsmall y).le, hint⟩
  have hdS : ∀ y, HasDerivAt (massAhead c n) (-(c⁻¹ * n y)) y :=
    fun y => hasDerivAt_massAhead hadm hnc y
  have hSanti : StrictAnti (massAhead c n) := strictAnti_of_deriv_neg (fun x => by
    rw [(hdS x).deriv]; exact neg_neg_of_pos (mul_pos (inv_pos.mpr hc) (hpos x)))
  have hSpos : ∀ y, 0 < massAhead c n y := fun y =>
    (massAhead_nonneg hc hadm (y + 1)).trans_lt (hSanti (by linarith))
  have hStop : Tendsto (massAhead c n) atTop (𝓝 0) := by
    rw [massAhead_eq hadm]
    have h := ((tendsto_const_nhds (x := ∫ z in Ioi (0 : ℝ), n z)).sub
      (intervalIntegral_tendsto_integral_Ioi 0 (hadm.int 0) tendsto_id)).const_mul c⁻¹
    simpa using h
  -- logistic matrix identity when d > 0
  have hlog : 0 < d → ∀ y, 1 - m y = coefOf κ d (massAhead c n y) := by
    intro hd0
    have hm1 : ∀ y, 0 < 1 - m y := fun y => by linarith [hm y]
    have hdΨ : ∀ y, HasDerivAt (fun y => m y / (1 - m y) * exp (κ * massAhead c n y)) 0 y := by
      intro y
      have h1 : HasDerivAt (fun y => m y / (1 - m y)) _ y :=
        (dm y).div ((dm y).const_sub 1) (hm1 y).ne'
      have h2 := ((hdS y).const_mul κ).exp
      have h4 : HasDerivAt (fun y => m y / (1 - m y) * exp (κ * massAhead c n y)) _ y :=
        h1.mul h2
      refine h4.congr_deriv ?_
      have h5 := (hm1 y).ne'
      have h6 := hc.ne'
      try dsimp only
      field_simp
      ring
    have hconst : ∀ x y, m x / (1 - m x) * exp (κ * massAhead c n x)
        = m y / (1 - m y) * exp (κ * massAhead c n y) :=
      is_const_of_deriv_eq_zero (fun y => (hdΨ y).differentiableAt) (fun y => (hdΨ y).deriv)
    have hlim : Tendsto (fun y => m y / (1 - m y) * exp (κ * massAhead c n y)) atTop
        (𝓝 (d / (1 - d) * exp (κ * 0))) :=
      (mEnd.div (mEnd.const_sub 1) hv.ne').mul
        ((Real.continuous_exp.tendsto _).comp (hStop.const_mul κ))
    have hval : ∀ y, m y / (1 - m y) * exp (κ * massAhead c n y) = d / (1 - d) := by
      intro y
      have h : Tendsto (fun x => m x / (1 - m x) * exp (κ * massAhead c n x)) atTop
          (𝓝 (m y / (1 - m y) * exp (κ * massAhead c n y))) := by
        have : (fun x => m x / (1 - m x) * exp (κ * massAhead c n x))
            = fun _ => m y / (1 - m y) * exp (κ * massAhead c n y) := funext fun x => hconst x y
        rw [this]; exact tendsto_const_nhds
      have := tendsto_nhds_unique h hlim
      simpa using this
    intro y
    have h := hval y
    have hE' : exp (-κ * massAhead c n y) * exp (κ * massAhead c n y) = 1 := by
      rw [← exp_add, show -κ * massAhead c n y + κ * massAhead c n y = 0 by ring, exp_zero]
    have hden := den_pos (κ := κ) hd0 hd1 (massAhead c n y)
    have h1 : m y * exp (κ * massAhead c n y) * (1 - d) = d * (1 - m y) := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (hm1 y).ne' hv.ne'] at h
      exact h
    have h2 : m y * (1 - d) = d * (1 - m y) * exp (-κ * massAhead c n y) := by
      calc m y * (1 - d)
          = m y * (1 - d) * (exp (-κ * massAhead c n y) * exp (κ * massAhead c n y)) := by
            rw [hE', mul_one]
        _ = (m y * exp (κ * massAhead c n y) * (1 - d)) * exp (-κ * massAhead c n y) := by ring
        _ = d * (1 - m y) * exp (-κ * massAhead c n y) := by rw [h1]
    have hmy : m y = matrixOf κ d (massAhead c n y) := by
      rw [matrixOf, eq_div_iff hden.ne']
      linear_combination h2
    rw [hmy, coefOf_eq hd0 hd1]
  -- exponential tail decay of q, massAhead c n, and n
  obtain ⟨Y, hY_half⟩ := eventually_atTop.mp ((tendsto_order.1 nEnd).2 (1 / 2) (by norm_num))
  set α : ℝ := (1 - d) / (2 * c) with hα_def
  have hα : 0 < α := div_pos hv (by positivity)
  have hq_exp : ∀ y, Y ≤ y → p y + c * n y ≤ (exp (α * Y) * (p Y + c * n Y)) * exp (-α * y) := by
    let f : ℝ → ℝ := fun y => exp (α * y) * (p y + c * n y)
    have hdf : ∀ y, HasDerivAt f
        (exp (α * y) * (α * (p y + c * n y) - (1 - n y) * n y * (1 - m y))) y := fun y => by
      have h := (hasDerivAt_exp_mul α y).mul (hdq y)
      refine h.congr_deriv ?_
      ring
    have hf_anti : AntitoneOn f (Ici Y) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici Y)
      · exact (continuous_iff_continuousAt.mpr fun y => (hdf y).continuousAt).continuousOn
      · exact fun y _ => (hdf y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        rw [(hdf y).deriv]
        have hn_half : n y ≤ 1 / 2 := (hY_half y hy.le).le
        have h1m : 1 - d ≤ 1 - m y := by linarith [hm y]
        have hq_le : p y + c * n y ≤ c * n y := by linarith [hfall y]
        have hαq : α * (p y + c * n y) ≤ ((1 - d) / 2) * n y := by
          calc α * (p y + c * n y)
              ≤ α * (c * n y) := mul_le_mul_of_nonneg_left hq_le hα.le
            _ = ((1 - d) / 2) * n y := by rw [hα_def]; field_simp [hc.ne']
        have hprod : ((1 - d) / 2) * n y ≤ (1 - n y) * n y * (1 - m y) := by
          have h1 : (1 - d) / 2 ≤ (1 - n y) * (1 - m y) := by nlinarith
          nlinarith [hpos y]
        exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
    intro y hy
    have hle : f y ≤ f Y := hf_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
    have hmul := mul_le_mul_of_nonneg_right hle (exp_pos (-α * y)).le
    have hcancel : exp (α * y) * (p y + c * n y) * exp (-α * y) = p y + c * n y := by
      have h1 : exp (α * y) * exp (-α * y) = 1 := by
        rw [← exp_add, show α * y + -α * y = 0 by ring, exp_zero]
      calc exp (α * y) * (p y + c * n y) * exp (-α * y)
          = (p y + c * n y) * (exp (α * y) * exp (-α * y)) := by ring
        _ = p y + c * n y := by rw [h1, mul_one]
    rw [hcancel] at hmul
    exact hmul
  have hS_le_q : ∀ y, Y ≤ y → massAhead c n y ≤ (2 / ((1 - d) * c)) * (p y + c * n y) := by
    intro y hy
    have hbound : ∀ W, y ≤ W →
        ((1 - d) / 2) * (∫ z in y..W, n z) ≤ p y + c * n y := by
      intro W hW
      have h1 : ∫ z in y..W, -((1 - n z) * n z * (1 - m z))
          = (p W + c * n W) - (p y + c * n y) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hdq z)
          (hRc.neg.intervalIntegrable y W)
      have h2 : ∫ z in y..W, ((1 - d) / 2) * n z
          ≤ ∫ z in y..W, (1 - n z) * n z * (1 - m z) :=
        intervalIntegral.integral_mono_on hW ((continuous_const.mul hnc).intervalIntegrable y W)
          (hRc.intervalIntegrable y W) (fun z hz => by
            have hn_half : n z ≤ 1 / 2 := (hY_half z (hy.trans hz.1)).le
            have h1m : 1 - d ≤ 1 - m z := by linarith [hm z]
            have hprod : (1 - d) / 2 ≤ (1 - n z) * (1 - m z) := by nlinarith
            nlinarith [hpos z])
      rw [intervalIntegral.integral_neg] at h1
      rw [intervalIntegral.integral_const_mul] at h2
      nlinarith [hq0 W]
    have htend := (intervalIntegral_tendsto_integral_Ioi y (hadm.int y) tendsto_id).const_mul ((1 - d) / 2)
    have hint_le : ((1 - d) / 2) * (∫ z in Ioi y, n z) ≤ p y + c * n y :=
      le_of_tendsto htend (by
        filter_upwards [eventually_ge_atTop y] with W hW
        exact hbound W hW)
    rw [massAhead]
    have hK : 0 < (1 - d) * c := mul_pos hv hc
    have h1 : c⁻¹ * (∫ z in Ioi y, n z) = (2 / ((1 - d) * c)) * (((1 - d) / 2) * ∫ z in Ioi y, n z) := by
      field_simp [hv.ne', hc.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_left hint_le (by positivity)
  set CS : ℝ := (2 / ((1 - d) * c)) * (exp (α * Y) * (p Y + c * n Y)) + 1 with hCS_def
  have hCS0 : 0 < CS := by
    have h1 : 0 ≤ (2 / ((1 - d) * c)) * (exp (α * Y) * (p Y + c * n Y)) :=
      mul_nonneg (by positivity) (mul_nonneg (exp_pos _).le (hq0 Y))
    linarith
  have hS_exp : ∀ y, Y ≤ y → massAhead c n y ≤ CS * exp (-α * y) := by
    intro y hy
    have h1 := hS_le_q y hy
    have h2 := hq_exp y hy
    have h3 : (2 / ((1 - d) * c)) * (p y + c * n y)
        ≤ ((2 / ((1 - d) * c)) * (exp (α * Y) * (p Y + c * n Y))) * exp (-α * y) := by
      calc (2 / ((1 - d) * c)) * (p y + c * n y)
          ≤ (2 / ((1 - d) * c)) * ((exp (α * Y) * (p Y + c * n Y)) * exp (-α * y)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((2 / ((1 - d) * c)) * (exp (α * Y) * (p Y + c * n Y))) * exp (-α * y) := by ring
    have h4 : 0 < exp (-α * y) := exp_pos _
    rw [hCS_def]
    nlinarith
  set Cn : ℝ := c * CS * exp α with hCn_def
  have hCn0 : 0 < Cn := by positivity
  have hn_exp : ∀ y, Y + 1 ≤ y → n y ≤ Cn * exp (-α * y) := by
    intro y hy
    have h1 : n y = ∫ _ in (y - 1)..y, n y := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have h2 : ∫ _ in (y - 1)..y, n y ≤ ∫ z in (y - 1)..y, n z :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hnc.intervalIntegrable _ _) (fun z hz => hanti hz.2)
    have h3 : ∫ z in (y - 1)..y, n z = ∫ z in Ioc (y - 1) y, n z :=
      intervalIntegral.integral_of_le (by linarith)
    have h4 : ∫ z in Ioc (y - 1) y, n z ≤ ∫ z in Ioi (y - 1), n z :=
      setIntegral_mono_set (hadm.int (y - 1))
        (Eventually.of_forall fun z => (hpos z).le)
        (Eventually.of_forall fun z hz => hz.1)
    have h5 : ∫ z in Ioi (y - 1), n z = c * massAhead c n (y - 1) := by
      simp only [massAhead]; field_simp [hc.ne']
    have h6 := hS_exp (y - 1) (by linarith)
    have h7 : exp (-α * (y - 1)) = exp α * exp (-α * y) := by
      rw [← exp_add]; congr 1; ring
    rw [h7] at h6
    have h8 : n y ≤ c * massAhead c n (y - 1) := by linarith
    have h9 : c * massAhead c n (y - 1) ≤ c * (CS * (exp α * exp (-α * y))) :=
      mul_le_mul_of_nonneg_left h6 hc.le
    calc n y ≤ c * (CS * (exp α * exp (-α * y))) := h8.trans h9
      _ = Cn * exp (-α * y) := by rw [hCn_def]; ring
  exact ⟨hadm, hq0, hSpos, hSanti, hlog, Y, α, CS, Cn, hα, hCS0, hCn0, hS_exp, hn_exp⟩

/-- Linear leading-edge speed floor `2 * sqrt (1 - d) ≤ c` for every `d ∈ [0, 1)`. -/
theorem leading_edge_floor_all {κ d c : ℝ} (hd : d ∈ Ico (0 : ℝ) 1)
    (hcw : c ∈ waveSpeeds κ d) : 2 * sqrt (1 - d) ≤ c := by
  obtain ⟨hc, n, p, m, hode, hbd, _, htop⟩ := hcw
  have hdn := fun y => (hode y).1
  have hdp := fun y => (hode y).2.1
  have hdm := fun y => (hode y).2.2
  have hnEnd : Tendsto n atTop (𝓝 0) := (continuous_fst.tendsto _).comp htop
  have hpEnd : Tendsto p atTop (𝓝 0) :=
    (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp htop)
  have hmEnd : Tendsto m atTop (𝓝 d) :=
    (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp htop)
  have hm_le : ∀ y, m y ≤ d := fun y => by
    rcases (hbd y).2.2.2 with ⟨hd0, hm0⟩ | ⟨_, hmd⟩
    · rw [hd0, hm0]
    · exact hmd.le
  obtain ⟨_, hq0, _, _, _, _⟩ := wave_props hd.2 hc hdn hdp hdm
    (fun y => (hbd y).1) (fun y => (hbd y).2.1) (fun y => (hbd y).2.2.1) hm_le hnEnd hpEnd hmEnd
  by_contra hlt
  push Not at hlt
  have hv : 0 < 1 - d := sub_pos.mpr hd.2
  have hsq : sqrt (1 - d) ^ 2 = 1 - d := sq_sqrt hv.le
  have hc2 : c ^ 2 / 4 < 1 - d := by nlinarith [sqrt_nonneg (1 - d)]
  set G : ℝ := (c ^ 2 / 4 + (1 - d)) / 2 with hG_def
  have hG_gt : c ^ 2 / 4 < G := by linarith
  have hG_lt : G < 1 - d := by linarith
  set w : ℝ := sqrt (G - c ^ 2 / 4) with hw_def
  have hw0 : 0 < w := sqrt_pos.mpr (by linarith)
  have hw2 : w ^ 2 = G - c ^ 2 / 4 := sq_sqrt (by linarith)
  have hε : 0 < 1 - G / (1 - d) := by
    have : G / (1 - d) < 1 := (div_lt_one hv).mpr hG_lt
    linarith
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((tendsto_order.1 hnEnd).2 (1 - G / (1 - d)) hε)
  let z : ℝ → ℝ := fun y => -p y / n y
  let g : ℝ → ℝ := fun y => (1 - n y) * (1 - m y)
  have hdn_z : ∀ y, HasDerivAt n (-z y * n y) y := fun y => by
    refine (hdn y).congr_deriv ?_
    simp only [z]; field_simp [(hbd y).1.ne']
  have hdz : ∀ y, HasDerivAt z (z y ^ 2 - c * z y + g y) y := fun y => by
    have h := (hdp y).neg.div (hdn y) (hbd y).1.ne'
    refine h.congr_deriv ?_
    simp only [z, g, Pi.neg_apply]; field_simp [(hbd y).1.ne']; ring
  have hz_mem : ∀ y, z y ∈ Icc 0 c := fun y => by
    have hn0 := (hbd y).1
    constructor
    · exact div_nonneg (by linarith [(hbd y).2.2.1]) hn0.le
    · rw [div_le_iff₀ hn0]; linarith [hq0 y]
  have hg_ge : ∀ y, L ≤ y → G ≤ g y := fun y hy => by
    have h1 : n y < 1 - G / (1 - d) := hL y hy
    have h2 : G / (1 - d) ≤ 1 - n y := by linarith
    have h3 : G ≤ (1 - n y) * (1 - d) := (div_le_iff₀ hv).mp h2
    have h4 : 1 - d ≤ 1 - m y := by linarith [hm_le y]
    have h5 : 0 ≤ 1 - n y := sub_nonneg.mpr (hbd y).2.1.le
    calc G ≤ (1 - n y) * (1 - d) := h3
      _ ≤ (1 - n y) * (1 - m y) := mul_le_mul_of_nonneg_left h4 h5
  have hlog_bd : ∀ r, L ≤ r → log (n L) - c * π / (2 * w) < log (n r) := fun r hr => by
    have h := phase_strip hc hw0 hw2 hr (fun y => (hbd y).1) hdn_z hdz hz_mem
      (fun y hy => hg_ge y hy.1)
    linarith
  have hlog_top : Tendsto (fun r => log (n r)) atTop atBot :=
    tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hnEnd (Eventually.of_forall fun y => (hbd y).1))
  obtain ⟨R, hR⟩ := eventually_atTop.mp (tendsto_atBot.mp hlog_top (log (n L) - c * π / (2 * w)))
  have h1 := hlog_bd (max L R) (le_max_left _ _)
  have h2 := hR (max L R) (le_max_right _ _)
  linarith

/-- Monotonicity of `coefOf` in `(κ, d)`: smaller `κ` and larger `d` give smaller `coefOf`. -/
theorem coefOf_mono_params {κ₁ κ₂ d₁ d₂ s : ℝ}
    (hκ : κ₂ ≤ κ₁) (hd10 : 0 < d₁) (hd12 : d₁ ≤ d₂) (hd21 : d₂ < 1) (hs : 0 ≤ s) :
    coefOf κ₂ d₂ s ≤ coefOf κ₁ d₁ s := by
  have hd11 : d₁ < 1 := lt_of_le_of_lt hd12 hd21
  have hd20 : 0 < d₂ := lt_of_lt_of_le hd10 hd12
  have hD1 := den_pos (κ := κ₁) hd10 hd11 s
  have hD2 := den_pos (κ := κ₂) hd20 hd21 s
  simp only [coefOf]
  rw [div_le_div_iff₀ hD2 hD1]
  have hexp : exp (-κ₁ * s) ≤ exp (-κ₂ * s) := exp_le_exp.mpr (by nlinarith)
  have hcoef : (1 - d₂) * d₁ ≤ (1 - d₁) * d₂ := by nlinarith
  have h1 : (1 - d₂) * d₁ * exp (-κ₁ * s) ≤ (1 - d₁) * d₂ * exp (-κ₂ * s) :=
    mul_le_mul hcoef hexp (exp_pos _).le (by nlinarith)
  nlinarith

/-- Elementary Lipschitz bound for `coefOf κ d`. -/
theorem coefOf_lip {κ d s₁ s₂ : ℝ} (hκ : 0 < κ) (hd0 : 0 < d) (hd1 : d < 1)
    (_hs2 : 0 ≤ s₂) (hle : s₂ ≤ s₁) :
    coefOf κ d s₁ - coefOf κ d s₂ ≤ κ * (s₁ - s₂) := by
  have hD1 := den_pos (κ := κ) hd0 hd1 s₁
  have hD2 := den_pos (κ := κ) hd0 hd1 s₂
  have hdiff : coefOf κ d s₁ - coefOf κ d s₂ =
      ((1 - d) / (1 - d + d * exp (-κ * s₁))) *
      ((d * exp (-κ * s₂)) / (1 - d + d * exp (-κ * s₂))) *
      (1 - exp (-(κ * (s₁ - s₂)))) := by
    have he : exp (-κ * s₂) * exp (-(κ * (s₁ - s₂))) = exp (-κ * s₁) := by
      rw [← exp_add]; congr 1; ring
    rw [coefOf, coefOf, div_sub_div _ _ hD1.ne' hD2.ne', div_mul_div_comm, div_mul_eq_mul_div]
    congr 1
    linear_combination (1 - d) * d * he
  rw [hdiff]
  have hA1 : (1 - d) / (1 - d + d * exp (-κ * s₁)) ≤ 1 :=
    (div_le_one hD1).mpr (by linarith [mul_pos hd0 (exp_pos (-κ * s₁))])
  have hA0 : 0 ≤ (1 - d) / (1 - d + d * exp (-κ * s₁)) :=
    div_nonneg (by linarith) hD1.le
  have hB1 : (d * exp (-κ * s₂)) / (1 - d + d * exp (-κ * s₂)) ≤ 1 :=
    (div_le_one hD2).mpr (by linarith)
  have hB0 : 0 ≤ (d * exp (-κ * s₂)) / (1 - d + d * exp (-κ * s₂)) :=
    div_nonneg (mul_nonneg hd0.le (exp_pos _).le) hD2.le
  have hC1 : 1 - exp (-(κ * (s₁ - s₂))) ≤ κ * (s₁ - s₂) := by
    have := add_one_le_exp (-(κ * (s₁ - s₂)))
    linarith
  have hC0 : 0 ≤ 1 - exp (-(κ * (s₁ - s₂))) := by
    have : exp (-(κ * (s₁ - s₂))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hAB1 : ((1 - d) / (1 - d + d * exp (-κ * s₁))) *
      ((d * exp (-κ * s₂)) / (1 - d + d * exp (-κ * s₂))) ≤ 1 := by
    nlinarith
  have hAB0 : 0 ≤ ((1 - d) / (1 - d + d * exp (-κ * s₁))) *
      ((d * exp (-κ * s₂)) / (1 - d + d * exp (-κ * s₂))) := mul_nonneg hA0 hB0
  calc _ ≤ 1 * (1 - exp (-(κ * (s₁ - s₂)))) := mul_le_mul_of_nonneg_right hAB1 hC0
    _ = 1 - exp (-(κ * (s₁ - s₂))) := one_mul _
    _ ≤ κ * (s₁ - s₂) := hC1

/-- Pointwise upper-barrier verification for the two-exponential perturbation
`ub(y) = min 1 (n₁ y + η * (exp (-lam * y) + exp (-γ * y)))` in all three regions. -/
private theorem super_two_exp
    {κ₂ d₂ c c' lam γ Δ α CS Cn Y_dec Y₀ Y₁ Ystar ε₁ pstar η : ℝ}
    {n₁ p₁ m₁ : ℝ → ℝ}
    (hκ2 : 0 < κ₂) (hd20 : 0 < d₂) (hd21 : d₂ < 1) (hc : 0 < c) (hcc' : c < c')
    (hlam0 : 0 < lam) (hlam_lt_γ : lam < γ) (hΔ0 : 0 < Δ)
    (hroot : lam ^ 2 - c' * lam + (1 - d₂) = 0)
    (hΔ_def : Δ = -(γ ^ 2 - c' * γ + (1 - d₂)))
    (hCS0 : 0 < CS) (hY₀_le_Y₁ : Y₀ ≤ Y₁) (hY₁_ge0 : 0 ≤ Y₁) (hY₁_ge_dec : Y_dec + 1 ≤ Y₁)
    (hε₁_def : ε₁ = c' * lam * (1 - c / c') * massAhead c n₁ Y₁)
    (_hpstar0 : 0 < pstar) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hη_star : η * (exp (-lam * Ystar) + exp (-γ * Ystar)) ≤ ε₁)
    (hη_0 : η * (exp (-lam * Y₀) + exp (-γ * Y₀)) ≤ (c' - c) * pstar)
    (hY₁a : ∀ y, Y₁ ≤ y → (2 * κ₂ * Cn / (c' * lam) + 2 * κ₂ * CS) * exp (-(lam + α - γ) * y) ≤ Δ / 2)
    (hY₁b : ∀ y, Y₁ ≤ y → (4 * κ₂ / (c' * lam)) * exp (-(2 * lam - γ) * y) ≤ Δ / 2)
    (hdn₁ : ∀ y, HasDerivAt n₁ (p₁ y) y)
    (hdp₁ : ∀ y, HasDerivAt p₁ (-c * p₁ y - (1 - n₁ y) * n₁ y * (1 - m₁ y)) y)
    (hn1_pos : ∀ y, 0 < n₁ y) (hn1_lt1 : ∀ y, n₁ y < 1) (hp1_neg : ∀ y, p₁ y < 0)
    (hn1_adm : Adm n₁) (hS1_pos : ∀ y, 0 < massAhead c n₁ y) (hS1_anti : StrictAnti (massAhead c n₁))
    (hS1_exp : ∀ y, Y_dec ≤ y → massAhead c n₁ y ≤ CS * exp (-α * y))
    (hn1_exp : ∀ y, Y_dec + 1 ≤ y → n₁ y ≤ Cn * exp (-α * y))
    (ha2_le_m1 : ∀ y, coefOf κ₂ d₂ (massAhead c n₁ y) ≤ 1 - m₁ y)
    (hn1_ge_half : ∀ y, y ≤ Y₀ → 1 / 2 ≤ n₁ y)
    (hYstar_le : ∀ y, y ≤ Ystar → 1 - n₁ y ≤ ε₁)
    (hp1_bd : ∀ y ∈ Icc Y₀ Y₁, p₁ y ≤ -pstar) :
    let ub : ℝ → ℝ := fun y => min 1 (n₁ y + η * (exp (-lam * y) + exp (-γ * y)))
    Adm ub ∧ (∀ y, waveOp c' (coefOf κ₂ d₂) ub y ≤ ub y) := by
  have hc' : 0 < c' := hc.trans hcc'
  have hγ0 : 0 < γ := hlam0.trans hlam_lt_γ
  have h1d2 : 0 < 1 - d₂ := sub_pos.mpr hd21
  have hn1c : Continuous n₁ := continuous_iff_continuousAt.mpr fun y => (hdn₁ y).continuousAt
  let v : ℝ → ℝ := fun y => η * (exp (-lam * y) + exp (-γ * y))
  let v1 : ℝ → ℝ := fun y => η * (-lam * exp (-lam * y) + -γ * exp (-γ * y))
  let v2 : ℝ → ℝ := fun y => η * (lam ^ 2 * exp (-lam * y) + γ ^ 2 * exp (-γ * y))
  let w : ℝ → ℝ := fun y => n₁ y + v y
  let ub : ℝ → ℝ := fun y => min 1 (w y)
  have hv_pos : ∀ y, 0 < v y := fun y => mul_pos hη0 (add_pos (exp_pos _) (exp_pos _))
  have hv_anti : Antitone v := fun x y hxy =>
    mul_le_mul_of_nonneg_left
      (add_le_add (exp_le_exp.mpr (by nlinarith only [hlam0, hxy]))
        (exp_le_exp.mpr (by nlinarith only [hγ0, hxy]))) hη0.le
  have hvc : Continuous v := by unfold v; fun_prop
  have hwc : Continuous w := hn1c.add hvc
  have hubc : Continuous ub := continuous_const.min hwc
  have hv_int : ∀ y, IntegrableOn v (Ioi y) := fun y =>
    ((integrableOn_exp_mul_Ioi (by linarith : -lam < 0) y).add
      (integrableOn_exp_mul_Ioi (by linarith : -γ < 0) y)).const_mul η
  have hub_adm : Adm ub := by
    refine ⟨hubc.measurable, fun y => le_min zero_le_one (by linarith only [hn1_pos y, hv_pos y]),
      fun y => min_le_left _ _, fun y => ?_⟩
    refine Integrable.mono' ((hn1_adm.int y).add (hv_int y)) hubc.measurable.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by linarith only [hn1_pos z, hv_pos z]))]
    exact min_le_right _ _
  have hSv_le : ∀ y, massAhead c' v y ≤ (1 / (c' * lam)) * v y := fun y => by
    have hI1 : ∫ z in Ioi y, exp (-lam * z) = exp (-lam * y) / lam := by
      rw [integral_exp_mul_Ioi (by linarith : -lam < 0) y]
      have := hlam0.ne'; field_simp
    have hI2 : ∫ z in Ioi y, exp (-γ * z) = exp (-γ * y) / γ := by
      rw [integral_exp_mul_Ioi (by linarith : -γ < 0) y]
      have := hγ0.ne'; field_simp
    have hIv : ∫ z in Ioi y, v z = η * (exp (-lam * y) / lam + exp (-γ * y) / γ) := by
      simp only [v]
      rw [integral_const_mul, integral_add (integrableOn_exp_mul_Ioi (by linarith : -lam < 0) y)
        (integrableOn_exp_mul_Ioi (by linarith : -γ < 0) y), hI1, hI2]
    have hγlam : exp (-γ * y) / γ ≤ exp (-γ * y) / lam :=
      div_le_div_of_nonneg_left (exp_pos _).le hlam0 hlam_lt_γ.le
    simp only [massAhead, hIv]
    have hsum : exp (-lam * y) / lam + exp (-γ * y) / γ ≤ (1 / lam) * (exp (-lam * y) + exp (-γ * y)) := by
      have : (1 / lam) * (exp (-lam * y) + exp (-γ * y)) = exp (-lam * y) / lam + exp (-γ * y) / lam := by ring
      linarith only [hγlam, this]
    have h1 : c'⁻¹ * (η * (exp (-lam * y) / lam + exp (-γ * y) / γ))
        ≤ c'⁻¹ * (η * ((1 / lam) * (exp (-lam * y) + exp (-γ * y)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hη0.le) (inv_pos.mpr hc').le
    calc _ ≤ c'⁻¹ * (η * ((1 / lam) * (exp (-lam * y) + exp (-γ * y)))) := h1
      _ = (1 / (c' * lam)) * v y := by simp only [v]; field_simp [hc'.ne', hlam0.ne']
  have hSub_le : ∀ y, massAhead c' ub y ≤ (c / c') * massAhead c n₁ y + massAhead c' v y := fun y => by
    have hint_le : ∫ z in Ioi y, ub z ≤ ∫ z in Ioi y, (n₁ z + v z) :=
      setIntegral_mono_on (hub_adm.int y) ((hn1_adm.int y).add (hv_int y)) measurableSet_Ioi
        (fun z _ => min_le_right _ _)
    rw [integral_add (hn1_adm.int y) (hv_int y)] at hint_le
    simp only [massAhead]
    have h1 := mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hc').le
    calc c'⁻¹ * ∫ z in Ioi y, ub z
        ≤ c'⁻¹ * ((∫ z in Ioi y, n₁ z) + ∫ z in Ioi y, v z) := h1
      _ = (c / c') * (c⁻¹ * ∫ z in Ioi y, n₁ z) + c'⁻¹ * ∫ z in Ioi y, v z := by
        field_simp [hc.ne', hc'.ne']
  have hdv : ∀ y, HasDerivAt v (v1 y) y := fun y =>
    ((hasDerivAt_exp_mul (-lam) y).add (hasDerivAt_exp_mul (-γ) y)).const_mul η
  have hdv1 : ∀ y, HasDerivAt v1 (v2 y) y := fun y => by
    have h := (((hasDerivAt_exp_mul (-lam) y).const_mul (-lam)).add
      ((hasDerivAt_exp_mul (-γ) y).const_mul (-γ))).const_mul η
    exact h.congr_deriv (by simp only [v2]; ring)
  have hv_lin : ∀ y, v2 y + c' * v1 y = -(1 - d₂) * v y - Δ * η * exp (-γ * y) := fun y => by
    simp only [v, v1, v2, hΔ_def]
    linear_combination (η * exp (-lam * y)) * hroot
  have ha2 := coef_coefOf hκ2 hd20 hd21
  refine ⟨hub_adm, ?_⟩
  have key := waveOp_le_of_super hc' ha2 hub_adm hubc (v := w)
    (v1 := fun y => p₁ y + v1 y)
    (v2 := fun y => (-c * p₁ y - (1 - n₁ y) * n₁ y * (1 - m₁ y)) + v2 y)
    hwc (fun y => by linarith only [hn1_pos y, hv_pos y]) ?_
  · intro y
    exact le_min (waveOp_mem hc' ha2 hub_adm y).2 (key y)
  · intro y hy
    refine ⟨min_eq_right hy.le,
      Eventually.of_forall fun z => (hdn₁ z).add (hdv z),
      (hdp₁ y).add (hdv1 y), ?_⟩
    set A := coefOf κ₂ d₂ (massAhead c' ub y)
    have hA_pos : 0 < A := coefOf_pos hd20 hd21 _
    have hA_le1 : A ≤ 1 := coefOf_le_one hd20 hd21 _
    have hdecomp : (-c * p₁ y - (1 - n₁ y) * n₁ y * (1 - m₁ y) + v2 y)
        + c' * (p₁ y + v1 y) + A * w y * (1 - w y)
        = (c' - c) * p₁ y
          + (A - (1 - m₁ y)) * (n₁ y * (1 - n₁ y))
          + (A - (1 - d₂)) * v y
          - Δ * η * exp (-γ * y)
          - A * (2 * n₁ y + v y) * v y := by
      have hlin := hv_lin y
      simp only [w]
      linear_combination hlin
    rw [hdecomp]
    have hT1_neg : (c' - c) * p₁ y < 0 :=
      mul_neg_of_pos_of_neg (by linarith only [hcc']) (hp1_neg y)
    have hT4_pos : 0 < Δ * η * exp (-γ * y) := by positivity
    have hT5_nonneg : 0 ≤ A * (2 * n₁ y + v y) * v y :=
      mul_nonneg (mul_nonneg hA_pos.le (by linarith only [hn1_pos y, hv_pos y])) (hv_pos y).le
    have hT2_left : y ≤ Y₁ → (A - (1 - m₁ y)) * (n₁ y * (1 - n₁ y)) ≤ 0 := fun hy1 => by
      have hv_le_eps : v y ≤ ε₁ := by
        rcases le_total y Ystar with hys | hys
        · have h1 : v y < 1 - n₁ y := by simp only [w] at hy; linarith only [hy]
          exact h1.le.trans (hYstar_le y hys)
        · exact (hv_anti hys).trans hη_star
      have hSv : massAhead c' v y ≤ (1 - c / c') * massAhead c n₁ Y₁ := by
        calc massAhead c' v y ≤ (1 / (c' * lam)) * v y := hSv_le y
          _ ≤ (1 / (c' * lam)) * ε₁ := mul_le_mul_of_nonneg_left hv_le_eps (by positivity)
          _ = (1 - c / c') * massAhead c n₁ Y₁ := by rw [hε₁_def]; field_simp [hc'.ne', hlam0.ne']
      have hS1_ge : massAhead c n₁ Y₁ ≤ massAhead c n₁ y := hS1_anti.antitone hy1
      have h1cc' : 0 < 1 - c / c' := by
        have : c / c' < 1 := (div_lt_one hc').mpr hcc'
        linarith only [this]
      have hS_le : massAhead c' ub y ≤ massAhead c n₁ y := by
        have hmul : (1 - c / c') * massAhead c n₁ Y₁ ≤ (1 - c / c') * massAhead c n₁ y :=
          mul_le_mul_of_nonneg_left hS1_ge h1cc'.le
        have hring : (c / c') * massAhead c n₁ y + (1 - c / c') * massAhead c n₁ y = massAhead c n₁ y := by ring
        linarith only [hSub_le y, hSv, hmul, hring]
      have hA_le : A ≤ 1 - m₁ y :=
        (coefOf_mono hκ2 hd20 hd21 hS_le).trans (ha2_le_m1 y)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hA_le])
        (mul_nonneg (hn1_pos y).le (sub_nonneg.mpr (hn1_lt1 y).le))
    by_cases hy0 : y ≤ Y₀
    · have hT2 := hT2_left (hy0.trans hY₀_le_Y₁)
      have hn_half := hn1_ge_half y hy0
      have hT35 : (A - (1 - d₂)) * v y - A * (2 * n₁ y + v y) * v y ≤ 0 := by
        have hcoef : A - (1 - d₂) - A * (2 * n₁ y + v y) ≤ 0 := by
          nlinarith only [hA_pos, h1d2, hn_half, hv_pos y]
        have heq : (A - (1 - d₂)) * v y - A * (2 * n₁ y + v y) * v y
            = (A - (1 - d₂) - A * (2 * n₁ y + v y)) * v y := by ring
        rw [heq]
        exact mul_nonpos_of_nonpos_of_nonneg hcoef (hv_pos y).le
      linarith only [hT1_neg, hT2, hT35, hT4_pos]
    · push Not at hy0
      by_cases hy1 : y ≤ Y₁
      · have hT2 := hT2_left hy1
        have hT1 : (c' - c) * p₁ y ≤ -((c' - c) * pstar) := by
          have hp := hp1_bd y ⟨hy0.le, hy1⟩
          nlinarith only [hp, hcc']
        have hT3 : (A - (1 - d₂)) * v y ≤ (c' - c) * pstar := by
          have h1 : A - (1 - d₂) ≤ 1 := by linarith only [hA_le1, h1d2]
          have h2 : v y ≤ v Y₀ := hv_anti hy0.le
          have h4 : (A - (1 - d₂)) * v y ≤ 1 * v y :=
            mul_le_mul_of_nonneg_right h1 (hv_pos y).le
          linarith only [h4, h2, hη_0]
        linarith only [hT1, hT2, hT3, hT4_pos, hT5_nonneg]
      · push Not at hy1
        have hy_ge0 : 0 ≤ y := hY₁_ge0.trans hy1.le
        have hy_ge_dec1 : Y_dec + 1 ≤ y := hY₁_ge_dec.trans hy1.le
        have hy_ge_dec : Y_dec ≤ y := by linarith only [hy_ge_dec1]
        have hEγ_le : exp (-γ * y) ≤ exp (-lam * y) :=
          exp_le_exp.mpr (by nlinarith only [hlam_lt_γ, hy_ge0])
        have hv_le2 : v y ≤ 2 * η * exp (-lam * y) := by
          simp only [v]; nlinarith only [hEγ_le, hη0]
        have hSv_le2 : massAhead c' v y ≤ (2 * η / (c' * lam)) * exp (-lam * y) := by
          calc massAhead c' v y ≤ (1 / (c' * lam)) * v y := hSv_le y
            _ ≤ (1 / (c' * lam)) * (2 * η * exp (-lam * y)) :=
              mul_le_mul_of_nonneg_left hv_le2 (by positivity)
            _ = (2 * η / (c' * lam)) * exp (-lam * y) := by ring
        have hSv_nonneg : 0 ≤ massAhead c' v y := by
          simp only [massAhead]
          exact mul_nonneg (inv_pos.mpr hc').le (setIntegral_nonneg measurableSet_Ioi fun z _ => (hv_pos z).le)
        have hcc1 : (c / c') * massAhead c n₁ y ≤ massAhead c n₁ y := by
          have : c / c' ≤ 1 := (div_le_one hc').mpr hcc'.le
          nlinarith only [this, hS1_pos y]
        have hT2_tail : (A - (1 - m₁ y)) * (n₁ y * (1 - n₁ y))
            ≤ (2 * κ₂ * Cn / (c' * lam)) * η * exp (-(lam + α) * y) := by
          have hA_diff : A - (1 - m₁ y) ≤ κ₂ * massAhead c' v y := by
            have h1 : A - (1 - m₁ y) ≤ A - coefOf κ₂ d₂ (massAhead c n₁ y) := by
              linarith only [ha2_le_m1 y]
            rcases le_total (massAhead c' ub y) (massAhead c n₁ y) with hS | hS
            · have h2 : A ≤ coefOf κ₂ d₂ (massAhead c n₁ y) := coefOf_mono hκ2 hd20 hd21 hS
              have h3 : 0 ≤ κ₂ * massAhead c' v y := mul_nonneg hκ2.le hSv_nonneg
              linarith only [h1, h2, h3]
            · have h2 : A - coefOf κ₂ d₂ (massAhead c n₁ y)
                  ≤ κ₂ * (massAhead c' ub y - massAhead c n₁ y) :=
                coefOf_lip hκ2 hd20 hd21 (hS1_pos y).le hS
              have h3 : massAhead c' ub y - massAhead c n₁ y ≤ massAhead c' v y := by
                linarith only [hSub_le y, hcc1]
              nlinarith only [h1, h2, h3, hκ2]
          have hA_diff2 : A - (1 - m₁ y) ≤ (2 * κ₂ * η / (c' * lam)) * exp (-lam * y) := by
            calc A - (1 - m₁ y) ≤ κ₂ * massAhead c' v y := hA_diff
              _ ≤ κ₂ * ((2 * η / (c' * lam)) * exp (-lam * y)) :=
                mul_le_mul_of_nonneg_left hSv_le2 hκ2.le
              _ = (2 * κ₂ * η / (c' * lam)) * exp (-lam * y) := by ring
          have hn_prod : n₁ y * (1 - n₁ y) ≤ Cn * exp (-α * y) := by
            have h1 : n₁ y * (1 - n₁ y) ≤ n₁ y := by nlinarith only [hn1_pos y, hn1_lt1 y]
            exact h1.trans (hn1_exp y hy_ge_dec1)
          have hexp_mul : exp (-lam * y) * exp (-α * y) = exp (-(lam + α) * y) := by
            rw [← exp_add]; congr 1; ring
          calc (A - (1 - m₁ y)) * (n₁ y * (1 - n₁ y))
              ≤ ((2 * κ₂ * η / (c' * lam)) * exp (-lam * y)) * (n₁ y * (1 - n₁ y)) :=
                mul_le_mul_of_nonneg_right hA_diff2
                  (mul_nonneg (hn1_pos y).le (sub_nonneg.mpr (hn1_lt1 y).le))
            _ ≤ ((2 * κ₂ * η / (c' * lam)) * exp (-lam * y)) * (Cn * exp (-α * y)) :=
                mul_le_mul_of_nonneg_left hn_prod (by positivity)
            _ = (2 * κ₂ * Cn / (c' * lam)) * η * (exp (-lam * y) * exp (-α * y)) := by ring
            _ = (2 * κ₂ * Cn / (c' * lam)) * η * exp (-(lam + α) * y) := by rw [hexp_mul]
        have hT3_tail : (A - (1 - d₂)) * v y
            ≤ (2 * κ₂ * CS) * η * exp (-(lam + α) * y)
              + (4 * κ₂ / (c' * lam)) * η * exp (-2 * lam * y) := by
          have hA0 : coefOf κ₂ d₂ 0 = 1 - d₂ := by simp [coefOf]
          have hSub_pos : 0 ≤ massAhead c' ub y := massAhead_nonneg hc' hub_adm y
          have hA_lip0 : A - (1 - d₂) ≤ κ₂ * massAhead c' ub y := by
            rw [← hA0]
            simpa using coefOf_lip hκ2 hd20 hd21 le_rfl hSub_pos
          have hSub_bd : massAhead c' ub y
              ≤ CS * exp (-α * y) + (2 * η / (c' * lam)) * exp (-lam * y) := by
            linarith only [hSub_le y, hcc1, hS1_exp y hy_ge_dec, hSv_le2]
          have hexp1 : exp (-α * y) * exp (-lam * y) = exp (-(lam + α) * y) := by
            rw [← exp_add]; congr 1; ring
          have hexp2 : exp (-lam * y) * exp (-lam * y) = exp (-2 * lam * y) := by
            rw [← exp_add]; congr 1; ring
          have hηsq : η ^ 2 ≤ η := by nlinarith only [hη0, hη1]
          calc (A - (1 - d₂)) * v y
              ≤ (κ₂ * massAhead c' ub y) * v y :=
                mul_le_mul_of_nonneg_right hA_lip0 (hv_pos y).le
            _ ≤ (κ₂ * (CS * exp (-α * y) + (2 * η / (c' * lam)) * exp (-lam * y))) *
                  (2 * η * exp (-lam * y)) := by
                apply mul_le_mul (mul_le_mul_of_nonneg_left hSub_bd hκ2.le) hv_le2 (hv_pos y).le
                exact mul_nonneg hκ2.le (add_nonneg (mul_nonneg hCS0.le (exp_pos _).le) (by positivity))
            _ = (2 * κ₂ * CS) * η * (exp (-α * y) * exp (-lam * y))
                  + (4 * κ₂ / (c' * lam)) * η ^ 2 * (exp (-lam * y) * exp (-lam * y)) := by ring
            _ = (2 * κ₂ * CS) * η * exp (-(lam + α) * y)
                  + (4 * κ₂ / (c' * lam)) * η ^ 2 * exp (-2 * lam * y) := by rw [hexp1, hexp2]
            _ ≤ (2 * κ₂ * CS) * η * exp (-(lam + α) * y)
                  + (4 * κ₂ / (c' * lam)) * η * exp (-2 * lam * y) := by
                have hnonneg : 0 ≤ (4 * κ₂ / (c' * lam)) * exp (-2 * lam * y) := by positivity
                nlinarith only [hηsq, hnonneg]
        have hfact1 : exp (-(lam + α) * y) = exp (-(lam + α - γ) * y) * exp (-γ * y) := by
          rw [← exp_add]; congr 1; ring
        have hfact2 : exp (-2 * lam * y) = exp (-(2 * lam - γ) * y) * exp (-γ * y) := by
          rw [← exp_add]; congr 1; ring
        have hbd1 := hY₁a y hy1.le
        have hbd2 := hY₁b y hy1.le
        have hT23 : (A - (1 - m₁ y)) * (n₁ y * (1 - n₁ y)) + (A - (1 - d₂)) * v y
            ≤ Δ * η * exp (-γ * y) := by
          have hsum : (A - (1 - m₁ y)) * (n₁ y * (1 - n₁ y)) + (A - (1 - d₂)) * v y
              ≤ ((2 * κ₂ * Cn / (c' * lam) + 2 * κ₂ * CS) * exp (-(lam + α - γ) * y)
                  + (4 * κ₂ / (c' * lam)) * exp (-(2 * lam - γ) * y))
                * (η * exp (-γ * y)) := by
            calc _ ≤ (2 * κ₂ * Cn / (c' * lam)) * η * exp (-(lam + α) * y)
                  + ((2 * κ₂ * CS) * η * exp (-(lam + α) * y)
                    + (4 * κ₂ / (c' * lam)) * η * exp (-2 * lam * y)) :=
                  add_le_add hT2_tail hT3_tail
              _ = ((2 * κ₂ * Cn / (c' * lam) + 2 * κ₂ * CS) * exp (-(lam + α - γ) * y)
                  + (4 * κ₂ / (c' * lam)) * exp (-(2 * lam - γ) * y)) * (η * exp (-γ * y)) := by
                  rw [hfact1, hfact2]; ring
          have hηe : 0 ≤ η * exp (-γ * y) := mul_nonneg hη0.le (exp_pos _).le
          calc _ ≤ ((2 * κ₂ * Cn / (c' * lam) + 2 * κ₂ * CS) * exp (-(lam + α - γ) * y)
                    + (4 * κ₂ / (c' * lam)) * exp (-(2 * lam - γ) * y)) * (η * exp (-γ * y)) := hsum
            _ ≤ (Δ / 2 + Δ / 2) * (η * exp (-γ * y)) :=
              mul_le_mul_of_nonneg_right (add_le_add hbd1 hbd2) hηe
            _ = Δ * η * exp (-γ * y) := by ring
        linarith only [hT1_neg, hT23, hT5_nonneg]

/-- Core comparison theorem: if `0 < κ₂ ≤ κ₁`, `0 ≤ d₁ ≤ d₂ < 1`, `0 < d₂`, and
`c ∈ waveSpeeds κ₁ d₁`, then every strictly larger speed `c' > c` lies in `waveSpeeds κ₂ d₂`. -/
theorem wave_speed_gt_of_le {κ₁ κ₂ d₁ d₂ c c' : ℝ}
    (hκ2 : 0 < κ₂) (hκ : κ₂ ≤ κ₁) (hd10 : 0 ≤ d₁) (hd12 : d₁ ≤ d₂) (hd20 : 0 < d₂) (hd21 : d₂ < 1)
    (hcw : c ∈ waveSpeeds κ₁ d₁) (hcc' : c < c') :
    c' ∈ waveSpeeds κ₂ d₂ := by
  have hd11 : d₁ < 1 := lt_of_le_of_lt hd12 hd21
  have hfloor : 2 * sqrt (1 - d₁) ≤ c := leading_edge_floor_all ⟨hd10, hd11⟩ hcw
  obtain ⟨hc, n₁, p₁, m₁, hode, hbd, hbot, htop⟩ := hcw
  have hc' : 0 < c' := hc.trans hcc'
  have hdn₁ := fun y => (hode y).1
  have hdp₁ := fun y => (hode y).2.1
  have hdm₁ := fun y => (hode y).2.2
  have hp1c : Continuous p₁ := continuous_iff_continuousAt.mpr fun y => (hdp₁ y).continuousAt
  have hn1_anti : Antitone n₁ := antitone_of_hasDerivAt_nonpos hdn₁ (fun y => (hbd y).2.2.1.le)
  have hn1_bot : Tendsto n₁ atBot (𝓝 1) := (continuous_fst.tendsto _).comp hbot
  have hn1_top : Tendsto n₁ atTop (𝓝 0) := (continuous_fst.tendsto _).comp htop
  have hp1_top : Tendsto p₁ atTop (𝓝 0) :=
    (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp htop)
  have hm1_top : Tendsto m₁ atTop (𝓝 d₁) :=
    (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp htop)
  have hm1_le : ∀ y, m₁ y ≤ d₁ := fun y => by
    rcases (hbd y).2.2.2 with ⟨hd0, hm0⟩ | ⟨_, hmd⟩
    · rw [hd0, hm0]
    · exact hmd.le
  obtain ⟨hn1_adm, _, hS1_pos, hS1_anti, hlog₁, Y_dec, α, CS, Cn, hα, hCS0, _, hS1_exp, hn1_exp⟩ :=
    wave_props hd11 hc hdn₁ hdp₁ hdm₁
      (fun y => (hbd y).1) (fun y => (hbd y).2.1) (fun y => (hbd y).2.2.1) hm1_le
      hn1_top hp1_top hm1_top
  have ha2_le_m1 : ∀ y, coefOf κ₂ d₂ (massAhead c n₁ y) ≤ 1 - m₁ y := fun y => by
    rcases eq_or_lt_of_le hd10 with rfl | hd1_pos
    · have hm0 : m₁ y = 0 := by
        rcases (hbd y).2.2.2 with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · linarith
      rw [hm0, sub_zero]
      exact coefOf_le_one hd20 hd21 _
    · rw [hlog₁ hd1_pos y]
      exact coefOf_mono_params hκ hd1_pos hd12 hd21 (hS1_pos y).le
  have h1d2 : 0 < 1 - d₂ := sub_pos.mpr hd21
  have h1d1 : 0 < 1 - d₁ := sub_pos.mpr hd11
  have hc2_ge : 4 * (1 - d₂) ≤ c ^ 2 := by
    have hsq1 : sqrt (1 - d₁) ^ 2 = 1 - d₁ := sq_sqrt h1d1.le
    nlinarith only [hfloor, hsq1, hd12, sqrt_nonneg (1 - d₁)]
  have hgap : 0 < c' ^ 2 - 4 * (1 - d₂) := by nlinarith only [hc, hcc', hc2_ge]
  set r : ℝ := sqrt (c' ^ 2 - 4 * (1 - d₂)) with hr_def
  have hr0 : 0 < r := sqrt_pos.mpr hgap
  have hr2 : r ^ 2 = c' ^ 2 - 4 * (1 - d₂) := sq_sqrt hgap.le
  have hrc' : r < c' := by
    by_contra hcon; push Not at hcon; nlinarith only [hcon, hr2, h1d2, hc']
  set lam : ℝ := (c' - r) / 2 with hlam_def
  set lamP : ℝ := (c' + r) / 2 with hlamP_def
  have hlam0 : 0 < lam := by linarith only [hlam_def, hrc']
  have h2lam_lt_c' : 2 * lam < c' := by linarith only [hlam_def, hr0]
  have hroot : lam ^ 2 - c' * lam + (1 - d₂) = 0 := by
    rw [hlam_def]; linear_combination hr2 / 4
  set step : ℝ := min lam (min α (lamP - lam)) / 2 with hstep_def
  have hstep0 : 0 < step := by
    have h1 : 0 < min α (lamP - lam) := lt_min hα (by linarith only [hlam_def, hlamP_def, hr0])
    have h2 : 0 < min lam (min α (lamP - lam)) := lt_min hlam0 h1
    linarith only [hstep_def, h2]
  set γ : ℝ := lam + step with hγ_def
  have hlam_lt_γ : lam < γ := by linarith only [hγ_def, hstep0]
  have hγ0 : 0 < γ := hlam0.trans hlam_lt_γ
  have hγ_lt_2lam : γ < 2 * lam := by
    have : step ≤ lam / 2 := by
      rw [hstep_def]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith only [hγ_def, this, hlam0]
  have hγ_lt_lamα : γ < lam + α := by
    have : step ≤ α / 2 := by
      rw [hstep_def]
      exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    linarith only [hγ_def, this, hα]
  have hγ_lt_lamP : γ < lamP := by
    have : step ≤ (lamP - lam) / 2 := by
      rw [hstep_def]
      exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    linarith only [hγ_def, this, hlam_def, hlamP_def, hr0]
  set Δ : ℝ := -(γ ^ 2 - c' * γ + (1 - d₂)) with hΔ_def
  have hΔ0 : 0 < Δ := by
    have hfac : γ ^ 2 - c' * γ + (1 - d₂) = (γ - lam) * (γ - lamP) := by
      rw [hlam_def, hlamP_def]; linear_combination hr2 / 4
    rw [hΔ_def, hfac]
    nlinarith only [hlam_lt_γ, hγ_lt_lamP]
  obtain ⟨Y₀', hY₀'⟩ := eventually_atBot.mp ((tendsto_order.1 hn1_bot).1 (1 / 2) (by norm_num))
  set Y₀ : ℝ := min 0 Y₀'
  have hY₀_le0 : Y₀ ≤ 0 := min_le_left _ _
  have hn1_ge_half : ∀ y, y ≤ Y₀ → 1 / 2 ≤ n₁ y := fun y hy =>
    (hY₀' y (hy.trans (min_le_right _ _))).le
  have h1_pos : 0 < lam + α - γ := by linarith only [hγ_lt_lamα]
  have h2_pos : 0 < 2 * lam - γ := by linarith only [hγ_lt_2lam]
  obtain ⟨Y₁a, hY₁a⟩ := eventually_atTop.mp
    ((tendsto_order.1 ((tendsto_exp_neg_mul h1_pos).const_mul (2 * κ₂ * Cn / (c' * lam) + 2 * κ₂ * CS))).2 (Δ / 2) (by linarith only [hΔ0]))
  obtain ⟨Y₁b, hY₁b⟩ := eventually_atTop.mp
    ((tendsto_order.1 ((tendsto_exp_neg_mul h2_pos).const_mul (4 * κ₂ / (c' * lam)))).2 (Δ / 2) (by linarith only [hΔ0]))
  set Y₁ : ℝ := max (max 0 (Y_dec + 1)) (max Y₁a Y₁b)
  have hY₁_ge0 : 0 ≤ Y₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hY₁_ge_dec : Y_dec + 1 ≤ Y₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hY₁_ge_a : Y₁a ≤ Y₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hY₁_ge_b : Y₁b ≤ Y₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hY₀_le_Y₁ : Y₀ ≤ Y₁ := hY₀_le0.trans hY₁_ge0
  set ε₁ : ℝ := c' * lam * (1 - c / c') * massAhead c n₁ Y₁ with hε₁_def
  have h1_cc' : 0 < 1 - c / c' := by
    have : c / c' < 1 := (div_lt_one hc').mpr hcc'
    linarith only [this]
  have hε₁0 : 0 < ε₁ := mul_pos (mul_pos (mul_pos hc' hlam0) h1_cc') (hS1_pos Y₁)
  obtain ⟨Ystar', hYstar'⟩ := eventually_atBot.mp
    ((tendsto_order.1 hn1_bot).1 (1 - ε₁) (by linarith only [hε₁0]))
  set Ystar : ℝ := min Y₀ Ystar'
  have hYstar_le : ∀ y, y ≤ Ystar → 1 - n₁ y ≤ ε₁ := fun y hy => by
    have := hYstar' y (hy.trans (min_le_right _ _))
    linarith only [this]
  obtain ⟨ym, _, hym_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hY₀_le_Y₁) hp1c.continuousOn
  set pstar : ℝ := -p₁ ym with hpstar_def
  have hpstar0 : 0 < pstar := by linarith only [hpstar_def, (hbd ym).2.2.1]
  have hp1_bd : ∀ y ∈ Icc Y₀ Y₁, p₁ y ≤ -pstar := fun y hy => by
    have hmax : p₁ y ≤ p₁ ym := hym_max hy
    linarith only [hmax, hpstar_def]
  set E_star : ℝ := exp (-lam * Ystar) + exp (-γ * Ystar)
  set E_0 : ℝ := exp (-lam * Y₀) + exp (-γ * Y₀)
  have hEstar0 : 0 < E_star := add_pos (exp_pos _) (exp_pos _)
  have hE0_pos : 0 < E_0 := add_pos (exp_pos _) (exp_pos _)
  set η : ℝ := min 1 (min (ε₁ / E_star) ((c' - c) * pstar / E_0))
  have hη0 : 0 < η := lt_min one_pos (lt_min (div_pos hε₁0 hEstar0)
    (div_pos (mul_pos (by linarith only [hcc']) hpstar0) hE0_pos))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη_star : η * E_star ≤ ε₁ := (le_div_iff₀ hEstar0).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hη_0 : η * E_0 ≤ (c' - c) * pstar := (le_div_iff₀ hE0_pos).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hub_adm, hsuper⟩ := super_two_exp hκ2 hd20 hd21 hc hcc' hlam0 hlam_lt_γ hΔ0 hroot hΔ_def
    hCS0 hY₀_le_Y₁ hY₁_ge0 hY₁_ge_dec hε₁_def hpstar0 hη0 hη1 hη_star hη_0
    (fun y hy => (hY₁a y (hY₁_ge_a.trans hy)).le)
    (fun y hy => (hY₁b y (hY₁_ge_b.trans hy)).le)
    hdn₁ hdp₁ (fun y => (hbd y).1) (fun y => (hbd y).2.1) (fun y => (hbd y).2.2.1)
    hn1_adm hS1_pos hS1_anti hS1_exp hn1_exp ha2_le_m1 hn1_ge_half hYstar_le hp1_bd
  let ub : ℝ → ℝ := fun y => min 1 (n₁ y + η * (exp (-lam * y) + exp (-γ * y)))
  have hub_anti : Antitone ub := fun x y hxy =>
    min_le_min le_rfl (add_le_add (hn1_anti hxy)
      (mul_le_mul_of_nonneg_left (add_le_add (exp_le_exp.mpr (by nlinarith only [hlam0, hxy]))
        (exp_le_exp.mpr (by nlinarith only [hγ0, hxy]))) hη0.le))
  have hub_top : Tendsto ub atTop (𝓝 0) := by
    have hv_top : Tendsto (fun y => η * (exp (-lam * y) + exp (-γ * y))) atTop (𝓝 0) := by
      simpa using ((tendsto_exp_neg_mul hlam0).add (tendsto_exp_neg_mul hγ0)).const_mul η
    have hw_top : Tendsto (fun y => n₁ y + η * (exp (-lam * y) + exp (-γ * y))) atTop (𝓝 0) := by
      simpa using hn1_top.add hv_top
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw_top
      (fun y => hub_adm.nonneg y) (fun y => min_le_right _ _)
  -- Construct translated exponential lower barrier lb ≤ ub
  set δ : ℝ := min lam ((c' - 2 * lam) / 2)
  have hδ0 : 0 < δ := lt_min hlam0 (by linarith only [h2lam_lt_c'])
  have hδl : δ ≤ lam := min_le_left _ _
  have hgap_δ : 0 < c' - 2 * lam - δ := by
    have : δ ≤ (c' - 2 * lam) / 2 := min_le_right _ _
    linarith only [this, h2lam_lt_c']
  set M : ℝ := max 1 (1 / (δ * (c' - 2 * lam - δ)))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMθ : 1 ≤ M * (δ * (c' - 2 * lam - δ)) := by
    have hpos_d : 0 < δ * (c' - 2 * lam - δ) := mul_pos hδ0 hgap_δ
    exact (div_le_iff₀ hpos_d).mp (le_max_right _ _)
  have hsub0 := sub_lower hκ2 hd20 hd21 hc' hlam0 hroot hδ0 hδl hM1 hMθ
  set hshift : ℝ := max 0 (-log η / lam)
  let lb : ℝ → ℝ := fun y => max 0 (lowerFn lam δ M (y + hshift))
  have hlbm : Measurable lb := by unfold lb lowerFn; fun_prop
  have hlb0 : ∀ y, 0 ≤ lb y := fun y => le_max_left _ _
  have hsub : ∀ y, lb y ≤ waveOp c' (coefOf κ₂ d₂) lb y := fun y => by
    have htr := waveOp_translate (c := c') (coefOf κ₂ d₂) (fun z => max 0 (lowerFn lam δ M z)) hshift y
    change max 0 (lowerFn lam δ M (y + hshift))
      ≤ waveOp c' (coefOf κ₂ d₂) (fun z => max 0 (lowerFn lam δ M (z + hshift))) y
    rw [htr]
    exact hsub0 (y + hshift)
  have hlble : ∀ y, lb y ≤ ub y := fun y => by
    refine max_le (hub_adm.nonneg y) (le_min (lowerFn_le_one hlam0 hδ0 hM1 (y + hshift)) ?_)
    have h1 : lowerFn lam δ M (y + hshift) ≤ exp (-lam * (y + hshift)) :=
      lowerFn_le_exp hM1 (y + hshift)
    have h2 : -lam * hshift ≤ log η := by
      have h3 := (div_le_iff₀ hlam0).mp (le_max_right (0 : ℝ) (-log η / lam))
      linarith only [h3]
    have h3 : exp (-lam * hshift) ≤ η := by
      rw [← exp_log hη0]; exact exp_le_exp.mpr h2
    have h4 : exp (-lam * (y + hshift)) = exp (-lam * hshift) * exp (-lam * y) := by
      rw [← exp_add]; congr 1; ring
    have h5 : exp (-lam * (y + hshift)) ≤ η * exp (-lam * y) := by
      rw [h4]; exact mul_le_mul_of_nonneg_right h3 (exp_pos _).le
    have h6 : η * exp (-lam * y) ≤ n₁ y + η * (exp (-lam * y) + exp (-γ * y)) := by
      linarith only [(hbd y).1, mul_pos hη0 (exp_pos (-γ * y))]
    exact h1.trans (h5.trans h6)
  have hlbpos : ∃ y₀, ∀ y, y₀ ≤ y → 0 < lb y := by
    obtain ⟨y₀, hy₀⟩ := lowerFn_eventually_pos (lam := lam) hδ0 hM1
    refine ⟨y₀ - hshift, fun y hy => ?_⟩
    exact (hy₀ (y + hshift) (by linarith only [hy])).trans_le (le_max_right _ _)
  obtain ⟨n₂, p₂, m₂, hode₂, hbd₂, hbot₂, htop₂⟩ :=
    wave_of_barriers hκ2 hd20 hd21 hc' hub_adm hub_anti hsuper hub_top
      hlbm hlb0 hlble hsub hlbpos
  exact ⟨hc', n₂, p₂, m₂, hode₂,
    fun y => ⟨(hbd₂ y).1, (hbd₂ y).2.1, (hbd₂ y).2.2.1, Or.inr (hbd₂ y).2.2.2⟩,
    hbot₂, htop₂⟩

/-- `waveSpeeds κ d` is nonempty for all `κ > 0` and `d ∈ [0, 1)`. -/
theorem waveSpeeds_nonempty {κ d : ℝ} (hκ : 0 < κ) (hd : d ∈ Ico (0 : ℝ) 1) :
    (waveSpeeds κ d).Nonempty := by
  rcases eq_or_lt_of_le hd.1 with rfl | hd0
  · exact ⟨5 / sqrt 6, ablowitz_zeppetella κ⟩
  · have h56_lt3 : 5 / sqrt 6 < 3 := by
      have hsq6 : 0 < sqrt 6 := sqrt_pos.mpr (by norm_num)
      rw [div_lt_iff₀ hsq6]
      have hsq6_gt : (2 : ℝ) < sqrt 6 := by
        rw [lt_sqrt (by norm_num)]; norm_num
      linarith
    exact ⟨3, wave_speed_gt_of_le hκ le_rfl le_rfl hd0.le hd0 hd.2
      (ablowitz_zeppetella κ) h56_lt3⟩

/-- Joint monotonicity of `minimalSpeed`: nondecreasing in `κ > 0` and nonincreasing in `d ∈ [0, 1)`. -/
theorem minimalSpeed_le_of_le {κ₁ κ₂ d₁ d₂ : ℝ}
    (hκ2 : 0 < κ₂) (hκ : κ₂ ≤ κ₁) (hd10 : 0 ≤ d₁) (hd12 : d₁ ≤ d₂) (hd21 : d₂ < 1) :
    minimalSpeed κ₂ d₂ ≤ minimalSpeed κ₁ d₁ := by
  have hκ1 : 0 < κ₁ := lt_of_lt_of_le hκ2 hκ
  have hd11 : d₁ < 1 := lt_of_le_of_lt hd12 hd21
  rcases eq_or_lt_of_le (hd10.trans hd12) with hd2_zero | hd2_pos
  · have hd2_eq : d₂ = 0 := hd2_zero.symm
    have hd1_eq : d₁ = 0 := le_antisymm (hd12.trans hd2_eq.le) hd10
    subst hd1_eq; subst hd2_eq
    simp only [minimalSpeed, waveSpeeds_zero_eq κ₂ κ₁]
    exact le_rfl
  · have hbdd : BddBelow (waveSpeeds κ₂ d₂) := ⟨0, fun c hc => hc.1.le⟩
    have hne : (waveSpeeds κ₁ d₁).Nonempty := waveSpeeds_nonempty hκ1 ⟨hd10, hd11⟩
    apply le_csInf hne
    intro c hc
    apply le_of_forall_pos_le_add
    intro ε hε
    exact csInf_le hbdd (wave_speed_gt_of_le hκ2 hκ hd10 hd12 hd2_pos hd21 hc (by linarith))


/-! ## Exact-speed compactness limit for `arxiv-2107.11106.R1.H2` -/

private theorem eq_zero_of_linear_rev {u u1 b : ℝ → ℝ} {c y₀ : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ y, HasDerivAt u (u1 y) y) (h2 : ∀ y, HasDerivAt u1 (-c * u1 y + b y * u y) y)
    (hb : ∀ y, |b y| ≤ 1) (h0 : u y₀ = 0) (h0' : u1 y₀ = 0) : ∀ y, y ≤ y₀ → u y = 0 := by
  let v : ℝ → ℝ := fun t => u (y₀ - t)
  let v1 : ℝ → ℝ := fun t => -u1 (y₀ - t)
  have hv1 : ∀ t, HasDerivAt v (v1 t) t := fun t => by
    have h := (h1 (y₀ - t)).comp t ((hasDerivAt_id' t).const_sub y₀)
    exact h.congr_deriv (by simp [v1])
  have hv2 : ∀ t, HasDerivAt v1 (c * v1 t + b (y₀ - t) * v t) t := fun t => by
    have h := ((h2 (y₀ - t)).comp t ((hasDerivAt_id' t).const_sub y₀)).neg
    exact h.congr_deriv (by simp only [v, v1]; ring)
  set K : ℝ := 2 + 2 * c
  have hE : ∀ t, HasDerivAt (fun t => (v t * v t + v1 t * v1 t) * exp (-K * t))
      ((v1 t * v t + v t * v1 t + ((c * v1 t + b (y₀ - t) * v t) * v1 t
        + v1 t * (c * v1 t + b (y₀ - t) * v t))) * exp (-K * t)
        + (v t * v t + v1 t * v1 t) * (exp (-K * t) * (-K * 1))) t := fun t =>
    (((hv1 t).mul (hv1 t)).add ((hv2 t).mul (hv2 t))).mul
      (((hasDerivAt_id' t).const_mul (-K)).exp)
  have hanti : Antitone (fun t => (v t * v t + v1 t * v1 t) * exp (-K * t)) := by
    refine antitone_of_hasDerivAt_nonpos hE (fun t => ?_)
    have hex := exp_pos (-K * t)
    have ht : |v t * v1 t| ≤ (v t * v t + v1 t * v1 t) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v t + v1 t), sq_nonneg (v t - v1 t)]
    have hbt : b (y₀ - t) * (v t * v1 t) ≤ (v t * v t + v1 t * v1 t) / 2 := by
      calc b (y₀ - t) * (v t * v1 t) ≤ |b (y₀ - t) * (v t * v1 t)| := le_abs_self _
        _ = |b (y₀ - t)| * |v t * v1 t| := abs_mul _ _
        _ ≤ 1 * |v t * v1 t| := mul_le_mul_of_nonneg_right (hb (y₀ - t)) (abs_nonneg _)
        _ ≤ (v t * v t + v1 t * v1 t) / 2 := by rw [one_mul]; exact ht
    have hvt : v t * v1 t ≤ (v t * v t + v1 t * v1 t) / 2 := (le_abs_self _).trans ht
    have hcv : 0 ≤ c * (v t * v t) := mul_nonneg hc (mul_self_nonneg _)
    have hfac : (v1 t * v t + v t * v1 t + ((c * v1 t + b (y₀ - t) * v t) * v1 t
        + v1 t * (c * v1 t + b (y₀ - t) * v t))) * exp (-K * t)
        + (v t * v t + v1 t * v1 t) * (exp (-K * t) * (-K * 1))
        = (2 * (v t * v1 t) + 2 * (b (y₀ - t) * (v t * v1 t)) - 2 * (c * (v t * v t))
          - 2 * (v t * v t + v1 t * v1 t)) * exp (-K * t) := by
      simp only [K]; ring
    show _ ≤ (0 : ℝ)
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hex.le
  intro y hy
  have h := hanti (show (0 : ℝ) ≤ y₀ - y by linarith)
  simp only [v, v1, sub_zero, h0, h0', neg_zero, mul_zero, add_zero, zero_mul] at h
  have hex := exp_pos (-K * (y₀ - y))
  have hsum : u (y₀ - (y₀ - y)) * u (y₀ - (y₀ - y))
      + (-u1 (y₀ - (y₀ - y))) * (-u1 (y₀ - (y₀ - y))) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    linarith [mul_pos hcon hex]
  have hsub : y₀ - (y₀ - y) = y := by ring
  rw [hsub] at hsum
  exact mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (u y), mul_self_nonneg (-u1 y)])

private theorem shift_wave_half {κ d c : ℝ} (hd0 : 0 < d) (_hd1 : d < 1)
    (hcw : c ∈ waveSpeeds κ d) :
    ∃ n p m : ℝ → ℝ,
      n 0 = 1 / 2 ∧
      (∀ y, HasDerivAt n (p y) y ∧ HasDerivAt p (-c * p y - (1 - n y) * n y * (1 - m y)) y ∧
        HasDerivAt m (κ / c * m y * (1 - m y) * n y) y) ∧
      (∀ y, 0 < n y ∧ n y < 1 ∧ p y < 0 ∧ 0 < m y ∧ m y < d) ∧
      Tendsto (fun y => (n y, p y, m y)) atBot (𝓝 (1, 0, 0)) ∧
      Tendsto (fun y => (n y, p y, m y)) atTop (𝓝 (0, 0, d)) := by
  obtain ⟨_, n, p, m, hode, hbd, hbot, htop⟩ := hcw
  have hnc : Continuous n := continuous_iff_continuousAt.mpr fun y => (hode y).1.continuousAt
  have hn_bot : Tendsto n atBot (𝓝 1) := (continuous_fst.tendsto _).comp hbot
  have hn_top : Tendsto n atTop (𝓝 0) := (continuous_fst.tendsto _).comp htop
  obtain ⟨a, ha⟩ := eventually_atBot.mp ((tendsto_order.1 hn_bot).1 (1 / 2) (by norm_num))
  obtain ⟨b, hb⟩ := eventually_atTop.mp ((tendsto_order.1 hn_top).2 (1 / 2) (by norm_num))
  set B : ℝ := max a b
  have ha_ge : 1 / 2 ≤ n a := (ha a le_rfl).le
  have hb_le : n B ≤ 1 / 2 := (hb B (le_max_right a b)).le
  have hmem : (1 / 2 : ℝ) ∈ Icc (n B) (n a) := ⟨hb_le, ha_ge⟩
  obtain ⟨y₀, _, hy₀⟩ := intermediate_value_Icc' (le_max_left a b) hnc.continuousOn hmem
  refine ⟨fun y => n (y + y₀), fun y => p (y + y₀), fun y => m (y + y₀), by simpa using hy₀,
    fun y => ?_, fun y => ?_, ?_, ?_⟩
  · have hshift : HasDerivAt (fun z : ℝ => z + y₀) 1 y := by
      simpa using (hasDerivAt_id y).add_const y₀
    refine ⟨?_, ?_, ?_⟩
    · have h := (hode (y + y₀)).1.comp y hshift
      simpa only [Function.comp_def, mul_one] using h
    · have h := (hode (y + y₀)).2.1.comp y hshift
      simpa only [Function.comp_def, mul_one] using h
    · have h := (hode (y + y₀)).2.2.comp y hshift
      simpa only [Function.comp_def, mul_one] using h
  · obtain ⟨h1, h2, h3, h4⟩ := hbd (y + y₀)
    have h4' : 0 < m (y + y₀) ∧ m (y + y₀) < d :=
      h4.resolve_left (fun hz => hd0.ne' hz.1)
    exact ⟨h1, h2, h3, h4'.1, h4'.2⟩
  · exact hbot.comp (tendsto_id.atBot_add tendsto_const_nhds)
  · exact htop.comp (tendsto_id.atTop_add tendsto_const_nhds)

private theorem wave_p_lower_bound {c d : ℝ} (hc : 0 < c) (hd1 : d < 1)
    {n p m : ℝ → ℝ}
    (hdp : ∀ y, HasDerivAt p (-c * p y - (1 - n y) * n y * (1 - m y)) y)
    (hbd : ∀ y, 0 < n y ∧ n y < 1 ∧ p y < 0 ∧ 0 < m y ∧ m y < d)
    (hp_bot : Tendsto p atBot (𝓝 0)) (hp_top : Tendsto p atTop (𝓝 0)) :
    ∀ y, -(1 / (4 * c)) ≤ p y := by
  intro y₀
  by_contra hlt
  push Not at hlt
  have hneg : -(1 / (4 * c)) < 0 := neg_lt_zero.mpr (by positivity)
  obtain ⟨A', hA'⟩ := eventually_atBot.mp ((tendsto_order.1 hp_bot).1 (-(1 / (4 * c))) hneg)
  obtain ⟨B', hB'⟩ := eventually_atTop.mp ((tendsto_order.1 hp_top).1 (-(1 / (4 * c))) hneg)
  set A : ℝ := min A' (y₀ - 1)
  set B : ℝ := max B' (y₀ + 1)
  have hAy : A < y₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hyB : y₀ < B := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun y => (hdp y).continuousAt
  obtain ⟨ym, hym_mem, hym_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (hAy.trans hyB).le) hpc.continuousOn
  have hym_le : p ym ≤ p y₀ := hym_min ⟨hAy.le, hyB.le⟩
  have hA_gt : -(1 / (4 * c)) < p A := hA' A (min_le_left _ _)
  have hB_gt : -(1 / (4 * c)) < p B := hB' B (le_max_left _ _)
  have hym_ne_A : ym ≠ A := fun h => by subst h; linarith
  have hym_ne_B : ym ≠ B := fun h => by subst h; linarith
  have hym_oo : ym ∈ Ioo A B := ⟨lt_of_le_of_ne hym_mem.1 hym_ne_A.symm,
    lt_of_le_of_ne hym_mem.2 hym_ne_B⟩
  have hloc : IsLocalMin p ym := by
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hym_oo) (fun z hz => ?_)
    exact hym_min ⟨hz.1.le, hz.2.le⟩
  have hzero : -c * p ym - (1 - n ym) * n ym * (1 - m ym) = 0 :=
    hloc.hasDerivAt_eq_zero (hdp ym)
  have hprod : (1 - n ym) * n ym ≤ 1 / 4 := by nlinarith [sq_nonneg (n ym - 1 / 2)]
  have h1m : 0 ≤ 1 - m ym ∧ 1 - m ym ≤ 1 := by
    have := (hbd ym).2.2.2
    exact ⟨by linarith, by linarith⟩
  have hreact : (1 - n ym) * n ym * (1 - m ym) ≤ 1 / 4 := by
    have hnn : 0 ≤ (1 - n ym) * n ym := by
      have := hbd ym; nlinarith
    nlinarith
  have hcp : 1 / 4 < -c * p ym := by
    have h1 : c * (1 / (4 * c)) < c * (-p ym) := mul_lt_mul_of_pos_left (by linarith) hc
    have h2 : c * (1 / (4 * c)) = 1 / 4 := by field_simp [hc.ne']
    linarith
  linarith

private theorem wave_uniform_tail {κ d c C₀ : ℝ} (_hd0 : 0 < d) (hd1 : d < 1)
    (hc : 0 < c) (hcC : c ≤ C₀)
    {n p m : ℝ → ℝ}
    (hn0 : n 0 = 1 / 2)
    (hode : ∀ y, HasDerivAt n (p y) y ∧ HasDerivAt p (-c * p y - (1 - n y) * n y * (1 - m y)) y ∧
      HasDerivAt m (κ / c * m y * (1 - m y) * n y) y)
    (hbd : ∀ y, 0 < n y ∧ n y < 1 ∧ p y < 0 ∧ 0 < m y ∧ m y < d)
    (htop : Tendsto (fun y => (n y, p y, m y)) atTop (𝓝 (0, 0, d))) :
    let α₀ : ℝ := (1 - d) / (2 * C₀)
    (∀ y, 0 ≤ y → ∫ z in Ioi y, n z ≤ (C₀ / (1 - d)) * exp (-α₀ * y)) ∧
    (∀ y, 1 ≤ y → n y ≤ (C₀ / (1 - d)) * exp (-α₀ * (y - 1))) := by
  intro α₀
  have hC0 : 0 < C₀ := hc.trans_le hcC
  have hv : 0 < 1 - d := sub_pos.mpr hd1
  have hα : 0 < α₀ := div_pos hv (by positivity)
  have hnc : Continuous n := continuous_iff_continuousAt.mpr fun y => (hode y).1.continuousAt
  have hanti : Antitone n := antitone_of_hasDerivAt_nonpos (fun y => (hode y).1) (fun y => (hbd y).2.2.1.le)
  have hn_top : Tendsto n atTop (𝓝 0) := (continuous_fst.tendsto _).comp htop
  have hp_top : Tendsto p atTop (𝓝 0) :=
    (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp htop)
  have hm_top : Tendsto m atTop (𝓝 d) :=
    (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp htop)
  have hq0 : ∀ y, 0 ≤ p y + c * n y := by
    have hdq : ∀ y, HasDerivAt (fun z => p z + c * n z) (-((1 - n y) * n y * (1 - m y))) y :=
      fun y => ((hode y).2.1.add ((hode y).1.const_mul c)).congr_deriv (by ring)
    have hq_anti : Antitone (fun z => p z + c * n z) :=
      antitone_of_hasDerivAt_nonpos hdq (fun y => by
        have h := hbd y
        have hpos_r : 0 < (1 - n y) * n y * (1 - m y) :=
          mul_pos (mul_pos (sub_pos.mpr h.2.1) h.1) (by linarith [h.2.2.2.2])
        show -((1 - n y) * n y * (1 - m y)) ≤ (0 : ℝ)
        linarith)
    have hq_top : Tendsto (fun z => p z + c * n z) atTop (𝓝 0) := by
      simpa using hp_top.add (hn_top.const_mul c)
    intro y
    exact le_of_tendsto hq_top (eventually_ge_atTop y |>.mono fun z hz => hq_anti hz)
  have hdq : ∀ y, HasDerivAt (fun z => p z + c * n z) (-((1 - n y) * n y * (1 - m y))) y :=
    fun y => ((hode y).2.1.add ((hode y).1.const_mul c)).congr_deriv (by ring)
  have hq_exp : ∀ y, 0 ≤ y → p y + c * n y ≤ (C₀ / 2) * exp (-α₀ * y) := by
    let f : ℝ → ℝ := fun y => exp (α₀ * y) * (p y + c * n y)
    have hdf : ∀ y, HasDerivAt f
        (exp (α₀ * y) * (α₀ * (p y + c * n y) - (1 - n y) * n y * (1 - m y))) y := fun y =>
      ((hasDerivAt_exp_mul α₀ y).mul (hdq y)).congr_deriv (by ring)
    have hf_anti : AntitoneOn f (Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr fun y => (hdf y).continuousAt).continuousOn
      · exact fun y _ => (hdf y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        rw [(hdf y).deriv]
        have hn_half : n y ≤ 1 / 2 := (hanti hy.le).trans_eq hn0
        have h1m : 1 - d ≤ 1 - m y := by linarith [(hbd y).2.2.2.2]
        have hq_le : p y + c * n y ≤ C₀ * n y := by
          have := (hbd y).1
          have := (hbd y).2.2.1
          nlinarith
        have hαq : α₀ * (p y + c * n y) ≤ ((1 - d) / 2) * n y := by
          calc α₀ * (p y + c * n y)
              ≤ α₀ * (C₀ * n y) := mul_le_mul_of_nonneg_left hq_le hα.le
            _ = ((1 - d) / 2) * n y := by simp only [α₀]; field_simp [hC0.ne']
        have hprod : ((1 - d) / 2) * n y ≤ (1 - n y) * n y * (1 - m y) := by
          have h1 : (1 - d) / 2 ≤ (1 - n y) * (1 - m y) := by nlinarith
          nlinarith [(hbd y).1]
        exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
    intro y hy
    have hle : f y ≤ f 0 := hf_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
    have hf0 : f 0 ≤ C₀ / 2 := by
      simp only [f, mul_zero, exp_zero, one_mul, hn0]
      linarith [(hbd 0).2.2.1]
    have hmul := mul_le_mul_of_nonneg_right (hle.trans hf0) (exp_pos (-α₀ * y)).le
    have hcancel : exp (α₀ * y) * (p y + c * n y) * exp (-α₀ * y) = p y + c * n y := by
      have h1 : exp (α₀ * y) * exp (-α₀ * y) = 1 := by
        rw [← exp_add, show α₀ * y + -α₀ * y = 0 by ring, exp_zero]
      calc exp (α₀ * y) * (p y + c * n y) * exp (-α₀ * y)
          = (p y + c * n y) * (exp (α₀ * y) * exp (-α₀ * y)) := by ring
        _ = p y + c * n y := by rw [h1, mul_one]
    rw [hcancel] at hmul
    exact hmul
  obtain ⟨hadm, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    wave_props hd1 hc (fun y => (hode y).1) (fun y => (hode y).2.1) (fun y => (hode y).2.2)
      (fun y => (hbd y).1) (fun y => (hbd y).2.1) (fun y => (hbd y).2.2.1)
      (fun y => (hbd y).2.2.2.2.le) hn_top hp_top hm_top
  have hRc : Continuous fun z => (1 - n z) * n z * (1 - m z) := by
    have hmc : Continuous m := continuous_iff_continuousAt.mpr fun y => (hode y).2.2.continuousAt
    fun_prop
  have hS_bound : ∀ y, 0 ≤ y → ∫ z in Ioi y, n z ≤ (C₀ / (1 - d)) * exp (-α₀ * y) := by
    intro y hy
    have hW_bd : ∀ W, y ≤ W → ∫ z in y..W, n z ≤ (2 / (1 - d)) * (p y + c * n y) := by
      intro W hW
      have h1 : ∫ z in y..W, -((1 - n z) * n z * (1 - m z))
          = (p W + c * n W) - (p y + c * n y) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hdq z)
          (hRc.neg.intervalIntegrable y W)
      have h2 : ∫ z in y..W, ((1 - d) / 2) * n z ≤ ∫ z in y..W, (1 - n z) * n z * (1 - m z) :=
        intervalIntegral.integral_mono_on hW ((continuous_const.mul hnc).intervalIntegrable y W)
          (hRc.intervalIntegrable y W) (fun z hz => by
            have hny : n z ≤ 1 / 2 := (hanti (hy.trans hz.1)).trans_eq hn0
            have h1m : 1 - d ≤ 1 - m z := by linarith [(hbd z).2.2.2.2]
            have h3 : (1 - d) / 2 ≤ (1 - n z) * (1 - m z) := by nlinarith
            nlinarith [(hbd z).1])
      rw [intervalIntegral.integral_neg] at h1
      rw [intervalIntegral.integral_const_mul] at h2
      have h3 : ((1 - d) / 2) * (∫ z in y..W, n z) ≤ p y + c * n y := by
        linarith [hq0 W]
      have hmul := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / (1 - d) by positivity)
      have hcan : (2 / (1 - d)) * (((1 - d) / 2) * ∫ z in y..W, n z) = ∫ z in y..W, n z := by
        field_simp [hv.ne']
      linarith
    have htend : Tendsto (fun W => ∫ z in y..W, n z) atTop (𝓝 (∫ z in Ioi y, n z)) :=
      intervalIntegral_tendsto_integral_Ioi y (hadm.int y) tendsto_id
    have hle1 : ∫ z in Ioi y, n z ≤ (2 / (1 - d)) * (p y + c * n y) :=
      le_of_tendsto htend (eventually_ge_atTop y |>.mono fun W hW => hW_bd W hW)
    calc ∫ z in Ioi y, n z
        ≤ (2 / (1 - d)) * (p y + c * n y) := hle1
      _ ≤ (2 / (1 - d)) * ((C₀ / 2) * exp (-α₀ * y)) :=
        mul_le_mul_of_nonneg_left (hq_exp y hy) (by positivity)
      _ = (C₀ / (1 - d)) * exp (-α₀ * y) := by ring
  refine ⟨hS_bound, fun y hy => ?_⟩
  have h1 : n y = ∫ z in (y - 1)..y, n y := by simp
  have h2 : ∫ z in (y - 1)..y, n y ≤ ∫ z in (y - 1)..y, n z :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hnc.intervalIntegrable _ _) (fun z hz => hanti hz.2)
  have h3 : ∫ z in (y - 1)..y, n z ≤ ∫ z in Ioi (y - 1), n z := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set (hadm.int (y - 1))
      (ae_of_all _ fun z => (hbd z).1.le) (Eventually.of_forall fun z hz => hz.1)
  exact (h1.le.trans (h2.trans h3)).trans (hS_bound (y - 1) (by linarith))

private theorem lip_subseq_3 {B L : ℝ} (_hB : 0 ≤ B) (_hL : 0 ≤ L)
    (fn fp fm : ℕ → ℝ → ℝ)
    (hbd : ∀ k y, |fn k y| ≤ B ∧ |fp k y| ≤ B ∧ |fm k y| ≤ B)
    (hlip : ∀ k x y, |fn k x - fn k y| ≤ L * |x - y| ∧
      |fp k x - fp k y| ≤ L * |x - y| ∧ |fm k x - fm k y| ≤ L * |x - y|) :
    ∃ (φ : ℕ → ℕ) (n p m : ℝ → ℝ),
      StrictMono φ ∧
      (∀ y, Tendsto (fun k => fn (φ k) y) atTop (𝓝 (n y)) ∧
        Tendsto (fun k => fp (φ k) y) atTop (𝓝 (p y)) ∧
        Tendsto (fun k => fm (φ k) y) atTop (𝓝 (m y))) ∧
      (∀ x y, |n x - n y| ≤ L * |x - y| ∧ |p x - p y| ≤ L * |x - y| ∧ |m x - m y| ≤ L * |x - y|) := by
  let F : ℕ → ℝ → ℝ × ℝ × ℝ := fun k y => (fn k y, fp k y, fm k y)
  have hF_bd : ∀ k y, F k y ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) B := fun k y => by
    rw [Metric.mem_closedBall, dist_zero_right]
    simp only [F, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (hbd k y).1 (max_le (hbd k y).2.1 (hbd k y).2.2)
  have hF_lip : ∀ k x y, dist (F k x) (F k y) ≤ L * |x - y| := fun k x y => by
    simp only [F, Prod.dist_eq, Real.dist_eq]
    exact max_le (hlip k x y).1 (max_le (hlip k x y).2.1 (hlip k x y).2.2)
  obtain ⟨q, hq_surj⟩ := exists_surjective_nat ℚ
  have hstep : ∀ (ψ : ℕ → ℕ) (r : ℚ),
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ a : ℝ × ℝ × ℝ, Tendsto (fun k => F (ψ (σ k)) (r : ℝ)) atTop (𝓝 a) := by
    intro ψ r
    obtain ⟨a, _, σ, hσ, ht⟩ := (isCompact_closedBall (0 : ℝ × ℝ × ℝ) B).tendsto_subseq
      (fun k => hF_bd (ψ k) (r : ℝ))
    exact ⟨σ, hσ, a, ht⟩
  let nextSub : (ℕ → ℕ) → ℚ → (ℕ → ℕ) := fun ψ r => Classical.choose (hstep ψ r)
  have hnext_mono : ∀ (ψ : ℕ → ℕ) (r : ℚ), StrictMono (nextSub ψ r) :=
    fun ψ r => (Classical.choose_spec (hstep ψ r)).1
  have hnext_conv : ∀ (ψ : ℕ → ℕ) (r : ℚ),
      ∃ a : ℝ × ℝ × ℝ, Tendsto (fun k => F (ψ (nextSub ψ r k)) (r : ℝ)) atTop (𝓝 a) :=
    fun ψ r => (Classical.choose_spec (hstep ψ r)).2
  let tower : ℕ → (ℕ → ℕ) := Nat.rec id (fun j prev => prev ∘ nextSub prev (q j))
  have htower_mono : ∀ j, StrictMono (tower j) := by
    intro j
    induction j with
    | zero => exact strictMono_id
    | succ j ih => exact ih.comp (hnext_mono (tower j) (q j))
  have htower_sub : ∀ j m, j ≤ m → ∃ g : ℕ → ℕ, StrictMono g ∧ tower m = tower j ∘ g := by
    intro j m hjm
    induction m, hjm using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ m _ ih =>
      obtain ⟨g, hg, heq⟩ := ih
      refine ⟨g ∘ nextSub (tower m) (q m), hg.comp (hnext_mono _ _), ?_⟩
      change tower m ∘ nextSub (tower m) (q m) = tower j ∘ (g ∘ nextSub (tower m) (q m))
      rw [heq]; rfl
  let φ : ℕ → ℕ := fun k => tower k k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change tower k k < tower k (nextSub (tower k) (q k) (k + 1))
    apply htower_mono k
    exact lt_of_lt_of_le (Nat.lt_succ_self k) ((hnext_mono (tower k) (q k)).id_le (k + 1))
  have hconv_rat : ∀ r : ℚ, ∃ a : ℝ × ℝ × ℝ, Tendsto (fun k => F (φ k) (r : ℝ)) atTop (𝓝 a) := by
    intro r
    obtain ⟨j, rfl⟩ := hq_surj r
    obtain ⟨a, ha⟩ := hnext_conv (tower j) (q j)
    refine ⟨a, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ha ε hε
    refine ⟨max (j + 1) K, fun k hk => ?_⟩
    obtain ⟨g, hg, heq⟩ := htower_sub (j + 1) k (le_of_max_le_left hk)
    have hgk : K ≤ g k := (le_of_max_le_right hk).trans (hg.id_le k)
    have hφk : φ k = tower (j + 1) (g k) := congrFun heq k
    rw [hφk]
    exact hK (g k) hgk
  have hconv_all : ∀ x : ℝ, ∃ a : ℝ × ℝ × ℝ, Tendsto (fun k => F (φ k) x) atTop (𝓝 a) := by
    intro x
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε / (3 * (L + 1)) := div_pos hε (by positivity)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x - ε / (3 * (L + 1)) < x + ε / (3 * (L + 1)) by linarith)
    have hxr : |x - (r : ℝ)| < ε / (3 * (L + 1)) := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hLxr : L * |x - (r : ℝ)| < ε / 3 := by
      have h1 : L * |x - (r : ℝ)| ≤ (L + 1) * |x - (r : ℝ)| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have h2 : (L + 1) * |x - (r : ℝ)| < (L + 1) * (ε / (3 * (L + 1))) :=
        mul_lt_mul_of_pos_left hxr (by positivity)
      have h3 : (L + 1) * (ε / (3 * (L + 1))) = ε / 3 := by field_simp [show L + 1 ≠ 0 by positivity]
      linarith
    obtain ⟨a, ha⟩ := hconv_rat r
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun k hk l hl => ?_⟩
    have d1 : dist (F (φ k) x) (F (φ k) (r : ℝ)) < ε / 3 := (hF_lip (φ k) x r).trans_lt hLxr
    have d2 : dist (F (φ k) (r : ℝ)) (F (φ l) (r : ℝ)) < ε / 3 := hN k hk l hl
    have d3 : dist (F (φ l) (r : ℝ)) (F (φ l) x) < ε / 3 := by
      rw [dist_comm]; exact (hF_lip (φ l) x r).trans_lt hLxr
    calc dist (F (φ k) x) (F (φ l) x)
        ≤ dist (F (φ k) x) (F (φ k) (r : ℝ)) + dist (F (φ k) (r : ℝ)) (F (φ l) x) := dist_triangle _ _ _
      _ ≤ dist (F (φ k) x) (F (φ k) (r : ℝ))
          + (dist (F (φ k) (r : ℝ)) (F (φ l) (r : ℝ)) + dist (F (φ l) (r : ℝ)) (F (φ l) x)) :=
          add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε := by linarith
  let G : ℝ → ℝ × ℝ × ℝ := fun x => Classical.choose (hconv_all x)
  have hG : ∀ x, Tendsto (fun k => F (φ k) x) atTop (𝓝 (G x)) := fun x => Classical.choose_spec (hconv_all x)
  let n : ℝ → ℝ := fun x => (G x).1
  let p : ℝ → ℝ := fun x => (G x).2.1
  let m : ℝ → ℝ := fun x => (G x).2.2
  have ht_comp : ∀ y, Tendsto (fun k => fn (φ k) y) atTop (𝓝 (n y)) ∧
      Tendsto (fun k => fp (φ k) y) atTop (𝓝 (p y)) ∧
      Tendsto (fun k => fm (φ k) y) atTop (𝓝 (m y)) := fun y =>
    ⟨(continuous_fst.tendsto _).comp (hG y),
     (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp (hG y)),
     (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp (hG y))⟩
  have hG_lip : ∀ x y, |n x - n y| ≤ L * |x - y| ∧ |p x - p y| ≤ L * |x - y| ∧ |m x - m y| ≤ L * |x - y| := by
    intro x y
    refine ⟨?_, ?_, ?_⟩
    · exact le_of_tendsto (((ht_comp x).1.sub (ht_comp y).1).abs) (Eventually.of_forall fun k => (hlip (φ k) x y).1)
    · exact le_of_tendsto (((ht_comp x).2.1.sub (ht_comp y).2.1).abs) (Eventually.of_forall fun k => (hlip (φ k) x y).2.1)
    · exact le_of_tendsto (((ht_comp x).2.2.sub (ht_comp y).2.2).abs) (Eventually.of_forall fun k => (hlip (φ k) x y).2.2)
  exact ⟨φ, n, p, m, hφ_mono, ht_comp, hG_lip⟩

private theorem barbalat_atTop {n p : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hdn : ∀ y, HasDerivAt n (p y) y) (hp0 : ∀ y, p y ≤ 0)
    (hlip : ∀ x y, |p x - p y| ≤ L * |x - y|)
    (hn_top : Tendsto n atTop (𝓝 0)) :
    Tendsto p atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (2 * L)
  have hδ : 0 < δ := div_pos hε (by positivity)
  set η : ℝ := ε * δ / 2
  have hη : 0 < η := by positivity
  obtain ⟨Y, hY⟩ := eventually_atTop.mp ((tendsto_order.1 hn_top).2 η hη)
  have hn_nonneg : ∀ y, 0 ≤ n y := fun y =>
    le_of_tendsto hn_top (eventually_ge_atTop y |>.mono fun z hz =>
      antitone_of_hasDerivAt_nonpos hdn hp0 hz)
  refine ⟨Y, fun y hy => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonpos (hp0 y)]
  by_contra hge
  push Not at hge
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun x => by
    rw [Metric.continuousAt_iff]
    intro r hr
    refine ⟨r / L, div_pos hr hL, fun z hz => ?_⟩
    rw [Real.dist_eq] at hz ⊢
    calc |p z - p x| ≤ L * |z - x| := hlip z x
      _ < L * (r / L) := mul_lt_mul_of_pos_left hz hL
      _ = r := mul_div_cancel₀ r hL.ne'
  have hsub : n (y + δ) - n y = ∫ z in y..(y + δ), p z :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hdn z)
      (hpc.intervalIntegrable y (y + δ))).symm
  have hle : ∫ z in y..(y + δ), p z ≤ ∫ z in y..(y + δ), -(ε / 2) :=
    intervalIntegral.integral_mono_on (by linarith) (hpc.intervalIntegrable _ _)
      intervalIntegrable_const (fun z hz => by
        have h1 : |p z - p y| ≤ L * |z - y| := hlip z y
        have h2 : |z - y| ≤ δ := by rw [abs_of_nonneg (by linarith [hz.1])]; linarith [hz.2]
        have h3 : p z - p y ≤ L * δ := (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 hL.le))
        have h4 : L * δ = ε / 2 := by simp only [δ]; field_simp [hL.ne']
        linarith)
  have hconst : ∫ _z in y..(y + δ), -(ε / 2) = -η := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    simp only [η]; ring
  have hny : n y < η := hY y hy
  have hnyd : 0 ≤ n (y + δ) := hn_nonneg (y + δ)
  linarith

private theorem barbalat_atBot {n p : ℝ → ℝ} {L Lbot : ℝ} (hL : 0 < L)
    (hdn : ∀ y, HasDerivAt n (p y) y) (hp0 : ∀ y, p y ≤ 0)
    (hlip : ∀ x y, |p x - p y| ≤ L * |x - y|)
    (hn_bot : Tendsto n atBot (𝓝 Lbot)) :
    Tendsto p atBot (𝓝 0) := by
  have hdn' : ∀ t, HasDerivAt (fun t => Lbot - n (-t)) (p (-t)) t := fun t => by
    have h1 := (hdn (-t)).comp t (hasDerivAt_neg' t)
    exact (h1.const_sub Lbot).congr_deriv (by ring)
  have hn_top' : Tendsto (fun t => Lbot - n (-t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => n (-t)) atTop (𝓝 Lbot) := hn_bot.comp tendsto_neg_atTop_atBot
    have h2 := (tendsto_const_nhds (x := Lbot)).sub h1
    simpa using h2
  have hlip' : ∀ x y, |p (-x) - p (-y)| ≤ L * |x - y| := fun x y => by
    have h := hlip (-x) (-y)
    rwa [show -x - -y = -(x - y) by ring, abs_neg] at h
  have htop := barbalat_atTop hL hdn' (fun t => hp0 (-t)) hlip' hn_top'
  have hcomp := htop.comp tendsto_neg_atBot_atTop
  exact hcomp.congr fun y => by simp

/-- Exact-speed comparison theorem: if `0 < κ₂ ≤ κ₁`, `0 ≤ d₁ ≤ d₂ < 1`, `0 < d₂`, and
`c ∈ waveSpeeds κ₁ d₁`, then `c ∈ waveSpeeds κ₂ d₂` directly via compactness as `c_k ↓ c`. -/
theorem wave_speed_eq_of_le {κ₁ κ₂ d₁ d₂ c : ℝ}
    (hκ2 : 0 < κ₂) (hκ : κ₂ ≤ κ₁) (hd10 : 0 ≤ d₁) (hd12 : d₁ ≤ d₂) (hd20 : 0 < d₂) (hd21 : d₂ < 1)
    (hcw : c ∈ waveSpeeds κ₁ d₁) :
    c ∈ waveSpeeds κ₂ d₂ := by
  have hc : 0 < c := hcw.1
  set C₀ : ℝ := c + 1 with hC0_def
  have hC0 : 0 < C₀ := by linarith
  have h1d2 : 0 < 1 - d₂ := sub_pos.mpr hd21
  let ck : ℕ → ℝ := fun k => c + 1 / ((k : ℝ) + 1)
  have hck_gt : ∀ k, c < ck k := fun k => lt_add_of_pos_right c (by positivity)
  have hck_le : ∀ k, ck k ≤ C₀ := fun k => by
    simp only [ck, C₀]
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    linarith
  have hck_pos : ∀ k, 0 < ck k := fun k => hc.trans (hck_gt k)
  have hck_tend : Tendsto ck atTop (𝓝 c) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [ck] using tendsto_const_nhds.add h1
  have hwave_k : ∀ k : ℕ, ∃ n p m : ℝ → ℝ,
      n 0 = 1 / 2 ∧
      (∀ y, HasDerivAt n (p y) y ∧ HasDerivAt p (-ck k * p y - (1 - n y) * n y * (1 - m y)) y ∧
        HasDerivAt m (κ₂ / ck k * m y * (1 - m y) * n y) y) ∧
      (∀ y, 0 < n y ∧ n y < 1 ∧ p y < 0 ∧ 0 < m y ∧ m y < d₂) ∧
      Tendsto (fun y => (n y, p y, m y)) atBot (𝓝 (1, 0, 0)) ∧
      Tendsto (fun y => (n y, p y, m y)) atTop (𝓝 (0, 0, d₂)) := fun k =>
    shift_wave_half hd20 hd21 (wave_speed_gt_of_le hκ2 hκ hd10 hd12 hd20 hd21 hcw (hck_gt k))
  let fn : ℕ → ℝ → ℝ := fun k => Classical.choose (hwave_k k)
  let fp : ℕ → ℝ → ℝ := fun k => Classical.choose (Classical.choose_spec (hwave_k k))
  let fm : ℕ → ℝ → ℝ := fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (hwave_k k)))
  have hspec : ∀ k, fn k 0 = 1 / 2 ∧
      (∀ y, HasDerivAt (fn k) (fp k y) y ∧
        HasDerivAt (fp k) (-ck k * fp k y - (1 - fn k y) * fn k y * (1 - fm k y)) y ∧
        HasDerivAt (fm k) (κ₂ / ck k * fm k y * (1 - fm k y) * fn k y) y) ∧
      (∀ y, 0 < fn k y ∧ fn k y < 1 ∧ fp k y < 0 ∧ 0 < fm k y ∧ fm k y < d₂) ∧
      Tendsto (fun y => (fn k y, fp k y, fm k y)) atBot (𝓝 (1, 0, 0)) ∧
      Tendsto (fun y => (fn k y, fp k y, fm k y)) atTop (𝓝 (0, 0, d₂)) :=
    fun k => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hwave_k k)))
  have hp_lb : ∀ k y, -(1 / (4 * c)) ≤ fp k y := fun k y => by
    have h1 := wave_p_lower_bound (hck_pos k) hd21 (fun z => (hspec k).2.1 z |>.2.1) (hspec k).2.2.1
      ((continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp (hspec k).2.2.2.1))
      ((continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp (hspec k).2.2.2.2)) y
    have h2 : 1 / (4 * ck k) ≤ 1 / (4 * c) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [hck_gt k])
    linarith
  set B : ℝ := max 1 (1 / (4 * c)) with hB_def
  have hB0 : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hbd_all : ∀ k y, |fn k y| ≤ B ∧ |fp k y| ≤ B ∧ |fm k y| ≤ B := fun k y => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hspec k).2.2.1 y
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_pos h1]; exact h2.le.trans (le_max_left _ _)
    · rw [abs_of_neg h3]; exact (by linarith [hp_lb k y] : -fp k y ≤ 1 / (4 * c)).trans (le_max_right _ _)
    · rw [abs_of_pos h4]; exact (h5.trans hd21).le.trans (le_max_left _ _)
  set L : ℝ := max 1 (max (1 / (4 * c)) (max (C₀ / (4 * c) + 1 / 4) (κ₂ / (4 * c)))) with hL_def
  have hLpos : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hlip_deriv : ∀ {f f' : ℝ → ℝ}, (∀ y, HasDerivAt f (f' y) y) → (∀ y, |f' y| ≤ L) →
      ∀ x y, |f x - f y| ≤ L * |x - y| := by
    intro f f' hd hM x y
    have hnorm : ∀ z ∈ (univ : Set ℝ), ‖deriv f z‖ ≤ L := fun z _ => by
      rw [(hd z).deriv, Real.norm_eq_abs]; exact hM z
    simpa [Real.dist_eq] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hd z).differentiableAt) hnorm convex_univ (mem_univ y) (mem_univ x)
  have hlip_all : ∀ k x y, |fn k x - fn k y| ≤ L * |x - y| ∧
      |fp k x - fp k y| ≤ L * |x - y| ∧ |fm k x - fm k y| ≤ L * |x - y| := by
    intro k x y
    have hL1 : 1 / (4 * c) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    have hL2 : C₀ / (4 * c) + 1 / 4 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hL3 : κ₂ / (4 * c) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    refine ⟨hlip_deriv (fun z => (hspec k).2.1 z |>.1) (fun z => ?_) x y,
      hlip_deriv (fun z => (hspec k).2.1 z |>.2.1) (fun z => ?_) x y,
      hlip_deriv (fun z => (hspec k).2.1 z |>.2.2) (fun z => ?_) x y⟩
    · rw [abs_of_neg ((hspec k).2.2.1 z).2.2.1]; linarith [hp_lb k z]
    · obtain ⟨h1, h2, h3, h4, h5⟩ := (hspec k).2.2.1 z
      have hprod : 0 ≤ (1 - fn k z) * fn k z * (1 - fm k z) ∧ (1 - fn k z) * fn k z * (1 - fm k z) ≤ 1 / 4 := by
        have hq : (1 - fn k z) * fn k z ≤ 1 / 4 := by nlinarith only [sq_nonneg (fn k z - 1 / 2)]
        have hq0 : 0 ≤ (1 - fn k z) * fn k z := mul_nonneg (sub_nonneg.mpr h2.le) h1.le
        have h1m : 0 ≤ 1 - fm k z ∧ 1 - fm k z ≤ 1 := ⟨by linarith only [h5, hd21], by linarith only [h4]⟩
        exact ⟨mul_nonneg hq0 h1m.1, by nlinarith only [hq, hq0, h1m.1, h1m.2]⟩
      have hcp : 0 ≤ -ck k * fp k z ∧ -ck k * fp k z ≤ C₀ / (4 * c) := by
        refine ⟨by nlinarith [hck_pos k], ?_⟩
        have hpf : -fp k z ≤ 1 / (4 * c) := by linarith [hp_lb k z]
        have := mul_le_mul (hck_le k) hpf (by linarith) hC0.le
        linarith [show C₀ * (1 / (4 * c)) = C₀ / (4 * c) by ring]
      rw [abs_le]; constructor <;> linarith
    · obtain ⟨h1, h2, _, h4, h5⟩ := (hspec k).2.2.1 z
      have hm1 : fm k z * (1 - fm k z) ≤ 1 / 4 := by nlinarith [sq_nonneg (fm k z - 1 / 2)]
      have hnn : 0 ≤ κ₂ / ck k * fm k z * (1 - fm k z) * fn k z := by
        have : 0 ≤ κ₂ / ck k := div_nonneg hκ2.le (hck_pos k).le
        have : 0 ≤ 1 - fm k z := by linarith
        positivity
      rw [abs_of_nonneg hnn]
      have hdiv : κ₂ / ck k ≤ κ₂ / c := div_le_div_of_nonneg_left hκ2.le hc (hck_gt k).le
      have h1' : κ₂ / ck k * fm k z * (1 - fm k z) * fn k z ≤ κ₂ / c * (1 / 4) * 1 := by
        have hnn1 : 0 ≤ fm k z * (1 - fm k z) := by nlinarith
        have hstep1 : κ₂ / ck k * (fm k z * (1 - fm k z)) ≤ κ₂ / c * (1 / 4) :=
          mul_le_mul hdiv hm1 hnn1 (div_nonneg hκ2.le hc.le)
        have hstep2 : κ₂ / ck k * (fm k z * (1 - fm k z)) * fn k z ≤ κ₂ / c * (1 / 4) * 1 :=
          mul_le_mul hstep1 h2.le h1.le (by positivity)
        linarith
      linarith [show κ₂ / c * (1 / 4) * 1 = κ₂ / (4 * c) by ring]
  obtain ⟨φ, n, p, m, hφ_mono, ht_comp, hlim_lip⟩ := lip_subseq_3 hB0 hLpos.le fn fp fm hbd_all hlip_all
  have hckφ_tend : Tendsto (fun k => ck (φ k)) atTop (𝓝 c) := hck_tend.comp hφ_mono.tendsto_atTop
  have hcont_lip : ∀ {g : ℝ → ℝ}, (∀ x y, |g x - g y| ≤ L * |x - y|) → Continuous g := by
    intro g hg
    refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun r hr => ?_
    refine ⟨r / L, div_pos hr hLpos, fun z hz => ?_⟩
    rw [Real.dist_eq] at hz ⊢
    calc |g z - g x| ≤ L * |z - x| := hg z x
      _ < L * (r / L) := mul_lt_mul_of_pos_left hz hLpos
      _ = r := mul_div_cancel₀ r hLpos.ne'
  have hnc : Continuous n := hcont_lip fun x y => (hlim_lip x y).1
  have hpc : Continuous p := hcont_lip fun x y => (hlim_lip x y).2.1
  have hmc : Continuous m := hcont_lip fun x y => (hlim_lip x y).2.2
  -- Pass ODE integral identities to limit via dominated convergence on 0..y
  have hdn : ∀ y, HasDerivAt n (p y) y := by
    have hint_eq : ∀ y, n y - n 0 = ∫ z in (0 : ℝ)..y, p z := by
      intro y
      have hLHS : Tendsto (fun k => fn (φ k) y - fn (φ k) 0) atTop (𝓝 (n y - n 0)) :=
        (ht_comp y).1.sub (ht_comp 0).1
      have hRHS : Tendsto (fun k => ∫ z in (0 : ℝ)..y, fp (φ k) z) atTop (𝓝 (∫ z in (0 : ℝ)..y, p z)) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
          (Eventually.of_forall fun k => (continuous_iff_continuousAt.mpr fun z =>
            ((hspec (φ k)).2.1 z).2.1.continuousAt).aestronglyMeasurable)
          (Eventually.of_forall fun k => Eventually.of_forall fun z _ => by
            rw [Real.norm_eq_abs]; exact (hbd_all (φ k) z).2.1)
          intervalIntegrable_const
          (Eventually.of_forall fun z _ => (ht_comp z).2.1)
      have heq : ∀ k, fn (φ k) y - fn (φ k) 0 = ∫ z in (0 : ℝ)..y, fp (φ k) z := fun k =>
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => ((hspec (φ k)).2.1 z).1)
          ((continuous_iff_continuousAt.mpr fun z => ((hspec (φ k)).2.1 z).2.1.continuousAt).intervalIntegrable 0 y)).symm
      exact tendsto_nhds_unique hLHS (by simpa only [← heq] using hRHS)
    intro y
    have h1 := intervalIntegral.integral_hasDerivAt_right (hpc.intervalIntegrable 0 y)
      hpc.aestronglyMeasurable.stronglyMeasurableAtFilter hpc.continuousAt
    have h2 : n = fun z => n 0 + ∫ s in (0 : ℝ)..z, p s := funext fun z => by linarith [hint_eq z]
    rw [h2]
    simpa using h1.const_add (n 0)
  have hdp : ∀ y, HasDerivAt p (-c * p y - (1 - n y) * n y * (1 - m y)) y := by
    let Rp : ℝ → ℝ := fun z => -c * p z - (1 - n z) * n z * (1 - m z)
    have hRpc : Continuous Rp := by unfold Rp; fun_prop
    have hint_eq : ∀ y, p y - p 0 = ∫ z in (0 : ℝ)..y, Rp z := by
      intro y
      have hLHS : Tendsto (fun k => fp (φ k) y - fp (φ k) 0) atTop (𝓝 (p y - p 0)) :=
        (ht_comp y).2.1.sub (ht_comp 0).2.1
      have hRHS : Tendsto (fun k => ∫ z in (0 : ℝ)..y,
          (-ck (φ k) * fp (φ k) z - (1 - fn (φ k) z) * fn (φ k) z * (1 - fm (φ k) z)))
          atTop (𝓝 (∫ z in (0 : ℝ)..y, Rp z)) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => L)
          (Eventually.of_forall fun k => ?_)
          (Eventually.of_forall fun k => Eventually.of_forall fun z _ => ?_)
          intervalIntegrable_const
          (Eventually.of_forall fun z _ => ?_)
        · have hc1 : Continuous (fn (φ k)) := continuous_iff_continuousAt.mpr fun z => ((hspec (φ k)).2.1 z).1.continuousAt
          have hc2 : Continuous (fp (φ k)) := continuous_iff_continuousAt.mpr fun z => ((hspec (φ k)).2.1 z).2.1.continuousAt
          have hc3 : Continuous (fm (φ k)) := continuous_iff_continuousAt.mpr fun z => ((hspec (φ k)).2.1 z).2.2.continuousAt
          exact (by fun_prop : Continuous fun z => -ck (φ k) * fp (φ k) z - (1 - fn (φ k) z) * fn (φ k) z * (1 - fm (φ k) z)).aestronglyMeasurable
        · rw [Real.norm_eq_abs]
          obtain ⟨h1, h2, h3, h4, h5⟩ := (hspec (φ k)).2.2.1 z
          have hprod : 0 ≤ (1 - fn (φ k) z) * fn (φ k) z * (1 - fm (φ k) z) ∧
              (1 - fn (φ k) z) * fn (φ k) z * (1 - fm (φ k) z) ≤ 1 / 4 := by
            have hq : (1 - fn (φ k) z) * fn (φ k) z ≤ 1 / 4 := by nlinarith only [sq_nonneg (fn (φ k) z - 1 / 2)]
            have hq0 : 0 ≤ (1 - fn (φ k) z) * fn (φ k) z := mul_nonneg (sub_nonneg.mpr h2.le) h1.le
            have h1m : 0 ≤ 1 - fm (φ k) z ∧ 1 - fm (φ k) z ≤ 1 := ⟨by linarith only [h5, hd21], by linarith only [h4]⟩
            exact ⟨mul_nonneg hq0 h1m.1, by nlinarith only [hq, hq0, h1m.1, h1m.2]⟩
          have hcp : 0 ≤ -ck (φ k) * fp (φ k) z ∧ -ck (φ k) * fp (φ k) z ≤ C₀ / (4 * c) := by
            refine ⟨by nlinarith [hck_pos (φ k)], ?_⟩
            have hpf : -fp (φ k) z ≤ 1 / (4 * c) := by linarith [hp_lb (φ k) z]
            have := mul_le_mul (hck_le (φ k)) hpf (by linarith) hC0.le
            linarith [show C₀ * (1 / (4 * c)) = C₀ / (4 * c) by ring]
          have hL2 : C₀ / (4 * c) + 1 / 4 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
          rw [abs_le]; constructor <;> linarith
        · exact (hckφ_tend.neg.mul (ht_comp z).2.1).sub
            (((tendsto_const_nhds.sub (ht_comp z).1).mul (ht_comp z).1).mul (tendsto_const_nhds.sub (ht_comp z).2.2))
      have heq : ∀ k, fp (φ k) y - fp (φ k) 0 =
          ∫ z in (0 : ℝ)..y, (-ck (φ k) * fp (φ k) z - (1 - fn (φ k) z) * fn (φ k) z * (1 - fm (φ k) z)) := fun k => by
        have hc1 : Continuous (fn (φ k)) := continuous_iff_continuousAt.mpr fun z => ((hspec (φ k)).2.1 z).1.continuousAt
        have hc2 : Continuous (fp (φ k)) := continuous_iff_continuousAt.mpr fun z => ((hspec (φ k)).2.1 z).2.1.continuousAt
        have hc3 : Continuous (fm (φ k)) := continuous_iff_continuousAt.mpr fun z => ((hspec (φ k)).2.1 z).2.2.continuousAt
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => ((hspec (φ k)).2.1 z).2.1)
          ((by fun_prop : Continuous fun z => -ck (φ k) * fp (φ k) z - (1 - fn (φ k) z) * fn (φ k) z * (1 - fm (φ k) z)).intervalIntegrable 0 y)).symm
      exact tendsto_nhds_unique hLHS (by simpa only [← heq] using hRHS)
    intro y
    have h1 := (intervalIntegral.integral_hasDerivAt_right (hRpc.intervalIntegrable 0 y)
      hRpc.aestronglyMeasurable.stronglyMeasurableAtFilter hRpc.continuousAt).const_add (p 0)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by linarith only [hint_eq z])
  have hdm : ∀ y, HasDerivAt m (κ₂ / c * m y * (1 - m y) * n y) y := by
    let Rm : ℝ → ℝ := fun z => κ₂ / c * m z * (1 - m z) * n z
    have hRmc : Continuous Rm := by unfold Rm; fun_prop
    have hint_eq : ∀ y, m y - m 0 = ∫ z in (0 : ℝ)..y, Rm z := by
      intro y
      have hLHS : Tendsto (fun k => fm (φ k) y - fm (φ k) 0) atTop (𝓝 (m y - m 0)) :=
        (ht_comp y).2.2.sub (ht_comp 0).2.2
      have hRHS : Tendsto (fun k => ∫ z in (0 : ℝ)..y,
          (κ₂ / ck (φ k) * fm (φ k) z * (1 - fm (φ k) z) * fn (φ k) z))
          atTop (𝓝 (∫ z in (0 : ℝ)..y, Rm z)) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => L)
          (Eventually.of_forall fun k => ?_)
          (Eventually.of_forall fun k => Eventually.of_forall fun z _ => ?_)
          intervalIntegrable_const
          (Eventually.of_forall fun z _ => ?_)
        · have hc1 : Continuous (fn (φ k)) := continuous_iff_continuousAt.mpr fun z => ((hspec (φ k)).2.1 z).1.continuousAt
          have hc3 : Continuous (fm (φ k)) := continuous_iff_continuousAt.mpr fun z => ((hspec (φ k)).2.1 z).2.2.continuousAt
          exact (by fun_prop : Continuous fun z => κ₂ / ck (φ k) * fm (φ k) z * (1 - fm (φ k) z) * fn (φ k) z).aestronglyMeasurable
        · rw [Real.norm_eq_abs]
          obtain ⟨h1, h2, _, h4, h5⟩ := (hspec (φ k)).2.2.1 z
          have hm1 : fm (φ k) z * (1 - fm (φ k) z) ≤ 1 / 4 := by nlinarith [sq_nonneg (fm (φ k) z - 1 / 2)]
          have hnn : 0 ≤ κ₂ / ck (φ k) * fm (φ k) z * (1 - fm (φ k) z) * fn (φ k) z := by
            have : 0 ≤ κ₂ / ck (φ k) := div_nonneg hκ2.le (hck_pos (φ k)).le
            have : 0 ≤ 1 - fm (φ k) z := by linarith
            positivity
          rw [abs_of_nonneg hnn]
          have hdiv : κ₂ / ck (φ k) ≤ κ₂ / c := div_le_div_of_nonneg_left hκ2.le hc (hck_gt (φ k)).le
          have hL3 : κ₂ / (4 * c) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
          have hstep1 : κ₂ / ck (φ k) * (fm (φ k) z * (1 - fm (φ k) z)) ≤ κ₂ / c * (1 / 4) :=
            mul_le_mul hdiv hm1 (by nlinarith) (div_nonneg hκ2.le hc.le)
          have hstep2 : κ₂ / ck (φ k) * (fm (φ k) z * (1 - fm (φ k) z)) * fn (φ k) z ≤ κ₂ / c * (1 / 4) * 1 :=
            mul_le_mul hstep1 h2.le h1.le (by positivity)
          linarith [show κ₂ / c * (1 / 4) * 1 = κ₂ / (4 * c) by ring]
        · exact (((tendsto_const_nhds.div hckφ_tend hc.ne').mul (ht_comp z).2.2).mul
            (tendsto_const_nhds.sub (ht_comp z).2.2)).mul (ht_comp z).1
      have heq : ∀ k, fm (φ k) y - fm (φ k) 0 =
          ∫ z in (0 : ℝ)..y, (κ₂ / ck (φ k) * fm (φ k) z * (1 - fm (φ k) z) * fn (φ k) z) := fun k => by
        have hc1 : Continuous (fn (φ k)) := continuous_iff_continuousAt.mpr fun z => ((hspec (φ k)).2.1 z).1.continuousAt
        have hc3 : Continuous (fm (φ k)) := continuous_iff_continuousAt.mpr fun z => ((hspec (φ k)).2.1 z).2.2.continuousAt
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => ((hspec (φ k)).2.1 z).2.2)
          ((by fun_prop : Continuous fun z => κ₂ / ck (φ k) * fm (φ k) z * (1 - fm (φ k) z) * fn (φ k) z).intervalIntegrable 0 y)).symm
      exact tendsto_nhds_unique hLHS (by simpa only [← heq] using hRHS)
    intro y
    have h1 := (intervalIntegral.integral_hasDerivAt_right (hRmc.intervalIntegrable 0 y)
      hRmc.aestronglyMeasurable.stronglyMeasurableAtFilter hRmc.continuousAt).const_add (m 0)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by linarith only [hint_eq z])
  -- Non-strict bounds and n 0 = 1 / 2
  have hn0 : n 0 = 1 / 2 :=
    tendsto_nhds_unique (ht_comp 0).1 (by simpa only [(hspec _).1] using tendsto_const_nhds)
  have hn_nonneg : ∀ y, 0 ≤ n y := fun y =>
    ge_of_tendsto (ht_comp y).1 (Eventually.of_forall fun k => ((hspec (φ k)).2.2.1 y).1.le)
  have hn_le1 : ∀ y, n y ≤ 1 := fun y =>
    le_of_tendsto (ht_comp y).1 (Eventually.of_forall fun k => ((hspec (φ k)).2.2.1 y).2.1.le)
  have hp_nonpos : ∀ y, p y ≤ 0 := fun y =>
    le_of_tendsto (ht_comp y).2.1 (Eventually.of_forall fun k => ((hspec (φ k)).2.2.1 y).2.2.1.le)
  have hm_nonneg : ∀ y, 0 ≤ m y := fun y =>
    ge_of_tendsto (ht_comp y).2.2 (Eventually.of_forall fun k => ((hspec (φ k)).2.2.1 y).2.2.2.1.le)
  have hm_led : ∀ y, m y ≤ d₂ := fun y =>
    le_of_tendsto (ht_comp y).2.2 (Eventually.of_forall fun k => ((hspec (φ k)).2.2.1 y).2.2.2.2.le)
  have hn_anti : Antitone n := antitone_of_hasDerivAt_nonpos hdn hp_nonpos
  -- Uniform exponential tail and dominated convergence for massAhead and m
  set α₀ : ℝ := (1 - d₂) / (2 * C₀) with hα₀_def
  have hα₀ : 0 < α₀ := div_pos h1d2 (by positivity)
  have htail_k : ∀ k y, 1 ≤ y → fn k y ≤ (C₀ / (1 - d₂)) * exp (-α₀ * (y - 1)) := fun k =>
    (wave_uniform_tail hd20 hd21 (hck_pos k) (hck_le k) (hspec k).1 (hspec k).2.1
      (hspec k).2.2.1 (hspec k).2.2.2.2).2
  let dom : ℝ → ℝ := fun z => min 1 ((C₀ / (1 - d₂)) * exp (-α₀ * (z - 1)))
  have hdom_int : ∀ y, IntegrableOn dom (Ioi y) := by
    intro y
    have hdom_meas : AEStronglyMeasurable dom (volume.restrict (Ioi y)) :=
      (by unfold dom; fun_prop : Continuous dom).aestronglyMeasurable
    have hsplit : Ioi y = Ioc y (max y 1) ∪ Ioi (max y 1) := by
      ext z; simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro hz; rcases le_or_gt z (max y 1) with h | h; exact Or.inl ⟨hz, h⟩; exact Or.inr h
      · rintro (⟨h, _⟩ | h); exact h; exact lt_of_le_of_lt (le_max_left y 1) h
    rw [hsplit]
    apply IntegrableOn.union
    · exact (by unfold dom; fun_prop : Continuous dom).integrableOn_Ioc
    · have hexp_int : IntegrableOn (fun z => (C₀ / (1 - d₂)) * exp (-α₀ * (z - 1))) (Ioi (max y 1)) := by
        have h1 : IntegrableOn (fun z => exp (-α₀ * z)) (Ioi (max y 1)) := integrableOn_exp_mul_Ioi (by linarith) _
        have heq : (fun z => (C₀ / (1 - d₂)) * exp (-α₀ * (z - 1))) =
            fun z => ((C₀ / (1 - d₂)) * exp α₀) * exp (-α₀ * z) := funext fun z => by
          rw [show -α₀ * (z - 1) = α₀ + -α₀ * z by ring, exp_add]; ring
        rw [heq]
        exact h1.const_mul _
      exact hexp_int.mono' (hdom_meas.mono_set (fun z hz => lt_of_le_of_lt (le_max_left y 1) hz))
        (ae_of_all _ fun z => by
          have hnn : 0 ≤ dom z := le_min (by norm_num) (by positivity)
          rw [Real.norm_of_nonneg hnn]
          exact min_le_right _ _)
  have hfn_dom : ∀ k z, ‖fn k z‖ ≤ dom z := fun k z => by
    rw [Real.norm_of_nonneg ((hspec k).2.2.1 z).1.le]
    rcases le_total 1 z with hz | hz
    · exact le_min ((hspec k).2.2.1 z).2.1.le (htail_k k z hz)
    · refine le_min ((hspec k).2.2.1 z).2.1.le ?_
      have h1 : 1 ≤ C₀ / (1 - d₂) := by
        rw [one_le_div h1d2]; linarith only [hc, hC0_def, hd20]
      have h2 : 1 ≤ exp (-α₀ * (z - 1)) := one_le_exp (by nlinarith only [hα₀, hz])
      have h3 : (1 : ℝ) ≤ (C₀ / (1 - d₂)) * exp (-α₀ * (z - 1)) := by nlinarith only [h1, h2]
      exact ((hspec k).2.2.1 z).2.1.le.trans h3
  have hn_int : ∀ y, IntegrableOn n (Ioi y) := fun y =>
    (hdom_int y).mono' hnc.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hn_nonneg z)]
      exact le_of_tendsto (ht_comp z).1 (Eventually.of_forall fun k => by
        simpa [Real.norm_of_nonneg ((hspec (φ k)).2.2.1 z).1.le] using hfn_dom (φ k) z))
  have hadm_n : Adm n := ⟨hnc.measurable, hn_nonneg, hn_le1, hn_int⟩
  have hmass_tend : ∀ y, Tendsto (fun k => massAhead (ck (φ k)) (fn (φ k)) y) atTop (𝓝 (massAhead c n y)) := by
    intro y
    have hint_tend : Tendsto (fun k => ∫ z in Ioi y, fn (φ k) z) atTop (𝓝 (∫ z in Ioi y, n z)) :=
      MeasureTheory.tendsto_integral_of_dominated_convergence dom
        (fun k => (continuous_iff_continuousAt.mpr fun z => ((hspec (φ k)).2.1 z).1.continuousAt).aestronglyMeasurable)
        (hdom_int y)
        (fun k => ae_of_all _ fun z => hfn_dom (φ k) z)
        (ae_of_all _ fun z => (ht_comp z).1)
    simpa only [massAhead] using (hckφ_tend.inv₀ hc.ne').mul hint_tend
  have hm_eq : ∀ y, m y = matrixOf κ₂ d₂ (massAhead c n y) := by
    intro y
    have hlog_k : ∀ k, fm (φ k) y = matrixOf κ₂ d₂ (massAhead (ck (φ k)) (fn (φ k)) y) := fun k => by
      obtain ⟨_, _, _, _, hlog, _, _, _, _, _, _, _, _, _⟩ :=
        wave_props hd21 (hck_pos (φ k)) (fun z => ((hspec (φ k)).2.1 z).1)
          (fun z => ((hspec (φ k)).2.1 z).2.1) (fun z => ((hspec (φ k)).2.1 z).2.2)
          (fun z => ((hspec (φ k)).2.2.1 z).1) (fun z => ((hspec (φ k)).2.2.1 z).2.1)
          (fun z => ((hspec (φ k)).2.2.1 z).2.2.1) (fun z => ((hspec (φ k)).2.2.1 z).2.2.2.2.le)
          ((continuous_fst.tendsto _).comp (hspec (φ k)).2.2.2.2)
          ((continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp (hspec (φ k)).2.2.2.2))
          ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp (hspec (φ k)).2.2.2.2))
      have h1 := hlog hd20 y
      rw [coefOf_eq hd20 hd21] at h1
      linarith
    have hR : Tendsto (fun k => matrixOf κ₂ d₂ (massAhead (ck (φ k)) (fn (φ k)) y))
        atTop (𝓝 (matrixOf κ₂ d₂ (massAhead c n y))) :=
      ((continuous_matrixOf hd20 hd21).tendsto _).comp (hmass_tend y)
    exact tendsto_nhds_unique (ht_comp y).2.2 (by simpa only [← hlog_k] using hR)
  -- Strict bounds: 0 < n < 1, 0 < m < d₂, p < 0
  have hn_pos : ∀ y, 0 < n y := by
    intro y
    by_contra hle
    have hy0 : n y = 0 := le_antisymm (not_lt.mp hle) (hn_nonneg y)
    have hpy0 : p y = 0 := (IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun z => by
      rw [hy0]; exact hn_nonneg z) (hdn y))
    have hy_ge0 : 0 ≤ y := by
      by_contra hneg
      have := hn_anti (le_of_lt (not_le.mp hneg))
      linarith [hn0]
    have hzero : n 0 = 0 := eq_zero_of_linear_rev (b := fun z => -((1 - n z) * (1 - m z))) hc.le hdn
      (fun z => (hdp z).congr_deriv (by ring))
      (fun z => by
        have h1m : 0 ≤ 1 - m z ∧ 1 - m z ≤ 1 := ⟨by linarith only [hm_led z, hd21], by linarith only [hm_nonneg z]⟩
        have h1n : 0 ≤ 1 - n z ∧ 1 - n z ≤ 1 := ⟨by linarith only [hn_le1 z], by linarith only [hn_nonneg z]⟩
        rw [abs_le]; constructor <;> nlinarith only [h1m.1, h1m.2, h1n.1, h1n.2])
      hy0 hpy0 0 hy_ge0
    linarith only [hzero, hn0]
  have hn_lt1 : ∀ y, n y < 1 := by
    intro y
    by_contra hge
    have hy1 : n y = 1 := le_antisymm (hn_le1 y) (not_lt.mp hge)
    have hpy0 : p y = 0 := (IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun z => by
      rw [hy1]; exact hn_le1 z) (hdn y))
    have hy_le0 : y ≤ 0 := by
      by_contra hpos
      have := hn_anti (le_of_lt (not_le.mp hpos))
      linarith only [this, hy1, hn0]
    have hzero : (fun z => 1 - n z) 0 = 0 :=
      eq_zero_of_linear (u := fun z => 1 - n z) (u1 := fun z => -p z)
        (b := fun z => n z * (1 - m z)) hc.le
      (fun z => ((hdn z).const_sub 1))
      (fun z => ((hdp z).neg).congr_deriv (by ring))
      (fun z => by
        have h1m : 0 ≤ 1 - m z ∧ 1 - m z ≤ 1 := ⟨by linarith only [hm_led z, hd21], by linarith only [hm_nonneg z]⟩
        have h1n := hn_nonneg z
        have h2n := hn_le1 z
        rw [abs_le]; constructor <;> nlinarith only [h1m.1, h1m.2, h1n, h2n])
      (by linarith only [hy1]) (by linarith only [hpy0]) 0 hy_le0
    dsimp only at hzero
    linarith only [hzero, hn0]
  have hS_pos : ∀ y, 0 < massAhead c n y := by
    intro y
    have hdS := hasDerivAt_massAhead (c := c) hadm_n hnc
    have hS_anti : StrictAnti (massAhead c n) := strictAnti_of_deriv_neg fun x => by
      rw [(hdS x).deriv]; exact neg_neg_of_pos (mul_pos (inv_pos.mpr hc) (hn_pos x))
    exact (massAhead_nonneg hc hadm_n (y + 1)).trans_lt (hS_anti (by linarith))
  have hm_pos : ∀ y, 0 < m y := fun y => by rw [hm_eq y]; exact matrixOf_pos hd20 hd21 _
  have hm_ltd : ∀ y, m y < d₂ := fun y => by rw [hm_eq y]; exact matrixOf_lt hκ2 hd20 hd21 (hS_pos y)
  have hp_neg : ∀ y, p y < 0 := by
    intro y
    by_contra hge
    have hpy0 : p y = 0 := le_antisymm (hp_nonpos y) (not_lt.mp hge)
    have hloc : IsLocalMax p y := Filter.Eventually.of_forall fun z => by rw [hpy0]; exact hp_nonpos z
    have hzero : -c * p y - (1 - n y) * n y * (1 - m y) = 0 := hloc.hasDerivAt_eq_zero (hdp y)
    have hpos_r : 0 < (1 - n y) * n y * (1 - m y) :=
      mul_pos (mul_pos (sub_pos.mpr (hn_lt1 y)) (hn_pos y)) (by linarith only [hm_ltd y, hd21])
    rw [hpy0] at hzero
    linarith only [hzero, hpos_r]
  -- Limits at atTop and atBot
  have hn_top : Tendsto n atTop (𝓝 0) := by
    have hdom_top : Tendsto (fun y => (C₀ / (1 - d₂)) * exp (-α₀ * (y - 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => exp (-α₀ * (y - 1))) atTop (𝓝 0) :=
        (tendsto_exp_neg_mul hα₀).comp (tendsto_id.atTop_add tendsto_const_nhds)
      simpa using h1.const_mul (C₀ / (1 - d₂))
    refine squeeze_zero' (Eventually.of_forall fun y => (hn_pos y).le)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun y hy =>
        le_of_tendsto (ht_comp y).1 (Eventually.of_forall fun k => htail_k (φ k) y hy)) hdom_top
  have hS_top : Tendsto (massAhead c n) atTop (𝓝 0) := by
    rw [massAhead_eq hadm_n]
    have h := ((tendsto_const_nhds (x := ∫ z in Ioi (0 : ℝ), n z)).sub
      (intervalIntegral_tendsto_integral_Ioi 0 (hadm_n.int 0) tendsto_id)).const_mul c⁻¹
    simpa using h
  have hm_top : Tendsto m atTop (𝓝 d₂) := by
    have h1 : Tendsto (fun y => matrixOf κ₂ d₂ (massAhead c n y)) atTop (𝓝 (matrixOf κ₂ d₂ 0)) :=
      ((continuous_matrixOf hd20 hd21).tendsto 0).comp hS_top
    rw [matrixOf_zero hd20 hd21] at h1
    exact h1.congr fun y => (hm_eq y).symm
  have hp_top : Tendsto p atTop (𝓝 0) :=
    barbalat_atTop hLpos hdn hp_nonpos (fun x y => (hlim_lip x y).2.1) hn_top
  have hS_bot : Tendsto (massAhead c n) atBot atTop := by
    refine tendsto_atTop_mono' atBot (eventually_le_atBot (0 : ℝ) |>.mono fun y hy => ?_)
      (Tendsto.atTop_div_const (r := 2 * c) (by positivity) tendsto_neg_atBot_atTop)
    show -y / (2 * c) ≤ massAhead c n y
    have h1 : (-y) / 2 ≤ ∫ z in y..(0 : ℝ), n z := by
      have hle : ∫ _z in y..(0 : ℝ), (1 / 2 : ℝ) ≤ ∫ z in y..(0 : ℝ), n z :=
        intervalIntegral.integral_mono_on hy intervalIntegrable_const (hnc.intervalIntegrable y 0)
          (fun z hz => by linarith [hn_anti hz.2, hn0])
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    have h2 : ∫ z in y..(0 : ℝ), n z ≤ ∫ z in Ioi y, n z := by
      rw [intervalIntegral.integral_of_le hy]
      exact setIntegral_mono_set (hadm_n.int y) (ae_of_all _ fun z => (hn_pos z).le)
        (Eventually.of_forall fun z hz => hz.1)
    simp only [massAhead]
    have h3 : c⁻¹ * ((-y) / 2) ≤ c⁻¹ * ∫ z in Ioi y, n z :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (inv_pos.mpr hc).le
    linarith [show c⁻¹ * ((-y) / 2) = -y / (2 * c) by field_simp [hc.ne']]
  have hm_bot : Tendsto m atBot (𝓝 0) :=
    ((tendsto_matrixOf_atTop hκ2 hd20 hd21).comp hS_bot).congr fun y => (hm_eq y).symm
  have hn_bot_ex : ∃ Lbot, Tendsto n atBot (𝓝 Lbot) ∧ 1 / 2 ≤ Lbot ∧ Lbot ≤ 1 := by
    have hmono : Monotone (fun t : ℝ => n (-t)) := fun a b hab => hn_anti (neg_le_neg hab)
    have hbdd : BddAbove (range fun t : ℝ => n (-t)) := ⟨1, by rintro _ ⟨t, rfl⟩; exact (hn_lt1 (-t)).le⟩
    set Lbot : ℝ := ⨆ t : ℝ, n (-t)
    have ht : Tendsto (fun t : ℝ => n (-t)) atTop (𝓝 Lbot) := tendsto_atTop_ciSup hmono hbdd
    have ht' : Tendsto n atBot (𝓝 Lbot) := (ht.comp tendsto_neg_atBot_atTop).congr fun y => by simp
    have hge : 1 / 2 ≤ Lbot := by
      have : n (-0) ≤ Lbot := le_ciSup hbdd 0
      simpa [hn0] using this
    have hle : Lbot ≤ 1 := ciSup_le fun t => (hn_lt1 (-t)).le
    exact ⟨Lbot, ht', hge, hle⟩
  obtain ⟨Lbot, hn_bot, hLbot_ge, hLbot_le⟩ := hn_bot_ex
  have hp_bot : Tendsto p atBot (𝓝 0) :=
    barbalat_atBot hLpos hdn hp_nonpos (fun x y => (hlim_lip x y).2.1) hn_bot
  have hLbot_eq : Lbot = 1 := by
    by_contra hne
    have hlt1 : Lbot < 1 := lt_of_le_of_ne hLbot_le hne
    set δ : ℝ := (1 - Lbot) * Lbot / 2 with hδ_def
    have hδ : 0 < δ := by
      have h1 : 0 < 1 - Lbot := sub_pos.mpr hlt1
      have h2 : 0 < Lbot := by linarith only [hLbot_ge]
      positivity
    have hdp_tend : Tendsto (fun y => -c * p y - (1 - n y) * n y * (1 - m y)) atBot
        (𝓝 (-((1 - Lbot) * Lbot))) := by
      have h1 := (hp_bot.const_mul (-c)).sub
        ((((tendsto_const_nhds (x := (1 : ℝ))).sub hn_bot).mul hn_bot).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hm_bot))
      simpa using h1
    have hev : ∀ᶠ y in atBot, -c * p y - (1 - n y) * n y * (1 - m y) ≤ -δ :=
      ((tendsto_order.1 hdp_tend).2 (-δ) (by linarith only [hδ, hδ_def])).mono fun y hy => hy.le
    exact not_eventually_deriv_le_neg_atBot hdp (B := 0) hp_nonpos hδ hev
  rw [hLbot_eq] at hn_bot
  refine ⟨hc, n, p, m, fun y => ⟨hdn y, hdp y, hdm y⟩,
    fun y => ⟨hn_pos y, hn_lt1 y, hp_neg y, Or.inr ⟨hm_pos y, hm_ltd y⟩⟩,
    hn_bot.prodMk_nhds (hp_bot.prodMk_nhds hm_bot),
    hn_top.prodMk_nhds (hp_top.prodMk_nhds hm_top)⟩

end TumourInvasion.Mono

theorem OMA.solution : OMA.R_arxiv_2107_11106_R1.H2 := by
  intro κ κ' d d' hκ hκle hd'0 hd'd hd0 hd1 c hc
  rw [OMA.R_arxiv_2107_11106_R1.scalarSpeeds_eq κ' d' ⟨hd'0, hd'd.trans_lt hd1⟩] at hc
  refine ⟨c, ?_, le_rfl⟩
  rw [OMA.R_arxiv_2107_11106_R1.scalarSpeeds_eq κ d ⟨hd0.le, hd1⟩]
  exact TumourInvasion.Mono.wave_speed_eq_of_le hκ hκle hd'0 hd'd hd0 hd1 hc
