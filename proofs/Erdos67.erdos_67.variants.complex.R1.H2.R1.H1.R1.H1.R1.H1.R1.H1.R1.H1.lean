import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open MeasureTheory Set Complex
open scoped FourierTransform

/-!
# Proof of `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1` (the Parseval bound in MRT Theorem A.2)

Saffari–Vaughan averaging over the window length turns the additive windows `[x, x + h]` into
multiplicative windows `[y, y(1+u)]`; for each fixed `u` the mean square of these is computed exactly
(a Plancherel identity for finite Mellin sums, proved via the autocorrelation of `e^z 1_{[0,δ]}` and the
Fourier transform of the Cauchy kernel, itself obtained by Fourier inversion of `e^{-|x|}`). The weight
`|ψ̂(t)|² ≪ min((h/X)², t⁻²)` and a dyadic decomposition of `|t| > X/h` finish the bound.
-/

namespace ParsDev

/-! ## Part A: `∫ e^{itx} / (1 + t²) dt = π e^{-|x|}` via Fourier inversion of `e^{-|x|}` -/

noncomputable def f0 : ℝ → ℂ := fun x => ((Real.exp (-|x|) : ℝ) : ℂ)

lemma f0_cont : Continuous f0 := by unfold f0; fun_prop

lemma f0_Ioi (x : ℝ) (hx : 0 < x) : f0 x = Complex.exp ((-1 : ℂ) * x) := by
  simp [f0, abs_of_pos hx, Complex.ofReal_exp]

lemma f0_Iic (x : ℝ) (hx : x ≤ 0) : f0 x = Complex.exp ((1 : ℂ) * x) := by
  simp [f0, abs_of_nonpos hx, Complex.ofReal_exp]

lemma f0_integrable : Integrable f0 := by
  have h1 : IntegrableOn f0 (Ioi 0) := by
    have := integrableOn_exp_mul_complex_Ioi (a := -1) (by simp) 0
    exact this.congr_fun (fun x hx => (f0_Ioi x hx).symm) measurableSet_Ioi
  have h2 : IntegrableOn f0 (Iic 0) := by
    have := integrableOn_exp_mul_complex_Iic (a := 1) (by simp) 0
    exact this.congr_fun (fun x hx => (f0_Iic x hx).symm) measurableSet_Iic
  have := h2.union h1
  rwa [Iic_union_Ioi, integrableOn_univ] at this

lemma one_add_ne (c : ℝ) : (1 : ℂ) + c * I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma one_sub_ne (c : ℝ) : (1 : ℂ) - c * I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma f0_fourier (ξ : ℝ) : 𝓕 f0 ξ = ((2 / (1 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  set g : ℝ → ℂ := fun v => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f0 v with hg
  have hg_int : Integrable g := by
    refine f0_integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact (Continuous.smul (by fun_prop : Continuous fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I)) f0_cont).aestronglyMeasurable
    · simp only [hg, smul_eq_mul, norm_mul]
      rw [Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hg_int, compl_Ioi]
  set c : ℝ := 2 * Real.pi * ξ with hc
  have e1 : ∫ v in Ioi (0 : ℝ), g v = ∫ v in Ioi (0 : ℝ), Complex.exp ((-1 - c * I) * v) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    simp only [hg, smul_eq_mul, f0_Ioi v hv, ← Complex.exp_add]
    congr 1; rw [hc]; push_cast; ring
  have e2 : ∫ v in Iic (0 : ℝ), g v = ∫ v in Iic (0 : ℝ), Complex.exp ((1 - c * I) * v) := by
    refine setIntegral_congr_fun measurableSet_Iic fun v hv => ?_
    simp only [hg, smul_eq_mul, f0_Iic v hv, ← Complex.exp_add]
    congr 1; rw [hc]; push_cast; ring
  rw [e1, e2, integral_exp_mul_complex_Ioi (by simp) 0, integral_exp_mul_complex_Iic (by simp) 0]
  have h1 := one_add_ne c
  have h2 := one_sub_ne c
  have h3 : (-1 : ℂ) - c * I ≠ 0 := by
    intro h; apply h1; linear_combination -h
  have hden : ((1 + c ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + c ^ 2 : ℝ) ≠ 0)
  have hden' : (1 : ℂ) + (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden
  have hcc : ((2 / (1 + c ^ 2) : ℝ) : ℂ) = 2 / (1 + (c : ℂ) ^ 2) := by push_cast; ring
  rw [hcc]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  linear_combination (-2 * (c : ℂ) ^ 2) * Complex.I_sq

lemma f0_fourier_integrable : Integrable (𝓕 f0) := by
  have h : Integrable fun ξ : ℝ => ((2 * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    have := (integrable_inv_one_add_sq.comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0))
    exact (this.const_mul 2).ofReal
  refine h.congr (Filter.Eventually.of_forall fun ξ => ?_)
  rw [f0_fourier]; push_cast; ring

/-- The Fourier transform of the Cauchy kernel. -/
theorem cauchy_integral (x : ℝ) :
    ∫ t : ℝ, Complex.exp (↑(t * x) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹ = Real.pi * Real.exp (-|x|) := by
  have hinv := congrFun (Continuous.fourierInv_fourier_eq f0_cont f0_integrable f0_fourier_integrable) x
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  simp only [f0_fourier, smul_eq_mul] at hinv
  set G : ℝ → ℂ := fun t => Complex.exp (↑(t * x) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹ with hG
  have hsub : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * -x) * I) *
      ((2 / (1 + (2 * Real.pi * v) ^ 2) : ℝ) : ℂ)) = fun v => 2 * G (2 * Real.pi * v) := by
    funext v; simp only [hG]; push_cast; ring_nf
  rw [hsub, integral_const_mul, Measure.integral_comp_mul_left G (2 * Real.pi)] at hinv
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [abs_of_pos (inv_pos.2 (by positivity : (0:ℝ) < 2 * Real.pi))] at hinv
  have hf0 : f0 x = ((Real.exp (-|x|) : ℝ) : ℂ) := rfl
  rw [hf0, Complex.real_smul] at hinv
  have hne : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by positivity
  have : (2 : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = ((Real.pi : ℝ) : ℂ)⁻¹ := by
    push_cast; field_simp
  calc ∫ t, G t = (Real.pi : ℂ) * (2 * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t, G t)) := by
        rw [← mul_assoc, ← mul_assoc, mul_assoc (Real.pi : ℂ), this, mul_inv_cancel₀ (by exact_mod_cast hpi.ne'), one_mul]
    _ = _ := by rw [hinv]


/-! ## Part B: the autocorrelation of `ψ = e^z 1_{[0,δ]}` -/

noncomputable def ψ (δ : ℝ) : ℝ → ℝ := Set.indicator (Icc 0 δ) Real.exp

noncomputable def Kδ (δ c : ℝ) : ℝ :=
  ((Real.exp (2 * δ) + 1) * Real.exp (-|c|) - Real.exp δ * (Real.exp (-|δ - c|) + Real.exp (-|δ + c|))) / 2

lemma integral_exp_two (c a b : ℝ) (hab : a ≤ b) :
    ∫ z in Icc a b, Real.exp (2 * z + c) = (Real.exp (2 * b + c) - Real.exp (2 * a + c)) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hd : ∀ z ∈ Set.uIcc a b, HasDerivAt (fun z => Real.exp (2 * z + c) / 2) (Real.exp (2 * z + c)) z := by
    intro z _
    have := ((hasDerivAt_id z).const_mul 2 |>.add_const c).exp.div_const 2
    exact this.congr_deriv (by simp only [id]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    exact (by fun_prop : Continuous fun z => Real.exp (2 * z + c)).intervalIntegrable a b)]
  ring

lemma kernel_eq (δ : ℝ) (hδ : 0 < δ) (c : ℝ) : ∫ z, ψ δ (z + c) * ψ δ z = Kδ δ c := by
  have hprod : (fun z => ψ δ (z + c) * ψ δ z) =
      Set.indicator (Icc 0 δ ∩ Icc (-c) (δ - c)) (fun z => Real.exp (2 * z + c)) := by
    funext z
    simp only [ψ, Set.indicator_apply, Set.mem_Icc, Set.mem_inter_iff]
    by_cases h1 : 0 ≤ z + c ∧ z + c ≤ δ <;> by_cases h2 : 0 ≤ z ∧ z ≤ δ
    · rw [if_pos h1, if_pos h2, if_pos ⟨h2, by constructor <;> linarith [h1.1, h1.2]⟩, ← Real.exp_add]
      ring_nf
    · rw [if_neg h2, mul_zero, if_neg (fun h => h2 h.1)]
    · rw [if_neg h1, zero_mul, if_neg (fun h => h1 ⟨by linarith [h.2.1], by linarith [h.2.2]⟩)]
    · rw [if_neg h1, zero_mul, if_neg (fun h => h2 h.1)]
  rw [hprod, integral_indicator (measurableSet_Icc.inter measurableSet_Icc)]
  set E := Real.exp δ with hE
  have hE0 : 0 < E := Real.exp_pos δ
  rcases le_or_gt 0 c with hc0 | hc0
  · rcases le_or_gt c δ with hcδ | hcδ
    · have hset : Icc 0 δ ∩ Icc (-c) (δ - c) = Icc 0 (δ - c) := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Icc]; constructor
        · rintro ⟨⟨a, _⟩, ⟨_, d⟩⟩; exact ⟨a, d⟩
        · rintro ⟨a, d⟩; exact ⟨⟨a, by linarith⟩, ⟨by linarith, d⟩⟩
      rw [hset, integral_exp_two c 0 (δ - c) (by linarith), Kδ, abs_of_nonneg hc0,
        abs_of_nonneg (by linarith : 0 ≤ δ - c), abs_of_nonneg (by linarith : 0 ≤ δ + c)]
      have e1 : Real.exp (2 * (δ - c) + c) = E ^ 2 / Real.exp c := by
        rw [show 2 * (δ - c) + c = δ + δ - c by ring, Real.exp_sub, Real.exp_add]; ring
      have e2 : Real.exp (2 * 0 + c) = Real.exp c := by ring_nf
      have e3 : Real.exp (2 * δ) = E ^ 2 := by rw [two_mul, Real.exp_add]; ring
      have e4 : Real.exp (-(δ - c)) = Real.exp c / E := by
        rw [show -(δ - c) = c - δ by ring, Real.exp_sub]
      have e5 : Real.exp (-(δ + c)) = 1 / (E * Real.exp c) := by
        rw [Real.exp_neg, Real.exp_add]; ring
      rw [e1, e2, e3, e4, e5, Real.exp_neg]
      have := Real.exp_pos c
      field_simp; ring
    · have hset : Icc 0 δ ∩ Icc (-c) (δ - c) = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨a, _⟩, ⟨_, d⟩⟩; linarith
      rw [hset, Measure.restrict_empty, integral_zero_measure, Kδ, abs_of_nonneg hc0,
        abs_of_neg (by linarith : δ - c < 0), abs_of_nonneg (by linarith : 0 ≤ δ + c)]
      have e3 : Real.exp (2 * δ) = E ^ 2 := by rw [two_mul, Real.exp_add]; ring
      have e4 : Real.exp (-(-(δ - c))) = E / Real.exp c := by
        rw [neg_neg, Real.exp_sub]
      have e5 : Real.exp (-(δ + c)) = 1 / (E * Real.exp c) := by
        rw [Real.exp_neg, Real.exp_add]; ring
      rw [e3, e4, e5, Real.exp_neg]
      have := Real.exp_pos c
      field_simp; ring
  · rcases le_or_gt (-δ) c with hcδ | hcδ
    · have hset : Icc 0 δ ∩ Icc (-c) (δ - c) = Icc (-c) δ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Icc]; constructor
        · rintro ⟨⟨_, b⟩, ⟨c', _⟩⟩; exact ⟨c', b⟩
        · rintro ⟨a, b⟩; exact ⟨⟨by linarith, b⟩, ⟨a, by linarith⟩⟩
      rw [hset, integral_exp_two c (-c) δ (by linarith), Kδ, abs_of_neg hc0,
        abs_of_nonneg (by linarith : 0 ≤ δ - c), abs_of_nonneg (by linarith : 0 ≤ δ + c)]
      have e1 : Real.exp (2 * δ + c) = E ^ 2 * Real.exp c := by
        rw [Real.exp_add, two_mul, Real.exp_add]; ring
      have e2 : Real.exp (2 * -c + c) = 1 / Real.exp c := by
        rw [show 2 * -c + c = -c by ring, Real.exp_neg]; ring
      have e3 : Real.exp (2 * δ) = E ^ 2 := by rw [two_mul, Real.exp_add]; ring
      have e4 : Real.exp (-(δ - c)) = Real.exp c / E := by
        rw [show -(δ - c) = c - δ by ring, Real.exp_sub]
      have e5 : Real.exp (-(δ + c)) = 1 / (E * Real.exp c) := by
        rw [Real.exp_neg, Real.exp_add]; ring
      rw [e1, e2, e3, e4, e5, neg_neg]
      have := Real.exp_pos c
      field_simp; ring
    · have hset : Icc 0 δ ∩ Icc (-c) (δ - c) = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, b⟩, ⟨c', _⟩⟩; linarith
      rw [hset, Measure.restrict_empty, integral_zero_measure, Kδ, abs_of_neg hc0,
        abs_of_nonneg (by linarith : 0 ≤ δ - c), abs_of_neg (by linarith : δ + c < 0)]
      have e3 : Real.exp (2 * δ) = E ^ 2 := by rw [two_mul, Real.exp_add]; ring
      have e4 : Real.exp (-(δ - c)) = Real.exp c / E := by
        rw [show -(δ - c) = c - δ by ring, Real.exp_sub]
      have e5 : Real.exp (-(-(δ + c))) = E * Real.exp c := by
        rw [neg_neg, Real.exp_add]
      rw [e3, e4, e5, neg_neg]
      have := Real.exp_pos c
      field_simp; ring


/-- The Fourier weight `|ψ̂(t)|² = |e^{(1-it)δ} - 1|² / (1 + t²)`, expanded. -/
noncomputable def Qr (δ t : ℝ) : ℝ :=
  ((Real.exp (2 * δ) + 1) - 2 * Real.exp δ * Real.cos (δ * t)) / (1 + t ^ 2)

lemma cauchy_int (x : ℝ) :
    Integrable fun t : ℝ => Complex.exp (↑(t * x) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹ := by
  refine integrable_inv_one_add_sq.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact (Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop)
      (fun t => by exact_mod_cast (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]

lemma fourier_side (δ : ℝ) (c : ℝ) :
    ∫ t : ℝ, Complex.exp (↑(-(t * c)) * I) * (Qr δ t : ℂ) = (2 * Real.pi * Kδ δ c : ℝ) := by
  have hexp : ∀ t : ℝ, Complex.exp (↑(-(t * c)) * I) * (Qr δ t : ℂ) =
      ((Real.exp (2 * δ) + 1 : ℝ) : ℂ) * (Complex.exp (↑(t * -c) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) -
        (Real.exp δ : ℂ) * (Complex.exp (↑(t * (δ - c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹ +
          Complex.exp (↑(t * -(δ + c)) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) := by
    intro t
    have hd : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)
    simp only [Qr]
    push_cast
    rw [Complex.cos]
    have f1 : Complex.exp (↑t * (↑δ - ↑c) * I) = Complex.exp (-(↑t * ↑c) * I) * Complex.exp (↑δ * ↑t * I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have f2 : Complex.exp (↑t * -(↑δ + ↑c) * I) = Complex.exp (-(↑t * ↑c) * I) * Complex.exp (-(↑δ * ↑t) * I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have f3 : Complex.exp (↑t * -↑c * I) = Complex.exp (-(↑t * ↑c) * I) := by congr 1; ring
    rw [f1, f2, f3]
    field_simp
  simp_rw [hexp]
  rw [integral_sub (by exact (cauchy_int (-c)).const_mul _)
      (by exact ((cauchy_int (δ - c)).add (cauchy_int (-(δ + c)))).const_mul _),
    integral_const_mul, integral_const_mul, integral_add (cauchy_int (δ - c)) (cauchy_int (-(δ + c))),
    cauchy_integral, cauchy_integral, cauchy_integral, abs_neg, abs_neg, Kδ]
  push_cast
  ring


lemma ψ_nonneg (δ z : ℝ) : 0 ≤ ψ δ z := by
  unfold ψ; exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z

lemma ψ_le (δ z : ℝ) : ψ δ z ≤ Real.exp δ := by
  unfold ψ; rw [Set.indicator_apply]
  split_ifs with h
  · exact Real.exp_le_exp.2 h.2
  · exact (Real.exp_pos δ).le

lemma ψ_meas (δ : ℝ) : Measurable (ψ δ) :=
  Real.measurable_exp.indicator measurableSet_Icc

lemma ψ_int (δ a : ℝ) : Integrable fun v => ψ δ (a - v) := by
  have h : Integrable (ψ δ) :=
    (Real.continuous_exp.integrableOn_Icc).integrable_indicator measurableSet_Icc
  exact h.comp_sub_left a

lemma Qr_abs_le (δ t : ℝ) : |Qr δ t| ≤ (Real.exp δ + 1) ^ 2 * (1 + t ^ 2)⁻¹ := by
  unfold Qr
  have hd : 0 < 1 + t ^ 2 := by positivity
  rw [abs_div, abs_of_pos hd, div_eq_mul_inv]
  gcongr
  have hc := Real.abs_cos_le_one (δ * t)
  have he := Real.exp_pos δ
  have e2 : Real.exp (2 * δ) = Real.exp δ ^ 2 := by rw [two_mul, Real.exp_add]; ring
  rw [e2, abs_le]
  constructor <;> nlinarith [abs_le.1 hc]

lemma Qr_int (δ c : ℝ) : Integrable fun t : ℝ => Complex.exp (↑(-(t * c)) * I) * (Qr δ t : ℂ) := by
  refine (integrable_inv_one_add_sq.const_mul ((Real.exp δ + 1) ^ 2)).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · refine (Continuous.mul (by fun_prop) ?_).aestronglyMeasurable
    unfold Qr
    refine Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity))
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact Qr_abs_le δ t

/-- **Plancherel identity** for the finite Mellin-window sums. -/
theorem herm (δ : ℝ) (hδ : 0 < δ) (M : Finset ℕ) (ℓ : ℕ → ℝ) (b : ℕ → ℂ) :
    ∫ v, ‖∑ m ∈ M, b m * (ψ δ (ℓ m - v) : ℂ)‖ ^ 2 =
      (1 / (2 * Real.pi)) * ∫ t, ‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ ^ 2 * Qr δ t := by
  have hsq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * (starRingEnd ℂ) w := by
    intro w; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  -- left side
  have hL : ((∫ v, ‖∑ m ∈ M, b m * (ψ δ (ℓ m - v) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ M, ∑ n ∈ M, b m * (starRingEnd ℂ) (b n) * (Kδ δ (ℓ m - ℓ n) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hsq, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
    have hterm : ∀ m n : ℕ, Integrable fun v : ℝ =>
        b m * (ψ δ (ℓ m - v) : ℂ) * ((starRingEnd ℂ) (b n) * (ψ δ (ℓ n - v) : ℂ)) := by
      intro m n
      refine ((ψ_int δ (ℓ n)).const_mul (‖b m‖ * ‖b n‖ * Real.exp δ)).mono' ?_ ?_
      · exact (((by fun_prop : Continuous fun _ : ℝ => b m).aestronglyMeasurable.mul
          (Complex.measurable_ofReal.comp ((ψ_meas δ).comp (measurable_const.sub measurable_id))).aestronglyMeasurable).mul
          ((by fun_prop : Continuous fun _ : ℝ => (starRingEnd ℂ) (b n)).aestronglyMeasurable.mul
          (Complex.measurable_ofReal.comp ((ψ_meas δ).comp (measurable_const.sub measurable_id))).aestronglyMeasurable))
      · refine Filter.Eventually.of_forall fun v => ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_conj,
          Real.norm_of_nonneg (ψ_nonneg _ _), Real.norm_of_nonneg (ψ_nonneg _ _)]
        have h1 := ψ_le δ (ℓ m - v)
        have h2 := ψ_nonneg δ (ℓ n - v)
        have := norm_nonneg (b m); have := norm_nonneg (b n)
        calc ‖b m‖ * ψ δ (ℓ m - v) * (‖b n‖ * ψ δ (ℓ n - v))
            = ‖b m‖ * ‖b n‖ * ψ δ (ℓ m - v) * ψ δ (ℓ n - v) := by ring
          _ ≤ ‖b m‖ * ‖b n‖ * Real.exp δ * ψ δ (ℓ n - v) := by gcongr
    rw [integral_finset_sum _ (fun m _ => integrable_finset_sum _ (fun n _ => hterm m n))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finset_sum _ (fun n _ => hterm m n)]
    refine Finset.sum_congr rfl fun n _ => ?_
    have e : (fun v : ℝ => b m * (ψ δ (ℓ m - v) : ℂ) * ((starRingEnd ℂ) (b n) * (ψ δ (ℓ n - v) : ℂ))) =
        fun v => (b m * (starRingEnd ℂ) (b n)) * ((ψ δ (ℓ m - v) * ψ δ (ℓ n - v) : ℝ) : ℂ) := by
      funext v; push_cast; ring
    rw [e, integral_const_mul, integral_complex_ofReal]
    congr 2
    have := integral_sub_left_eq_self (fun z => ψ δ (z + (ℓ m - ℓ n)) * ψ δ z) (μ := volume) (ℓ n)
    rw [← kernel_eq δ hδ (ℓ m - ℓ n), ← this]
    congr 1; funext v; congr 2; ring
  -- right side
  have hR : (((1 / (2 * Real.pi)) * ∫ t, ‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ ^ 2 * Qr δ t : ℝ) : ℂ) =
      ∑ m ∈ M, ∑ n ∈ M, b m * (starRingEnd ℂ) (b n) * (Kδ δ (ℓ m - ℓ n) : ℂ) := by
    rw [Complex.ofReal_mul, ← integral_complex_ofReal]
    have hexpc : ∀ (t x : ℝ), (starRingEnd ℂ) (Complex.exp (↑(-(t * x)) * I)) = Complex.exp (↑(t * x) * I) := by
      intro t x; rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring_nf
    have hint : ∀ m n : ℕ, Integrable fun t : ℝ =>
        b m * (starRingEnd ℂ) (b n) * (Complex.exp (↑(-(t * (ℓ m - ℓ n))) * I) * (Qr δ t : ℂ)) :=
      fun m n => (Qr_int δ (ℓ m - ℓ n)).const_mul _
    have e : ∀ t : ℝ, (((‖∑ m ∈ M, b m * Complex.exp (↑(-(t * ℓ m)) * I)‖ ^ 2 * Qr δ t : ℝ)) : ℂ) =
        ∑ m ∈ M, ∑ n ∈ M, b m * (starRingEnd ℂ) (b n) * (Complex.exp (↑(-(t * (ℓ m - ℓ n))) * I) * (Qr δ t : ℂ)) := by
      intro t
      rw [Complex.ofReal_mul, hsq, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, hexpc]
      have : Complex.exp (↑(-(t * (ℓ m - ℓ n))) * I) =
          Complex.exp (↑(-(t * ℓ m)) * I) * Complex.exp (↑(t * ℓ n) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; ring
    simp_rw [e]
    rw [integral_finset_sum _ (fun m _ => integrable_finset_sum _ (fun n _ => hint m n)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finset_sum _ (fun n _ => hint m n), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, fourier_side]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  rw [hL, hR]


/-! ## Part C: bounds for `Qr` and the mean square of multiplicative-window sums -/

lemma Qr_num (δ t : ℝ) : (Real.exp (2 * δ) + 1) - 2 * Real.exp δ * Real.cos (δ * t) =
    (Real.exp δ - 1) ^ 2 + 2 * Real.exp δ * (1 - Real.cos (δ * t)) := by
  rw [show Real.exp (2 * δ) = Real.exp δ ^ 2 by rw [two_mul, Real.exp_add]; ring]; ring

lemma Qr_nonneg (δ t : ℝ) : 0 ≤ Qr δ t := by
  unfold Qr; rw [Qr_num]
  have := Real.cos_le_one (δ * t); have := Real.exp_pos δ
  positivity

lemma Qr_le_sq (δ t : ℝ) (hδ : 0 ≤ δ) : Qr δ t ≤ Real.exp (2 * δ) * δ ^ 2 := by
  unfold Qr; rw [Qr_num, div_le_iff₀ (by positivity)]
  have hE := Real.exp_pos δ
  have h1 : Real.exp δ - 1 ≤ δ * Real.exp δ := by
    have := Real.add_one_le_exp (-δ)
    have h2 : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have h0 : 0 ≤ Real.exp δ - 1 := by linarith [Real.add_one_le_exp δ]
  have hc : 1 - Real.cos (δ * t) ≤ (δ * t) ^ 2 / 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := δ * t); linarith
  have hE2 : Real.exp (2 * δ) = Real.exp δ ^ 2 := by rw [two_mul, Real.exp_add]; ring
  have hE1 : 1 ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
  rw [hE2]
  have hsq : (Real.exp δ - 1) ^ 2 ≤ (δ * Real.exp δ) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have : 2 * Real.exp δ * (1 - Real.cos (δ * t)) ≤ Real.exp δ * (δ * t) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (δ * t), sq_nonneg δ]

lemma Qr_le_inv (δ t : ℝ) : t ^ 2 * Qr δ t ≤ (Real.exp δ + 1) ^ 2 := by
  have hd : 0 < 1 + t ^ 2 := by positivity
  have h := Qr_abs_le δ t
  have h0 := Qr_nonneg δ t
  rw [abs_of_nonneg h0] at h
  have : t ^ 2 * Qr δ t ≤ (1 + t ^ 2) * Qr δ t := by nlinarith
  calc t ^ 2 * Qr δ t ≤ (1 + t ^ 2) * Qr δ t := this
    _ ≤ (1 + t ^ 2) * ((Real.exp δ + 1) ^ 2 * (1 + t ^ 2)⁻¹) := by gcongr
    _ = (Real.exp δ + 1) ^ 2 := by field_simp

/-- The multiplicative window sum. -/
noncomputable def Wsum (M : Finset ℕ) (a : ℕ → ℂ) (δ y : ℝ) : ℂ :=
  ∑ m ∈ M, a m * (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * Real.exp δ then 1 else 0)

lemma Wsum_eq (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (a : ℕ → ℂ) (δ y : ℝ) (hy : 0 < y) :
    Wsum M a δ y = (y : ℂ) * ∑ m ∈ M, (a m / (m : ℂ)) * (ψ δ (Real.log m - Real.log y) : ℂ) := by
  unfold Wsum; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hM m hm
  have hiff : (y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * Real.exp δ) ↔
      (0 ≤ Real.log m - Real.log y ∧ Real.log m - Real.log y ≤ δ) := by
    have hl : Real.log (y * Real.exp δ) = Real.log y + δ := by
      rw [Real.log_mul hy.ne' (Real.exp_pos δ).ne', Real.log_exp]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨sub_nonneg.2 (Real.log_le_log hy h1), ?_⟩
      have := Real.log_le_log hm0 h2
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨(Real.log_le_log_iff hy hm0).1 (by linarith), ?_⟩
      exact (Real.log_le_log_iff hm0 (by positivity)).1 (by linarith)
  unfold ψ; rw [Set.indicator_apply]
  simp only [Set.mem_Icc]
  by_cases h : y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * Real.exp δ
  · rw [if_pos h, if_pos (hiff.1 h), Real.exp_sub, Real.exp_log hm0, Real.exp_log hy]
    have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    push_cast
    field_simp
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]; simp

/-- Mean square of multiplicative-window sums over `[Y₁, Y₂]`. -/
theorem window_ms (δ : ℝ) (hδ : 0 < δ) (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (a : ℕ → ℂ)
    (Y₁ Y₂ : ℝ) (hY₁ : 0 < Y₁) (hY : Y₁ ≤ Y₂) :
    ∫ y in Y₁..Y₂, ‖Wsum M a δ y‖ ^ 2 ≤
      Y₂ ^ 3 * ((1 / (2 * Real.pi)) * ∫ t, ‖∑ m ∈ M, (a m / (m : ℂ)) *
        Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 * Qr δ t) := by
  set b : ℕ → ℂ := fun m => a m / (m : ℂ) with hb
  set F : ℝ → ℂ := fun v => ∑ m ∈ M, b m * (ψ δ (Real.log m - v) : ℂ) with hF
  rw [← herm δ hδ M (fun m => Real.log m) b]
  -- integrability of `‖F‖²`
  set B0 : ℝ := ∑ m ∈ M, ‖b m‖ * Real.exp δ with hB0
  have hFle : ∀ v, ‖F v‖ ≤ ∑ m ∈ M, ‖b m‖ * ψ δ (Real.log m - v) := by
    intro v
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ψ_nonneg _ _)]
  have hGint : Integrable fun v => ∑ m ∈ M, ‖b m‖ * ψ δ (Real.log m - v) :=
    integrable_finset_sum _ fun m _ => (ψ_int δ _).const_mul _
  have hGle : ∀ v, ∑ m ∈ M, ‖b m‖ * ψ δ (Real.log m - v) ≤ B0 :=
    fun v => Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (ψ_le _ _) (norm_nonneg _)
  have hFm : Measurable F := Finset.measurable_sum M (fun m _ => measurable_const.mul
      (Complex.measurable_ofReal.comp ((ψ_meas δ).comp (measurable_const.sub measurable_id))))
  have hFmeas : AEStronglyMeasurable F := hFm.aestronglyMeasurable
  have hF2int : Integrable fun v => ‖F v‖ ^ 2 := by
    refine (hGint.const_mul B0).mono' (hFmeas.norm.pow 2) (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := hFle v; have h2 := hGle v
    have h0 : 0 ≤ ‖F v‖ := norm_nonneg _
    nlinarith
  -- the substitution `y = e^x`
  have hstep1 : ∫ y in Y₁..Y₂, ‖Wsum M a δ y‖ ^ 2 =
      ∫ y in Ioi Y₁, (Iic Y₂).indicator (fun y => ‖Wsum M a δ y‖ ^ 2) y := by
    rw [intervalIntegral.integral_of_le hY, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  rw [hstep1, ← Real.exp_log hY₁, ← integral_comp_exp_Ioi]
  have hpt : ∀ x : ℝ, Real.exp x • (Iic Y₂).indicator (fun y => ‖Wsum M a δ y‖ ^ 2) (Real.exp x) ≤
      Y₂ ^ 3 * ‖F x‖ ^ 2 := by
    intro x
    rw [smul_eq_mul, Set.indicator_apply]
    split_ifs with h
    · rw [Wsum_eq M hM a δ _ (Real.exp_pos x), Real.log_exp, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos x).le]
      have hx : Real.exp x ≤ Y₂ := h
      have he := Real.exp_pos x
      have : Real.exp x * (Real.exp x * ‖F x‖) ^ 2 = Real.exp x ^ 3 * ‖F x‖ ^ 2 := by ring
      rw [this]
      gcongr
    · rw [mul_zero]; exact mul_nonneg (pow_nonneg (by linarith) 3) (sq_nonneg _)
  calc ∫ x in Ioi (Real.log Y₁), Real.exp x • (Iic Y₂).indicator (fun y => ‖Wsum M a δ y‖ ^ 2) (Real.exp x)
      ≤ ∫ x in Ioi (Real.log Y₁), Y₂ ^ 3 * ‖F x‖ ^ 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
          (hF2int.const_mul _).integrableOn (Filter.Eventually.of_forall hpt)
        simp only [Pi.zero_apply, smul_eq_mul]
        exact mul_nonneg (Real.exp_pos x).le (Set.indicator_nonneg (fun _ _ => by positivity) _)
    _ ≤ ∫ x, Y₂ ^ 3 * ‖F x‖ ^ 2 :=
        setIntegral_le_integral (hF2int.const_mul _) (Filter.Eventually.of_forall fun x => mul_nonneg (pow_nonneg (by linarith) 3) (sq_nonneg _))
    _ = Y₂ ^ 3 * ∫ x, ‖F x‖ ^ 2 := integral_const_mul _ _


/-! ## Part E: the dyadic tail -/

lemma one_sided_tail (g : ℝ → ℝ) (hg0 : ∀ t, 0 ≤ g t) (hgc : Continuous g) (G0 : ℝ)
    (hgb : ∀ t, g t ≤ G0) (H B : ℝ) (hH : 0 < H)
    (hB : ∀ T : ℝ, H ≤ T → ∫ t in T..(2 * T), g t ≤ B * (T / H)) :
    ∫ t in Ioi H, g t * (H ^ 2 / t ^ 2) ≤ 2 * B := by
  have hint : IntegrableOn (fun t => g t * (H ^ 2 / t ^ 2)) (Ioi H) := by
    have h2 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi H) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hH
    refine (h2.const_mul (G0 * H ^ 2)).mono' ?_ ?_
    · exact (hgc.measurable.mul (measurable_const.div (measurable_id.pow_const 2))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := lt_trans hH ht
      rw [Real.norm_of_nonneg (mul_nonneg (hg0 t) (by positivity)), Real.rpow_neg ht0.le,
        Real.rpow_two, div_eq_mul_inv]
      have := hgb t
      have hp : 0 ≤ H ^ 2 * (t ^ 2)⁻¹ := by positivity
      nlinarith
  have hB0 : 0 ≤ B := by
    have := hB H le_rfl
    have hnn : 0 ≤ ∫ t in H..(2 * H), g t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => hg0 t)
    have : 0 ≤ B * (H / H) := le_trans hnn this
    rwa [div_self hH.ne', mul_one] at this
  set a : ℕ → ℝ := fun k => 2 ^ k * H with ha
  have hlim := intervalIntegral_tendsto_integral_Ioi H hint
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2) |>.atTop_mul_const hH)
  refine le_of_tendsto' hlim fun K => ?_
  have hblock : ∀ k : ℕ, ∫ t in a k..a (k + 1), g t * (H ^ 2 / t ^ 2) ≤ B * (1 / 2) ^ k := by
    intro k
    have hak : H ≤ a k := by
      simp only [ha]; have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num); nlinarith
    have hak0 : 0 < a k := lt_of_lt_of_le hH hak
    have hsucc : a (k + 1) = 2 * a k := by simp only [ha]; ring
    rw [hsucc]
    calc ∫ t in a k..(2 * a k), g t * (H ^ 2 / t ^ 2)
        ≤ ∫ t in a k..(2 * a k), g t * (H ^ 2 / a k ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun t ht => ?_
          · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
            exact hint.mono_set (fun t ht => lt_of_le_of_lt hak ht.1)
          · exact (hgc.mul continuous_const).intervalIntegrable _ _
          · have ht0 : 0 < t := lt_of_lt_of_le hak0 ht.1
            apply mul_le_mul_of_nonneg_left _ (hg0 t)
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact pow_le_pow_left₀ hak0.le ht.1 2
      _ = (H ^ 2 / a k ^ 2) * ∫ t in a k..(2 * a k), g t := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
      _ ≤ (H ^ 2 / a k ^ 2) * (B * (a k / H)) := by gcongr; exact hB (a k) hak
      _ = B * (1 / 2) ^ k := by
          simp only [ha]; field_simp
          have : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
          linear_combination (-B) * this
  have hII : ∀ k < K, IntervalIntegrable (fun t => g t * (H ^ 2 / t ^ 2)) volume (a k) (a (k + 1)) := by
    intro k _
    have hak : H ≤ a k := by
      simp only [ha]; have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num); nlinarith
    have hle : a k ≤ a (k + 1) := by simp only [ha]; rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) k]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact hint.mono_set (fun t ht => lt_of_le_of_lt hak ht.1)
  have h0 : a 0 = H := by simp [ha]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hII
  rw [h0] at hsum
  have hK : a K = 2 ^ K * H := rfl
  rw [← hK, ← hsum]
  calc ∑ k ∈ Finset.range K, ∫ t in a k..a (k + 1), g t * (H ^ 2 / t ^ 2)
      ≤ ∑ k ∈ Finset.range K, B * (1 / 2) ^ k := Finset.sum_le_sum fun k _ => hblock k
    _ = B * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
    _ ≤ B * 2 := by
        gcongr
        have := sum_geometric_two_le K
        simpa using this
    _ = 2 * B := by ring


noncomputable def wt (H t : ℝ) : ℝ := if t ^ 2 ≤ H ^ 2 then 1 else H ^ 2 / t ^ 2

lemma wt_nonneg (H t : ℝ) : 0 ≤ wt H t := by
  unfold wt; split_ifs <;> positivity

lemma wt_le_one (H t : ℝ) : wt H t ≤ 1 := by
  unfold wt; split_ifs with h
  · exact le_rfl
  · push_neg at h; rw [div_le_one (lt_of_le_of_lt (sq_nonneg H) h)]; exact h.le

lemma wt_neg (H t : ℝ) : wt H (-t) = wt H t := by simp [wt]

lemma wt_meas (H : ℝ) : Measurable (wt H) :=
  Measurable.ite (measurableSet_le (measurable_id.pow_const 2) measurable_const) measurable_const
    (measurable_const.div (measurable_id.pow_const 2))

lemma wt_int (H : ℝ) (hH : 1 ≤ H) : Integrable (wt H) := by
  refine (integrable_inv_one_add_sq.const_mul (2 * H ^ 2)).mono' (wt_meas H).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (wt_nonneg H t)]
  have hd : 0 < 1 + t ^ 2 := by positivity
  unfold wt
  split_ifs with ht
  · rw [← div_eq_mul_inv, le_div_iff₀ hd]; nlinarith
  · push_neg at ht
    have ht0 : 0 < t ^ 2 := by nlinarith
    rw [← div_eq_mul_inv, div_le_div_iff₀ ht0 hd]
    nlinarith [mul_nonneg (sq_nonneg H) (by nlinarith : (0:ℝ) ≤ t ^ 2 - 1)]

/-- Two-sided dyadic tail. -/
theorem two_sided (f : ℝ → ℝ) (hf0 : ∀ t, 0 ≤ f t) (hfc : Continuous f) (F0 : ℝ) (hfb : ∀ t, f t ≤ F0)
    (H B : ℝ) (hH : 1 ≤ H)
    (hB : ∀ T : ℝ, H ≤ T → H / T * ((∫ t in (-(2 * T))..(-T), f t) + ∫ t in T..(2 * T), f t) ≤ B) :
    ∫ t, f t * wt H t ≤ (∫ t in (-H)..H, f t) + 4 * B := by
  have hH0 : 0 < H := by linarith
  have hint : Integrable fun t => f t * wt H t :=
    (wt_int H hH).bdd_mul (c := F0) hfc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (hf0 t)]; exact hfb t)
      |>.congr (Filter.Eventually.of_forall fun t => by ring)
  have hside : ∀ g : ℝ → ℝ, (∀ t, 0 ≤ g t) → Continuous g → (∀ t, g t ≤ F0) →
      (∀ T : ℝ, H ≤ T → ∫ t in T..(2 * T), g t ≤ B * (T / H)) →
      ∫ t in Ioi H, g t * wt H t ≤ 2 * B := by
    intro g hg0 hgc hgb hgB
    have := one_sided_tail g hg0 hgc F0 hgb H B hH0 hgB
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)) this
    have ht' : H < t := ht
    have : ¬ t ^ 2 ≤ H ^ 2 := by push_neg; nlinarith
    simp only [wt, if_neg this]
  have hblock : ∀ T : ℝ, H ≤ T →
      (∫ t in (-(2 * T))..(-T), f t) + ∫ t in T..(2 * T), f t ≤ B * (T / H) := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have := hB T hT
    rw [div_mul_eq_mul_div, div_le_iff₀ hT0] at this
    rw [mul_div_assoc', le_div_iff₀ hH0]; linarith
  have hpos : ∀ T : ℝ, H ≤ T → ∫ t in T..(2 * T), f t ≤ B * (T / H) := by
    intro T hT
    have := hblock T hT
    have : 0 ≤ ∫ t in (-(2 * T))..(-T), f t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => hf0 t
    linarith
  have hneg : ∀ T : ℝ, H ≤ T → ∫ t in T..(2 * T), f (-t) ≤ B * (T / H) := by
    intro T hT
    have := hblock T hT
    rw [intervalIntegral.integral_comp_neg (fun t => f t)]
    have : 0 ≤ ∫ t in T..(2 * T), f t := intervalIntegral.integral_nonneg (by linarith) fun t _ => hf0 t
    rw [show -(2 * T) = -(2 * T) from rfl]
    linarith
  have h1 := hside f hf0 hfc hfb hpos
  have h2 := hside (fun t => f (-t)) (fun t => hf0 _) (hfc.comp continuous_neg) (fun t => hfb _) hneg
  -- split the real line
  have hsplit : ∫ t, f t * wt H t = (∫ t in Iic (-H), f t * wt H t) + (∫ t in Ioc (-H) H, f t * wt H t) +
      ∫ t in Ioi H, f t * wt H t := by
    rw [← setIntegral_union (Iic_disjoint_Ioc (le_refl _)) measurableSet_Ioc hint.integrableOn hint.integrableOn,
      Iic_union_Ioc_eq_Iic (by linarith), ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  have hmid : ∫ t in Ioc (-H) H, f t * wt H t ≤ ∫ t in (-H)..H, f t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_mono_on hint.integrableOn (hfc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      measurableSet_Ioc fun t _ => ?_
    calc f t * wt H t ≤ f t * 1 := mul_le_mul_of_nonneg_left (wt_le_one H t) (hf0 t)
      _ = f t := mul_one _
  have hleft : ∫ t in Iic (-H), f t * wt H t ≤ 2 * B := by
    have e : ∫ t in Iic (-H), f t * wt H t = ∫ t in Ioi H, f (-t) * wt H t := by
      rw [← integral_comp_neg_Ioi H (fun x => f x * wt H x)]; simp only [wt_neg]
    rw [e]; exact h2
  linarith

/-- `m^{-(1+it)} = m^{-1} e^{-it log m}`. -/
lemma cpow_conv (m : ℕ) (hm : 0 < m) (t : ℝ) :
    (m : ℂ) ^ (-(1 + Complex.I * t)) = 1 / (m : ℂ) * Complex.exp (↑(-(t * Real.log m)) * I) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hlog : Complex.log (m : ℂ) = ((Real.log m : ℝ) : ℂ) := by
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_log (Nat.cast_nonneg m)]
  rw [Complex.cpow_def_of_ne_zero hm0, hlog]
  have : ((Real.log m : ℝ) : ℂ) * -(1 + Complex.I * t) = -((Real.log m : ℝ) : ℂ) + ↑(-(t * Real.log m)) * I := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hm)]
  push_cast; ring

/-- The weight bound: `Qr (log (1+u)) t ≤ 25 U² wt H t` for `0 < u ≤ U ≤ 3`, `1/U ≤ H`. -/
lemma Qr_wt (u U H t : ℝ) (hu : 0 < u) (huU : u ≤ U) (hU3 : U ≤ 3) (hUH : 1 ≤ U * H) :
    Qr (Real.log (1 + u)) t ≤ 25 * U ^ 2 * wt H t := by
  have hU0 : 0 < U := lt_of_lt_of_le hu huU
  set δ := Real.log (1 + u) with hδ
  have hδ0 : 0 ≤ δ := Real.log_nonneg (by linarith)
  have hδu : δ ≤ u := by have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + u); linarith
  have heδ : Real.exp δ = 1 + u := Real.exp_log (by linarith)
  have h1 := Qr_le_sq δ t hδ0
  have h2 := Qr_le_inv δ t
  have hQ0 := Qr_nonneg δ t
  rw [heδ] at h2
  have he2 : Real.exp (2 * δ) = (1 + u) ^ 2 := by rw [two_mul, Real.exp_add, heδ]; ring
  rw [he2] at h1
  have hA : Qr δ t ≤ 16 * U ^ 2 := by
    calc Qr δ t ≤ (1 + u) ^ 2 * δ ^ 2 := h1
      _ ≤ 4 ^ 2 * U ^ 2 := by gcongr <;> nlinarith
      _ = 16 * U ^ 2 := by ring
  unfold wt
  split_ifs with hw
  · linarith
  · push_neg at hw
    have ht2 : 0 < t ^ 2 := lt_of_le_of_lt (sq_nonneg H) hw
    have hB2 : t ^ 2 * Qr δ t ≤ 25 := by nlinarith
    rw [mul_div_assoc', le_div_iff₀ ht2]
    have : 1 ≤ U ^ 2 * H ^ 2 := by nlinarith
    nlinarith


/-! ## Part D: Saffari–Vaughan averaging -/

noncomputable def Vc (M : Finset ℕ) (a : ℕ → ℂ) (x u : ℝ) : ℂ :=
  ∑ m ∈ M, a m * (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u) then 1 else 0)

noncomputable def Vo (M : Finset ℕ) (a : ℕ → ℂ) (x u : ℝ) : ℂ :=
  ∑ m ∈ M, a m * (if x < (m : ℝ) ∧ (m : ℝ) ≤ x * (1 + u) then 1 else 0)

lemma Vc_meas (M : Finset ℕ) (a : ℕ → ℂ) : Measurable (Function.uncurry (Vc M a)) := by
  have : Function.uncurry (Vc M a) = fun p : ℝ × ℝ => ∑ m ∈ M, a m *
      (if p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2) then (1 : ℂ) else 0) := by
    funext p; rfl
  rw [this]
  refine Finset.measurable_sum M fun m _ => measurable_const.mul (Measurable.ite ?_ measurable_const measurable_const)
  exact (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_const (measurable_fst.mul (measurable_const.add measurable_snd)))

lemma Vo_meas (M : Finset ℕ) (a : ℕ → ℂ) : Measurable (Function.uncurry (Vo M a)) := by
  have : Function.uncurry (Vo M a) = fun p : ℝ × ℝ => ∑ m ∈ M, a m *
      (if p.1 < (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2) then (1 : ℂ) else 0) := by
    funext p; rfl
  rw [this]
  refine Finset.measurable_sum M fun m _ => measurable_const.mul (Measurable.ite ?_ measurable_const measurable_const)
  exact (measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_le measurable_const (measurable_fst.mul (measurable_const.add measurable_snd)))

lemma ite_norm_le (p : Prop) [Decidable p] : ‖(if p then (1 : ℂ) else 0)‖ ≤ 1 := by
  split_ifs <;> simp

lemma Vc_bound (M : Finset ℕ) (a : ℕ → ℂ) (x u : ℝ) : ‖Vc M a x u‖ ≤ ∑ m ∈ M, ‖a m‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (ite_norm_le _)

lemma Vo_bound (M : Finset ℕ) (a : ℕ → ℂ) (x u : ℝ) : ‖Vo M a x u‖ ≤ ∑ m ∈ M, ‖a m‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (ite_norm_le _)

lemma Vc_eq_Wsum (M : Finset ℕ) (a : ℕ → ℂ) (x u : ℝ) (hu : -1 < u) :
    Vc M a x u = Wsum M a (Real.log (1 + u)) x := by
  unfold Vc Wsum; rw [Real.exp_log (by linarith)]

/-- `Vo = Vc` off the finite set `M`. -/
lemma Vo_ae (M : Finset ℕ) (a : ℕ → ℂ) (u : ℝ) :
    (fun x => ‖Vo M a x u‖ ^ 2) =ᵐ[volume] fun x => ‖Vc M a x u‖ ^ 2 := by
  have hfin : ((M.image (fun m : ℕ => (m : ℝ))) : Set ℝ).Finite := Finset.finite_toSet _
  refine (Filter.eventually_of_mem (compl_mem_ae_iff.2 (hfin.measure_zero volume)) ?_)
  intro x hx
  simp only [Set.mem_compl_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe, not_exists, not_and] at hx
  have : Vo M a x u = Vc M a x u := by
    unfold Vo Vc
    refine Finset.sum_congr rfl fun m hm => ?_
    have hne : x ≠ (m : ℝ) := fun h => hx m hm h.symm
    congr 1
    by_cases h : x ≤ (m : ℝ)
    · have h' : x < (m : ℝ) := lt_of_le_of_ne h hne
      simp [h, h']
    · have h' : ¬ x < (m : ℝ) := fun h'' => h h''.le
      simp [h, h']
  simp only [this]

/-- Weighted Dirichlet-polynomial mean square. -/
noncomputable def Jw (M : Finset ℕ) (a : ℕ → ℂ) (H : ℝ) : ℝ :=
  ∫ t, ‖∑ m ∈ M, (a m / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 * wt H t

lemma Dfun_cont (M : Finset ℕ) (a : ℕ → ℂ) :
    Continuous fun t : ℝ => ‖∑ m ∈ M, (a m / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 := by
  fun_prop

lemma Dfun_bound (M : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖∑ m ∈ M, (a m / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 ≤ (∑ m ∈ M, ‖a m / (m : ℂ)‖) ^ 2 := by
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Fubini + the window bound on a rectangle. -/
theorem rect_bound (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (a : ℕ → ℂ) (V : ℝ → ℝ → ℂ)
    (hVm : Measurable (Function.uncurry V)) (N : ℝ) (hVb : ∀ x u, ‖V x u‖ ≤ N)
    (Y₁ Y₂ U H : ℝ) (hY₁ : 0 < Y₁) (hY : Y₁ ≤ Y₂) (hU : 0 < U) (hU3 : U ≤ 3) (hH : 1 ≤ H) (hUH : 1 ≤ U * H)
    (hV : ∀ u, 0 < u → (fun x => ‖V x u‖ ^ 2) =ᵐ[volume] fun x => ‖Wsum M a (Real.log (1 + u)) x‖ ^ 2) :
    (∫ x in Y₁..Y₂, ∫ u in (0 : ℝ)..U, ‖V x u‖ ^ 2) ≤
      U * (Y₂ ^ 3 * ((1 / (2 * Real.pi)) * (25 * U ^ 2 * Jw M a H))) := by
  set f : ℝ → ℝ := fun t => ‖∑ m ∈ M, (a m / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 with hf
  set F0 := (∑ m ∈ M, ‖a m / (m : ℂ)‖) ^ 2
  have hN0 : 0 ≤ N := le_trans (norm_nonneg _) (hVb 0 0)
  -- integrability on the rectangle
  set μ := volume.restrict (Ioc Y₁ Y₂)
  set ν := volume.restrict (Ioc (0 : ℝ) U)
  have hG : Integrable (Function.uncurry fun x u => ‖V x u‖ ^ 2) (μ.prod ν) := by
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    refine Integrable.of_bound ((hVm.norm.pow_const 2).aestronglyMeasurable) (N ^ 2)
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hVb _ _) 2
  rw [intervalIntegral.integral_of_le hY]
  have hin : ∀ x, ∫ u in (0 : ℝ)..U, ‖V x u‖ ^ 2 = ∫ u, ‖V x u‖ ^ 2 ∂ν := fun x =>
    intervalIntegral.integral_of_le hU.le
  simp_rw [hin]
  rw [integral_integral_swap hG]
  -- the inner bound
  have hfQ : ∀ u, Integrable fun t => f t * Qr (Real.log (1 + u)) t := by
    intro u
    refine (integrable_inv_one_add_sq.const_mul (F0 * (Real.exp (Real.log (1 + u)) + 1) ^ 2)).mono'
      ((Dfun_cont M a).aestronglyMeasurable.mul ?_) (Filter.Eventually.of_forall fun t => ?_)
    · unfold Qr
      exact (Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Qr_nonneg _ _))]
      have h1 := Dfun_bound M a t
      have h2 := Qr_abs_le (Real.log (1 + u)) t
      rw [abs_of_nonneg (Qr_nonneg _ _)] at h2
      have h3 : 0 ≤ f t := sq_nonneg _
      calc f t * Qr (Real.log (1 + u)) t ≤ F0 * ((Real.exp (Real.log (1 + u)) + 1) ^ 2 * (1 + t ^ 2)⁻¹) :=
            mul_le_mul h1 h2 (Qr_nonneg _ _) (sq_nonneg _)
        _ = _ := by ring
  have hfw : Integrable fun t => f t * wt H t :=
    (wt_int H hH).bdd_mul (c := F0) (Dfun_cont M a).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact Dfun_bound M a t)
      |>.congr (Filter.Eventually.of_forall fun t => by ring)
  have hinner : ∀ u ∈ Ioc (0 : ℝ) U, ∫ x, ‖V x u‖ ^ 2 ∂μ ≤
      Y₂ ^ 3 * ((1 / (2 * Real.pi)) * (25 * U ^ 2 * Jw M a H)) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hδ : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
    rw [integral_congr_ae (ae_restrict_of_ae (hV u hu0)), ← intervalIntegral.integral_of_le hY]
    refine (window_ms (Real.log (1 + u)) hδ M hM a Y₁ Y₂ hY₁ hY).trans ?_
    have hY2 : 0 ≤ Y₂ ^ 3 := by have : 0 < Y₂ := by linarith
                                positivity
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hY2
    unfold Jw
    rw [← integral_const_mul]
    refine integral_mono (hfQ u) (hfw.const_mul _) fun t => ?_
    have := Qr_wt u U H t hu0 hu.2 hU3 hUH
    have h3 : 0 ≤ f t := sq_nonneg _
    calc f t * Qr (Real.log (1 + u)) t ≤ f t * (25 * U ^ 2 * wt H t) := mul_le_mul_of_nonneg_left this h3
      _ = 25 * U ^ 2 * (f t * wt H t) := by ring
  have hint_in : Integrable (fun u => ∫ x, ‖V x u‖ ^ 2 ∂μ) ν := hG.integral_prod_right
  calc ∫ u, ∫ x, ‖V x u‖ ^ 2 ∂μ ∂ν ≤ ∫ u, Y₂ ^ 3 * ((1 / (2 * Real.pi)) * (25 * U ^ 2 * Jw M a H)) ∂ν :=
        setIntegral_mono_on hint_in (integrable_const _) measurableSet_Ioc hinner
    _ = U * (Y₂ ^ 3 * ((1 / (2 * Real.pi)) * (25 * U ^ 2 * Jw M a H))) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hU.le, sub_zero, smul_eq_mul]


lemma ii_V (V : ℝ → ℝ → ℂ) (hVm : Measurable (Function.uncurry V)) (N : ℝ) (hVb : ∀ x u, ‖V x u‖ ≤ N)
    (g : ℝ → ℝ × ℝ) (hg : Measurable g) (a b : ℝ) :
    IntervalIntegrable (fun w => ‖V (g w).1 (g w).2‖ ^ 2) volume a b := by
  have hm : Measurable fun w => ‖V (g w).1 (g w).2‖ ^ 2 := by
    have : (fun w => ‖V (g w).1 (g w).2‖ ^ 2) = (fun p : ℝ × ℝ => ‖Function.uncurry V p‖ ^ 2) ∘ g := by
      funext w; rfl
    rw [this]; exact (hVm.norm.pow_const 2).comp hg
  refine ⟨?_, ?_⟩ <;>
  · have : IsFiniteMeasure (volume.restrict (Ioc (min a b) (max a b))) :=
      isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    first
    | exact Integrable.of_bound hm.aestronglyMeasurable (N ^ 2) (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hVb _ _) 2)
    | (have : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
       exact Integrable.of_bound hm.aestronglyMeasurable (N ^ 2) (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hVb _ _) 2))
    | (have : IsFiniteMeasure (volume.restrict (Ioc b a)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
       exact Integrable.of_bound hm.aestronglyMeasurable (N ^ 2) (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hVb _ _) 2))

lemma sq_sub_le (z w : ℂ) : ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h := norm_sub_le z w
  have h0 := norm_nonneg (z - w)
  nlinarith [sq_nonneg (‖z‖ - ‖w‖), norm_nonneg z, norm_nonneg w]

/-- The Saffari–Vaughan step, pointwise in `x ∈ [X, 2X]`. -/
theorem sv_point (M : Finset ℕ) (a : ℕ → ℂ) (X h x : ℝ) (hX : 0 < X) (hh : 0 < h) (hhX : h ≤ X)
    (hx1 : X ≤ x) (hx2 : x ≤ 2 * X) (hwin : Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊ ⊆ M) :
    ‖∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a m‖ ^ 2 ≤
      (1 / h) * (2 * X * (∫ u in (0 : ℝ)..(3 * h / X), ‖Vc M a x u‖ ^ 2) +
        3 * X * (∫ u in (0 : ℝ)..(3 * h / X), ‖Vo M a (x + h) u‖ ^ 2)) := by
  have hx0 : 0 < x := by linarith
  set U := 3 * h / X with hU
  set S := ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a m with hSdef
  set N := ∑ m ∈ M, ‖a m‖
  -- `S` as a sum over `M`
  have hSM : S = ∑ m ∈ M, a m * (if x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h then 1 else 0) := by
    have hfil : Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊ = M.filter (fun m : ℕ => x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hm
        refine ⟨hwin (Finset.mem_Icc.2 hm), Nat.ceil_le.1 hm.1, ?_⟩
        exact (Nat.le_floor_iff (by linarith)).1 hm.2
      · rintro ⟨_, h1, h2⟩
        exact ⟨Nat.ceil_le.2 h1, (Nat.le_floor_iff (by linarith)).2 h2⟩
    rw [hSdef, hfil, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  have hS : ∀ w, h ≤ w → S = Vc M a x (w / x) - Vo M a (x + h) ((w - h) / (x + h)) := by
    intro w hw
    rw [hSM, Vc, Vo, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e1 : x * (1 + w / x) = x + w := by field_simp
    have e2 : (x + h) * (1 + (w - h) / (x + h)) = x + w := by
      have : x + h ≠ 0 := by linarith
      field_simp; ring
    rw [e1, e2, ← mul_sub]
    congr 1
    rcases le_or_gt (m : ℝ) (x + h) with h2 | h2
    · have h3 : (m : ℝ) ≤ x + w := by linarith
      have h4 : ¬ (x + h < (m : ℝ)) := not_lt.2 h2
      by_cases h1 : x ≤ (m : ℝ)
      · simp [h1, h2, h3, h4]
      · simp [h1, h4]
    · have h1 : x ≤ (m : ℝ) := by linarith
      have h2' : ¬ (m : ℝ) ≤ x + h := not_le.2 h2
      by_cases h3 : (m : ℝ) ≤ x + w
      · simp [h1, h2', h2, h3]
      · simp [h2', h3]
  have hbd : ∀ w, h ≤ w → ‖S‖ ^ 2 ≤
      2 * ‖Vc M a x (w / x)‖ ^ 2 + 2 * ‖Vo M a (x + h) ((w - h) / (x + h))‖ ^ 2 := by
    intro w hw; rw [hS w hw]; exact sq_sub_le _ _
  have hint1 : IntervalIntegrable (fun w => ‖Vc M a x (w / x)‖ ^ 2) volume h (3 * h) :=
    ii_V (Vc M a) (Vc_meas M a) N (Vc_bound M a) (fun w => (x, w / x))
      (measurable_const.prodMk (measurable_id.div_const x)) h (3 * h)
  have hint2 : IntervalIntegrable (fun w => ‖Vo M a (x + h) ((w - h) / (x + h))‖ ^ 2) volume h (3 * h) :=
    ii_V (Vo M a) (Vo_meas M a) N (Vo_bound M a) (fun w => (x + h, (w - h) / (x + h)))
      (measurable_const.prodMk ((measurable_id.sub_const h).div_const (x + h))) h (3 * h)
  have hconst : ‖S‖ ^ 2 = (1 / (2 * h)) * ∫ w in h..(3 * h), ‖S‖ ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring
  have hmono : ∫ w in h..(3 * h), ‖S‖ ^ 2 ≤
      ∫ w in h..(3 * h), (2 * ‖Vc M a x (w / x)‖ ^ 2 + 2 * ‖Vo M a (x + h) ((w - h) / (x + h))‖ ^ 2) :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((hint1.const_mul 2).add (hint2.const_mul 2)) fun w hw => hbd w hw.1
  rw [intervalIntegral.integral_add (hint1.const_mul 2) (hint2.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  -- substitution in the first integral
  have hU1 : ∫ w in h..(3 * h), ‖Vc M a x (w / x)‖ ^ 2 ≤ 2 * X * ∫ u in (0 : ℝ)..U, ‖Vc M a x u‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_div (fun u => ‖Vc M a x u‖ ^ 2) hx0.ne', smul_eq_mul]
    have hi : IntervalIntegrable (fun u => ‖Vc M a x u‖ ^ 2) volume 0 U :=
      ii_V (Vc M a) (Vc_meas M a) N (Vc_bound M a) (fun u => (x, u)) (measurable_const.prodMk measurable_id) 0 U
    have hle : ∫ u in (h / x)..(3 * h / x), ‖Vc M a x u‖ ^ 2 ≤ ∫ u in (0 : ℝ)..U, ‖Vc M a x u‖ ^ 2 := by
      refine intervalIntegral.integral_mono_interval (by positivity) ?_ ?_
        (Filter.Eventually.of_forall fun u => sq_nonneg _) hi
      · rw [div_le_div_iff_of_pos_right hx0]; linarith
      · rw [hU, div_le_div_iff₀ hx0 hX]; nlinarith
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..U, ‖Vc M a x u‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun u _ => sq_nonneg _
    calc x * ∫ u in (h / x)..(3 * h / x), ‖Vc M a x u‖ ^ 2 ≤ x * ∫ u in (0 : ℝ)..U, ‖Vc M a x u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hle hx0.le
      _ ≤ 2 * X * ∫ u in (0 : ℝ)..U, ‖Vc M a x u‖ ^ 2 := mul_le_mul_of_nonneg_right hx2 hnn
  -- substitution in the second integral
  have hU2 : ∫ w in h..(3 * h), ‖Vo M a (x + h) ((w - h) / (x + h))‖ ^ 2 ≤
      3 * X * ∫ u in (0 : ℝ)..U, ‖Vo M a (x + h) u‖ ^ 2 := by
    have hxh : 0 < x + h := by linarith
    rw [intervalIntegral.integral_comp_sub_right (fun v => ‖Vo M a (x + h) (v / (x + h))‖ ^ 2) h,
      intervalIntegral.integral_comp_div (fun u => ‖Vo M a (x + h) u‖ ^ 2) hxh.ne', smul_eq_mul]
    have hi : IntervalIntegrable (fun u => ‖Vo M a (x + h) u‖ ^ 2) volume 0 U :=
      ii_V (Vo M a) (Vo_meas M a) N (Vo_bound M a) (fun u => (x + h, u)) (measurable_const.prodMk measurable_id) 0 U
    have hle : ∫ u in ((h - h) / (x + h))..((3 * h - h) / (x + h)), ‖Vo M a (x + h) u‖ ^ 2 ≤
        ∫ u in (0 : ℝ)..U, ‖Vo M a (x + h) u‖ ^ 2 := by
      rw [sub_self, zero_div]
      refine intervalIntegral.integral_mono_interval le_rfl (div_nonneg (by linarith) hxh.le) ?_
        (Filter.Eventually.of_forall fun u => sq_nonneg _) hi
      rw [hU, div_le_div_iff₀ hxh hX]; nlinarith
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..U, ‖Vo M a (x + h) u‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun u _ => sq_nonneg _
    calc (x + h) * ∫ u in ((h - h) / (x + h))..((3 * h - h) / (x + h)), ‖Vo M a (x + h) u‖ ^ 2
        ≤ (x + h) * ∫ u in (0 : ℝ)..U, ‖Vo M a (x + h) u‖ ^ 2 := mul_le_mul_of_nonneg_left hle hxh.le
      _ ≤ 3 * X * ∫ u in (0 : ℝ)..U, ‖Vo M a (x + h) u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
  rw [hconst]
  have h2h : 0 < 1 / (2 * h) := by positivity
  calc (1 / (2 * h)) * ∫ w in h..(3 * h), ‖S‖ ^ 2
      ≤ (1 / (2 * h)) * (2 * (2 * X * ∫ u in (0 : ℝ)..U, ‖Vc M a x u‖ ^ 2) +
          2 * (3 * X * ∫ u in (0 : ℝ)..U, ‖Vo M a (x + h) u‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (hmono.trans ?_) h2h.le
        linarith
    _ = _ := by ring


lemma I_ii (V : ℝ → ℝ → ℂ) (hVm : Measurable (Function.uncurry V)) (N : ℝ) (hVb : ∀ x u, ‖V x u‖ ≤ N)
    (U Y₁ Y₂ : ℝ) (hU : 0 ≤ U) (hY : Y₁ ≤ Y₂) :
    IntervalIntegrable (fun x => ∫ u in (0 : ℝ)..U, ‖V x u‖ ^ 2) volume Y₁ Y₂ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY]
  have : IsFiniteMeasure (volume.restrict (Ioc Y₁ Y₂)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) U)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hG : Integrable (Function.uncurry fun x u => ‖V x u‖ ^ 2)
      ((volume.restrict (Ioc Y₁ Y₂)).prod (volume.restrict (Ioc (0 : ℝ) U))) := by
    refine Integrable.of_bound ((hVm.norm.pow_const 2).aestronglyMeasurable) (N ^ 2)
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hVb _ _) 2
  refine hG.integral_prod_left.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.uncurry]
  rw [intervalIntegral.integral_of_le hU]

theorem k1h1 : OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨50000, 1, by norm_num, ?_⟩
  intro X h hX1 hh1 hhX a _ha _hsupp B hB
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := by linarith
  set M := Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊ with hMdef
  have hM : ∀ m ∈ M, 0 < m := fun m hm =>
    lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hm).1
  set f : ℝ → ℝ := fun t => ‖∑ m ∈ M, (a m / (m : ℂ)) * Complex.exp (↑(-(t * Real.log m)) * I)‖ ^ 2 with hf
  have hDf : ∀ t : ℝ, ‖∑ m ∈ M, a m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 = f t := by
    intro t
    simp only [hf]
    congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [cpow_conv m (hM m hm) t]; ring
  simp_rw [hDf] at hB ⊢
  set H := X / h with hH
  set U := 3 * h / X with hU
  have hH1 : 1 ≤ H := (one_le_div hh0).2 hhX
  have hU0 : 0 < U := by positivity
  have hU3 : U ≤ 3 := by rw [hU, div_le_iff₀ hX0]; linarith
  have hUH : 1 ≤ U * H := by
    have : U * H = 3 := by rw [hU, hH]; field_simp
    linarith
  set N := ∑ m ∈ M, ‖a m‖
  set I1 : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..U, ‖Vc M a x u‖ ^ 2 with hI1
  set I2 : ℝ → ℝ := fun y => ∫ u in (0 : ℝ)..U, ‖Vo M a y u‖ ^ 2 with hI2
  have hwin : ∀ x, X ≤ x → x ≤ 2 * X → Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊ ⊆ M := by
    intro x hx1 hx2 m hm
    rw [Finset.mem_Icc] at hm ⊢
    exact ⟨le_trans (Nat.ceil_mono hx1) hm.1, le_trans hm.2 (Nat.floor_mono (by linarith))⟩
  -- pointwise bound
  have hpt : ∀ x ∈ Ioc X (2 * X), ‖(1 / (h : ℂ)) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a m‖ ^ 2 ≤
      (1 / h ^ 3) * (2 * X * I1 x + 3 * X * I2 (x + h)) := by
    intro x hx
    have := sv_point M a X h x hX0 hh0 hhX hx.1.le hx.2 (hwin x hx.1.le hx.2)
    rw [norm_mul, mul_pow, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hh0.le]
    calc (1 / h) ^ 2 * ‖∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a m‖ ^ 2
        ≤ (1 / h) ^ 2 * ((1 / h) * (2 * X * I1 x + 3 * X * I2 (x + h))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by field_simp
  -- integrability
  have hI1i : IntervalIntegrable I1 volume X (2 * X) :=
    I_ii (Vc M a) (Vc_meas M a) N (Vc_bound M a) U X (2 * X) hU0.le (by linarith)
  have hI2i : IntervalIntegrable I2 volume X (3 * X) :=
    I_ii (Vo M a) (Vo_meas M a) N (Vo_bound M a) U X (3 * X) hU0.le (by linarith)
  have hI2s : IntervalIntegrable (fun x => I2 (x + h)) volume X (2 * X) := by
    have := (I_ii (Vo M a) (Vo_meas M a) N (Vo_bound M a) U (X + h) (2 * X + h) hU0.le (by linarith)).comp_add_right h
    simpa using this
  have hI1n : ∀ x, 0 ≤ I1 x := fun x => intervalIntegral.integral_nonneg hU0.le fun u _ => sq_nonneg _
  have hI2n : ∀ x, 0 ≤ I2 x := fun x => intervalIntegral.integral_nonneg hU0.le fun u _ => sq_nonneg _
  have hRi : IntervalIntegrable (fun x => (1 / h ^ 3) * (2 * X * I1 x + 3 * X * I2 (x + h))) volume X (2 * X) :=
    ((hI1i.const_mul (2 * X)).add (hI2s.const_mul (3 * X))).const_mul _
  have hstep : ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a m‖ ^ 2 ≤
      ∫ x in X..(2 * X), (1 / h ^ 3) * (2 * X * I1 x + 3 * X * I2 (x + h)) := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hRi) ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hpt)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hI1i.const_mul _) (hI2s.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hstep
  -- the two rectangle bounds
  set K := (1 / (2 * Real.pi)) * (25 * U ^ 2 * Jw M a H) with hK
  have hR1 : ∫ x in X..(2 * X), I1 x ≤ U * ((2 * X) ^ 3 * K) :=
    rect_bound M hM a (Vc M a) (Vc_meas M a) N (Vc_bound M a) X (2 * X) U H hX0 (by linarith) hU0 hU3 hH1 hUH
      (fun u hu => Filter.Eventually.of_forall fun x => by
        simp only; rw [Vc_eq_Wsum M a x u (by linarith)])
  have hR2 : ∫ x in X..(2 * X), I2 (x + h) ≤ U * ((3 * X) ^ 3 * K) := by
    rw [intervalIntegral.integral_comp_add_right I2 h]
    refine le_trans (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall hI2n) hI2i) ?_
    exact rect_bound M hM a (Vo M a) (Vo_meas M a) N (Vo_bound M a) X (3 * X) U H hX0 (by linarith) hU0 hU3 hH1 hUH
      (fun u hu => (Vo_ae M a u).trans (Filter.Eventually.of_forall fun x => by
        simp only; rw [Vc_eq_Wsum M a x u (by linarith)]))
  -- the weighted integral
  have hJ : Jw M a H ≤ (∫ t in (-H)..H, f t) + 4 * B := by
    have := two_sided f (fun t => sq_nonneg _) (Dfun_cont M a) _ (Dfun_bound M a) H B hH1 hB
    exact this
  have hB0 : 0 ≤ B := by
    have h1 := hB H le_rfl
    have h2 : 0 ≤ (∫ t in (-(2 * H))..(-H), f t) + ∫ t in H..(2 * H), f t :=
      add_nonneg (intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _)
        (intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _)
    rw [div_self (by linarith)] at h1; linarith
  have hI0 : 0 ≤ ∫ t in (-H)..H, f t := intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _
  have hJ0 : 0 ≤ Jw M a H := integral_nonneg fun t => mul_nonneg (sq_nonneg _) (wt_nonneg _ _)
  have hpi : 6 ≤ 2 * Real.pi := by have := Real.pi_gt_three; linarith
  -- collect
  have hUX : U * X = 3 * h := by rw [hU]; field_simp
  have hfinal : (1 / X) * ((1 / h ^ 3) * (2 * X * (U * ((2 * X) ^ 3 * K)) + 3 * X * (U * ((3 * X) ^ 3 * K)))) =
      97 * 25 * 27 * ((1 / (2 * Real.pi)) * Jw M a H) := by
    rw [hK]
    have : U = 3 * h / X := hU
    rw [this]; field_simp; ring
  have hK0 : 0 ≤ K := by positivity
  calc (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a m‖ ^ 2
      ≤ (1 / X) * ((1 / h ^ 3) * (2 * X * (U * ((2 * X) ^ 3 * K)) + 3 * X * (U * ((3 * X) ^ 3 * K)))) := by
        refine mul_le_mul_of_nonneg_left (hstep.trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left hR1 (by positivity : (0 : ℝ) ≤ 2 * X)
        have := mul_le_mul_of_nonneg_left hR2 (by positivity : (0 : ℝ) ≤ 3 * X)
        linarith
    _ = 97 * 25 * 27 * ((1 / (2 * Real.pi)) * Jw M a H) := hfinal
    _ ≤ 97 * 25 * 27 * ((1 / 6) * Jw M a H) := by
        gcongr
    _ ≤ 50000 * ((∫ t in (-H)..H, f t) + B) := by nlinarith

end ParsDev

theorem OMA.solution : OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  ParsDev.k1h1
