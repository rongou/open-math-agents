import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H1_R1_H2_R1
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Analysis.MellinInversion
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Hecke expansion and Poisson summation in arbitrary signature. Summing the q143 ideal-class averages identifies the normalized Mellin kernel at q143 scales. -/

namespace OMA.HeckeExpansion

namespace DedekindMellin

open Complex Filter Set NumberField NumberField.InfinitePlace MeasureTheory Asymptotics
open scoped NumberField Topology

noncomputable abbrev q0 (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

theorem q1 (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (q0 K k : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum, q0]
  congr
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem q2 (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (q0 K n : ℂ)) s := by
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (q0 K n : ℝ))
    (r := 1) (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using q1 K))
    (fun n => Nat.cast_nonneg _) zero_le_one hs
  simpa only [ofReal_natCast] using h

def q3 (q192 b : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re ∈ Icc q192 b → ‖F s‖ ≤ C

def q4 (q192 b : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re ∈ Icc q192 b → (1 + s.im ^ 2) * ‖F s‖ ≤ C

theorem q4.bound {q192 b : ℝ} {F : ℂ → ℂ} (h : q4 q192 b F) : q3 q192 b F := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun s hs => le_trans ?_ (h s hs)⟩
  nlinarith [mul_nonneg (sq_nonneg s.im) (norm_nonneg (F s))]

theorem q3.pow {q192 b : ℝ} {F : ℂ → ℂ} (h : q3 q192 b F) (n : ℕ) :
    q3 q192 b (fun s => F s ^ n) := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C ^ n, pow_nonneg hC _, fun s hs => (norm_pow _ _).le.trans (pow_le_pow_left₀ (norm_nonneg _) (h s hs) n)⟩

theorem q4.mul_bound {q192 b : ℝ} {F q202 : ℂ → ℂ} (hF : q4 q192 b F) (hG : q3 q192 b q202) :
    q4 q192 b (fun s => F s * q202 s) := by
  obtain ⟨C, hC, hF⟩ := hF
  obtain ⟨D, hD, hG⟩ := hG
  refine ⟨C * D, mul_nonneg hC hD, fun s hs => ?_⟩
  dsimp only
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul (hF s hs) (hG s hs) (norm_nonneg _) hC

theorem q4.pow_succ {q192 b : ℝ} {F : ℂ → ℂ} (hF : q4 q192 b F) (n : ℕ) :
    q4 q192 b (fun s => F s ^ (n + 1)) := by
  simpa only [pow_succ'] using hF.mul_bound (hF.bound.pow n)

theorem q5 {q192 b : ℝ} (ha : 0 < q192) : q4 q192 b Gamma := by
  let g (x : ℝ) := Real.Gamma x + Real.Gamma (x + 2)
  have hcont {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x :=
    (Real.differentiableAt_Gamma (fun n => ne_of_gt (by have := Nat.cast_nonneg (α := ℝ) n; linarith : -(n : ℝ) < x))).continuousAt
  have hg : ContinuousOn g (Icc q192 b) := by
    intro x hx
    have hadd : ContinuousAt (fun y : ℝ => y + 2) x := by fun_prop
    have hshift : ContinuousAt (fun y : ℝ => Real.Gamma (y + 2)) x :=
      (hcont (x := x + 2) (by linarith [hx.1])).comp (f := fun y : ℝ => y + 2) hadd
    exact ((hcont (ha.trans_le hx.1)).fun_add hshift).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  have h0 : 0 < s.re := ha.trans_le hs.1
  have h2 := OMA.R_ERH_extended_riemann_hypothesis_R1_H1_R1_H2_R1.gamma_shift_bound h0 2
  simp only [Nat.cast_ofNat, sq_abs] at h2
  calc (1 + s.im ^ 2) * ‖Gamma s‖ ≤ g s.re := by dsimp [g]; linarith [OMA.R_ERH_extended_riemann_hypothesis_R1_H1_R1_H2_R1.norm_Gamma_le_real h0]
       _ ≤ C := hC (mem_image_of_mem _ hs)
       _ ≤ _ := le_max_left _ _

theorem q6 {q192 b : ℝ} (ha : 0 < q192) : q4 q192 b Gammaℝ := by
  obtain ⟨C, hC, h⟩ := q5 (b := b / 2) (half_pos ha)
  refine ⟨4 * C, by positivity, fun s hs => ?_⟩
  have hhalf : (s / 2).re ∈ Icc (q192 / 2) (b / 2) := by
    simp only [Set.mem_Icc, div_ofNat_re]; constructor <;> linarith [hs.1, hs.2]
  have hx := h (s / 2) hhalf
  have hπ : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    simp; linarith [hs.1]
  have hG : ‖Gammaℝ s‖ ≤ ‖Gamma (s / 2)‖ := by
    rw [Gammaℝ_def, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hπ
  refine (mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 1 + s.im ^ 2)).trans ?_
  simp only [div_ofNat_im] at hx
  nlinarith [norm_nonneg (Gamma (s / 2))]

theorem q7 {q192 b : ℝ} (ha : 0 < q192) : q4 q192 b Gammaℂ := by
  have hR := q6 (b := b) ha
  obtain ⟨C, hC, h⟩ := (q6 (b := b + 1) (q192 := q192 + 1) (by linarith)).bound
  have hp : q3 q192 b (fun s => Gammaℝ (s + 1)) :=
    ⟨C, hC, fun s hs => h (s + 1) (by simpa [Set.mem_Icc] using hs)⟩
  simpa only [Gammaℝ_mul_Gammaℝ_add_one] using hR.mul_bound hp

theorem q4.vertical {F : ℂ → ℂ} {q192 b σ : ℝ} (h : q4 q192 b F) (hσ : σ ∈ Icc q192 b)
    (hcont : Continuous (fun y : ℝ => F (σ + y * I))) : VerticalIntegrable F σ := by
  obtain ⟨C, hC, h⟩ := h
  apply (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
  filter_upwards with y
  change ‖F (σ + y * I)‖ ≤ C * (1 + y ^ 2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa [mul_comm] using h ((σ : ℂ) + y * I) (by simpa using hσ)

noncomputable def q8 (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) * Gammaℝ s ^ nrRealPlaces K *
    Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s

noncomputable abbrev kernel (K : Type*) [Field K] [NumberField K] := mellinInv 2 (q8 K)

end DedekindMellin

namespace DedekindIdealClasses

open Submodule Set NumberField NumberField.InfinitePlace NumberField.Units NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone
open scoped NumberField nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

abbrev q9 (C : ClassGroup (𝓞 K)) (n : ℕ) :=
  {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n ∧ ClassGroup.mk0 I = C}

theorem q10 {C : ClassGroup (𝓞 K)} (J : (Ideal (𝓞 K))⁰)
    (hJ : ClassGroup.mk0 J = C⁻¹) (n : ℕ) :
    Nat.card (q9 K C n) = Nat.card {I : (Ideal (𝓞 K))⁰ //
      (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
      Ideal.absNorm (I : Ideal (𝓞 K)) = Ideal.absNorm (J : Ideal (𝓞 K)) * n} := by
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  apply Nat.card_congr
  refine ((Equiv.dvd J).subtypeEquiv (p := fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm (I : Ideal (𝓞 K)) = n ∧ ClassGroup.mk0 I = C) ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : (Ideal (𝓞 K))⁰ => J ∣ I) _)
  intro I
  rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
  simp only [Equiv.dvd_apply, Submonoid.coe_mul, ← Submonoid.mul_def, _root_.map_mul, hJ, inv_mul_eq_one,
    Nat.mul_right_inj (Ideal.absNorm_pos_of_nonZeroDivisors J).ne']
  tauto

theorem q11 (C : ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰) (hJ : ClassGroup.mk0 J = C⁻¹) (n : ℕ) :
    Nat.card (q9 K C n) * torsionOrder K =
      Nat.card {x : idealSet K J // mixedEmbedding.norm (x : mixedSpace K) =
        (Ideal.absNorm (J : Ideal (𝓞 K)) * n : ℕ)} := by
  rw [q10 K J hJ n, torsionOrder, ← Nat.card_prod]
  exact Nat.card_congr (idealSetEquivNorm (K := K) (J := J) _).symm

theorem q12 {n : ℕ} (hn : n ≠ 0) :
    DedekindMellin.q0 K n = ∑ C : ClassGroup (𝓞 K), Nat.card (q9 K C n) := by
  classical
  let A := {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
  let asNonzero (x : A) : (Ideal (𝓞 K))⁰ := ⟨x.1, mem_nonZeroDivisors_iff_ne_zero.mpr (by
    intro h; apply hn; rw [← x.2, h]; exact map_zero _)⟩
  let fieldClass (x : A) := ClassGroup.mk0 (asNonzero x)
  let e (C : ClassGroup (𝓞 K)) : {x : A // fieldClass x = C} ≃ q9 K C n := {
    toFun := fun x => ⟨asNonzero x.1, x.1.2, x.2⟩
    invFun := fun I => ⟨⟨I.1.1, I.2.1⟩, I.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let : Finite A := (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
  let (C : ClassGroup (𝓞 K)) : Finite (q9 K C n) := Finite.of_equiv _ (e C)
  rw [← Nat.card_sigma]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv fieldClass).symm.trans (Equiv.sigmaCongrRight e))

end DedekindIdealClasses

namespace DedekindIdealPlane

open NumberField NumberField.mixedEmbedding
open scoped NumberField nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

noncomputable abbrev q13 (J : (Ideal (𝓞 K))⁰) := idealLattice K (FractionalIdeal.mk0 K J)

end DedekindIdealPlane

namespace DedekindIdealSeries

open NumberField NumberField.mixedEmbedding DedekindIdealPlane
open scoped NumberField nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

noncomputable def q14 (J : (Ideal (𝓞 K))⁰) (x : q13 K J) : ℕ := (OMA.R_ERH_extended_riemann_hypothesis_R1_H1_R1_H2_R1.exists_grade K J x).choose

theorem q15 (J : (Ideal (𝓞 K))⁰) (x : q13 K J) (n : ℕ) :
    q14 K J x = n ↔ mixedEmbedding.norm (x : mixedSpace K) = (Ideal.absNorm (J : Ideal (𝓞 K)) * n : ℕ) := by
  rw [(OMA.R_ERH_extended_riemann_hypothesis_R1_H1_R1_H2_R1.exists_grade K J x).choose_spec, Nat.cast_inj, Nat.mul_right_inj (Ideal.absNorm_pos_of_nonZeroDivisors J).ne']
  rfl

end DedekindIdealSeries

namespace DedekindRealMellin

open Complex Set MeasureTheory
open scoped Convolution

theorem q16 (q193 : ℝ → ℂ) (s q192 : ℂ) : HasMellin q193 s q192 ↔
    Integrable (fun u : ℝ => exp (s * u) * q193 (Real.exp u)) ∧
      (∫ u : ℝ, exp (s * u) * q193 (Real.exp u)) = q192 := by
  have hr : Real.exp '' univ = Ioi 0 := by rw [image_univ, Real.range_exp]
  have h (u : ℝ) : |Real.exp u| • (((Real.exp u : ℂ) ^ (s - 1)) • q193 (Real.exp u)) = exp (s * u) * q193 (Real.exp u) := by
    rw [abs_of_pos (Real.exp_pos _), Complex.real_smul, smul_eq_mul, ← mul_assoc,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'), ← ofReal_log (Real.exp_pos _).le,
      Real.log_exp, ofReal_exp, ← Complex.exp_add]
    congr 2; ring
  unfold HasMellin MellinConvergent mellin
  rw [← hr, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn, integrableOn_univ, setIntegral_univ]
  simp only [h]

noncomputable def q17 (x : ℝ) : ℂ := Real.exp (-Real.pi * x ^ 2)

theorem q18 {s : ℂ} (hs : 0 < s.re) : HasMellin q17 s (Gammaℝ s / 2) := by
  have hcont : Continuous q17 := by unfold q17; fun_prop
  constructor
  · unfold MellinConvergent
    rw [mellin_convergent_iff_norm (s := s) (Subset.rfl) measurableSet_Ioi hcont.aestronglyMeasurable]
    simp only [q17, Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos (by linarith)
  · let g (t : ℝ) : ℂ := Real.exp (-t)
    have hsq : q17 = fun x : ℝ => g (Real.pi * x ^ (2 : ℝ)) := by
      funext x; simp [q17, g]
    have hg := mellin_comp_rpow (fun t => g (Real.pi * t)) s 2
    rw [hsq, hg, mellin_comp_mul_left g _ Real.pi_pos]
    have hgamma : mellin g (s / 2) = Gamma (s / 2) := by
      rw [Gamma_eq_integral (by simpa using half_pos hs : 0 < (s / 2).re), GammaIntegral_eq_mellin]
    simp only [ofReal_ofNat, hgamma, Gammaℝ_def, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      Complex.real_smul, smul_eq_mul, ofReal_inv, neg_div]
    ring

end DedekindRealMellin

namespace DedekindArchimedeanProduct

open Complex Set MeasureTheory DedekindRealMellin
open scoped Convolution

noncomputable def q19 (q193 g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ v : ℝ, q193 (Real.exp v) * g (x / Real.exp v)

noncomputable def q20 (s : ℂ) (q193 : ℝ → ℂ) (u : ℝ) := exp (s * u) * q193 (Real.exp u)

theorem q21 (s : ℂ) (q193 g : ℝ → ℂ) (w : ℝ) :
    q20 s (q19 q193 g) w = (q20 s q193 ⋆[ContinuousLinearMap.mul ℝ ℂ] q20 s g) w := by
  simp only [q20, q19, ← integral_const_mul]
  change _ = ∫ v : ℝ, q20 s q193 v * q20 s g (w-v)
  apply integral_congr_ae
  filter_upwards with v
  simp only [q20, Real.exp_sub, ofReal_sub]
  rw [mul_mul_mul_comm, ← Complex.exp_add, show s * (v : ℂ) + s * ((w : ℂ) - v) = s * w by ring]

theorem hasMellin_convolution {q193 g : ℝ → ℂ} {s q192 b : ℂ} (hf : HasMellin q193 s q192) (hg : HasMellin g s b) :
    HasMellin (q19 q193 g) s (q192 * b) := by
  let F (u : ℝ) := exp (s * u) * q193 (Real.exp u)
  let q202 (u : ℝ) := exp (s * u) * g (Real.exp u)
  obtain ⟨hiF, hF⟩ := (q16 q193 s q192).mp hf
  obtain ⟨hiG, hG⟩ := (q16 g s b).mp hg
  have he (w : ℝ) : exp (s * w) * q19 q193 g (Real.exp w) = (F ⋆[ContinuousLinearMap.mul ℝ ℂ] q202) w :=
    q21 s q193 g w
  rw [q16]
  simp_rw [he]
  refine ⟨hiF.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hiG, ?_⟩
  rw [integral_convolution _ hiF hiG]
  change (∫ u : ℝ, F u) * (∫ u : ℝ, q202 u) = q192 * b
  exact congrArg₂ (· * ·) hF hG

noncomputable def q23 (x : ℝ) : ℂ := Real.exp (-(2 * Real.pi * x))

theorem q24 {s : ℂ} (hs : 0 < s.re) : HasMellin q23 s (Gammaℂ s / 2) := by
  let g (x : ℝ) : ℂ := Real.exp (-x)
  have hI : MellinConvergent g s := by
    simpa only [MellinConvergent, g, smul_eq_mul, mul_comm] using (Complex.GammaIntegral_convergent hs)
  have hm : mellin g s = Gamma s := by rw [Gamma_eq_integral hs, GammaIntegral_eq_mellin]
  have hπ : 0 < 2 * Real.pi := by positivity
  change HasMellin (fun t => g ((2 * Real.pi) * t)) s _
  refine ⟨(MellinConvergent.comp_mul_left hπ).mpr hI, ?_⟩
  rw [mellin_comp_mul_left g s hπ, hm, Gammaℂ_def, smul_eq_mul, ofReal_mul, ofReal_ofNat]
  ring

inductive PlaceKind | real | complex

noncomputable def q25 : PlaceKind → ℝ → ℂ
  | .real => q17
  | .complex => q23

noncomputable def q26 : PlaceKind → ℂ → ℂ
  | .real => Gammaℝ
  | .complex => Gammaℂ

noncomputable def product (first : PlaceKind) : List PlaceKind → ℝ → ℂ
  | [] => q25 first
  | k :: ks => q19 (q25 k) (product first ks)

theorem local_mellin (k : PlaceKind) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (q25 k) s (q26 k s / 2) := by
  cases k with
  | real => exact q18 hs
  | complex => exact q24 hs

theorem product_mellin (first : PlaceKind) (ks : List PlaceKind) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (product first ks) s (((ks.map (fun k => q26 k s / 2)).prod) * (q26 first s / 2)) := by
  induction ks with
  | nil => simpa only [product, List.map_nil, List.prod_nil, one_mul] using local_mellin first hs
  | cons k ks ih => simpa only [product, List.map_cons, List.prod_cons, mul_assoc] using
      hasMellin_convolution (local_mellin k hs) ih

theorem q30 (k : PlaceKind) : Continuous (q20 2 (q25 k)) := by
  cases k <;> unfold q20 <;> simp only [q25, q17, q23] <;> fun_prop

theorem q31 (k : PlaceKind) : BddAbove (range fun u => ‖q20 2 (q25 k) u‖) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hπ : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  have he (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  cases k with
  | real =>
    simp only [q20, q25, q17, norm_mul, norm_exp, Complex.norm_of_nonneg (Real.exp_pos _).le,
      mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, zero_mul, sub_zero, ← Real.exp_add, Real.exp_le_one_iff]
    have hs : Real.exp u ^ 2 = Real.exp (2*u) := by rw [pow_two, ← Real.exp_add, two_mul]
    rw [hs]; nlinarith [he (2*u), mul_le_mul_of_nonneg_right hπ (Real.exp_pos (2*u)).le]
  | complex =>
    simp only [q20, q25, q23, norm_mul, norm_exp, Complex.norm_of_nonneg (Real.exp_pos _).le,
      mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, zero_mul, sub_zero, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [he u, mul_le_mul_of_nonneg_right hπ (Real.exp_pos u).le]

theorem q32 (first : PlaceKind) (ks : List PlaceKind) : Continuous (q20 2 (product first ks)) := by
  cases ks with
  | nil => exact q30 first
  | cons k ks =>
    have hi := ((q16 _ _ _).mp (product_mellin first ks (s := 2) (by norm_num))).1
    change Continuous (q20 2 (q19 (q25 k) (product first ks)))
    rw [funext (q21 2 _ _)]
    exact (q31 k).continuous_convolution_left_of_integrable _ (q30 k) hi

theorem q33 (first : PlaceKind) (ks : List PlaceKind) {x : ℝ} (hx : 0 < x) : ContinuousAt (product first ks) x := by
  let F := product first ks
  have he : F =ᶠ[nhds x] (fun t : ℝ => exp (-(2 * (Real.log t : ℂ))) * q20 2 F (Real.log t)) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    simp only [q20, Real.exp_log ht, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  apply ContinuousAt.congr_of_eventuallyEq _ he
  have hc := Real.continuousAt_log hx.ne'
  exact (by fun_prop : ContinuousAt (fun t : ℝ => exp (-(2 * (Real.log t : ℂ)))) x).mul ((q32 first ks).continuousAt.comp hc)

end DedekindArchimedeanProduct

namespace DedekindGeneralExpansion

open Complex Filter Set MeasureTheory NumberField NumberField.InfinitePlace DedekindMellin
open scoped NumberField Topology

noncomputable def q34 (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K

theorem q35 (K : Type*) [Field K] [NumberField K] : Continuous (fun y : ℝ => q34 K ((2 : ℂ) + y * I)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let z := (2 : ℂ) + y * I
  have hz : 0 < z.re := by simp [z]
  have hR {w : ℂ} (hw : 0 < w.re) : ContinuousAt Gammaℝ w := by
    simpa only [Pi.inv_def, inv_inv] using (differentiable_Gammaℝ_inv w).continuousAt.inv₀ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hw))
  have hC : ContinuousAt Gammaℂ z := by
    have hshift : 0 < (z + 1).re := by norm_num [z]
    rw [show Gammaℂ = fun w => Gammaℝ w * Gammaℝ (w + 1) from funext fun w => (Gammaℝ_mul_Gammaℝ_add_one w).symm]
    exact (hR hz).mul ((hR hshift).comp (f := fun w : ℂ => w + 1) (by fun_prop))
  exact (((hR hz).pow _).mul (hC.pow _)).comp (f := fun y : ℝ => (2 : ℂ) + y * I) (by fun_prop)

theorem q36 (K : Type*) [Field K] [NumberField K] : VerticalIntegrable (q34 K) 2 := by
  have hR := q6 (q192 := 2) (b := 2) (by norm_num)
  have hG := q7 (q192 := 2) (b := 2) (by norm_num)
  have hplaces : 0 < nrRealPlaces K + nrComplexPlaces K := by
    rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]; exact Fintype.card_pos
  have harch : q4 2 2 (q34 K) := by
    unfold q34
    cases hr : nrRealPlaces K with
    | succ n => exact (hR.pow_succ n).mul_bound (hG.bound.pow _)
    | zero =>
      cases hc : nrComplexPlaces K with
      | zero => simp [hr, hc] at hplaces
      | succ n => simpa using hG.pow_succ n
  exact harch.vertical ⟨le_rfl, le_rfl⟩ (q35 K)

theorem q37 (K : Type*) [Field K] [NumberField K] (A : ℂ → ℂ)
    (hA : VerticalIntegrable A 2) (hcont : Continuous (fun y : ℝ => A ((2 : ℂ) + y * I)))
    {x : ℝ} (hx : 0 < x) :
    mellinInv 2 (fun s => A s * dedekindZeta K s) x =
      ∑' n : ℕ, if n = 0 then 0 else (q0 K n : ℂ) * mellinInv 2 A (x * n) := by
  let z (y : ℝ) : ℂ := 2 + y * I
  let q192 (n : ℕ) : ℂ := q0 K n
  let q202 (n : ℕ) (y : ℝ) := (x : ℂ) ^ (-(z y)) * A (z y) * LSeries.term q192 (z y) n
  let w (n : ℕ) := ‖LSeries.term q192 2 n‖
  have hw (n : ℕ) (y : ℝ) : ‖q202 n y‖ = (x ^ (-(2 : ℝ)) * w n) * ‖A (z y)‖ := by
    simp only [q202, w, norm_mul, LSeries.norm_term_eq, norm_cpow_eq_rpow_re_of_pos hx, neg_re]
    simp [z, mul_right_comm]
  have hG (n : ℕ) : Integrable (q202 n) := by
    apply (hA.norm.const_mul (x ^ (-(2 : ℝ)) * w n)).mono'
    · by_cases hn : n = 0
      · subst n; simpa [q202, LSeries.term] using (aestronglyMeasurable_const (b := (0 : ℂ)) (μ := (volume : Measure ℝ)))
      · have hz : Continuous z := by dsimp [z]; fun_prop
        have hp : Continuous (fun y : ℝ => (x : ℂ) ^ (-z y)) := hz.neg.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
        have hg : Continuous (fun y : ℝ => A (z y)) := hcont
        have ht : Continuous (fun y => LSeries.term q192 (z y) n) := by
          simp only [LSeries.term_of_ne_zero hn]
          have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          exact continuous_const.div₀ (hz.const_cpow (Or.inl hn')) (fun y => cpow_ne_zero_iff.mpr (Or.inl hn'))
        exact ((hp.fun_mul hg).fun_mul ht).aestronglyMeasurable
    · exact Eventually.of_forall fun y => (hw n y).le
  have hsum : Summable fun n => ∫ y : ℝ, ‖q202 n y‖ := by
    simp_rw [hw, integral_const_mul, mul_assoc]
    exact (((DedekindMellin.q2 K (s := 2) (by norm_num)).norm.mul_right _).mul_left _)
  have hex (y : ℝ) : (x : ℂ) ^ (-z y) • (A (z y) * dedekindZeta K (z y)) = ∑' n, q202 n y := by
    simp only [q202, dedekindZeta, LSeries, ← tsum_mul_left, smul_eq_mul, mul_assoc, q192, q0]
  unfold mellinInv
  change (1 / (2 * Real.pi) : ℝ) • (∫ y : ℝ, (x : ℂ) ^ (-z y) • (A (z y) * dedekindZeta K (z y))) = _
  simp_rw [hex]
  rw [← integral_tsum_of_summable_integral_norm hG hsum, ← tsum_const_smul'']
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n; simp [q202, LSeries.term]
  · rw [if_neg hn]
    have hterm (y : ℝ) : q202 n y = q192 n * ((↑(x * n) : ℂ) ^ (-z y) • A (z y)) := by
      dsimp only [q202]
      rw [LSeries.term_of_ne_zero hn, ofReal_mul, mul_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg _), ofReal_natCast]
      simp only [cpow_neg, smul_eq_mul, div_eq_mul_inv]
      ring
    simp_rw [hterm, integral_const_mul]
    simp [z, q192, Algebra.smul_def, mul_left_comm, mul_assoc]

theorem q38 (K : Type*) [Field K] [NumberField K] {x : ℝ} (hx : 0 < x) :
    let q95 := (Real.sqrt ((discr K).natAbs : ℝ))⁻¹
    kernel K x = ∑' n : ℕ, if n = 0 then 0 else (q0 K n : ℂ) * mellinInv 2 (q34 K) (q95 * x * n) := by
  let d := Real.sqrt ((discr K).natAbs : ℝ)
  let q95 := d⁻¹
  have hd₀ : 0 < ((discr K).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
  have hd : 0 < d := Real.sqrt_pos.mpr hd₀
  have hq : 0 < q95 := inv_pos.mpr hd
  have hc (s : ℂ) : exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) = (q95 : ℂ) ^ (-s) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq.ne'), ← ofReal_log hq.le]
    dsimp only [q95, d]
    rw [Real.log_inv, Real.log_sqrt hd₀.le, ofReal_neg]; congr 1; ring
  have hcomp : q8 K = fun s => 1 * ((q95 : ℂ) ^ (-s) * (q34 K s * dedekindZeta K s)) := by
    funext s; simp only [q8, hc, q34, one_mul, mul_assoc]
  dsimp only
  rw [kernel, hcomp, OMA.R_ERH_extended_riemann_hypothesis_R1_H1_R1_H2_R1.inverse_scaled _ _ hq hx _, one_mul,
    q37 K (q34 K) (q36 K) (q35 K) (mul_pos hq hx)]

end DedekindGeneralExpansion

namespace DedekindSignatureKernel

open Complex NumberField NumberField.InfinitePlace DedekindArchimedeanProduct DedekindGeneralExpansion DedekindMellin
open scoped NumberField

noncomputable def q39 : ℕ → ℕ → ℝ → ℂ
  | r+1, c => product .real (List.replicate r .real ++ List.replicate c .complex)
  | 0, c+1 => product .complex (List.replicate c .complex)
  | 0, 0 => 0

theorem q40 (r c : ℕ) (h : 0 < r + c) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (q39 r c) s ((Gammaℝ s / 2) ^ r * (Gammaℂ s / 2) ^ c) := by
  cases r with
  | succ r =>
    have hm := product_mellin .real (List.replicate r .real ++ List.replicate c .complex) hs
    simpa only [q39, List.map_append, List.map_replicate, List.prod_append, List.prod_replicate, q26,
      pow_succ, mul_right_comm] using hm
  | zero =>
    cases c with
    | zero => omega
    | succ c => simpa only [q39, List.map_replicate, List.prod_replicate, q26, pow_zero, one_mul, pow_succ] using
        product_mellin .complex (List.replicate c .complex) hs

theorem q41 (r c : ℕ) {x : ℝ} (hx : 0 < x) : ContinuousAt (q39 r c) x := by
  cases r with
  | succ r => exact q33 _ _ hx
  | zero => cases c with
    | zero => exact continuousAt_const
    | succ c => exact q33 _ _ hx

variable (K : Type*) [Field K] [NumberField K]

theorem q42 {x : ℝ} (hx : 0 < x) : mellinInv 2 (q34 K) x =
    (2 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K) * q39 (nrRealPlaces K) (nrComplexPlaces K) x := by
  let r := nrRealPlaces K
  let c := nrComplexPlaces K
  let F (x : ℝ) := (2 : ℂ) ^ (r + c) * q39 r c x
  have hp : 0 < r + c := by dsimp only [r, c]; rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]; exact Fintype.card_pos
  have hm {s : ℂ} (hs : 0 < s.re) : HasMellin F s (q34 K s) := by
    have h := q40 r c hp hs
    have he := hasMellin_const_smul h.1 ((2 : ℂ) ^ (r+c))
    have hg : (2 : ℂ) ^ (r+c) * ((Gammaℝ s / 2) ^ r * (Gammaℂ s / 2) ^ c) = q34 K s := by
      change _ = Gammaℝ s ^ r * Gammaℂ s ^ c
      rw [pow_add, div_pow, div_pow]; field_simp
    rw [h.2, smul_eq_mul, hg] at he
    exact he
  have heq (y : ℝ) : mellin F ((2 : ℂ) + y * I) = q34 K (2 + y * I) := (hm (by simp)).2
  have hV : VerticalIntegrable (mellin F) 2 := by
    change MeasureTheory.Integrable (fun y : ℝ => mellin F ((2 : ℂ) + y * I))
    simpa only [VerticalIntegrable, ofReal_ofNat, heq] using q36 K
  have hfc : ContinuousAt F x := continuousAt_const.mul (q41 r c hx)
  change mellinInv 2 (q34 K) x = F x
  rw [← mellinInv_mellin_eq 2 F hx (hm (s := 2) (by norm_num)).1 hV hfc]
  unfold mellinInv
  simp only [ofReal_ofNat, heq]

theorem q43 {x : ℝ} (hx : 0 < x) :
    let q95 := (Real.sqrt ((discr K).natAbs : ℝ))⁻¹
    let r := nrRealPlaces K
    let c := nrComplexPlaces K
    kernel K x = (2 : ℂ) ^ (r+c) * ∑' n : ℕ, if n = 0 then 0 else
      (q0 K n : ℂ) * q39 r c (q95 * x * n) := by
  dsimp only
  rw [q38 K hx, ← tsum_mul_left]
  apply tsum_congr
  intro n
  split_ifs with hn
  · simp
  · have hd : 0 < Real.sqrt ((discr K).natAbs : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K))
    rw [q42 K (mul_pos (mul_pos (inv_pos.mpr hd) hx) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))]
    ring

end DedekindSignatureKernel

namespace DedekindRealUnits

open NumberField NumberField.Units NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone DedekindIdealPlane
open scoped NumberField nonZeroDivisors Classical

variable (K : Type*) [Field K] [NumberField K]

theorem q44 {J : (Ideal (𝓞 K))⁰} (u : (𝓞 K)ˣ) {x : mixedSpace K} (hx : x ∈ q13 K J) :
    u • x ∈ q13 K J := by
  obtain ⟨y, hy, rfl⟩ := (mem_idealLattice K _).mp hx
  apply (mem_idealLattice K _).mpr
  let I := ((FractionalIdeal.mk0 K J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
  refine ⟨(u : 𝓞 K) • y, (I : Submodule (𝓞 K) K).smul_mem (u : 𝓞 K) hy, ?_⟩
  change mixedEmbedding K ((u : K) * y) = _
  rw [unitSMul_smul, map_mul]

end DedekindRealUnits

namespace DedekindUnitVectors

open NumberField NumberField.Units NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone DedekindIdealPlane
open scoped NumberField nonZeroDivisors Classical

variable (K : Type*) [Field K] [NumberField K]

abbrev q45 := Fin (rank K) → ℤ

noncomputable def q46 (k : q45 K) : (𝓞 K)ˣ := ∏ i, fundSystem K i ^ k i

theorem q47 : q46 K 0 = 1 := by simp [q46]

theorem q48 (k : q45 K) : q46 K (-k) = (q46 K k)⁻¹ := by
  simp [q46, Pi.neg_apply, zpow_neg]

theorem q49 (k l : q45 K) : q46 K (k-l) = q46 K k * (q46 K l)⁻¹ := by
  simp only [q46, Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

theorem q50 {k : q45 K} (hk : q46 K k ∈ torsion K) : k = 0 := by
  have h := fun_eq_repr (K := K) (x := q46 K k) (ζ := 1) (f := k) (one_mem _) (by rw [one_mul]; rfl)
  have h0 := fun_eq_repr (K := K) (x := q46 K k) (f := 0) hk (by simp)
  exact h.trans h0.symm

noncomputable def q51 (J : (Ideal (𝓞 K))⁰) :
    q45 K × idealSet K J ≃ {x : q13 K J // x ≠ 0} := by
  let F (p : q45 K × idealSet K J) : {x : q13 K J // x ≠ 0} :=
    ⟨⟨q46 K p.1 • p.2.val, DedekindRealUnits.q44 K _ p.2.prop.2⟩, by
      intro h
      have hh := congrArg (fun z : q13 K J => (z : mixedSpace K)) h
      have hz := (unit_smul_eq_zero (q46 K p.1) p.2.val).mp hh
      exact (norm_pos_of_mem p.2.prop.1).ne' (hz ▸ map_zero _)⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · rintro ⟨k, q192⟩ ⟨l, b⟩ h
    have he : q46 K k • q192.val = q46 K l • b.val := congrArg (fun z : {x : q13 K J // x ≠ 0} => z.1.val) h
    have hd : q46 K (k-l) • q192.val = b.val := by rw [q49, mul_comm, mul_smul, he, inv_smul_smul]
    have ht := (unit_smul_mem_iff_mem_torsion q192.prop.1 _).mp (hd ▸ b.prop.1)
    have hkl : k = l := sub_eq_zero.mp (q50 K ht)
    subst l
    exact Prod.ext rfl (Subtype.ext (by simpa [q47] using hd))
  · intro x
    obtain ⟨y, _, hy⟩ := (mem_idealLattice K _).mp x.1.prop
    have hn : mixedEmbedding.norm x.1.val ≠ 0 := (mixedEmbedding.norm_eq_zero_iff' ⟨y, hy⟩).not.mpr
      (fun h => x.prop (Subtype.ext h))
    obtain ⟨v, hv⟩ := exists_unit_smul_mem hn
    obtain ⟨⟨ζ, k⟩, hk, _⟩ := exist_unique_eq_mul_prod K v
    change v = (ζ : (𝓞 K)ˣ) * q46 K k at hk
    let b := q46 K k • x.1.val
    have hb : b ∈ fundamentalCone K := by
      have h := torsion_smul_mem_of_mem hv ((torsion K).inv_mem ζ.prop)
      simpa only [hk, mul_smul, inv_smul_smul, b] using h
    refine ⟨⟨-k, ⟨b, hb, DedekindRealUnits.q44 K _ x.1.prop⟩⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change q46 K (-k) • (q46 K k • x.1.val) = x.1.val
    rw [q48, inv_smul_smul]

theorem q52 (J : (Ideal (𝓞 K))⁰) (p : q45 K × idealSet K J) :
    ((q51 K J p).val : mixedSpace K) = q46 K p.1 • p.2.val := rfl

end DedekindUnitVectors

namespace DedekindUnitDomain

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem NumberField.InfinitePlace
open MeasureTheory Module DedekindUnitVectors Additive
open scoped NumberField Classical

variable (K : Type*) [Field K] [NumberField K]

noncomputable def q53 : Set (logSpace K) := ZSpan.fundamentalDomain ((basisUnitLattice K).ofZLatticeBasis ℝ _)

theorem q54 : IsAddFundamentalDomain (unitLattice K) (q53 K) volume :=
  ZLattice.isAddFundamentalDomain (basisUnitLattice K) volume

theorem q55 : volume.real (q53 K) = regulator K :=
  (ZLattice.covolume_eq_measure_fundamentalDomain _ _ (q54 K)).symm

noncomputable def q56 : q45 K ≃ unitLattice K := (basisUnitLattice K).equivFun.toEquiv.symm

theorem q57 (k : q45 K) : logEmbedding K (ofMul (q46 K k)) = (q56 K k : logSpace K) := by
  change logEmbedding K (ofMul (∏ i, fundSystem K i ^ k i)) = ↑((basisUnitLattice K).equivFun.symm k)
  simp only [ofMul_prod, ofMul_zpow, map_sum, map_zsmul, logEmbedding_fundSystem,
    Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower]

theorem q58 (q193 : logSpace K → ℂ) (hf : Integrable q193) :
    (∫ y : logSpace K, q193 y) = ∑' k : q45 K, ∫ y in q53 K, q193 (y + logEmbedding K (ofMul (q46 K k))) := by
  let : MeasurableVAdd (unitLattice K) (logSpace K) := (inferInstance : MeasurableVAdd (unitLattice K).toAddSubgroup (logSpace K))
  let : VAddInvariantMeasure (unitLattice K) (logSpace K) volume := (inferInstance : VAddInvariantMeasure (unitLattice K).toAddSubgroup (logSpace K) volume)
  rw [(q54 K).integral_eq_tsum'' q193 hf, ← (q56 K).tsum_eq]
  apply tsum_congr
  intro k
  rw [q57]
  apply setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet _)
  intro y _
  exact congrArg q193 (add_comm _ _)

noncomputable def q59 (y : logSpace K) (w : InfinitePlace K) : ℝ :=
  if h : w = w₀ then -∑ v, y v else y ⟨w, h⟩

theorem q60 (y : logSpace K) : ∑ w, q59 K y w = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
  have he (w : {w : InfinitePlace K // w ≠ w₀}) : q59 K y w.val = y w := by simp only [q59, dif_neg w.prop]
  have hb : q59 K y w₀ = -∑ v, y v := dif_pos rfl
  rw [hb, Finset.sum_congr rfl (fun i _ => he i), neg_add_cancel]

theorem q61 (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    q59 K (logEmbedding K (ofMul u)) w = (mult w : ℝ) * Real.log (w (u : K)) := by
  by_cases hw : w = w₀
  · subst w
    rw [q59, dif_pos rfl, sum_logEmbedding_component, neg_mul, neg_neg]
  · simp [q59, hw, logEmbedding_component]

end DedekindUnitDomain

namespace DedekindUnitGaussian

open NumberField NumberField.Units NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding DedekindUnitDomain DedekindUnitVectors MeasureTheory Additive
open scoped NumberField nonZeroDivisors Classical

variable (K : Type*) [Field K] [NumberField K]

noncomputable def q62 (y : logSpace K) (w : InfinitePlace K) : ℝ := Real.exp (q59 K y w / mult w)

theorem q63 (y z : logSpace K) (w : InfinitePlace K) : q59 K (y+z) w = q59 K y w + q59 K z w := by
  by_cases h : w = w₀ <;> simp [q59, h, Finset.sum_add_distrib, add_comm]

theorem q64 (y : logSpace K) : ∏ w, (q62 K y w) ^ mult w = 1 := by
  have he (w : InfinitePlace K) : (q62 K y w) ^ mult w = Real.exp (q59 K y w) := by
    rw [q62, ← Real.exp_nat_mul]; congr 1; field_simp [mult_coe_ne_zero]
  simp_rw [he, ← Real.exp_sum, q60, Real.exp_zero]

theorem q65 (u : (𝓞 K)ˣ) (y : logSpace K) (w : InfinitePlace K) :
    q62 K (y + logEmbedding K (ofMul u)) w = q62 K y w * w (u : K) := by
  rw [q62, q63, add_div, Real.exp_add, q61,
    mul_div_cancel_left₀ _ mult_coe_ne_zero, Real.exp_log (pos_at_place u w)]
  rfl

noncomputable def q66 (t : ℝ) (q192 : mixedSpace K) (y : logSpace K) : ℂ :=
  Real.exp (-(Real.pi * t) * ∑ w : InfinitePlace K, (mult w : ℝ) * (q62 K y w * normAtPlace w q192) ^ 2)

theorem q67 (u : (𝓞 K)ˣ) (q192 : mixedSpace K) (t : ℝ) (y : logSpace K) :
    q66 K t (u • q192) y = q66 K t q192 (y + logEmbedding K (ofMul u)) := by
  simp only [q66, q65, unitSMul_smul, map_mul, normAtPlace_apply, mul_assoc]

theorem q68 (q192 : mixedSpace K) (t : ℝ) (hI : Integrable (q66 K t q192)) :
    (∑' k : q45 K, ∫ y in q53 K, q66 K t (q46 K k • q192) y) = ∫ y, q66 K t q192 y := by
  rw [q58 K _ hI]; simp_rw [q67]

end DedekindUnitGaussian

namespace DedekindRadialOrbit

open NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding
open DedekindUnitDomain DedekindUnitGaussian MeasureTheory
open scoped NumberField Classical

variable (K : Type*) [Field K] [NumberField K]

theorem q69 (b : InfinitePlace K → ℝ) (hb : ∑ w, b w = 0) (w : InfinitePlace K) :
    q59 K (fun v => b v.val) w = b w := by
  by_cases hw : w = w₀
  · subst w
    rw [q59, dif_pos rfl]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hb
    linarith
  · simp only [q59, dif_neg hw]

noncomputable def q70 (q192 : mixedSpace K) : ℝ := Real.exp (Real.log (mixedEmbedding.norm q192) / Module.finrank ℚ K)

theorem q71 (q192 : mixedSpace K) (ha : mixedEmbedding.norm q192 ≠ 0) (w : InfinitePlace K) :
    normAtPlace w q192 = q70 K q192 * q62 K (logMap q192) w := by
  let n : ℝ := Module.finrank ℚ K
  let L := Real.log (mixedEmbedding.norm q192)
  let b (v : InfinitePlace K) := (mult v : ℝ) * (Real.log (normAtPlace v q192) - L / n)
  have hn : n ≠ 0 := by dsimp only [n]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hmul : ∑ v : InfinitePlace K, (mult v : ℝ) = n := by dsimp only [n]; exact_mod_cast (sum_mult_eq (K := K))
  have hlog : ∑ v : InfinitePlace K, (mult v : ℝ) * Real.log (normAtPlace v q192) = L := by
    simp only [L, mixedEmbedding.norm_apply, Real.log_prod (fun i _ => pow_ne_zero _ (mixedEmbedding.norm_ne_zero_iff.mp ha i)), Real.log_pow]
  have hb : ∑ v, b v = 0 := by
    simp only [b, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlog, hmul]
    field_simp; ring
  have he : logMap q192 = fun v => b v.val := by ext v; simp only [logMap_apply, b, L, n, div_eq_mul_inv]
  rw [q70, q62, he, q69 K b hb, ← Real.exp_add]
  change normAtPlace w q192 = Real.exp (L/n + ((mult w : ℝ) * (Real.log (normAtPlace w q192) - L/n)) / mult w)
  rw [mul_div_cancel_left₀ _ mult_coe_ne_zero, add_sub_cancel, Real.exp_log]
  exact lt_of_le_of_ne (normAtPlace_nonneg w q192) (mixedEmbedding.norm_ne_zero_iff.mp ha w).symm

theorem q72 (q192 : mixedSpace K) (ha : mixedEmbedding.norm q192 ≠ 0) (t : ℝ) (y : logSpace K) :
    q66 K t q192 y = q66 K (t * q70 K q192 ^ 2) 1 (y + logMap q192) := by
  have hd (w : InfinitePlace K) : q62 K (y + logMap q192) w = q62 K y w * q62 K (logMap q192) w := by
    rw [q62, q63, add_div, Real.exp_add]; rfl
  have he (w : InfinitePlace K) : (mult w : ℝ) * (q62 K y w * normAtPlace w q192) ^ 2 =
      (q70 K q192)^2 * ((mult w : ℝ) * (q62 K (y+logMap q192) w)^2) := by
    rw [q71 K q192 ha w, hd]; ring
  simp only [q66, he, ← Finset.mul_sum, map_one, mul_one]
  congr 2; ring

theorem q73 (q192 : mixedSpace K) (ha : mixedEmbedding.norm q192 ≠ 0) (t : ℝ) :
    (∫ y, q66 K t q192 y) = ∫ y, q66 K (t * q70 K q192 ^ 2) 1 y := by
  simp_rw [q72 K q192 ha t]
  exact integral_add_right_eq_self _ _

end DedekindRadialOrbit

namespace DedekindOrbitIntegrable

open Set NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding
open DedekindUnitDomain DedekindUnitGaussian DedekindRadialOrbit DedekindUnitVectors MeasureTheory
open scoped NumberField Classical

theorem q74 {b : ℝ} (hb : 0 < b) : Integrable (fun x : ℝ => Real.exp (-b * |x|)) := by
  rw [← integrableOn_univ, ← (Iic_union_Ioi (a := (0 : ℝ))), integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_Iic hb 0).congr_fun _ measurableSet_Iic
    intro x hx; simp [abs_of_nonpos (mem_Iic.mp hx)]
  · apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0).congr_fun _ measurableSet_Ioi
    intro x hx; simp [abs_of_pos (mem_Ioi.mp hx)]

variable (K : Type*) [Field K] [NumberField K]

theorem q75 (y : logSpace K) :
    ∑ v, |y v| ≤ ∑ w : InfinitePlace K, (mult w : ℝ) * (q62 K y w) ^ 2 := by
  let z := q59 K y
  have hc (w : InfinitePlace K) : |z w| + z w ≤ (mult w : ℝ) * (q62 K y w) ^ 2 := by
    rcases le_total 0 (z w) with hp | hn
    · rw [abs_of_nonneg hp]
      let m : ℝ := mult w
      have hm : m ≠ 0 := mult_coe_ne_zero
      have he : 2 * (z w / m) ≤ Real.exp (2 * (z w / m)) := by linarith [Real.add_one_le_exp (2 * (z w / m))]
      have hp' := mul_le_mul_of_nonneg_left he (show 0 ≤ m from Nat.cast_nonneg _)
      change z w + z w ≤ m * (Real.exp (z w / m)) ^ 2
      rw [pow_two, ← Real.exp_add, show z w / m + z w / m = 2 * (z w / m) by ring]
      exact (show z w + z w = m * (2 * (z w / m)) by field_simp; ring).le.trans hp'
    · rw [abs_of_nonpos hn, neg_add_cancel]; positivity
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hc w)
  rw [Finset.sum_add_distrib, show ∑ w, z w = 0 from q60 K y, add_zero] at hs
  apply le_trans _ hs
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun w => |z w|) w₀]
  have he (v : {w : InfinitePlace K // w ≠ w₀}) : |z v.val| = |y v| := by simp only [z, q59, dif_neg v.prop]
  rw [Finset.sum_congr rfl (fun v _ => he v)]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem q76 (w : InfinitePlace K) : Continuous (fun y : logSpace K => q59 K y w) := by
  by_cases h : w = w₀
  · simp only [q59, dif_pos h]
    exact (continuous_finsetSum _ (fun i _ => continuous_apply i)).neg
  · simp only [q59, dif_neg h]
    exact continuous_apply _

theorem q77 (t : ℝ) (q192 : mixedSpace K) : Continuous (q66 K t q192) := by
  have hd (w : InfinitePlace K) : Continuous (fun y : logSpace K => q62 K y w) :=
    ((q76 K w).div_const _).rexp
  apply Complex.continuous_ofReal.comp
  apply Real.continuous_exp.comp
  apply continuous_const.mul
  exact continuous_finsetSum _ (fun w _ => continuous_const.mul (((hd w).mul continuous_const).pow 2))

theorem q78 {t : ℝ} (ht : 0 < t) : Integrable (q66 K t 1) := by
  let b := Real.pi * t
  have hb : 0 < b := mul_pos Real.pi_pos ht
  have hdom : Integrable (fun y : logSpace K => ∏ v, Real.exp (-b * |y v|)) :=
    Integrable.fintype_prod (μ := fun _ : {w : InfinitePlace K // w ≠ w₀} => (volume : Measure ℝ))
      (f := fun _ v => Real.exp (-b * |v|)) (fun _ => q74 hb)
  apply hdom.mono' (q77 K t 1).aestronglyMeasurable
  filter_upwards with y
  simp only [q66, map_one, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (q75 K y) (neg_nonpos.mpr hb.le)

theorem q79 {q192 : mixedSpace K} (ha : mixedEmbedding.norm q192 ≠ 0) {t : ℝ} (ht : 0 < t) :
    Integrable (q66 K t q192) := by
  have hr : 0 < q70 K q192 := Real.exp_pos _
  have h := (q78 K (mul_pos ht (sq_pos_of_pos hr))).comp_add_right (logMap q192)
  exact h.congr (.of_forall (fun y => (q72 K q192 ha t y).symm))

theorem q80 {q192 : mixedSpace K} (ha : mixedEmbedding.norm q192 ≠ 0) {t : ℝ} (ht : 0 < t) :
    (∑' k : q45 K, ∫ y in q53 K, q66 K t (q46 K k • q192) y) =
      ∫ y, q66 K (t * q70 K q192 ^ 2) 1 y :=
  (q68 K q192 t (q79 K ha ht)).trans (q73 K q192 ha t)

end DedekindOrbitIntegrable

namespace DedekindHyperplaneMellin

open Complex Set MeasureTheory DedekindRealMellin DedekindArchimedeanProduct
open scoped Classical Topology

variable {ι : Type*} [Fintype ι]

noncomputable def q81 (k₀ : PlaceKind) (k : ι → PlaceKind) (x : ℝ) : ℂ :=
  ∫ y : ι → ℝ, q25 k₀ (Real.exp (Real.log x - ∑ i, y i)) *
    ∏ i, q25 (k i) (Real.exp (y i))

private theorem q82 (s : ℂ) (k : PlaceKind) : Continuous (q20 s (q25 k)) := by
  cases k <;> unfold q20 <;> simp only [q25, q17, q23] <;> fun_prop

private theorem q83 (k₀ : PlaceKind) (k : ι → PlaceKind) (s : ℂ) (v : ℝ) :
    q20 s (q81 k₀ k) v = ∫ y : ι → ℝ, q20 s (q25 k₀) (v - ∑ i, y i) *
      ∏ i, q20 s (q25 (k i)) (y i) := by
  simp only [q20, q81, Real.log_exp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, mul_mul_mul_comm, ← Complex.exp_add]
  simp only [← Finset.mul_sum, ofReal_sub, ofReal_sum]
  rw [← mul_add, sub_add_cancel]

theorem q84 (k₀ : PlaceKind) (k : ι → PlaceKind) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (q81 k₀ k) s ((q26 k₀ s / 2) * ∏ i, (q26 (k i) s / 2)) := by
  let F := q20 s (q25 k₀)
  let q202 (y : ι → ℝ) := ∏ i, q20 s (q25 (k i)) (y i)
  let H (v : ℝ) (y : ι → ℝ) := F (v - ∑ i, y i) * q202 y
  have hF := (q16 _ _ _).mp (local_mellin k₀ hs)
  have hG (i : ι) := (q16 _ _ _).mp (local_mellin (k i) hs)
  have hiF : Integrable F := hF.1
  have hiG : Integrable q202 := Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
    (f := fun i => q20 s (q25 (k i))) (fun i => (hG i).1)
  have hcG : Continuous q202 := continuous_finsetProd _ (fun i _ => (q82 s (k i)).comp (continuous_apply i))
  have hcont : Continuous (Function.uncurry H) :=
    ((q82 s k₀).comp (continuous_fst.sub (continuous_finsetSum _ (fun i _ => (continuous_apply i).comp continuous_snd)))).mul (hcG.comp continuous_snd)
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    apply (integrable_prod_iff' hcont.aestronglyMeasurable).mpr
    constructor
    · exact .of_forall fun y => by simpa only [H, Function.uncurry_apply_pair, sub_eq_add_neg] using
        (hiF.comp_add_right (-∑ i, y i)).mul_const (q202 y)
    · change Integrable (fun y => ∫ v : ℝ, ‖F (v - ∑ i, y i) * q202 y‖)
      have ht (y : ι → ℝ) : (∫ v : ℝ, ‖F (v - ∑ i, y i)‖) = ∫ v, ‖F v‖ :=
        integral_add_right_eq_self (fun v => ‖F v‖) (-∑ i, y i)
      simp only [norm_mul, integral_mul_const, ht]
      exact hiG.norm.const_mul _
  rw [q16]
  change Integrable (q20 s (q81 k₀ k)) ∧ (∫ v, q20 s (q81 k₀ k) v) = _
  simp_rw [funext (q83 k₀ k s)]
  refine ⟨hi.integral_prod_left, ?_⟩
  change (∫ v, ∫ y, H v y) = _
  rw [integral_integral_swap hi]
  simp only [H, integral_mul_const, sub_eq_add_neg, integral_add_right_eq_self, integral_const_mul]
  change (∫ v, F v) * (∫ y : ι → ℝ, ∏ i, q20 s (q25 (k i)) (y i)) = _
  rw [show (∫ v, F v) = q26 k₀ s / 2 from hF.2, integral_fintype_prod_volume_eq_prod]
  exact congrArg (_ * ·) (Finset.prod_congr rfl (fun i _ => (hG i).2))

theorem q85 (k₀ : PlaceKind) (k : ι → PlaceKind) : Continuous (q20 2 (q81 k₀ k)) := by
  let F := q20 2 (q25 k₀)
  let q202 (y : ι → ℝ) := ∏ i, q20 2 (q25 (k i)) (y i)
  have hcG : Continuous q202 := continuous_finsetProd _ (fun i _ => (q82 2 (k i)).comp (continuous_apply i))
  have hiG : Integrable q202 := Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
    (f := fun i => q20 2 (q25 (k i))) (fun i => ((q16 _ _ _).mp (local_mellin (k i) (s := 2) (by norm_num))).1)
  obtain ⟨B, hB⟩ := q31 k₀
  rw [funext (q83 k₀ k 2)]
  apply continuous_of_dominated (bound := fun y => B * ‖q202 y‖)
  · intro v
    exact (((q82 2 k₀).comp (continuous_const.sub (continuous_finsetSum _ (fun i _ => continuous_apply i)))).mul hcG).aestronglyMeasurable
  · intro v; exact .of_forall fun y => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB (mem_range_self _)) (norm_nonneg _)
  · exact hiG.norm.const_mul B
  · exact .of_forall fun y => ((q82 2 k₀).comp (continuous_id.sub continuous_const)).mul continuous_const

theorem q86 (k₀ : PlaceKind) (k : ι → PlaceKind) {x : ℝ} (hx : 0 < x) : ContinuousAt (q81 k₀ k) x := by
  let F := q81 k₀ k
  have he : F =ᶠ[nhds x] (fun t : ℝ => exp (-(2 * (Real.log t : ℂ))) * q20 2 F (Real.log t)) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    simp only [q20, Real.exp_log ht, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  apply ContinuousAt.congr_of_eventuallyEq _ he
  exact (by fun_prop : ContinuousAt (fun t : ℝ => exp (-(2 * (Real.log t : ℂ)))) x).mul
    ((q85 k₀ k).continuousAt.comp (Real.continuousAt_log hx.ne'))

end DedekindHyperplaneMellin

namespace DedekindOrbitProfile

open Complex NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone MeasureTheory
open DedekindArchimedeanProduct DedekindHyperplaneMellin DedekindSignatureKernel
open DedekindUnitDomain DedekindUnitGaussian DedekindRadialOrbit DedekindOrbitIntegrable
open scoped Classical NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

noncomputable def q87 (w : InfinitePlace K) : PlaceKind := if IsReal w then .real else .complex

omit [NumberField K] in
private theorem q88 (w : InfinitePlace K) (v : ℝ) : q25 (q87 w) (Real.exp v) =
    (Real.exp (-(Real.pi * mult w) * Real.exp (v / mult w) ^ 2) : ℂ) := by
  by_cases h : IsReal w
  · simp [q87, h, mult, q25, DedekindRealMellin.q17]
  · simp only [q87, if_neg h, mult, q25, q23, Nat.cast_ofNat,
      pow_two, ← Real.exp_add, add_halves, mul_comm Real.pi (2 : ℝ), neg_mul]

variable (K)

noncomputable abbrev q89 := q81 (q87 (w₀ : InfinitePlace K)) (fun v : {w : InfinitePlace K // w ≠ w₀} => q87 v.val)

theorem q90 {x : ℝ} (hx : 0 < x) : q89 K x = q39 (nrRealPlaces K) (nrComplexPlaces K) x := by
  let M : ℂ := 2 ^ (nrRealPlaces K + nrComplexPlaces K)
  let F (x : ℝ) := M * q89 K x
  have hm {s : ℂ} (hs : 0 < s.re) : HasMellin F s (DedekindGeneralExpansion.q34 K s) := by
    let g (w : InfinitePlace K) := q26 (q87 w) s / 2
    have hg : ∏ w, g w = (Gammaℝ s / 2) ^ nrRealPlaces K * (Gammaℂ s / 2) ^ nrComplexPlaces K := by
      rw [prod_eq_prod_mul_prod]
      have hr (w : {w : InfinitePlace K // IsReal w}) : g w.val = Gammaℝ s / 2 := by simp [g, q87, w.prop, q26]
      have hc (w : {w : InfinitePlace K // IsComplex w}) : g w.val = Gammaℂ s / 2 := by simp [g, q87, not_isReal_iff_isComplex.mpr w.prop, q26]
      simp only [hr, hc, Finset.prod_const, Finset.card_univ, nrRealPlaces, nrComplexPlaces]
    have hs₀ := q84 (q87 (w₀ : InfinitePlace K)) (fun v : {w : InfinitePlace K // w ≠ w₀} => q87 v.val) hs
    change HasMellin (q89 K) s (g w₀ * ∏ v : {w : InfinitePlace K // w ≠ w₀}, g v.val) at hs₀
    rw [← Fintype.prod_eq_mul_prod_subtype_ne g w₀, hg] at hs₀
    have he := hasMellin_const_smul hs₀.1 M
    rw [hs₀.2, smul_eq_mul] at he
    have hval : M * ((Gammaℝ s / 2) ^ nrRealPlaces K * (Gammaℂ s / 2) ^ nrComplexPlaces K) = DedekindGeneralExpansion.q34 K s := by
      dsimp only [M, DedekindGeneralExpansion.q34]; rw [pow_add, div_pow, div_pow]; field_simp
    simpa only [F, smul_eq_mul, hval] using he
  have heq (y : ℝ) : mellin F ((2 : ℂ) + y * I) = DedekindGeneralExpansion.q34 K (2 + y * I) := (hm (by simp)).2
  have hV : VerticalIntegrable (mellin F) 2 := by
    change Integrable (fun y : ℝ => mellin F ((2 : ℂ) + y * I))
    simpa only [VerticalIntegrable, ofReal_ofNat, heq] using DedekindGeneralExpansion.q36 K
  have hinv : mellinInv 2 (DedekindGeneralExpansion.q34 K) x = F x := by
    rw [← mellinInv_mellin_eq 2 F hx (hm (s := 2) (by norm_num)).1 hV
      (continuousAt_const.mul (q86 _ _ hx))]
    unfold mellinInv; simp only [ofReal_ofNat, heq]
  rw [q42 K hx] at hinv
  exact (mul_left_cancel₀ (show M ≠ 0 from pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)) hinv).symm

theorem q91 {z : ℝ} (hz : 0 < z) :
    (∫ y, q66 K (z ^ ((2 : ℝ) / Module.finrank ℚ K)) 1 y) = q39 (nrRealPlaces K) (nrComplexPlaces K) z := by
  let d : ℝ := Module.finrank ℚ K
  let L := Real.log z / d
  let b (w : InfinitePlace K) := (mult w : ℝ) * L
  let shift : logSpace K := fun v => b v.val
  have hd : d ≠ 0 := by dsimp [d]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hb : ∑ w, b w = Real.log z := by
    dsimp only [b, L]; rw [← Finset.sum_mul, show ∑ w : InfinitePlace K, (mult w : ℝ) = d by dsimp only [d]; exact_mod_cast (sum_mult_eq (K := K))]
    field_simp
  have hsq : Real.exp L ^ 2 = z ^ ((2 : ℝ) / d) := by
    rw [Real.rpow_def_of_pos hz, pow_two, ← Real.exp_add]; congr 1; dsimp only [L]; ring
  let U (y : logSpace K) (w : InfinitePlace K) := q59 K y w + b w
  have hU (y : logSpace K) (v : {w : InfinitePlace K // w ≠ w₀}) : U y v.val = (y + shift) v := by
    simp only [U, q59, dif_neg v.prop, Pi.add_apply, shift]
  have h₀ (y : logSpace K) : U y w₀ = Real.log z - ∑ v, (y + shift) v := by
    have hsum : ∑ w, U y w = Real.log z := by simp only [U, Finset.sum_add_distrib, q60, zero_add, hb]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hsum
    simp only [hU] at hsum; linarith
  let A (y : logSpace K) := q25 (q87 (w₀ : InfinitePlace K)) (Real.exp (Real.log z - ∑ v, y v)) *
    ∏ v, q25 (q87 v.val) (Real.exp (y v))
  have hprod (y : logSpace K) : ∏ w, q25 (q87 w) (Real.exp (U y w)) = A (y + shift) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ w₀]; simp only [A, h₀, hU]
  have hv (y : logSpace K) (w : InfinitePlace K) : Real.exp (U y w / mult w) = q62 K y w * Real.exp L := by
    simp only [U, b, add_div, mul_div_cancel_left₀ _ mult_coe_ne_zero, Real.exp_add, q62]
  have he (y : logSpace K) : q66 K (z ^ ((2 : ℝ) / d)) 1 y = A (y + shift) := by
    rw [← hprod]
    simp only [q66, map_one, mul_one, q88, hv, mul_pow, ← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2
    simp_rw [show ∀ w : InfinitePlace K, -(Real.pi * mult w) * (q62 K y w ^ 2 * Real.exp L ^ 2) =
      -(Real.pi * (z ^ ((2 : ℝ) / d))) * (mult w * q62 K y w ^ 2) by intro w; rw [hsq]; ring]
    rw [Finset.mul_sum]
  rw [← q90 K hz]
  change (∫ y, q66 K (z ^ ((2 : ℝ) / d)) 1 y) = ∫ y, A y
  simp_rw [he]; exact integral_add_right_eq_self A shift

theorem q92 {T : ℝ} (hT : 0 < T) (q192 : mixedSpace K) (ha : 0 < mixedEmbedding.norm q192) :
    (∑' k : DedekindUnitVectors.q45 K, ∫ y in q53 K,
      q66 K (T ^ ((2 : ℝ) / Module.finrank ℚ K)) (DedekindUnitVectors.q46 K k • q192) y) =
    q39 (nrRealPlaces K) (nrComplexPlaces K) (T * mixedEmbedding.norm q192) := by
  have hrad : q70 K q192 ^ 2 = mixedEmbedding.norm q192 ^ ((2 : ℝ) / Module.finrank ℚ K) := by
    rw [q70, pow_two, ← Real.exp_add, Real.rpow_def_of_pos ha]; congr 1; ring
  rw [q80 K ha.ne' (Real.rpow_pos_of_pos hT _), hrad, ← Real.mul_rpow hT.le ha.le]
  exact q91 K (mul_pos hT ha)

end DedekindOrbitProfile

namespace DedekindGeneralTheta

open NumberField NumberField.Units NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open DedekindIdealPlane DedekindIdealClasses DedekindSignatureKernel DedekindMellin
open scoped NumberField nonZeroDivisors Classical

variable (K : Type*) [Field K] [NumberField K]

noncomputable def q93 (C : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ := (ClassGroup.mk0_surjective C⁻¹).choose

theorem q94 (C : ClassGroup (𝓞 K)) : ClassGroup.mk0 (q93 K C) = C⁻¹ := (ClassGroup.mk0_surjective C⁻¹).choose_spec

noncomputable def q95 := (Real.sqrt ((discr K).natAbs : ℝ))⁻¹

noncomputable def q96 (C : ClassGroup (𝓞 K)) (t : ℝ) : ℂ :=
  let J := q93 K C
  let s := (q95 K * t / Ideal.absNorm (J : Ideal (𝓞 K))) ^ ((2 : ℝ) / Module.finrank ℚ K)
  ∫ y in DedekindUnitDomain.q53 K, ∑' q192 : q13 K J, DedekindUnitGaussian.q66 K s q192.val y

def q97 : Prop := ∀ C : ClassGroup (𝓞 K), ∀ t : ℝ, 0 < t →
  HasSum (fun n : ℕ => (Nat.card (q9 K C n) * torsionOrder K : ℕ) *
    q39 (nrRealPlaces K) (nrComplexPlaces K) (q95 K * t * n)) (q96 K C t - (regulator K : ℂ))

theorem q98 (hu : q97 K) {t : ℝ} (ht : 0 < t) :
    let M := (2 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K)
    let c : ℂ := ((2 : ℝ) ^ (nrRealPlaces K + nrComplexPlaces K) * regulator K * classNumber K / torsionOrder K : ℝ)
    kernel K t + c = M / (torsionOrder K : ℂ) * ∑ C, q96 K C t := by
  let M := (2 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K)
  let W : ℂ := torsionOrder K
  let R : ℂ := regulator K
  let b (n : ℕ) : ℂ := if n = 0 then 0 else (q0 K n : ℂ) * q39 (nrRealPlaces K) (nrComplexPlaces K) (q95 K * t * n)
  have hs : HasSum (fun n => W * b n) (∑ C, (q96 K C t - R)) := by
    apply (hasSum_sum fun C _ => hu C t ht).congr_fun
    intro n
    simp only [b, ← Finset.sum_mul, ← Nat.cast_sum, ← Finset.sum_mul]
    by_cases hn : n = 0
    · subst n
      have h0 (C : ClassGroup (𝓞 K)) : Nat.card (q9 K C 0) = 0 := by
        let : IsEmpty (q9 K C 0) := ⟨fun I => (Ideal.absNorm_pos_of_nonZeroDivisors I.val).ne' I.prop.1⟩
        simp
      simp [h0]
    · rw [if_neg hn, ← q12 K hn, Nat.cast_mul]; dsimp only [W]; ring
  have htot := hs.tsum_eq
  rw [tsum_mul_left, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
  have hA : ∑ C, q96 K C t = W * (∑' n, b n) + (classNumber K : ℂ) * R := (eq_sub_iff_add_eq.mp htot).symm
  have hw : W ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have hk : kernel K t = M * ∑' n, b n := q43 K ht
  dsimp only
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  rw [hk, hA]
  change M * _ + M * R * (classNumber K : ℂ) / W = M / W * _
  field_simp

end DedekindGeneralTheta

namespace DedekindLatticeGaussian

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding DedekindUnitDomain DedekindUnitGaussian DedekindIdealPlane
open scoped NumberField nonZeroDivisors Classical

theorem q99 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {b : ℝ} (hb : 0 < b) : Summable (fun x : L => Real.exp (-b * ‖x‖ ^ 2)) := by
  let m := Module.finrank ℤ L + 1
  let r : ℝ := -((2 * m : ℕ) : ℝ)
  have hr : r < -(Module.finrank ℤ L : ℝ) := by dsimp [r, m]; push_cast; linarith
  apply Summable.of_norm_bounded_eventually ((ZLattice.summable_norm_rpow L r hr).mul_left ((m.factorial : ℝ) / b ^ m))
  filter_upwards [Filter.eventually_cofinite_ne (0 : L)] with x hx
  have hX : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hF : 0 < (m.factorial : ℝ) := by positivity
  have h := Real.pow_div_factorial_le_exp (b * ‖x‖ ^ 2) (mul_nonneg hb.le (sq_nonneg ‖x‖)) m
  have hrx : ‖x‖ ^ r = (‖x‖ ^ (2 * m))⁻¹ := by dsimp only [r]; rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, hrx, neg_mul, Real.exp_neg]
  rw [mul_pow, ← pow_mul] at h
  calc (Real.exp (b * ‖x‖ ^ 2))⁻¹ ≤ (b ^ m * ‖x‖ ^ (2 * m) / (m.factorial : ℝ))⁻¹ := by
         simpa only [one_div] using one_div_le_one_div_of_le (div_pos (mul_pos (pow_pos hb _) (pow_pos hX _)) hF) h
       _ = (m.factorial : ℝ) / b ^ m * (‖x‖ ^ (2 * m))⁻¹ := by rw [inv_div, ← div_eq_mul_inv, div_div]

variable (K : Type*) [Field K] [NumberField K]

theorem q100 : Bornology.IsBounded (q53 K) := ZSpan.fundamentalDomain_isBounded _

theorem q101 : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ q53 K, ∀ w, c ≤ q62 K y w := by
  have h0 : (0 : logSpace K) ∈ q53 K := by simp [q53, ZSpan.fundamentalDomain]
  have hC := (q100 K).isCompact_closure
  have hw (w : InfinitePlace K) : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ q53 K, c ≤ q62 K y w := by
    have hd : Continuous (fun y : logSpace K => q62 K y w) :=
      ((DedekindOrbitIntegrable.q76 K w).div_const _).rexp
    obtain ⟨q192, _, ha⟩ := hC.exists_isMinOn ⟨_, subset_closure h0⟩ hd.continuousOn
    exact ⟨_, Real.exp_pos _, fun y hy => isMinOn_iff.mp ha y (subset_closure hy)⟩
  choose c hc hle using hw
  obtain ⟨v, _, hv⟩ := Finset.univ.exists_min_image c Finset.univ_nonempty
  exact ⟨c v, hc v, fun y hy w => (hv w (Finset.mem_univ _)).trans (hle w y hy)⟩

theorem q102 {c : ℝ} (hc : 0 < c) (y : logSpace K) (hy : ∀ w, c ≤ q62 K y w)
    (q192 : mixedSpace K) : c ^ 2 * ‖q192‖ ^ 2 ≤
      ∑ w : InfinitePlace K, (mult w : ℝ) * (q62 K y w * normAtPlace w q192) ^ 2 := by
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun w : InfinitePlace K => normAtPlace w q192)
  rw [norm_eq_sup'_normAtPlace, hw, ← mul_pow]
  have h := mul_le_mul_of_nonneg_right (hy w) (normAtPlace_nonneg w q192)
  calc _ ≤ (q62 K y w * normAtPlace w q192) ^ 2 := pow_le_pow_left₀ (mul_nonneg hc.le (normAtPlace_nonneg w q192)) h 2
       _ ≤ (mult w : ℝ) * _ := le_mul_of_one_le_left (sq_nonneg _) one_le_mult
       _ ≤ _ := Finset.single_le_sum (fun v _ => mul_nonneg (Nat.cast_nonneg (mult v)) (sq_nonneg (q62 K y v * normAtPlace v q192))) (Finset.mem_univ w)

theorem q103 (J : (Ideal (𝓞 K))⁰) {s : ℝ} (hs : 0 < s) :
    ∃ B : q13 K J → ℝ, Summable B ∧ ∀ x : q13 K J, ∀ y ∈ q53 K, ‖q66 K s x.val y‖ ≤ B x := by
  obtain ⟨c, hc, hle⟩ := q101 K
  let b := Real.pi * s * c ^ 2
  refine ⟨fun x => Real.exp (-b * ‖x‖ ^ 2), q99 _ (mul_pos (mul_pos Real.pi_pos hs) (sq_pos_of_pos hc)), ?_⟩
  intro x y hy
  simp only [q66, Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  calc _ ≤ -(Real.pi * s) * (c ^ 2 * ‖x.val‖ ^ 2) := mul_le_mul_of_nonpos_left (q102 K hc y (hle y hy) _) (neg_nonpos.mpr (mul_pos Real.pi_pos hs).le)
       _ = _ := by change _ = -((Real.pi * s) * c ^ 2) * ‖x.val‖ ^ 2; ring

end DedekindLatticeGaussian

namespace DedekindClassUnfold

open MeasureTheory NumberField NumberField.Units NumberField.InfinitePlace NumberField.mixedEmbedding
open NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding.fundamentalCone
open DedekindUnitDomain DedekindUnitGaussian DedekindIdealPlane DedekindUnitVectors
open DedekindGeneralTheta DedekindIdealClasses DedekindSignatureKernel
open scoped NumberField nonZeroDivisors Classical

variable (K : Type*) [Field K] [NumberField K]

theorem q104 (J : (Ideal (𝓞 K))⁰) {s : ℝ} (hs : 0 < s) :
    HasSum (fun x : q13 K J => ∫ y in q53 K, q66 K s x.val y)
      (∫ y in q53 K, ∑' x : q13 K J, q66 K s x.val y) := by
  obtain ⟨B, hB, hb⟩ := DedekindLatticeGaussian.q103 K J hs
  have hD : MeasurableSet (q53 K) := ZSpan.fundamentalDomain_measurableSet _
  have hV : volume (q53 K) ≠ ⊤ := ((DedekindLatticeGaussian.q100 K).measure_lt_top).ne
  apply hasSum_integral_of_dominated_convergence (fun x _ => B x)
  · intro x; exact (DedekindOrbitIntegrable.q77 K s _).aestronglyMeasurable
  · intro x; filter_upwards [ae_restrict_mem hD] with y hy using hb x y hy
  · exact .of_forall fun _ => hB
  · exact integrableOn_const hV
  · filter_upwards [ae_restrict_mem hD] with y hy
    exact (hB.of_norm_bounded fun x => hb x y hy).hasSum

theorem q105 (J : (Ideal (𝓞 K))⁰) {s : ℝ} (hs : 0 < s) :
    HasSum (fun q192 : idealSet K J => ∑' k : q45 K, ∫ y in q53 K, q66 K s (q46 K k • q192.val) y)
      ((∫ y in q53 K, ∑' x : q13 K J, q66 K s x.val y) - (regulator K : ℂ)) := by
  classical
  have h := (({0} : Finset (q13 K J)).hasSum_iff_compl).mp (q104 K J hs)
  have hz (y : logSpace K) : q66 K s 0 y = 1 := by simp [q66]
  have hI : (∫ y in q53 K, q66 K s (0 : q13 K J).val y) = (regulator K : ℂ) := by
    simp only [Submodule.coe_zero, hz, setIntegral_const, q55, Complex.real_smul, mul_one]
  rw [Finset.sum_singleton, hI] at h
  let e : {x : q13 K J // x ≠ 0} ≃ {x : q13 K J // x ∉ ({0} : Finset (q13 K J))} :=
    Equiv.subtypeEquivRight (fun x => by simp)
  let E := (Equiv.prodComm (idealSet K J) (q45 K)).trans ((q51 K J).trans e)
  have hp := E.hasSum_iff.mpr h
  rw [← hp.tsum_eq, hp.summable.tsum_prod]
  exact hp.summable.prod.hasSum

theorem q106 : q97 K := by
  intro C t ht
  let J := q93 K C
  let N : ℝ := Ideal.absNorm (J : Ideal (𝓞 K))
  let T := q95 K * t / N
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J
  have hq : 0 < q95 K := inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)))
  have hT : 0 < T := div_pos (mul_pos hq ht) hN
  have h : HasSum (fun q192 : idealSet K J => q39 (nrRealPlaces K) (nrComplexPlaces K) (T * mixedEmbedding.norm q192.val))
      (q96 K C t - (regulator K : ℂ)) := by
    apply (q105 K J (Real.rpow_pos_of_pos hT ((2 : ℝ) / Module.finrank ℚ K))).congr_fun
    intro q192; exact (DedekindOrbitProfile.q92 K hT q192.val (norm_pos_of_mem q192.prop.1)).symm
  let g (q192 : idealSet K J) := DedekindIdealSeries.q14 K J ⟨q192.val, q192.prop.2⟩
  have hg (q192 : idealSet K J) (n : ℕ) : g q192 = n ↔ mixedEmbedding.norm q192.val = (Ideal.absNorm (J : Ideal (𝓞 K)) * n : ℕ) :=
    DedekindIdealSeries.q15 K J _ n
  have hv (n : ℕ) (q192 : g ⁻¹' {n}) : T * mixedEmbedding.norm q192.val.val = q95 K * t * n := by
    rw [(hg q192.val n).mp q192.prop, Nat.cast_mul]
    change (q95 K * t / N) * (N * n) = _
    field_simp
  apply (h.tsum_fiberwise g).congr_fun
  intro n
  simp_rw [hv n]
  rw [tsum_const, nsmul_eq_mul, q11 K C J (q94 K C) n]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun q192 => (hg q192 n).symm)

end DedekindClassUnfold

end OMA.HeckeExpansion

namespace OMA.IdealThetaReciprocity

namespace DedekindDualIdeals

open NumberField
open scoped NumberField nonZeroDivisors Classical

variable (K : Type*) [Field K] [NumberField K]

abbrev q107 := FractionalIdeal (𝓞 K)⁰ K

noncomputable def q108 (J : (q107 K)ˣ) : (q107 K)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ (J : q107 K)) (FractionalIdeal.dual_ne_zero ℤ ℚ J.ne_zero)

theorem q109 (J : (q107 K)ˣ) : q108 K J = q108 K 1 * J⁻¹ := by
  apply Units.ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, q108, Units.val_mk0, Units.val_one]
  exact FractionalIdeal.dual_eq_mul_inv ℤ ℚ (J : q107 K)

noncomputable def q110 : Equiv.Perm (ClassGroup (𝓞 K)) where
  toFun C := ClassGroup.mk K (q108 K 1) * C⁻¹
  invFun C := ClassGroup.mk K (q108 K 1) * C⁻¹
  left_inv C := by simp [mul_left_comm, mul_comm, mul_assoc]
  right_inv C := by simp [mul_left_comm, mul_comm, mul_assoc]

theorem q111 (J : (q107 K)ˣ) : ClassGroup.mk K (q108 K J) = q110 K (ClassGroup.mk K J) := by
  rw [q109, map_mul, map_inv]; rfl

theorem q112 (J : (q107 K)ˣ) :
    FractionalIdeal.absNorm (q108 K J : q107 K) = (((discr K).natAbs : ℚ) * FractionalIdeal.absNorm (J : q107 K))⁻¹ := by
  have hD : FractionalIdeal.dual ℤ ℚ (1 : q107 K) = ((differentIdeal ℤ (𝓞 K) : q107 K))⁻¹ := by
    rw [coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), inv_inv]
  change FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (J : q107 K)) = _
  rw [FractionalIdeal.dual_eq_mul_inv, hD, map_mul, map_inv₀, map_inv₀, FractionalIdeal.coeIdeal_absNorm,
    absNorm_differentIdeal K (𝓞 K), mul_inv]

end DedekindDualIdeals

namespace DedekindIdealPlane
open NumberField NumberField.mixedEmbedding
open scoped NumberField nonZeroDivisors
variable (K : Type*) [Field K] [NumberField K]

noncomputable abbrev q13 (J : (Ideal (𝓞 K))⁰) := idealLattice K (FractionalIdeal.mk0 K J)

end DedekindIdealPlane

namespace DedekindRealUnits

open NumberField NumberField.Units NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone DedekindIdealPlane
open scoped NumberField nonZeroDivisors Classical

variable (K : Type*) [Field K] [NumberField K]

theorem q44 {J : (Ideal (𝓞 K))⁰} (u : (𝓞 K)ˣ) {x : mixedSpace K} (hx : x ∈ q13 K J) :
    u • x ∈ q13 K J := by
  obtain ⟨y, hy, rfl⟩ := (mem_idealLattice K _).mp hx
  apply (mem_idealLattice K _).mpr
  let I := ((FractionalIdeal.mk0 K J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
  refine ⟨(u : 𝓞 K) • y, (I : Submodule (𝓞 K) K).smul_mem (u : 𝓞 K) hy, ?_⟩
  change mixedEmbedding K ((u : K) * y) = _
  rw [unitSMul_smul, map_mul]

end DedekindRealUnits

namespace DedekindUnitVectors

open NumberField NumberField.Units NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone DedekindIdealPlane
open scoped NumberField nonZeroDivisors Classical

variable (K : Type*) [Field K] [NumberField K]

abbrev q45 := Fin (rank K) → ℤ

noncomputable def q46 (k : q45 K) : (𝓞 K)ˣ := ∏ i, fundSystem K i ^ k i

end DedekindUnitVectors

namespace DedekindUnitDomain

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem NumberField.InfinitePlace
open MeasureTheory Module DedekindUnitVectors Additive
open scoped NumberField Classical

variable (K : Type*) [Field K] [NumberField K]

noncomputable def q53 : Set (logSpace K) := ZSpan.fundamentalDomain ((basisUnitLattice K).ofZLatticeBasis ℝ _)

theorem q54 : IsAddFundamentalDomain (unitLattice K) (q53 K) volume :=
  ZLattice.isAddFundamentalDomain (basisUnitLattice K) volume



noncomputable def q56 : q45 K ≃ unitLattice K := (basisUnitLattice K).equivFun.toEquiv.symm

theorem q57 (k : q45 K) : logEmbedding K (ofMul (q46 K k)) = (q56 K k : logSpace K) := by
  change logEmbedding K (ofMul (∏ i, fundSystem K i ^ k i)) = ↑((basisUnitLattice K).equivFun.symm k)
  simp only [ofMul_prod, ofMul_zpow, map_sum, map_zsmul, logEmbedding_fundSystem,
    Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower]



noncomputable def q59 (y : logSpace K) (w : InfinitePlace K) : ℝ :=
  if h : w = w₀ then -∑ v, y v else y ⟨w, h⟩

theorem q60 (y : logSpace K) : ∑ w, q59 K y w = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
  have he (w : {w : InfinitePlace K // w ≠ w₀}) : q59 K y w.val = y w := by simp only [q59, dif_neg w.prop]
  have hb : q59 K y w₀ = -∑ v, y v := dif_pos rfl
  rw [hb, Finset.sum_congr rfl (fun i _ => he i), neg_add_cancel]

theorem q61 (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    q59 K (logEmbedding K (ofMul u)) w = (mult w : ℝ) * Real.log (w (u : K)) := by
  by_cases hw : w = w₀
  · subst w
    rw [q59, dif_pos rfl, sum_logEmbedding_component, neg_mul, neg_neg]
  · simp [q59, hw, logEmbedding_component]

end DedekindUnitDomain

namespace DedekindUnitGaussian

open NumberField NumberField.Units NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding DedekindUnitDomain DedekindUnitVectors MeasureTheory Additive
open scoped NumberField nonZeroDivisors Classical

variable (K : Type*) [Field K] [NumberField K]

noncomputable def q62 (y : logSpace K) (w : InfinitePlace K) : ℝ := Real.exp (q59 K y w / mult w)

theorem q63 (y z : logSpace K) (w : InfinitePlace K) : q59 K (y+z) w = q59 K y w + q59 K z w := by
  by_cases h : w = w₀ <;> simp [q59, h, Finset.sum_add_distrib, add_comm]

theorem q64 (y : logSpace K) : ∏ w, (q62 K y w) ^ mult w = 1 := by
  have he (w : InfinitePlace K) : (q62 K y w) ^ mult w = Real.exp (q59 K y w) := by
    rw [q62, ← Real.exp_nat_mul]; congr 1; field_simp [mult_coe_ne_zero]
  simp_rw [he, ← Real.exp_sum, q60, Real.exp_zero]

theorem q65 (u : (𝓞 K)ˣ) (y : logSpace K) (w : InfinitePlace K) :
    q62 K (y + logEmbedding K (ofMul u)) w = q62 K y w * w (u : K) := by
  rw [q62, q63, add_div, Real.exp_add, q61,
    mul_div_cancel_left₀ _ mult_coe_ne_zero, Real.exp_log (pos_at_place u w)]
  rfl

noncomputable def q66 (t : ℝ) (q192 : mixedSpace K) (y : logSpace K) : ℂ :=
  Real.exp (-(Real.pi * t) * ∑ w : InfinitePlace K, (mult w : ℝ) * (q62 K y w * normAtPlace w q192) ^ 2)

theorem q67 (u : (𝓞 K)ˣ) (q192 : mixedSpace K) (t : ℝ) (y : logSpace K) :
    q66 K t (u • q192) y = q66 K t q192 (y + logEmbedding K (ofMul u)) := by
  simp only [q66, q65, unitSMul_smul, map_mul, normAtPlace_apply, mul_assoc]

end DedekindUnitGaussian

namespace DedekindRadialOrbit

open NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding
open DedekindUnitDomain DedekindUnitGaussian MeasureTheory
open scoped NumberField Classical

variable (K : Type*) [Field K] [NumberField K]

theorem q69 (b : InfinitePlace K → ℝ) (hb : ∑ w, b w = 0) (w : InfinitePlace K) :
    q59 K (fun v => b v.val) w = b w := by
  by_cases hw : w = w₀
  · subst w
    rw [q59, dif_pos rfl]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hb
    linarith
  · simp only [q59, dif_neg hw]

noncomputable def q70 (q192 : mixedSpace K) : ℝ := Real.exp (Real.log (mixedEmbedding.norm q192) / Module.finrank ℚ K)

theorem q71 (q192 : mixedSpace K) (ha : mixedEmbedding.norm q192 ≠ 0) (w : InfinitePlace K) :
    normAtPlace w q192 = q70 K q192 * q62 K (logMap q192) w := by
  let n : ℝ := Module.finrank ℚ K
  let L := Real.log (mixedEmbedding.norm q192)
  let b (v : InfinitePlace K) := (mult v : ℝ) * (Real.log (normAtPlace v q192) - L / n)
  have hn : n ≠ 0 := by dsimp only [n]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hmul : ∑ v : InfinitePlace K, (mult v : ℝ) = n := by dsimp only [n]; exact_mod_cast (sum_mult_eq (K := K))
  have hlog : ∑ v : InfinitePlace K, (mult v : ℝ) * Real.log (normAtPlace v q192) = L := by
    simp only [L, mixedEmbedding.norm_apply, Real.log_prod (fun i _ => pow_ne_zero _ (mixedEmbedding.norm_ne_zero_iff.mp ha i)), Real.log_pow]
  have hb : ∑ v, b v = 0 := by
    simp only [b, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlog, hmul]
    field_simp; ring
  have he : logMap q192 = fun v => b v.val := by ext v; simp only [logMap_apply, b, L, n, div_eq_mul_inv]
  rw [q70, q62, he, q69 K b hb, ← Real.exp_add]
  change normAtPlace w q192 = Real.exp (L/n + ((mult w : ℝ) * (Real.log (normAtPlace w q192) - L/n)) / mult w)
  rw [mul_div_cancel_left₀ _ mult_coe_ne_zero, add_sub_cancel, Real.exp_log]
  exact lt_of_le_of_ne (normAtPlace_nonneg w q192) (mixedEmbedding.norm_ne_zero_iff.mp ha w).symm

end DedekindRadialOrbit

namespace DedekindGeneralTheta

open NumberField NumberField.Units NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open DedekindIdealPlane
open scoped NumberField nonZeroDivisors Classical

variable (K : Type*) [Field K] [NumberField K]

noncomputable def q93 (C : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ := (ClassGroup.mk0_surjective C⁻¹).choose

theorem q94 (C : ClassGroup (𝓞 K)) : ClassGroup.mk0 (q93 K C) = C⁻¹ := (ClassGroup.mk0_surjective C⁻¹).choose_spec

noncomputable def q113 : Equiv.Perm (ClassGroup (𝓞 K)) :=
  ((Equiv.inv _).trans (DedekindDualIdeals.q110 K)).trans (Equiv.inv _)

noncomputable def q95 := (Real.sqrt ((discr K).natAbs : ℝ))⁻¹

noncomputable def q96 (C : ClassGroup (𝓞 K)) (t : ℝ) : ℂ :=
  let J := q93 K C
  let s := (q95 K * t / Ideal.absNorm (J : Ideal (𝓞 K))) ^ ((2 : ℝ) / Module.finrank ℚ K)
  ∫ y in DedekindUnitDomain.q53 K, ∑' q192 : q13 K J, DedekindUnitGaussian.q66 K s q192.val y



def q114 : Prop := ∀ (C : ClassGroup (𝓞 K)) (t : ℝ), 0 < t →
  q96 K C (1/t) = (t : ℂ) * q96 K (q113 K C) t

end DedekindGeneralTheta

namespace DedekindClassPeriods

open MeasureTheory NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.InfinitePlace NumberField.mixedEmbedding DedekindUnitDomain DedekindUnitGaussian
open DedekindUnitVectors DedekindRadialOrbit DedekindIdealPlane
open scoped NumberField nonZeroDivisors Classical Pointwise

variable (K : Type*) [Field K] [NumberField K]

theorem q115 (q193 : logSpace K → ℂ) (hf : ∀ (v : unitLattice K) y, q193 (v.val + y) = q193 y)
    (b : logSpace K) : (∫ y in q53 K, q193 (b - y)) = ∫ y in q53 K, q193 y := by
  let : MeasurableVAdd (unitLattice K) (logSpace K) := (inferInstance : MeasurableVAdd (unitLattice K).toAddSubgroup (logSpace K))
  let : VAddInvariantMeasure (unitLattice K) (logSpace K) volume := (inferInstance : VAddInvariantMeasure (unitLattice K).toAddSubgroup (logSpace K) volume)
  let e : logSpace K ≃ logSpace K := { toFun := fun y => b-y, invFun := fun y => b-y,
                                        left_inv := sub_sub_cancel b, right_inv := sub_sub_cancel b }
  have hm := Measure.measurePreserving_sub_left (volume : Measure (logSpace K)) b
  have he : MeasurableEmbedding (fun y : logSpace K => b - y) :=
    (Homeomorph.subLeft b).measurableEmbedding
  have hD : IsAddFundamentalDomain (unitLattice K) (e '' q53 K) volume :=
    (q54 K).image_of_equiv e hm.quasiMeasurePreserving (Equiv.neg _) (by
      intro v y; change b - (-v.val + y) = v.val + (b-y); abel)
  exact (hm.setIntegral_image_emb he q193 (q53 K)).symm.trans (hD.setIntegral_eq (q54 K) hf)



theorem q116 (q192 b : mixedSpace K) (ha : mixedEmbedding.norm q192 ≠ 0) (s : ℝ) (y : logSpace K) :
    q66 K s (q192*b) y = q66 K (s * q70 K q192 ^ 2) b (y + logMap q192) := by
  have hd (w : InfinitePlace K) : q62 K (y + logMap q192) w = q62 K y w * q62 K (logMap q192) w := by
    rw [q62, q63, add_div, Real.exp_add]; rfl
  have hw (w : InfinitePlace K) : (mult w : ℝ) * (q62 K y w * normAtPlace w (q192*b)) ^ 2 =
      q70 K q192 ^ 2 * ((mult w : ℝ) * (q62 K (y+logMap q192) w * normAtPlace w b) ^ 2) := by
    rw [map_mul, q71 K q192 ha w, hd]; ring
  simp only [q66, hw, ← Finset.mul_sum]; congr 2; ring

theorem q117 (J : (Ideal (𝓞 K))⁰) (s : ℝ) (v : unitLattice K) (y : logSpace K) :
    (∑' q192 : q13 K J, q66 K s q192.val (v.val + y)) = ∑' q192 : q13 K J, q66 K s q192.val y := by
  let k := (q56 K).symm v
  let u := q46 K k
  have hv : v.val = logEmbedding K (Additive.ofMul u) := by rw [q57]; exact congrArg Subtype.val ((q56 K).apply_symm_apply v).symm
  let e : q13 K J ≃ q13 K J := {
    toFun := fun q192 => ⟨u • q192.val, DedekindRealUnits.q44 K u q192.prop⟩
    invFun := fun q192 => ⟨u⁻¹ • q192.val, DedekindRealUnits.q44 K u⁻¹ q192.prop⟩
    left_inv := fun q192 => Subtype.ext (inv_smul_smul u q192.val)
    right_inv := fun q192 => Subtype.ext (smul_inv_smul u q192.val) }
  rw [hv, add_comm]
  simp_rw [← q67]
  exact e.tsum_eq (fun q192 => q66 K s q192.val y)

end DedekindClassPeriods

namespace DedekindFractionalTheta

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding DedekindGeneralTheta DedekindDualIdeals DedekindClassPeriods
open DedekindUnitDomain DedekindUnitGaussian DedekindRadialOrbit
open scoped NumberField nonZeroDivisors Classical

variable (K : Type*) [Field K] [NumberField K]

abbrev q118 := (q107 K)ˣ
abbrev q119 (J : q118 K) := ↥((J.val : q107 K) : Submodule (𝓞 K) K)

noncomputable def q120 (J : q118 K) : q119 K J ≃ idealLattice K J :=
  Equiv.ofBijective (fun q192 => ⟨mixedEmbedding K q192.val, (mem_idealLattice K J).mpr ⟨q192.val,q192.prop,rfl⟩⟩)
    ⟨fun q192 b h => Subtype.ext (mixedEmbedding_injective (K := K) (congrArg Subtype.val h)), by
      intro x; obtain ⟨y, hy, he⟩ := (mem_idealLattice K J).mp x.prop; exact ⟨⟨y,hy⟩,Subtype.ext he⟩⟩

noncomputable def q121 (J : q118 K) : ℝ := FractionalIdeal.absNorm J.val

theorem q122 (J : q118 K) : 0 < q121 K J := by
  dsimp only [q121]; exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg J.val) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr J.ne_zero))

noncomputable def q123 (J : q118 K) (t : ℝ) := (q95 K * t / q121 K J) ^ ((2 : ℝ) / Module.finrank ℚ K)

noncomputable def q124 (J : q118 K) (t : ℝ) (y : logSpace K) : ℂ :=
  ∑' q192 : q119 K J, q66 K (q123 K J t) (mixedEmbedding K q192.val) y

theorem q125 (J : q118 K) (t : ℝ) (y : logSpace K) : q124 K J t y =
    ∑' q192 : idealLattice K J, q66 K (q123 K J t) q192.val y :=
  (q120 K J).tsum_eq (fun q192 => q66 K (q123 K J t) q192.val y)

theorem q126 (C : ClassGroup (𝓞 K)) (t : ℝ) : q96 K C t =
    ∫ y in q53 K, q124 K (FractionalIdeal.mk0 K (q93 K C)) t y := by
  simp only [q96, q125, q123, q121, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]

theorem q127 {I J : q118 K} (h : ClassGroup.mk K I = ClassGroup.mk K J) :
    ∃ u : Kˣ, J = toPrincipalIdeal (𝓞 K) K u * I := by
  have h₁ : ClassGroup.mk K (J / I) = 1 := by simp only [map_div, ← h, div_self']
  have hp := ClassGroup.mk_eq_one_iff.mp h₁
  obtain ⟨q192,ha⟩ := @Submodule.IsPrincipal.principal _ _ _ _ _ _ hp
  have he : ((J / I : q118 K) : q107 K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ q192 := by
    apply Subtype.coe_injective; simp only [FractionalIdeal.val_eq_coe, ha, FractionalIdeal.coe_spanSingleton]
  have hn : q192 ≠ 0 := by intro hz; apply (J / I).ne_zero; simpa [hz] using he
  let u := Units.mk0 q192 hn
  have hI : toPrincipalIdeal (𝓞 K) K u = J / I := (toPrincipalIdeal_eq_iff).mpr he.symm
  exact ⟨u, by rw [hI, div_mul_cancel]⟩

variable (I : q118 K) (u : Kˣ)

theorem q128 (z : K) :
    z ∈ (↑(toPrincipalIdeal (𝓞 K) K u * I) : q107 K) ↔ ∃ q192 ∈ I.val, z = (u : K) * q192 := by
  rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul]

noncomputable def q129 : q119 K I ≃ q119 K (toPrincipalIdeal (𝓞 K) K u * I) :=
  Equiv.ofBijective (fun q192 => ⟨(u : K) * q192.val,(q128 K I u _).mpr ⟨q192.val,q192.prop,rfl⟩⟩)
    ⟨fun q192 b h => Subtype.ext (mul_left_cancel₀ u.ne_zero (congrArg Subtype.val h)), by
      intro z; obtain ⟨q192,ha,hz⟩ := (q128 K I u _).mp z.prop; exact ⟨⟨q192,ha⟩,Subtype.ext hz.symm⟩⟩

theorem q130 : q121 K (toPrincipalIdeal (𝓞 K) K u * I) =
    mixedEmbedding.norm (mixedEmbedding K u.val) * q121 K I := by
  simp only [q121, Units.val_mul, map_mul, coe_toPrincipalIdeal, FractionalIdeal.absNorm_span_singleton,
    norm_eq_norm, Rat.cast_mul, Rat.cast_abs]

theorem q131 (t : ℝ) (ht : 0 < t) (y : logSpace K) :
    q124 K (toPrincipalIdeal (𝓞 K) K u * I) t y = q124 K I t (y + logMap (mixedEmbedding K u.val)) := by
  let q192 := mixedEmbedding K u.val
  have hA : 0 < mixedEmbedding.norm q192 := lt_of_le_of_ne (mixedEmbedding.norm_nonneg q192)
    (Ne.symm ((mixedEmbedding.norm_eq_zero_iff' ⟨u.val,rfl⟩).not.mpr (fun hz => u.ne_zero ((mixedEmbedding_injective (K := K)) (hz.trans (map_zero (mixedEmbedding K)).symm)))))
  have hq : 0 < q95 K := inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)))
  have ha : q70 K q192 ^ 2 = mixedEmbedding.norm q192 ^ ((2 : ℝ) / Module.finrank ℚ K) := by
    rw [q70, pow_two, ← Real.exp_add, Real.rpow_def_of_pos hA]; congr 1; ring
  have hscale : q123 K (toPrincipalIdeal (𝓞 K) K u * I) t * q70 K q192 ^ 2 = q123 K I t := by
    rw [q123, q123, q130, ha, ← Real.mul_rpow (div_pos (mul_pos hq ht) (mul_pos hA (q122 K I))).le hA.le]
    congr 1; change q95 K * t / (mixedEmbedding.norm q192 * q121 K I) * mixedEmbedding.norm q192 = q95 K * t / q121 K I
    field_simp [hA.ne']
  unfold q124; rw [← (q129 K I u).tsum_eq]; apply tsum_congr
  intro z
  change q66 K _ (mixedEmbedding K ((u : K) * z.val)) y = _
  rw [map_mul, q116 K q192 _ hA.ne', hscale]

theorem q132 (C : ClassGroup (𝓞 K)) (t : ℝ) (v : unitLattice K) (y : logSpace K) :
    q124 K (FractionalIdeal.mk0 K (q93 K C)) t (v.val + y) = q124 K (FractionalIdeal.mk0 K (q93 K C)) t y := by
  simp only [q125]; exact q117 K (q93 K C) _ v y

theorem q133 (C : ClassGroup (𝓞 K)) :
    ClassGroup.mk K (q108 K (FractionalIdeal.mk0 K (q93 K C))) =
      ClassGroup.mk K (FractionalIdeal.mk0 K (q93 K (q113 K C))) := by
  rw [q111, ClassGroup.mk_mk0, ClassGroup.mk_mk0, q94, q94]
  simp [q113]

theorem q134
    (hP : ∀ (C : ClassGroup (𝓞 K)) (t : ℝ), 0 < t → ∀ y : logSpace K,
      let I := FractionalIdeal.mk0 K (q93 K C)
      q124 K I (1/t) y = (t : ℂ) * q124 K (q108 K I) t (-y)) : q114 K := by
  intro C t ht
  let I := FractionalIdeal.mk0 K (q93 K C)
  let J := FractionalIdeal.mk0 K (q93 K (q113 K C))
  obtain ⟨u,hu⟩ := q127 K (q133 K C).symm
  have he (y : logSpace K) : q124 K (q108 K I) t (-y) = q124 K J t (logMap (mixedEmbedding K u.val) - y) := by
    rw [show q108 K I = toPrincipalIdeal (𝓞 K) K u * J from hu, q131 K J u t ht, sub_eq_add_neg, add_comm]
  rw [q126, q126]; change (∫ y in q53 K, q124 K I (1/t) y) = (t : ℂ) * ∫ y in q53 K, q124 K J t y
  simp_rw [show ∀ y, q124 K I (1/t) y = (t : ℂ) * q124 K (q108 K I) t (-y) from hP C t ht, he, integral_const_mul]
  exact congrArg ((t : ℂ) * ·) (q115 K (q124 K J t) (q132 K (q113 K C) t) _)

end DedekindFractionalTheta

namespace DedekindThetaScales

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding DedekindDualIdeals DedekindFractionalTheta DedekindGeneralTheta
open DedekindUnitGaussian
open scoped NumberField nonZeroDivisors Classical

variable (K : Type*) [Field K] [NumberField K]

theorem q135 : 0 < q95 K := inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)))

theorem q136 : q95 K ^ 2 = ((discr K).natAbs : ℝ)⁻¹ := by
  dsimp [q95]; rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem q137 (I : q118 K) : q121 K (q108 K I) = q95 K ^ 2 / q121 K I := by
  rw [q136]; simp only [q121, q112, Rat.cast_inv, Rat.cast_mul, Rat.cast_natCast, mul_inv, div_eq_mul_inv]

theorem q138 (I : q118 K) {t : ℝ} (ht : 0 < t) : q123 K (q108 K I) t = (q123 K I (1/t))⁻¹ := by
  have hq := q135 K; have hN := q122 K I
  rw [q123, q123, q137, ← Real.inv_rpow (div_nonneg (mul_nonneg hq.le (one_div_pos.mpr ht).le) hN.le)]
  congr 1; field_simp

theorem q139 (I : q118 K) {t : ℝ} (ht : 0 < t) :
    (q95 K / q121 K I) * (q123 K I (1/t)) ^ (-(Module.finrank ℚ K : ℝ) / 2) = t := by
  have hq := q135 K; have hN := q122 K I
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [q123, ← Real.rpow_mul (div_nonneg (mul_nonneg hq.le (one_div_pos.mpr ht).le) hN.le),
    show ((2 : ℝ) / Module.finrank ℚ K) * (-(Module.finrank ℚ K : ℝ)/2) = -1 by field_simp,
    Real.rpow_neg_one]; field_simp

theorem q140 (I : q118 K) :
    (2 : ℝ) ^ nrComplexPlaces K * ZLattice.covolume (idealLattice K I) = q121 K I / q95 K := by
  rw [mixedEmbedding.covolume_idealLattice]
  simp only [q121, q95, div_inv_eq_mul, Nat.cast_natAbs, Int.cast_abs]
  rw [show (2 : ℝ)⁻¹ ^ nrComplexPlaces K = ((2 : ℝ) ^ nrComplexPlaces K)⁻¹ by rw [inv_pow]]
  field_simp

noncomputable def q141 (I : q118 K) (s : ℝ) (y : logSpace K) : ℂ :=
  ∑' q192 : q119 K I, q66 K s (mixedEmbedding K q192.val) y

def q142 : Prop := ∀ (I : q118 K) (s : ℝ), 0 < s → ∀ y : logSpace K,
    q141 K I s y = (((q95 K / q121 K I) * s ^ (-(Module.finrank ℚ K : ℝ) / 2) : ℝ) : ℂ) * q141 K (q108 K I) s⁻¹ (-y)

theorem q143 (h : q142 K) : q114 K := by
  apply q134 K; intro C t ht y
  let I := FractionalIdeal.mk0 K (q93 K C)
  have hs : 0 < q123 K I (1/t) := Real.rpow_pos_of_pos (div_pos (mul_pos (q135 K) (one_div_pos.mpr ht)) (q122 K I)) _
  have he := h I _ hs y
  rw [q139 K I ht, ← q138 K I ht] at he
  exact he

end DedekindThetaScales

namespace DedekindTorusPoisson

open MeasureTheory Set UnitAddTorus Filter Topology
open scoped Classical

variable {d : Type*} [Fintype d]

noncomputable def q144 (k : d → ℤ) : d → ℝ := fun i => k i

noncomputable def q145 (x : d → ℝ) : UnitAddTorus d := fun i => x i

theorem q146 : IsOpenQuotientMap (q145 (d := d)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

theorem q147 (k : d → ℤ) : q145 (q144 k) = 0 := by
  funext i; change ((k i : ℝ) : UnitAddCircle) = 0
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k i, by simp⟩

theorem q148 (x y : d → ℝ) : q145 (x+y) = q145 x + q145 y := rfl

theorem q149 {x y : d → ℝ} (h : q145 x = q145 y) : ∃ k : d → ℤ, x = y + q144 k := by
  have he (i : d) : ∃ n : ℤ, (n : ℝ) = x i - y i := by
    have hh : (((x i - y i : ℝ)) : UnitAddCircle) = 0 := by
      change ((x i : UnitAddCircle) - (y i : UnitAddCircle)) = 0; exact sub_eq_zero.mpr (congrFun h i)
    simpa using ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hh)
  choose k hk using he
  exact ⟨k, funext fun i => by change x i = y i + (k i : ℝ); rw [hk]; ring⟩

noncomputable def q150 (q193 : (d → ℝ) → ℂ) (x : d → ℝ) := ∑' k : d → ℤ, q193 (x + q144 k)

theorem q151 (q193 : (d → ℝ) → ℂ) (x : d → ℝ) (k : d → ℤ) : q150 q193 (x + q144 k) = q150 q193 x := by
  have he (n : d → ℤ) : x + q144 k + q144 n = x + q144 (k+n) := by ext i; simp [q144,add_assoc]
  simp only [q150, he]; exact (Equiv.addLeft k).tsum_eq (fun n => q193 (x + q144 n))

def q152 (q193 : (d → ℝ) → ℂ) : Prop := ∀ q89 : Set (d → ℝ), IsCompact q89 →
    ∃ B : (d → ℤ) → ℝ, Summable B ∧ ∀ k, ∀ x ∈ q89, ‖q193 (x + q144 k)‖ ≤ B k

theorem q153 {q193 : (d → ℝ) → ℂ} (hf : Continuous q193) (hB : q152 q193) : Continuous (q150 q193) := by
  apply continuous_iff_continuousAt.mpr; intro x
  obtain ⟨B,hS,h⟩ := hB _ (isCompact_closedBall x 1)
  have hc : ContinuousOn (q150 q193) (Metric.closedBall x 1) :=
    continuousOn_tsum (fun k => (hf.comp (continuous_id.add continuous_const)).continuousOn) hS h
  exact (hc x (Metric.mem_closedBall_self zero_le_one)).continuousAt (Metric.closedBall_mem_nhds _ zero_lt_one)

theorem q154 {q193 : (d → ℝ) → ℂ} (hf : Continuous q193) (hB : q152 q193) :
    ∃ F : C(UnitAddTorus d, ℂ), ∀ x, F (q145 x) = q150 q193 x := by
  let p := q145 (d := d)
  let g (z : UnitAddTorus d) := (q146.surjective z).choose
  let F (z : UnitAddTorus d) := q150 q193 (g z)
  have he (x : d → ℝ) : F (p x) = q150 q193 x := by
    obtain ⟨k,hk⟩ := q149 ((q146.surjective (p x)).choose_spec)
    change q150 q193 (g (p x)) = _; rw [show g (p x) = x + q144 k from hk, q151]
  refine ⟨⟨F, q146.isQuotientMap.continuous_iff.mpr ?_⟩,he⟩
  change Continuous (F ∘ p); rw [show F ∘ p = q150 q193 from funext he]; exact q153 hf hB

noncomputable def q155 (d : Type*) := {x : d → ℝ | ∀ i, x i ∈ Ioc 0 1}

theorem q156 : MeasurableSet (q155 d) := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

theorem q157 : q155 d ⊆ Icc (0 : d → ℝ) 1 := fun _ hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩

theorem q158 (q202 : (d → ℝ) → ℂ) (hG : Integrable q202) :
    (∫ x, q202 x) = ∑' k : d → ℤ, ∫ x in q155 d, q202 (x + q144 k) := by
  letI : AddAction (d → ℤ) (d → ℝ) := {
    vadd := fun k x => q144 k + x
    zero_vadd := fun x => by funext i; change ((0 : ℤ) : ℝ) + x i = x i; simp
    add_vadd := fun k l x => by funext i; change ((k i + l i : ℤ) : ℝ) + x i = (k i : ℝ) + ((l i : ℝ) + x i); simp [add_assoc] }
  letI : MeasurableConstVAdd (d → ℤ) (d → ℝ) := ⟨fun k => measurable_const_add _⟩
  letI : VAddInvariantMeasure (d → ℤ) (d → ℝ) volume :=
    ⟨fun k _ h => (measurePreserving_add_left volume (q144 k)).measure_preimage h.nullMeasurableSet⟩
  have hD : IsAddFundamentalDomain (d → ℤ) (q155 d) volume := by
    apply IsAddFundamentalDomain.mk' q156.nullMeasurableSet
    intro x
    have hi (i : d) : ∃! n : ℤ, (n : ℝ) + x i ∈ Ioc 0 1 := by
      simpa only [zero_add, zsmul_eq_mul, mul_one, add_comm (x i)] using existsUnique_add_zsmul_mem_Ioc (zero_lt_one : 0 < (1 : ℝ)) (x i) 0
    choose n hn hu using hi
    exact ⟨n,hn,fun k hk => funext fun i => hu i (k i) (hk i)⟩
  rw [hD.integral_eq_tsum'' q202 hG]; apply tsum_congr; intro k
  change (∫ x in q155 d, q202 (q144 k + x)) = _
  simp_rw [add_comm (q144 k)]

noncomputable def q159 (n : d → ℤ) (x : d → ℝ) : ℂ := mFourier (-n) (q145 x)

theorem q160 (n : d → ℤ) (x : d → ℝ) : ‖q159 n x‖ = 1 := by
  simp [q159,mFourier,fourier_apply,norm_prod,Circle.norm_coe]

theorem q161 {q193 : (d → ℝ) → ℂ} (hf : Continuous q193) (hi : Integrable q193) (hb : q152 q193)
    (F : C(UnitAddTorus d, ℂ)) (hF : ∀ x, F (q145 x) = q150 q193 x) (n : d → ℤ) :
    mFourierCoeff F n = ∫ x, q159 n x * q193 x := by
  let e := q159 n
  let q202 (x : d → ℝ) := e x * q193 x
  have he : Continuous e := (mFourier (-n)).continuous.comp q146.continuous
  have hG : Integrable q202 := hi.norm.mono' (he.mul hf).aestronglyMeasurable (.of_forall fun x => by
    simp only [q202,e,norm_mul,q160,one_mul,le_rfl])
  have hper (x : d → ℝ) (k : d → ℤ) : e (x+q144 k) = e x := by simp [e,q159,q148,q147]
  obtain ⟨B,hB,h⟩ := hb _ (isCompact_Icc (a := (0 : d → ℝ)) (b := 1))
  have hbound (k : d → ℤ) (x : d → ℝ) (hx : x ∈ q155 d) : ‖q202 (x + q144 k)‖ ≤ B k := by
    simp only [q202,e,norm_mul,q160,one_mul]; exact h k x (q157 hx)
  have hs : HasSum (fun k : d → ℤ => ∫ x in q155 d, q202 (x+q144 k)) (∫ x in q155 d, ∑' k, q202 (x+q144 k)) := by
    apply hasSum_integral_of_dominated_convergence (fun k _ => B k)
    · intro k; exact ((he.mul hf).comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · intro k; filter_upwards [ae_restrict_mem q156] with x hx using hbound k x hx
    · exact .of_forall fun _ => hB
    · exact integrableOn_const ((measure_mono q157).trans_lt isCompact_Icc.measure_lt_top).ne
    · filter_upwards [ae_restrict_mem q156] with x hx
      exact (hB.of_norm_bounded (fun k => hbound k x hx)).hasSum
  rw [mFourierCoeff_eq_integral F n 0, q158 q202 hG, hs.tsum_eq]
  simp only [Pi.zero_apply, zero_add, smul_eq_mul]
  change (∫ x in q155 d, e x * F (q145 x)) = _
  simp only [q202,hper,← tsum_mul_left,hF,q150]

theorem q162 {q193 : (d → ℝ) → ℂ} (hf : Continuous q193) (hi : Integrable q193) (hb : q152 q193)
    (hD : Summable fun n : d → ℤ => ∫ x, q159 n x * q193 x) :
    (∑' k : d → ℤ, q193 (q144 k)) = ∑' n : d → ℤ, ∫ x, q159 n x * q193 x := by
  obtain ⟨F,hF⟩ := q154 hf hb
  have hcoeff := q161 hf hi hb F hF
  have hS : Summable (mFourierCoeff F) := hD.congr fun n => (hcoeff n).symm
  have h0 (n : d → ℤ) : mFourier n (q145 (0 : d → ℝ)) = 1 := by simp [mFourier,q145]
  have hsum := (hasSum_mFourier_series_apply_of_summable hS (q145 0)).tsum_eq.symm
  simpa only [h0,smul_eq_mul,mul_one,hF,q150,zero_add,hcoeff] using hsum

end DedekindTorusPoisson

namespace DedekindTraceCoordinates

open Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open DedekindDualIdeals DedekindFractionalTheta
open scoped NumberField nonZeroDivisors Classical

variable (K : Type*) [Field K] [NumberField K]

noncomputable def q163 (z : mixedSpace K) : ℝ := (∑ w, z.1 w) + ∑ w, 2 * (z.2 w).re

theorem q164 (q192 : K) : q163 K (mixedEmbedding K q192) = (Algebra.trace ℚ K q192 : ℝ) := by
  let e := (indexEquiv K).trans (RingHom.equivRatAlgHom K ℂ)
  have hh := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := q192)
  rw [← e.sum_comp (fun σ : K →ₐ[ℚ] ℂ => σ q192)] at hh
  have h := congrArg Complex.re hh
  simp only [eq_ratCast, Complex.ratCast_re, Complex.re_sum, Fintype.sum_sum_type,
    Finset.univ_product_univ.symm, Finset.sum_product, Fin.sum_univ_two, e, Equiv.trans_apply,
    RingHom.equivRatAlgHom_apply, RingHom.toRatAlgHom_apply, indexEquiv_apply_isReal,
    indexEquiv_apply_isComplex_fst, indexEquiv_apply_isComplex_snd, ComplexEmbedding.conjugate_coe_eq,
    Complex.conj_re, ← two_mul, Complex.add_re] at h
  have hr (w : {w : InfinitePlace K // IsReal w}) : (w.val.embedding q192).re = embedding_of_isReal w.prop q192 := by
    rw [← embedding_of_isReal_apply w.prop q192, Complex.ofReal_re]
  simpa only [q163,mixedEmbedding_apply_isReal,mixedEmbedding_apply_isComplex,
    hr] using h.symm

noncomputable def q165 (x z : mixedSpace K) : ℝ := q163 K (x * z)

theorem q166 (x z : K) : q165 K (mixedEmbedding K x) (mixedEmbedding K z) =
    (Algebra.trace ℚ K (x*z) : ℝ) := by rw [q165, ← map_mul, q164]

theorem q167 {ι : Type*} [Fintype ι] (b : ι → mixedSpace K) (x : ι → ℝ) (z : mixedSpace K) :
    q165 K (∑ i, x i • b i) z = ∑ i, x i * q165 K (b i) z := by
  let A : mixedSpace K →ₗ[ℝ] ℝ := {
    toFun := q163 K
    map_add' := fun u v => by simp only [q163,Prod.fst_add,Prod.snd_add,Pi.add_apply,Complex.add_re,mul_add,Finset.sum_add_distrib]; ring
    map_smul' := fun c u => by simp only [q163,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,Complex.smul_re, RingHom.id_apply, mul_add,Finset.mul_sum]; ring_nf }
  change A ((∑ i, x i • b i) * z) = ∑ i, x i * A (b i * z)
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]

variable (I : q118 K)

abbrev q168 := Free.ChooseBasisIndex ℤ I

theorem q169 : Submodule.span ℤ (Set.range (basisOfFractionalIdeal K I).traceDual) =
    (((q108 K I).val : Submodule (𝓞 K) K).restrictScalars ℤ) := by
  have h : (I.val : Submodule (𝓞 K) K).restrictScalars ℤ = Submodule.span ℤ (Set.range (basisOfFractionalIdeal K I)) := by
    ext x; exact (mem_span_basisOfFractionalIdeal K).symm
  change _ = ((FractionalIdeal.dual ℤ ℚ I.val : Submodule (𝓞 K) K).restrictScalars ℤ)
  rw [FractionalIdeal.coe_dual ℤ ℚ I.ne_zero]
  exact (Submodule.traceDual_span_of_basis ℤ (I.val : Submodule (𝓞 K) K) (basisOfFractionalIdeal K I) h).symm

noncomputable def q170 : (q168 K I → ℤ) ≃ q119 K (q108 K I) :=
  (((basisOfFractionalIdeal K I).traceDual.restrictScalars ℤ).equivFun.toEquiv.symm).trans
    (Equiv.subtypeEquivRight fun x => SetLike.ext_iff.mp (q169 K I) x)

theorem q171 (n : q168 K I → ℤ) (i : q168 K I) :
    Algebra.trace ℚ K ((q170 K I n).val * basisOfFractionalIdeal K I i) = (n i : ℚ) := by
  let b := (basisOfFractionalIdeal K I).traceDual
  let z := (b.restrictScalars ℤ).equivFun.symm n
  have h := b.restrictScalars_repr_apply ℤ z i
  have hz : (b.restrictScalars ℤ).repr z i = n i := congrFun ((b.restrictScalars ℤ).equivFun.apply_symm_apply n) i
  rw [hz] at h
  change Algebra.trace ℚ K (z.val * basisOfFractionalIdeal K I i) = _
  simpa [b,Basis.traceDual_repr_apply,Algebra.traceForm_apply] using h.symm

theorem q172 (n : q168 K I → ℤ) (x : q168 K I → ℝ) :
    q165 K ((fractionalIdealLatticeBasis K I).equivFun.symm x) (mixedEmbedding K (q170 K I n).val) =
      ∑ i, x i * (n i : ℝ) := by
  rw [Basis.equivFun_symm_apply,q167]
  apply Finset.sum_congr rfl; intro i _
  rw [fractionalIdealLatticeBasis_apply, q166, mul_comm (basisOfFractionalIdeal K I i), q171, Rat.cast_intCast]

end DedekindTraceCoordinates

namespace DedekindDiagonalTransform

open MeasureTheory Complex
open scoped Classical

variable {d : Type*} [Fintype d]

noncomputable def q173 (t : ℝ) : ℂ := Complex.exp (-(2 * Real.pi * I) * t)

theorem q174 (n : d → ℤ) (x : d → ℝ) : DedekindTorusPoisson.q159 n x =
    q173 (∑ i, x i * (n i : ℝ)) := by
  simp only [DedekindTorusPoisson.q159,UnitAddTorus.mFourier,ContinuousMap.coe_mk,
    DedekindTorusPoisson.q145,Pi.neg_apply,fourier_coe_apply,Int.cast_neg,ofReal_one,div_one,
    q173,ofReal_sum,Finset.mul_sum,ofReal_mul,ofReal_intCast,Complex.exp_sum]
  apply Finset.prod_congr rfl; intro i _; congr 1; ring

noncomputable def q175 (q192 q193 x : d → ℝ) : ℂ :=
  q173 (∑ i, x i * q193 i) * (Real.exp (-Real.pi * ∑ i, q192 i * (x i)^2) : ℂ)

theorem q176 (q192 q193 x : d → ℝ) : q175 q192 q193 x = Complex.exp
    (-(∑ i, (Real.pi * q192 i : ℝ) * (x i : ℂ)^2) + ∑ i, (-(2 * Real.pi * I) * q193 i) * x i) := by
  simp only [q175,q173,Complex.ofReal_exp,← Complex.exp_add,ofReal_neg,ofReal_sum,ofReal_mul,ofReal_pow,
    Finset.mul_sum,neg_mul,Finset.sum_neg_distrib]
  congr 1
  rw [add_comm]; congr 1 <;> try apply congrArg Neg.neg <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem q177 (q192 q193 : d → ℝ) (ha : ∀ i, 0 < q192 i) : Integrable (q175 q192 q193) := by
  simp_rw [funext (q176 q192 q193)]
  exact GaussianFourier.integrable_cexp_neg_sum_mul_add (fun i => (show 0 < (↑(Real.pi * q192 i) : ℂ).re from mul_pos Real.pi_pos (ha i))) _

theorem q178 (q192 q193 : d → ℝ) (ha : ∀ i, 0 < q192 i) :
    (∫ x, q175 q192 q193 x) = ((∏ i, (q192 i) ^ (-(1/2) : ℝ)) : ℝ) *
      (Real.exp (-Real.pi * ∑ i, (q193 i)^2 / q192 i) : ℂ) := by
  simp_rw [q176]
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add (fun i => (show 0 < (↑(Real.pi * q192 i) : ℂ).re from mul_pos Real.pi_pos (ha i))), Finset.prod_mul_distrib]
  congr 1
  · rw [ofReal_prod]; apply Finset.prod_congr rfl; intro i _
    rw [show ((Real.pi : ℂ) / ↑(Real.pi * q192 i)) = ((q192 i)⁻¹ : ℝ) by push_cast; field_simp [Real.pi_ne_zero],
      show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow (inv_nonneg.mpr (ha i).le), Real.inv_rpow (ha i).le, Real.rpow_neg (ha i).le]
  · rw [← Complex.exp_sum, ofReal_exp]; congr 1
    simp only [ofReal_mul,ofReal_neg,ofReal_sum,ofReal_div,ofReal_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hai : (q192 i : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ha i).ne'
    field_simp; ring_nf; simp [I_sq]

end DedekindDiagonalTransform

namespace DedekindBasisMeasure

open MeasureTheory MeasureTheory.Measure Module ZSpan
open NumberField NumberField.mixedEmbedding DedekindFractionalTheta
open scoped Classical NumberField nonZeroDivisors

variable {d E : Type*} [Fintype d] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

theorem q179 (b : Basis d ℝ E) (μ : Measure E) [IsAddHaarMeasure μ] :
    μ.map b.equivFunL = μ (fundamentalDomain b) • (volume : Measure (d → ℝ)) := by
  have he : b.map b.equivFunL.toLinearEquiv = Pi.basisFun ℝ d := by
    ext i : 1; funext j
    simp [Pi.basisFun_apply,Basis.repr_self,Pi.single_apply,Finsupp.single_apply,eq_comm]
  have hm := addHaarMeasure_unique μ b.parallelepiped
  have hb : μ = μ (fundamentalDomain b) • b.addHaar := by
    rw [measure_congr (fundamentalDomain_ae_parallelepiped b μ)]
    simpa only [Basis.coe_parallelepiped,Basis.addHaar_def] using hm
  conv_lhs => rw [hb,Measure.map_smul,b.map_addHaar,he,Basis.addHaar_def,Basis.parallelepiped_basisFun,addHaarMeasure_eq_volume_pi]

theorem q180 (b : Basis d ℝ E) (μ : Measure E) [IsAddHaarMeasure μ] (q193 : E → ℂ) :
    (∫ x, q193 x ∂μ) = μ.real (fundamentalDomain b) • ∫ u, q193 (b.equivFun.symm u) := by
  let e := b.equivFunL.toHomeomorph.toMeasurableEquiv
  have h := e.measurableEmbedding.integral_map (μ := μ) (fun u => q193 (b.equivFun.symm u))
  change (∫ u, q193 (b.equivFun.symm u) ∂μ.map b.equivFunL) = ∫ x, q193 (b.equivFun.symm (b.equivFun x)) ∂μ at h
  simpa only [LinearEquiv.symm_apply_apply,q179,integral_smul_measure,measureReal_def] using h.symm

theorem q181 (b : Basis d ℝ E) (μ : Measure E) [IsAddHaarMeasure μ] (q193 : E → ℂ) :
    Integrable q193 μ ↔ Integrable (fun u => q193 (b.equivFun.symm u)) := by
  let e := b.equivFunL.toHomeomorph.toMeasurableEquiv
  have h := e.measurableEmbedding.integrable_map_iff (μ := μ) (g := fun u => q193 (b.equivFun.symm u))
  change Integrable _ (μ.map b.equivFunL) ↔ Integrable (fun x => q193 (b.equivFun.symm (b.equivFun x))) μ at h
  rw [q179,integrable_smul_measure (measure_fundamentalDomain_ne_zero (μ := μ) b) (fundamentalDomain_isBounded b).measure_lt_top.ne] at h
  simpa using h.symm

end DedekindBasisMeasure

namespace DedekindLatticeGaussian

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding DedekindUnitDomain DedekindUnitGaussian DedekindIdealPlane
open scoped NumberField nonZeroDivisors Classical

theorem q99 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {b : ℝ} (hb : 0 < b) : Summable (fun x : L => Real.exp (-b * ‖x‖ ^ 2)) := by
  let m := Module.finrank ℤ L + 1
  let r : ℝ := -((2 * m : ℕ) : ℝ)
  have hr : r < -(Module.finrank ℤ L : ℝ) := by dsimp [r, m]; push_cast; linarith
  apply Summable.of_norm_bounded_eventually ((ZLattice.summable_norm_rpow L r hr).mul_left ((m.factorial : ℝ) / b ^ m))
  filter_upwards [Filter.eventually_cofinite_ne (0 : L)] with x hx
  have hX : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hF : 0 < (m.factorial : ℝ) := by positivity
  have h := Real.pow_div_factorial_le_exp (b * ‖x‖ ^ 2) (mul_nonneg hb.le (sq_nonneg ‖x‖)) m
  have hrx : ‖x‖ ^ r = (‖x‖ ^ (2 * m))⁻¹ := by dsimp only [r]; rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, hrx, neg_mul, Real.exp_neg]
  rw [mul_pow, ← pow_mul] at h
  calc (Real.exp (b * ‖x‖ ^ 2))⁻¹ ≤ (b ^ m * ‖x‖ ^ (2 * m) / (m.factorial : ℝ))⁻¹ := by
         simpa only [one_div] using one_div_le_one_div_of_le (div_pos (mul_pos (pow_pos hb _) (pow_pos hX _)) hF) h
       _ = (m.factorial : ℝ) / b ^ m * (‖x‖ ^ (2 * m))⁻¹ := by rw [inv_div, ← div_eq_mul_inv, div_div]

variable (K : Type*) [Field K] [NumberField K]



theorem q102 {c : ℝ} (hc : 0 < c) (y : logSpace K) (hy : ∀ w, c ≤ q62 K y w)
    (q192 : mixedSpace K) : c ^ 2 * ‖q192‖ ^ 2 ≤
      ∑ w : InfinitePlace K, (mult w : ℝ) * (q62 K y w * normAtPlace w q192) ^ 2 := by
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun w : InfinitePlace K => normAtPlace w q192)
  rw [norm_eq_sup'_normAtPlace, hw, ← mul_pow]
  have h := mul_le_mul_of_nonneg_right (hy w) (normAtPlace_nonneg w q192)
  calc _ ≤ (q62 K y w * normAtPlace w q192) ^ 2 := pow_le_pow_left₀ (mul_nonneg hc.le (normAtPlace_nonneg w q192)) h 2
       _ ≤ (mult w : ℝ) * _ := le_mul_of_one_le_left (sq_nonneg _) one_le_mult
       _ ≤ _ := Finset.single_le_sum (fun v _ => mul_nonneg (Nat.cast_nonneg (mult v)) (sq_nonneg (q62 K y v * normAtPlace v q192))) (Finset.mem_univ w)

end DedekindLatticeGaussian

namespace DedekindGaussianConvergence

open MeasureTheory Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem DedekindFractionalTheta DedekindTraceCoordinates
open DedekindLatticeGaussian DedekindUnitGaussian DedekindTorusPoisson
open scoped Classical NumberField nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

noncomputable def q182 (I : q118 K) : (q168 K I → ℤ) ≃ idealLattice K I :=
  (((fractionalIdealLatticeBasis K I).restrictScalars ℤ).equivFun.toEquiv.symm).trans
    (Equiv.subtypeEquivRight fun x => SetLike.ext_iff.mp (span_idealLatticeBasis K I) x)

theorem q183 (I : q118 K) (k : q168 K I → ℤ) : (q182 K I k).val =
    (fractionalIdealLatticeBasis K I).equivFun.symm (q144 k) := by
  let b := fractionalIdealLatticeBasis K I
  let v := (b.restrictScalars ℤ).equivFun.symm k
  apply b.equivFun.injective; rw [LinearEquiv.apply_symm_apply]; funext i
  have h := b.restrictScalars_repr_apply ℤ v i
  have hv : (b.restrictScalars ℤ).repr v i = k i := congrFun ((b.restrictScalars ℤ).equivFun.apply_symm_apply k) i
  rw [hv] at h
  change b.repr v.val i = (k i : ℝ)
  simpa using h.symm

theorem q184 {s : ℝ} (hs : 0 < s) (y : logSpace K) : ∃ b : ℝ, 0 < b ∧ ∀ z : mixedSpace K,
    ‖q66 K s z y‖ ≤ Real.exp (-b * ‖z‖^2) := by
  obtain ⟨w,_,hw⟩ := Finset.univ.exists_min_image (q62 K y) Finset.univ_nonempty
  let c := q62 K y w
  have hc : 0 < c := Real.exp_pos _
  refine ⟨Real.pi * s * c^2,mul_pos (mul_pos Real.pi_pos hs) (sq_pos_of_pos hc),fun z => ?_⟩
  simp only [q66,Complex.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  have h := mul_le_mul_of_nonpos_left (q102 K hc y (fun v => hw v (Finset.mem_univ _)) z) (neg_nonpos.mpr (mul_pos Real.pi_pos hs).le)
  linarith only [h]

theorem q185 (I : q118 K) {s : ℝ} (hs : 0 < s) (y : logSpace K) :
    Summable fun z : q119 K I => q66 K s (mixedEmbedding K z.val) y := by
  obtain ⟨b,hb,h⟩ := q184 K hs y
  exact (q120 K I).summable_iff.mpr ((q99 (idealLattice K I) hb).of_norm_bounded (fun z => h z.val))

noncomputable def q186 (I : q118 K) (s : ℝ) (y : logSpace K) (x : q168 K I → ℝ) :=
  q66 K s ((fractionalIdealLatticeBasis K I).equivFun.symm x) y

theorem q187 (I : q118 K) (s : ℝ) (y : logSpace K) : Continuous (q186 K I s y) := by
  have h (w : InfinitePlace K) := (continuous_normAtPlace w).comp (fractionalIdealLatticeBasis K I).equivFunL.symm.continuous
  unfold q186 q66
  exact Complex.continuous_ofReal.comp (Continuous.rexp (continuous_const.mul (continuous_finsetSum _ (fun w _ => continuous_const.mul ((continuous_const.mul (h w)).pow 2)))))

theorem q188 (I : q118 K) {s : ℝ} (hs : 0 < s) (y : logSpace K) : q152 (q186 K I s y) := by
  intro q89 hS
  let e := (fractionalIdealLatticeBasis K I).equivFunL.symm
  obtain ⟨R,hR,hSR⟩ := (hS.image e.continuous).isBounded.exists_pos_norm_le
  obtain ⟨b,hb,h⟩ := q184 K hs y
  let B (z : idealLattice K I) := Real.exp (b * R^2) * Real.exp (-(b/2) * ‖z‖^2)
  refine ⟨fun k => B (q182 K I k),(q182 K I).summable_iff.mpr ((q99 _ (half_pos hb)).mul_left _),?_⟩
  intro k x hx
  let z := (q182 K I k).val
  have hz : e (q144 k) = z := (q183 K I k).symm
  have hR' : ‖e x‖ ≤ R := hSR _ ⟨_,hx,rfl⟩
  have ht : ‖z‖ ≤ R + ‖e x + z‖ := by
    have := norm_sub_le (e x + z) (e x)
    rw [add_sub_cancel_left] at this; linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg z) ht 2
  have hh : ‖z‖^2 / 2 - R^2 ≤ ‖e x + z‖^2 := by nlinarith [sq_nonneg (R-‖e x+z‖)]
  change ‖q66 K s (e (x+q144 k)) y‖ ≤ Real.exp (b*R^2) * Real.exp (-(b/2)*‖z‖^2)
  rw [map_add,hz,← Real.exp_add]; apply (h _).trans; apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hh hb.le]

end DedekindGaussianConvergence

namespace DedekindMixedAxes

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open DedekindTraceCoordinates DedekindUnitGaussian DedekindUnitDomain
open scoped Classical NumberField

variable (K : Type*) [Field K] [NumberField K]

def q189 : index K → InfinitePlace K := Sum.elim Subtype.val (fun p => p.1.val)

def q190 : index K → ℝ := Sum.elim (fun _ => 1) (fun p => if p.2 = 0 then 1 else -1)

noncomputable def q191 (z : mixedSpace K) := (stdBasis K).equivFun z

noncomputable def q192 (s : ℝ) (y : logSpace K) (i : index K) : ℝ :=
  s * (mult (q189 K i) : ℝ) * q62 K y (q189 K i) ^ 2

noncomputable def q193 (z : mixedSpace K) (i : index K) : ℝ :=
  mult (q189 K i) * q190 K i * q191 K z i

theorem q194 {s : ℝ} (hs : 0 < s) (y : logSpace K) (i : index K) : 0 < q192 K s y i :=
  mul_pos (mul_pos hs (Nat.cast_pos.mpr mult_pos)) (sq_pos_of_pos (Real.exp_pos _))

theorem q195 (y : logSpace K) (w : InfinitePlace K) : q62 K (-y) w = (q62 K y w)⁻¹ := by
  have h : q59 K (-y) w = -q59 K y w := by
    by_cases hw : w = w₀ <;> simp [q59,hw,Finset.sum_neg_distrib]
  rw [q62,q62,h,neg_div,Real.exp_neg]

theorem q196 (s : ℝ) (y : logSpace K) (z : mixedSpace K) :
    ∑ i, q192 K s y i * (q191 K z i)^2 = s * ∑ w : InfinitePlace K, (mult w : ℝ) * (q62 K y w * normAtPlace w z)^2 := by
  rw [sum_eq_sum_add_sum (fun w : InfinitePlace K => (mult w : ℝ) * _),mul_add]
  simp only [Fintype.sum_sum_type,← Finset.univ_product_univ,Finset.sum_product,Fin.sum_univ_two,
    q192,q189,Sum.elim_inl,Sum.elim_inr,q191,Module.Basis.equivFun_apply,stdBasis_apply_isReal,
    stdBasis_apply_isComplex_fst,stdBasis_apply_isComplex_snd,mult_isReal,mult_isComplex,
    Finset.mul_sum,Nat.cast_one,Nat.cast_ofNat]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro w _
  · rw [normAtPlace_apply_of_isReal w.prop]; simp [Real.norm_eq_abs,mul_pow,sq_abs,mul_assoc]
  · rw [normAtPlace_apply_of_isComplex w.prop]; simp [mul_pow,Complex.sq_norm,Complex.normSq_apply]; ring

theorem q197 (u z : mixedSpace K) : ∑ i, q191 K u i * q193 K z i = q165 K u z := by
  simp only [q193,q190,q189,q191,Module.Basis.equivFun_apply,Fintype.sum_sum_type,← Finset.univ_product_univ,
    Finset.sum_product,Fin.sum_univ_two,Sum.elim_inl,Sum.elim_inr,stdBasis_apply_isReal,
    stdBasis_apply_isComplex_fst,stdBasis_apply_isComplex_snd,mult_isReal,mult_isComplex,
    q165,q163,Prod.fst_mul,Prod.snd_mul,Pi.mul_apply,Complex.mul_re]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro w _ <;> norm_num <;> ring

theorem q198 (i : index K) : q190 K i ^ 2 = 1 := by
  rcases i with w | ⟨w,j⟩ <;> simp [q190]

theorem q199 {s : ℝ} (hs : 0 < s) (y : logSpace K) (z : mixedSpace K) :
    ∑ i, (q193 K z i)^2 / q192 K s y i = s⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) * (q62 K (-y) w * normAtPlace w z)^2 := by
  rw [← q196]; apply Finset.sum_congr rfl; intro i _
  simp only [q192,q193,q195,mul_pow,q198,mul_one,inv_pow]
  have hd : q62 K y (q189 K i) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hs.ne',mult_coe_ne_zero,hd]

theorem q200 (g : InfinitePlace K → ℝ) : (∏ i : index K, g (q189 K i)) = ∏ w, (g w) ^ mult w := by
  rw [prod_eq_prod_mul_prod (fun w : InfinitePlace K => (g w)^mult w)]
  simp [Fintype.prod_sum_type,← Finset.univ_product_univ,Finset.prod_product,Fin.prod_univ_two,q189,mult_isReal,mult_isComplex,pow_two]

theorem q201 {s : ℝ} (hs : 0 < s) (y : logSpace K) :
    (∏ i, (q192 K s y i)^(-(1/2):ℝ)) = ((2:ℝ)^nrComplexPlaces K)⁻¹ * s^(-(Module.finrank ℚ K : ℝ)/2) := by
  let p : ℝ := -(1/2)
  have hD (w : InfinitePlace K) : (q62 K y w ^ 2) ^ p = (q62 K y w)⁻¹ := by
    have hd : 0 ≤ q62 K y w := (Real.exp_pos _).le
    rw [← Real.rpow_natCast_mul hd]; norm_num [p,Real.rpow_neg_one]
  have hM : (∏ i : index K, (mult (q189 K i) : ℝ)^p) = ((2:ℝ)^nrComplexPlaces K)⁻¹ := by
    rw [q200 K (fun w => (mult w : ℝ)^p),prod_eq_prod_mul_prod]
    simp only [mult_isReal,mult_isComplex,Nat.cast_one,Real.one_rpow,one_pow,Finset.prod_const_one,one_mul,
      Nat.cast_ofNat,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [p, nrComplexPlaces, inv_pow]
  have hV : (∏ i : index K, (q62 K y (q189 K i))⁻¹) = 1 := by
    rw [Finset.prod_inv_distrib,q200,q64,inv_one]
  simp only [q192,Real.mul_rpow (mul_nonneg hs.le (Nat.cast_nonneg _)) (sq_nonneg _),Real.mul_rpow hs.le (Nat.cast_nonneg _),Finset.prod_mul_distrib]
  change _ * (∏ i, (mult (q189 K i) : ℝ)^p) * (∏ i, (q62 K y (q189 K i)^2)^p) = _
  simp only [hD,hV,hM,mul_one,Finset.prod_const,Finset.card_univ,← Real.rpow_mul_natCast hs.le]
  rw [← Module.finrank_eq_card_basis (stdBasis K),mixedEmbedding.finrank]
  ring_nf

end DedekindMixedAxes

namespace DedekindIdealPoisson

open MeasureTheory NumberField NumberField.mixedEmbedding NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open DedekindFractionalTheta DedekindDualIdeals DedekindTraceCoordinates DedekindUnitGaussian
open DedekindThetaScales DedekindGaussianConvergence DedekindMixedAxes DedekindDiagonalTransform DedekindGeneralTheta
open scoped Classical NumberField nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

noncomputable def q202 (s : ℝ) (y : logSpace K) (z w : mixedSpace K) : ℂ :=
  q173 (q165 K w z) * q66 K s w y

theorem q203 (s : ℝ) (y : logSpace K) (z w : mixedSpace K) :
    q202 K s y z w = q175 (q192 K s y) (q193 K z) (q191 K w) := by
  simp only [q202,q175,q197,q66,q196,neg_mul,mul_assoc]

theorem q204 (s : ℝ) (y : logSpace K) (z : mixedSpace K) (u : index K → ℝ) :
    q202 K s y z ((stdBasis K).equivFun.symm u) = q175 (q192 K s y) (q193 K z) u := by
  rw [q203,q191,LinearEquiv.apply_symm_apply]

theorem q205 {s : ℝ} (hs : 0 < s) (y : logSpace K) (z : mixedSpace K) :
    (∫ w, q202 K s y z w) = ((((2:ℝ)^nrComplexPlaces K)⁻¹ * s^(-(Module.finrank ℚ K : ℝ)/2) : ℝ) : ℂ) * q66 K s⁻¹ z (-y) := by
  rw [DedekindBasisMeasure.q180 (stdBasis K) volume]
  simp only [measureReal_def,volume_fundamentalDomain_stdBasis,ENNReal.toReal_one,one_smul,q204,
    q178 _ _ (q194 K hs y),q201 K hs,q199 K hs]
  simp only [q66,← mul_assoc,neg_mul]

theorem q206 (I : q118 K) (s : ℝ) (y : logSpace K) (n : q168 K I → ℤ) (x : q168 K I → ℝ) :
    q202 K s y (mixedEmbedding K (q170 K I n).val) ((fractionalIdealLatticeBasis K I).equivFun.symm x) =
      DedekindTorusPoisson.q159 n x * q186 K I s y x := by
  rw [q202,q172,q174]; rfl

theorem q207 (I : q118 K) {s : ℝ} (hs : 0 < s) (y : logSpace K) : Integrable (q186 K I s y) := by
  have hi : Integrable (q202 K s y 0) := (DedekindBasisMeasure.q181 (stdBasis K) volume _).mpr (by
    simp only [q204]; exact q177 _ _ (q194 K hs y))
  have h := (DedekindBasisMeasure.q181 (fractionalIdealLatticeBasis K I) volume _).mp hi
  change Integrable (fun u : q168 K I → ℝ => q66 K s ((fractionalIdealLatticeBasis K I).equivFun.symm u) y)
  simpa only [q202,q165,mul_zero,q163,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,Complex.zero_re,
    Finset.sum_const_zero,zero_add,q173,Complex.ofReal_zero,Complex.exp_zero,one_mul] using h

noncomputable def q208 (I : q118 K) (s : ℝ) : ℂ := ((q95 K / q121 K I) * s^(-(Module.finrank ℚ K : ℝ)/2) : ℝ)

theorem q161 (I : q118 K) {s : ℝ} (hs : 0 < s) (y : logSpace K) (n : q168 K I → ℤ) :
    (∫ x, DedekindTorusPoisson.q159 n x * q186 K I s y x) =
      q208 K I s * q66 K s⁻¹ (mixedEmbedding K (q170 K I n).val) (-y) := by
  let z := mixedEmbedding K (q170 K I n).val
  let V := ZLattice.covolume (idealLattice K I)
  let m := s^(-(Module.finrank ℚ K : ℝ)/2)
  have hV : V ≠ 0 := ZLattice.covolume_ne_zero (idealLattice K I) volume
  have hA : (2:ℝ)^nrComplexPlaces K * V = q121 K I / q95 K := q140 K I
  have hfactor : V * (q95 K / q121 K I * m) = ((2:ℝ)^nrComplexPlaces K)⁻¹ * m := by
    field_simp [(q122 K I).ne',(q135 K).ne'] at hA ⊢; linear_combination m*hA
  have h := DedekindBasisMeasure.q180 (fractionalIdealLatticeBasis K I) volume (q202 K s y z)
  rw [← ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K I),Complex.real_smul,
    q205 K hs] at h
  simp only [z,q206] at h
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hV)
  rw [← h,← mul_assoc]
  change _ = ((V : ℂ) * ((q95 K / q121 K I * m : ℝ) : ℂ)) * _
  rw [← Complex.ofReal_mul,hfactor]

theorem q209 : q142 K := by
  intro I s hs y
  let b := fractionalIdealLatticeBasis K I
  let g (z : q119 K (q108 K I)) := q66 K s⁻¹ (mixedEmbedding K z.val) (-y)
  have hD : Summable fun n : q168 K I → ℤ => ∫ x, DedekindTorusPoisson.q159 n x * q186 K I s y x := by
    simp only [q161 K I hs y]
    exact ((q170 K I).summable_iff.mpr (q185 K (q108 K I) (inv_pos.mpr hs) (-y))).mul_left _
  have hP := DedekindTorusPoisson.q162 (q187 K I s y) (q207 K I hs y) (q188 K I hs y) hD
  have he : q141 K I s y = ∑' k : q168 K I → ℤ, q186 K I s y (DedekindTorusPoisson.q144 k) := by
    calc q141 K I s y = ∑' z : idealLattice K I, q66 K s z.val y :=
           (q120 K I).tsum_eq (fun z => q66 K s z.val y)
         _ = _ := by rw [← (q182 K I).tsum_eq]; simp only [q183,q186]
  rw [he,hP]; simp only [q161 K I hs y,tsum_mul_left]
  exact congrArg (q208 K I s * ·) ((q170 K I).tsum_eq g)

theorem q210 : q114 K := q143 K (q209 K)

end DedekindIdealPoisson

end OMA.IdealThetaReciprocity

namespace OMA.ThetaInversion

open NumberField NumberField.Units NumberField.InfinitePlace

open scoped NumberField

theorem q211 {ι : Type*} [Fintype ι] {q193 g : ι → ℂ} (p : Equiv.Perm ι) (x m : ℂ)
    (hp : ∀ C, q193 C = x * g (p C)) : m * (∑ C, q193 C) = x * (m * ∑ C, g C) := by
  simp_rw [hp]; rw [← Finset.mul_sum, Equiv.sum_comp p g, mul_left_comm]

theorem q124 {K : Type*} [Field K] [NumberField K] {x : ℝ} (hx : 0 < x) :
    let c : ℂ := ((2 : ℝ) ^ (nrRealPlaces K + nrComplexPlaces K) * regulator K * classNumber K / torsionOrder K : ℝ)
    HeckeExpansion.DedekindMellin.kernel K (1/x) + c = (x : ℂ) * (HeckeExpansion.DedekindMellin.kernel K x + c) := by
  dsimp only
  have hrec (C : ClassGroup (𝓞 K)) : HeckeExpansion.DedekindGeneralTheta.q96 K C (1/x) =
      (x : ℂ) * HeckeExpansion.DedekindGeneralTheta.q96 K (IdealThetaReciprocity.DedekindGeneralTheta.q113 K C) x :=
    IdealThetaReciprocity.DedekindIdealPoisson.q210 K C x hx
  rw [HeckeExpansion.DedekindGeneralTheta.q98 K (HeckeExpansion.DedekindClassUnfold.q106 K) (one_div_pos.mpr hx),
    HeckeExpansion.DedekindGeneralTheta.q98 K (HeckeExpansion.DedekindClassUnfold.q106 K) hx]
  exact q211 (IdealThetaReciprocity.DedekindGeneralTheta.q113 K) (x : ℂ) _ hrec

end OMA.ThetaInversion

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R1_H1_R1_H2_R1.H2 := by
  intro K _ _ _ q193 c x hx
  exact OMA.ThetaInversion.q124 (K := K) (zero_lt_one.trans_le hx)
