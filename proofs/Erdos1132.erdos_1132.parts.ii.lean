import FormalConjectures.ErdosProblems.«1132»
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Tactic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Erdős problem 1132, part (ii)

The proof for triangular arrays is by Anonymous, *Sharp pointwise bounds for
Lebesgue functions*, Theorem 1(ii), https://zenodo.org/records/22646508.
The archive erdos-1132-lean.zip is licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). Its thirty modules needed
for the almost-everywhere theorem are collected below in dependency order.
The final section specializes the result to initial segments of a sequence and
identifies the two definitions of the Lebesgue function.
-/

-- Erdos1132.Shared.PoissonKernel
/- # The Poisson kernel and its mass

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology NNReal

namespace Erdos1132

def zq127 (h t : ℝ) : ℝ := h / (Real.pi * (t ^ 2 + h ^ 2))

theorem zq105 {h : ℝ} (hh : 0 < h) (t : ℝ) : 0 < zq127 h t := by
  unfold zq127
  positivity

theorem zq103 (h t : ℝ) : zq127 h (-t) = zq127 h t := by
  simp [zq127]

theorem zq43 {h : ℝ} (hh : 0 < h) : Continuous (zq127 h) := by
  unfold zq127
  exact continuous_const.div (by fun_prop) (fun t => ne_of_gt (by positivity))

theorem zq30 {h : ℝ} (hh : 0 ≤ h) :
    zq127 h = ProbabilityTheory.cauchyPDFReal 0 ⟨h, hh⟩ := by
  ext t
  change h / (Real.pi * (t ^ 2 + h ^ 2)) =
    Real.pi⁻¹ * h * ((t - 0) ^ 2 + h ^ 2)⁻¹
  simp only [sub_zero, div_eq_mul_inv, mul_inv_rev]
  ring

theorem zq42 {h : ℝ} (hh : 0 ≤ h) : Integrable (zq127 h) := by
  rw [zq30 hh]
  exact ProbabilityTheory.integrable_cauchyPDFReal _

theorem zq62 {h : ℝ} (hh : 0 < h) : ∫ t, zq127 h t = 1 := by
  rw [zq30 hh.le]
  apply ProbabilityTheory.integral_cauchyPDFReal_eq_one 0
  change (⟨h, hh.le⟩ : ℝ≥0) ≠ 0
  intro he
  have he' := congrArg (fun a : ℝ≥0 => (a : ℝ)) he
  exact hh.ne' he'

theorem zq23 {h : ℝ} (hh : 0 < h) (x t : ℝ) :
    HasDerivAt (fun y => Real.arctan ((y - x) / h) / Real.pi) (zq127 h (t - x)) t := by
  convert! (((((hasDerivAt_id t).sub_const x).div_const h).arctan).div_const Real.pi) using 1
  unfold zq127
  field_simp
  dsimp only [id_eq]
  ring

theorem zq10 {h : ℝ} (hh : 0 < h) (x a b : ℝ) :
    (∫ t in a..b, zq127 h (t - x)) =
      (Real.arctan ((b - x) / h) - Real.arctan ((a - x) / h)) / Real.pi := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => zq23 hh x t)
    (((zq43 hh).comp (continuous_id.sub continuous_const)).intervalIntegrable a b)]
  ring

theorem zq26 {h : ℝ} (hh : 0 < h) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Set.Icc a b, zq127 h t) =
      (Real.arctan (b / h) - Real.arctan (a / h)) / Real.pi := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  simpa using zq10 hh 0 a b

theorem poissonKernel_centered_interval {h : ℝ} (hh : 0 < h) {K : ℝ} (hK : 0 ≤ K) :
    (∫ t in Set.Icc (-K * h) (K * h), zq127 h t) =
      2 / Real.pi * Real.arctan K := by
  rw [zq26 hh (by nlinarith)]
  simp only [mul_div_cancel_right₀ _ hh.ne', Real.arctan_neg]
  ring

end Erdos1132

end

-- Erdos1132.Shared.Cayley
/- # Cayley coordinates and the Cauchy boundary integral

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open MeasureTheory Filter Complex Metric Set
open scoped Topology

namespace Erdos1132

def cayley (x h : ℝ) (w : ℂ) : ℂ := x + h * I * (1 + w) / (1 - w)

def zq128 (t : ℝ) : ℂ := ((t : ℂ) - I) / ((t : ℂ) + I)

theorem zq141 (x h : ℝ) : cayley x h 0 = (x : ℂ) + h * I := by
  simp [cayley]

theorem zq22 (t : ℝ) : (t : ℂ) + I ≠ 0 := by
  intro he
  have := congrArg Complex.im he
  norm_num at this

theorem zq77 (t : ℝ) : zq128 t ≠ 1 := by
  rw [zq128, ne_eq, div_eq_one_iff_eq (zq22 t)]
  intro he
  have := congrArg Complex.im he
  norm_num at this

theorem zq94 (t : ℝ) : ‖zq128 t‖ = 1 := by
  rw [zq128, norm_div]
  have hn : ‖(t : ℂ) - I‖ = ‖(t : ℂ) + I‖ := by
    convert! norm_conj ((t : ℂ) + I) using 1
    simp [sub_eq_add_neg]
  rw [hn, div_self (norm_ne_zero_iff.mpr (zq22 t))]

theorem zq84 (x h t : ℝ) :
    cayley x h (zq128 t) = ((x + h * t : ℝ) : ℂ) := by
  unfold cayley zq128
  push_cast
  field_simp [zq22 t]
  ring

theorem zq144 (x h : ℝ) {w : ℂ} :
    (cayley x h w).im = h * (1 - ‖w‖ ^ 2) / normSq (1 - w) := by
  simp [cayley, div_im, normSq_apply, Complex.sq_norm]
  ring

theorem zq129 (x : ℝ) {h : ℝ} (hh : 0 < h) {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (cayley x h w).im := by
  rw [zq144]
  have hn : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hw1 : 1 - w ≠ 0 := by
    intro he
    have : w = 1 := (sub_eq_zero.mp he).symm
    simp [this] at hw
  exact div_pos (mul_pos hh hn) (normSq_pos.mpr hw1)

theorem zq104 (x h : ℝ) {w : ℂ} (hw : w ≠ 1) :
    AnalyticAt ℂ (cayley x h) w := by
  unfold cayley
  fun_prop (disch := exact sub_ne_zero.mpr hw.symm)

theorem zq41 : Continuous zq128 := by
  unfold zq128
  exact (continuous_ofReal.sub continuous_const).div
    (continuous_ofReal.add continuous_const) zq22

theorem zq72 (x h t : ℝ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => cayley x h ((r n : ℂ) * zq128 t)) atTop
      (𝓝 ((x + h * t : ℝ) : ℂ)) := by
  have hc := (zq104 x h (zq77 t)).continuousAt
  have ht : Tendsto (fun n => (r n : ℂ) * zq128 t) atTop
      (𝓝 (zq128 t)) := by simpa using (continuous_ofReal.tendsto 1 |>.comp hr).mul_const (zq128 t)
  simpa only [zq84, Function.comp_def] using hc.tendsto.comp ht

def zq140 (t : ℝ) : ℝ := 2 * Real.arctan t + Real.pi

theorem zq61 (t : ℝ) :
    HasDerivAt zq140 (2 / (1 + t ^ 2)) t := by
  convert! ((Real.hasDerivAt_arctan t).const_mul 2).add_const Real.pi using 1
  simp [div_eq_mul_inv]

theorem zq69 : Function.Injective zq140 := by
  intro x y h
  apply Real.arctan_injective
  dsimp [zq140] at h
  linarith

theorem zq106 : range zq140 = Ioo 0 (2 * Real.pi) := by
  ext θ
  constructor
  · rintro ⟨t, rfl⟩
    have ht := Real.arctan_mem_Ioo t
    dsimp [zq140]
    constructor <;> linarith [ht.1, ht.2]
  · intro hθ
    refine ⟨Real.tan ((θ - Real.pi) / 2), ?_⟩
    dsimp [zq140]
    rw [Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])]
    ring

theorem zq70 (t : ℝ) :
    circleMap 0 1 (zq140 t) = zq128 t := by
  have hs : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hc (θ : ℝ) : circleMap 0 1 θ = ⟨Real.cos θ, Real.sin θ⟩ := by
    apply Complex.ext <;> simp [circleMap, Complex.exp_re, Complex.exp_im]
  rw [hc]
  apply Complex.ext <;> simp [zq140, zq128,
    Complex.div_re, Complex.div_im, Complex.normSq_apply, Real.cos_add_pi,
    Real.sin_add_pi, Real.cos_two_mul, Real.sin_two_mul,
    Real.cos_arctan, Real.sin_arctan]
  · field_simp
    rw [hs]
    ring
  · field_simp
    rw [hs]
    ring

theorem zq16 (r t : ℝ) :
    circleMap 0 r (zq140 t) = (r : ℂ) * zq128 t := by
  rw [← zq70 t]
  simp [circleMap]

/-- Stereographic parametrization expresses a circle mean as a Cauchy integral. -/
theorem zq4 (f : ℂ → ℝ) (r : ℝ) :
    Real.circleAverage f 0 r = ∫ t, zq127 1 t * f ((r : ℂ) * zq128 t) := by
  have hpos (t : ℝ) : 0 < 2 / (1 + t ^ 2) := by positivity
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (zq61 t).hasDerivWithinAt) zq69.injOn
    (fun θ => f (circleMap 0 r θ))
  simp only [image_univ, zq106, Measure.restrict_univ, smul_eq_mul,
    abs_of_pos (hpos _)] at h
  rw [Real.circleAverage_def, smul_eq_mul,
    intervalIntegral.integral_of_le (show 0 ≤ 2 * Real.pi by positivity),
    integral_Ioc_eq_integral_Ioo, h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [zq16]
  unfold zq127
  field_simp
  ring

open InnerProductSpace in
/-- Boundary limits of a bounded harmonic function in stereographic coordinates. -/
theorem zq45 {u : ℂ → ℝ} {M : ℝ}
    (hu : HarmonicOnNhd u (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, |u z| ≤ M)
    (r : ℕ → ℝ) (hr : ∀ n, r n ∈ Ico 0 1) (b : ℝ → ℝ)
    (hl : ∀ᵐ t, Tendsto (fun n => u ((r n : ℂ) * zq128 t)) atTop (𝓝 (b t))) :
    (∫ t, zq127 1 t * b t) = u 0 := by
  have hm (n : ℕ) (t : ℝ) : (r n : ℂ) * zq128 t ∈ ball (0 : ℂ) 1 := by
    simp [mem_ball, dist_eq_norm, zq94,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr n).1, (hr n).2]
  have hcont (n : ℕ) : Continuous (fun t => u ((r n : ℂ) * zq128 t)) :=
    hu.contDiffOn.continuousOn.comp_continuous
      (continuous_const.mul zq41) (hm n)
  have ht := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun n t => zq127 1 t * u ((r n : ℂ) * zq128 t))
    (f := fun t => zq127 1 t * b t)
    (fun t => zq127 1 t * M)
    (fun n => ((zq43 (h := 1) (by norm_num)).mul (hcont n)).aestronglyMeasurable)
    ((zq42 (by norm_num : (0 : ℝ) ≤ 1)).mul_const M)
    (fun n => ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (zq105 (by norm_num) t)]
      exact mul_le_mul_of_nonneg_left (hb _ (hm n t)) (zq105 (by norm_num) t).le)
    (by filter_upwards [hl] with t ht; exact tendsto_const_nhds.mul ht)
  have hav (n : ℕ) : (∫ t, zq127 1 t * u ((r n : ℂ) * zq128 t)) = u 0 := by
    rw [← zq4]
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    apply hu.mono
    apply closedBall_subset_ball
    rw [abs_of_nonneg (hr n).1]
    exact (hr n).2
  have he : (fun n => ∫ t, zq127 1 t * u ((r n : ℂ) * zq128 t)) =
      fun _ => u 0 := funext hav
  rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end Erdos1132

end

-- Erdos1132.Interpolation
/- # Interpolation nodes, cardinal polynomials, and Lebesgue functions

Both manuscripts: §1, interpolation nodes and Lebesgue functions.
-/

noncomputable section

open scoped BigOperators
open Polynomial Finset

namespace Erdos1132

/-- A row of distinct interpolation nodes in `[-1, 1]`. -/
structure Nodes (n : ℕ) where
  point : Fin n → ℝ
  injective : Function.Injective point
  mem_interval : ∀ i, point i ∈ Set.Icc (-1) 1

namespace Nodes

variable {n : ℕ} (X : Nodes n)

def cardinal (i : Fin n) : ℝ[X] := Lagrange.basis univ X.point i

def lebesgue (x : ℝ) : ℝ := ∑ i, |(X.cardinal i).eval x|

def nodePolynomial : ℝ[X] := Lagrange.nodal univ X.point

def weight (i : Fin n) : ℝ := Lagrange.nodalWeight univ X.point i

def totalWeight : ℝ := ∑ i, |X.weight i|

def mass (i : Fin n) : ℝ := |X.weight i| / X.totalWeight

def signedMass (i : Fin n) : ℝ := X.weight i / X.totalWeight

theorem weight_ne_zero (i : Fin n) : X.weight i ≠ 0 :=
  Lagrange.nodalWeight_ne_zero X.injective.injOn (mem_univ i)

theorem weight_eq_derivative (i : Fin n) :
    X.weight i = ((X.nodePolynomial.derivative).eval (X.point i))⁻¹ :=
  Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ i)

theorem totalWeight_pos (hn : 0 < n) : 0 < X.totalWeight := by
  apply sum_pos'
  · intro i _
    exact abs_nonneg _
  · exact ⟨⟨0, hn⟩, mem_univ _, abs_pos.mpr (X.weight_ne_zero _)⟩

theorem mass_pos (hn : 0 < n) (i : Fin n) : 0 < X.mass i :=
  div_pos (abs_pos.mpr (X.weight_ne_zero i)) (X.totalWeight_pos hn)

theorem sum_mass (hn : 0 < n) : ∑ i, X.mass i = 1 := by
  simp only [mass, ← sum_div]
  change X.totalWeight / X.totalWeight = 1
  exact div_self (ne_of_gt (X.totalWeight_pos hn))

theorem abs_signedMass (hn : 0 < n) (i : Fin n) :
    |X.signedMass i| = X.mass i := by
  rw [signedMass, mass, abs_div, abs_of_pos (X.totalWeight_pos hn)]

theorem cardinal_at_node (i j : Fin n) :
    (X.cardinal i).eval (X.point j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [cardinal, Lagrange.eval_basis_self X.injective.injOn]
  · simp [cardinal, h, Lagrange.eval_basis_of_ne h]

theorem lebesgue_at_node (j : Fin n) : X.lebesgue (X.point j) = 1 := by
  simp only [lebesgue, X.cardinal_at_node, apply_ite abs, abs_one, abs_zero]
  simp

theorem lebesgue_nonneg (x : ℝ) : 0 ≤ X.lebesgue x :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem continuous_lebesgue : Continuous X.lebesgue := by
  unfold lebesgue
  fun_prop

theorem measurable_lebesgue : Measurable X.lebesgue :=
  X.continuous_lebesgue.measurable

/-- The signed barycentric weights annihilate polynomials of degree below `n - 1`. -/
theorem weight_cancellation {p : ℝ[X]} (hp : p.degree < (n - 1 : ℕ)) :
    ∑ i, X.weight i * p.eval (X.point i) = 0 := by
  have hpn : p.degree < (n : ℕ) :=
    hp.trans_le (by exact_mod_cast Nat.sub_le n 1)
  have h := Lagrange.coeff_eq_sum X.injective.injOn (s := univ) (P := p)
    (by simpa using hpn)
  have hc : p.coeff (n - 1) = 0 := Polynomial.coeff_eq_zero_of_degree_lt hp
  simp only [card_univ, Fintype.card_fin, hc] at h
  apply Eq.trans ?_ h.symm
  apply sum_congr rfl
  intro i _
  simp [weight, Lagrange.nodalWeight, prod_inv_distrib, div_eq_mul_inv, mul_comm]

theorem signedMass_cancellation {p : ℝ[X]} (hp : p.degree < (n - 1 : ℕ)) :
    ∑ i, X.signedMass i * p.eval (X.point i) = 0 := by
  simp only [signedMass, div_mul_eq_mul_div, ← sum_div, X.weight_cancellation hp, zero_div]

theorem sum_signedMass (hn : 2 ≤ n) : ∑ i, X.signedMass i = 0 := by
  simpa using X.signedMass_cancellation (p := 1)
    (by simp only [degree_one]; exact_mod_cast (show 0 < n - 1 by omega))

theorem split_mass_nonneg (hn : 0 < n) (i : Fin n) :
    0 ≤ X.mass i + X.signedMass i ∧ 0 ≤ X.mass i - X.signedMass i := by
  have h := abs_le.mp (le_of_eq (X.abs_signedMass hn i))
  constructor <;> linarith

theorem sum_split_mass (hn : 2 ≤ n) :
    (∑ i, (X.mass i + X.signedMass i)) = 1 ∧
    (∑ i, (X.mass i - X.signedMass i)) = 1 := by
  simp [sum_add_distrib, sum_sub_distrib, X.sum_mass (by omega), X.sum_signedMass hn]

end Nodes

end Erdos1132

end

-- Erdos1132.Shared.Cauchy
/- # Positive and signed Cauchy transforms of the node weights

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace Erdos1132

/-- A finite positive measure of total mass one. -/
structure AtomicProbability (n : ℕ) where
  point : Fin n → ℝ
  mass : Fin n → ℝ
  mass_nonneg : ∀ i, 0 ≤ mass i
  sum_mass : ∑ i, mass i = 1

namespace AtomicProbability

variable {n : ℕ} (μ : AtomicProbability n)

def cauchy (z : ℂ) : ℂ := ∑ i, (μ.mass i : ℂ) / (z - μ.point i)

def boundary (x : ℝ) : ℝ := ∑ i, μ.mass i / (x - μ.point i)

def gamma (h x : ℝ) : ℝ := ∑ i, μ.mass i * h / ((x - μ.point i) ^ 2 + h ^ 2)

theorem exists_mass_pos : ∃ i, 0 < μ.mass i := by
  by_contra! h
  have hs := sum_nonpos (s := univ) (fun i _ => h i)
  rw [μ.sum_mass] at hs
  norm_num at hs

theorem gamma_pos {h : ℝ} (hh : 0 < h) (x : ℝ) : 0 < μ.gamma h x := by
  obtain ⟨i, hi⟩ := μ.exists_mass_pos
  refine sum_pos' (fun j _ => div_nonneg (mul_nonneg (μ.mass_nonneg j) hh.le)
    (by positivity)) ⟨i, mem_univ _, ?_⟩
  exact div_pos (mul_pos hi hh) (by positivity)

theorem cauchy_ofReal (x : ℝ) : μ.cauchy x = (μ.boundary x : ℂ) := by
  simp [cauchy, boundary]

theorem neg_im_cauchy (h x : ℝ) :
    -(μ.cauchy ((x : ℂ) + h * Complex.I)).im = μ.gamma h x := by
  simp only [cauchy, Complex.im_sum, ← sum_neg_distrib, gamma]
  apply sum_congr rfl
  intro i _
  simp [Complex.div_im, Complex.normSq_apply, pow_two]

theorem gamma_lower {h x : ℝ} (hh : 0 < h)
    (hx : x ∈ Set.Icc (-1) 1) (hs : ∀ i, μ.point i ∈ Set.Icc (-1) 1) :
    h / (4 + h ^ 2) ≤ μ.gamma h x := by
  calc
    h / (4 + h ^ 2) = ∑ i, μ.mass i * (h / (4 + h ^ 2)) := by
      rw [← sum_mul, μ.sum_mass, one_mul]
    _ ≤ μ.gamma h x := by
      apply sum_le_sum
      intro i _
      have hi := hs i
      have hsq : (x - μ.point i) ^ 2 ≤ 4 := by
        have h₁ : 0 ≤ 2 - (x - μ.point i) := by linarith [hx.2, hi.1]
        have h₂ : 0 ≤ 2 + (x - μ.point i) := by linarith [hx.1, hi.2]
        nlinarith [mul_nonneg h₁ h₂]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (mul_nonneg (μ.mass_nonneg i) hh.le)
        (by positivity) (by linarith)

end AtomicProbability

namespace Nodes

variable {n : ℕ} (X : Nodes n)

def probability (hn : 0 < n) : AtomicProbability n where
  point := X.point
  mass := X.mass
  mass_nonneg i := (X.mass_pos hn i).le
  sum_mass := X.sum_mass hn

def plusProbability (hn : 2 ≤ n) : AtomicProbability n where
  point := X.point
  mass i := X.mass i + X.signedMass i
  mass_nonneg i := (X.split_mass_nonneg (by omega) i).1
  sum_mass := (X.sum_split_mass hn).1

def minusProbability (hn : 2 ≤ n) : AtomicProbability n where
  point := X.point
  mass i := X.mass i - X.signedMass i
  mass_nonneg i := (X.split_mass_nonneg (by omega) i).2
  sum_mass := (X.sum_split_mass hn).2

def signedCauchy (z : ℂ) : ℂ := ∑ i, (X.signedMass i : ℂ) / (z - X.point i)

def signedBoundary (x : ℝ) : ℝ := ∑ i, X.signedMass i / (x - X.point i)

def absoluteTransform (x : ℝ) : ℝ := ∑ i, X.mass i / |x - X.point i|

theorem cauchy_plus (hn : 2 ≤ n) (z : ℂ) :
    (X.plusProbability hn).cauchy z =
      (X.probability (by omega)).cauchy z + X.signedCauchy z := by
  simp [AtomicProbability.cauchy, plusProbability, probability, signedCauchy,
    add_div, sum_add_distrib]

theorem cauchy_minus (hn : 2 ≤ n) (z : ℂ) :
    (X.minusProbability hn).cauchy z =
      (X.probability (by omega)).cauchy z - X.signedCauchy z := by
  simp [AtomicProbability.cauchy, minusProbability, probability, signedCauchy,
    sub_div, sum_sub_distrib]

theorem nodePolynomial_ne_zero {x : ℝ} (hx : ∀ i, x ≠ X.point i) :
    X.nodePolynomial.eval x ≠ 0 :=
  Lagrange.eval_nodal_not_at_node (fun i _ => hx i)

theorem signedBoundary_eq (hn : 0 < n) {x : ℝ} (hx : ∀ i, x ≠ X.point i) :
    X.signedBoundary x = 1 / (X.totalWeight * X.nodePolynomial.eval x) := by
  have hs : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  have h := Lagrange.eval_interpolate_not_at_node (1 : Fin n → ℝ)
    (s := univ) (v := X.point) (fun i _ => hx i)
  simp only [Lagrange.interpolate_one X.injective.injOn hs, Polynomial.eval_one,
    Pi.one_apply, mul_one] at h
  have hp := X.nodePolynomial_ne_zero hx
  have hw := ne_of_gt (X.totalWeight_pos hn)
  have hg : ∑ i, X.weight i / (x - X.point i) = (X.nodePolynomial.eval x)⁻¹ := by
    rw [← one_div, eq_div_iff hp]
    simpa [nodePolynomial, weight, div_eq_mul_inv, mul_comm] using h.symm
  simp only [signedBoundary, signedMass, div_right_comm (X.weight _) X.totalWeight,
    ← sum_div, hg]
  field_simp

theorem lebesgue_transform (hn : 0 < n) {x : ℝ} (hx : ∀ i, x ≠ X.point i) :
    X.lebesgue x = X.absoluteTransform x / |X.signedBoundary x| := by
  have hp := X.nodePolynomial_ne_zero hx
  have hw := ne_of_gt (X.totalWeight_pos hn)
  have hb : X.lebesgue x = |X.nodePolynomial.eval x| * X.totalWeight *
      X.absoluteTransform x := by
    simp only [lebesgue, absoluteTransform, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [cardinal, Lagrange.eval_basis_not_at_node (mem_univ _) (hx i)]
    simp only [abs_mul, abs_inv, mass, nodePolynomial, weight]
    field_simp
  rw [hb, X.signedBoundary_eq hn hx, abs_div, abs_one, abs_mul,
    abs_of_pos (X.totalWeight_pos hn)]
  field_simp

end Nodes

end Erdos1132

end

-- Erdos1132.Shared.IntervalHarmonic
/- # Harmonic measure of a boundary interval

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open Complex Filter InnerProductSpace
open scoped Topology

namespace Erdos1132

def zq111 (a b : ℝ) (z : ℂ) : ℝ := ((z - a) / (z - b)).arg / Real.pi

theorem zq89 (a b : ℝ) (z : ℂ) :
    ((z - a) / (z - b)).im = (a - b) * z.im / normSq (z - b) := by
  simp [div_im]
  ring

theorem zq44 {a b : ℝ} (hab : a < b) {z : ℂ} (hz : z.im < 0) :
    0 < ((z - a) / (z - b)).im := by
  rw [zq89]
  have hzb : z - (b : ℂ) ≠ 0 := by
    intro he
    have := congrArg Complex.im he
    simp at this
    linarith
  exact div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hab) hz) (normSq_pos.mpr hzb)

theorem zq21 (a b : ℝ) (z : ℂ) : |zq111 a b z| ≤ 1 := by
  rw [zq111, abs_div, abs_of_pos Real.pi_pos]
  exact (div_le_one Real.pi_pos).mpr (abs_arg_le_pi _)

theorem zq3 {F : ℂ → ℂ} {z : ℂ} {a b : ℝ}
    (hab : a < b) (hF : AnalyticAt ℂ F z) (hi : (F z).im < 0) :
    HarmonicAt (fun w => zq111 a b (F w)) z := by
  have hn : F z - (b : ℂ) ≠ 0 := by
    intro he
    have := congrArg Complex.im he
    simp at this
    linarith
  have hq : AnalyticAt ℂ (fun w => (F w - a) / (F w - b)) z := by
    fun_prop (disch := exact hn)
  have hs : (F z - a) / (F z - b) ∈ slitPlane :=
    Or.inr (ne_of_gt (zq44 hab hi))
  have hh := (hq.clog hs).harmonicAt_im
  convert! hh.const_smul (c := Real.pi⁻¹) using 1
  funext w
  simp [zq111, Complex.log_im, div_eq_mul_inv, mul_comm]

theorem zq15 {a b t : ℝ} (hab : a < b)
    (hta : t ≠ a) (htb : t ≠ b) {f : ℕ → ℂ}
    (hf : Tendsto f atTop (𝓝 (t : ℂ))) (hi : ∀ n, (f n).im < 0) :
    Tendsto (fun n => zq111 a b (f n)) atTop
      (𝓝 (if a < t ∧ t < b then 1 else 0)) := by
  have hq := (hf.sub_const (a : ℂ)).div (hf.sub_const (b : ℂ))
    (by exact_mod_cast sub_ne_zero.mpr htb)
  have hq' : Tendsto (fun n => (f n - a) / (f n - b)) atTop
      (𝓝 (((t - a) / (t - b) : ℝ) : ℂ)) := by
    convert! hq using 1
    simp
  by_cases ht : a < t ∧ t < b
  · have hneg : (t - a) / (t - b) < 0 :=
      div_neg_of_pos_of_neg (sub_pos.mpr ht.1) (sub_neg.mpr ht.2)
    have hwithin : Tendsto (fun n => (f n - a) / (f n - b)) atTop
        (𝓝[{z : ℂ | 0 ≤ z.im}] (((t - a) / (t - b) : ℝ) : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hq', .of_forall fun n => (zq44 hab (hi n)).le⟩
    have harg := (tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hneg rfl).comp hwithin
    simpa [zq111, ht, Real.pi_ne_zero] using harg.div_const Real.pi
  · have hpos : 0 < (t - a) / (t - b) := by
      by_cases h : t < a
      · exact div_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans hab))
      · have h₁ : a < t := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hta)
        have h₂ : b < t := lt_of_le_of_ne (not_lt.mp (fun h' => ht ⟨h₁, h'⟩)) (Ne.symm htb)
        exact div_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)
    have harg := (continuousAt_arg (Or.inl hpos)).tendsto.comp hq'
    simpa only [zq111, if_neg ht, ← Complex.ofReal_sub, ← Complex.ofReal_div,
      arg_ofReal_of_nonneg hpos.le, zero_div, Function.comp_def] using harg.div_const Real.pi

namespace AtomicProbability

variable {n : ℕ} (μ : AtomicProbability n)

theorem cauchy_im_neg {z : ℂ} (hz : 0 < z.im) : (μ.cauchy z).im < 0 := by
  have h := μ.neg_im_cauchy z.im z.re
  rw [Complex.re_add_im] at h
  linarith [μ.gamma_pos hz z.re]

theorem analyticAt_cauchy {z : ℂ} (hz : ∀ i, z ≠ (μ.point i : ℂ)) :
    AnalyticAt ℂ μ.cauchy z := by
  unfold cauchy
  fun_prop (disch := exact sub_ne_zero.mpr (hz _))

theorem analyticAt_cauchy_upper {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ μ.cauchy z := by
  apply μ.analyticAt_cauchy
  intro i hi
  simp [hi] at hz

end AtomicProbability

end Erdos1132

end

-- Erdos1132.Shared.CauchyRational
/- # Rational formulas and boundary limits for Cauchy transforms

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open scoped BigOperators
open Polynomial Finset Complex Set

namespace Erdos1132.AtomicProbability

variable {n : ℕ} (μ : AtomicProbability n)

def denominator : ℂ[X] := Lagrange.nodal univ (fun i => (μ.point i : ℂ))

def numerator : ℂ[X] :=
  ∑ i, C (μ.mass i : ℂ) * Lagrange.nodal (univ.erase i) (fun j => (μ.point j : ℂ))

theorem denominator_eval_ne_zero {z : ℂ} (hz : ∀ i, z ≠ (μ.point i : ℂ)) :
    μ.denominator.eval z ≠ 0 :=
  Lagrange.eval_nodal_not_at_node (fun i _ => hz i)

theorem numerator_eval {z : ℂ} (hz : ∀ i, z ≠ (μ.point i : ℂ)) :
    μ.numerator.eval z = μ.denominator.eval z * μ.cauchy z := by
  simp only [numerator, eval_finsetSum, eval_mul, eval_C, cauchy, mul_sum]
  apply sum_congr rfl
  intro i _
  have h := congrArg (Polynomial.eval z)
    (Lagrange.nodal_eq_mul_nodal_erase (v := fun j => (μ.point j : ℂ)) (mem_univ i))
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h
  have hzi := sub_ne_zero.mpr (hz i)
  apply (mul_right_cancel₀ hzi)
  rw [mul_assoc _ (_ / _) _, div_mul_cancel₀ _ hzi]
  dsimp [denominator]
  linear_combination -(μ.mass i : ℂ) * h

theorem finite_boundary_fiber (v : ℝ) : {t : ℝ | μ.boundary t = v}.Finite := by
  let q : ℂ[X] := C (v : ℂ) * μ.denominator - μ.numerator
  have heval {z : ℂ} (hz : ∀ i, z ≠ (μ.point i : ℂ)) :
      q.eval z = μ.denominator.eval z * ((v : ℂ) - μ.cauchy z) := by
    simp only [q, eval_sub, eval_mul, eval_C, μ.numerator_eval hz]
    ring
  have hI (i : Fin n) : I ≠ (μ.point i : ℂ) := by
    intro hi
    have := congrArg Complex.im hi
    norm_num at this
  have hq : q ≠ 0 := by
    intro hq
    have h := heval hI
    rw [hq, eval_zero] at h
    have hc : (v : ℂ) = μ.cauchy I := sub_eq_zero.mp
      ((mul_eq_zero.mp h.symm).resolve_left (μ.denominator_eval_ne_zero hI))
    have hi := μ.cauchy_im_neg (z := I) (by simp)
    rw [← hc] at hi
    simp at hi
  have hf : {t : ℝ | q.IsRoot (t : ℂ)}.Finite :=
    Set.Finite.preimage Complex.ofReal_injective.injOn (Polynomial.finite_setOfPred_isRoot hq)
  apply ((Set.finite_range μ.point).union hf).subset
  intro t ht
  by_cases hnode : t ∈ range μ.point
  · exact Or.inl hnode
  · right
    have htn (i : Fin n) : (t : ℂ) ≠ (μ.point i : ℂ) := by
      intro hi
      exact hnode ⟨i, (Complex.ofReal_injective hi).symm⟩
    change q.eval (t : ℂ) = 0
    rw [heval htn, μ.cauchy_ofReal t, ht, sub_self, mul_zero]

theorem ae_regular_boundary_comp (a b : ℝ) {g : ℝ → ℝ} (hg : Function.Injective g) :
    ∀ᵐ t, (∀ i, g t ≠ μ.point i) ∧ μ.boundary (g t) ≠ a ∧ μ.boundary (g t) ≠ b := by
  have hfinite : (range μ.point ∪ {t | μ.boundary t = a} ∪ {t | μ.boundary t = b}).Finite :=
    ((Set.finite_range μ.point).union (μ.finite_boundary_fiber a)).union (μ.finite_boundary_fiber b)
  have hnull := (Set.Finite.preimage hg.injOn hfinite).measure_zero (μ := MeasureTheory.volume)
  have hae : ∀ᵐ t, t ∉ g ⁻¹' (range μ.point ∪ {t | μ.boundary t = a} ∪ {t | μ.boundary t = b}) := by
    apply MeasureTheory.ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [hae] with t ht
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, not_or] at ht
  exact ⟨fun i hi => ht.1.1 ⟨i, hi.symm⟩, ht.1.2, ht.2⟩

end Erdos1132.AtomicProbability

end

-- Erdos1132.Shared.BoundaryMeasure
/- # The boundary harmonic-measure identity

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open MeasureTheory Filter InnerProductSpace Metric Set Complex
open scoped Topology

namespace Erdos1132

def zq136 (j : ℕ) : ℝ := 1 - 1 / ((j : ℝ) + 1)

theorem zq108 (j : ℕ) : zq136 j ∈ Ico 0 1 := by
  have hp : 0 < (j : ℝ) + 1 := by positivity
  have hd : 1 / ((j : ℝ) + 1) ≤ 1 := (div_le_one hp).mpr
    (by linarith [Nat.cast_nonneg j (α := ℝ)])
  have hd' : 0 < 1 / ((j : ℝ) + 1) := by positivity
  dsimp [zq136]
  constructor <;> linarith

theorem zq81 : Tendsto zq136 atTop (𝓝 1) := by
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  convert! hc.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1
  norm_num

theorem zq54 {h : ℝ} (hh : 0 < h) (x : ℝ) (f : ℝ → ℝ) :
    (∫ y, zq127 h (y - x) * f y) =
      ∫ t, zq127 1 t * f (x + h * t) := by
  have hi : Function.Injective (fun t : ℝ => x + h * t) := by
    intro s t hst
    exact (mul_left_cancel₀ hh.ne') (add_left_cancel hst)
  have hs : Function.Surjective (fun t : ℝ => x + h * t) := by
    intro y
    refine ⟨(y - x) / h, ?_⟩
    field_simp
    ring
  have hd (t : ℝ) : HasDerivAt (fun t => x + h * t) h t := by
    convert! ((hasDerivAt_id t).const_mul h).const_add x using 1
    simp
  have he := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (hd t).hasDerivWithinAt) hi.injOn
    (fun y => zq127 h (y - x) * f y)
  simp only [image_univ, hs.range_eq, Measure.restrict_univ, abs_of_pos hh,
    smul_eq_mul] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards with t
  unfold zq127
  field_simp
  ring

namespace AtomicProbability

variable {n : ℕ} (μ : AtomicProbability n)

theorem boundary_measure_stereographic {a b h : ℝ} (hab : a < b) (hh : 0 < h) (x : ℝ) :
    (∫ t, zq127 1 t *
      (if a < μ.boundary (x + h * t) ∧ μ.boundary (x + h * t) < b then 1 else 0)) =
      zq111 a b (μ.cauchy ((x : ℂ) + h * I)) := by
  let u : ℂ → ℝ := fun w => zq111 a b (μ.cauchy (cayley x h w))
  have hu : HarmonicOnNhd u (ball 0 1) := by
    intro w hw
    have hwn : ‖w‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
    have hc : 0 < (cayley x h w).im := zq129 x hh hwn
    have hw1 : w ≠ 1 := by intro he; simp [he] at hwn
    exact zq3 hab
      ((μ.analyticAt_cauchy_upper hc).comp (f := cayley x h) (zq104 x h hw1))
      (μ.cauchy_im_neg hc)
  let r := zq136
  have hr := zq108
  have hrt := zq81
  have hinj : Function.Injective (fun t : ℝ => x + h * t) := by
    intro s t hst
    exact (mul_left_cancel₀ hh.ne') (add_left_cancel hst)
  have hl : ∀ᵐ t, Tendsto (fun j => u ((r j : ℂ) * zq128 t)) atTop
      (𝓝 (if a < μ.boundary (x + h * t) ∧ μ.boundary (x + h * t) < b then 1 else 0)) := by
    filter_upwards [μ.ae_regular_boundary_comp a b hinj] with t ht
    have hc := (μ.analyticAt_cauchy (z := ((x + h * t : ℝ) : ℂ))
      (fun i hi => ht.1 i (Complex.ofReal_injective hi))).continuousAt
    have hlim := hc.tendsto.comp (zq72 x h t hrt)
    rw [μ.cauchy_ofReal] at hlim
    apply zq15 hab ht.2.1 ht.2.2 hlim
    intro j
    apply μ.cauchy_im_neg
    apply zq129 x hh
    simpa [zq94, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hr j).1] using (hr j).2
  have he := zq45 hu (fun w _ => zq21 a b _)
    r hr _ hl
  simpa only [u, zq141] using he

/-- Boundary harmonic measure for a finite positive Cauchy transform. -/
theorem boundary_harmonic_measure {a b h : ℝ} (hab : a < b) (hh : 0 < h) (x : ℝ) :
    (∫ y, zq127 h (x - y) *
      (if a < μ.boundary y ∧ μ.boundary y < b then 1 else 0)) =
      zq111 a b (μ.cauchy ((x : ℂ) + h * I)) := by
  rw [← μ.boundary_measure_stereographic hab hh x,
    ← zq54 hh x (fun y => if a < μ.boundary y ∧ μ.boundary y < b then 1 else 0)]
  apply integral_congr_ae
  filter_upwards with y
  rw [show x - y = -(y - x) by ring, zq103]

end AtomicProbability

end Erdos1132

end

-- Erdos1132.Shared.PoissonSemigroup
/- # The convolution identity for Poisson kernels

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open scoped BigOperators Topology
open MeasureTheory Filter Complex InnerProductSpace Metric

namespace Erdos1132.AtomicProbability

variable {n : ℕ} (μ : AtomicProbability n)

theorem norm_cauchy_le {z : ℂ} {h : ℝ} (hh : 0 < h) (hz : h ≤ z.im) :
    ‖μ.cauchy z‖ ≤ 1 / h := by
  have hd (i : Fin n) : h ≤ ‖z - (μ.point i : ℂ)‖ := by
    calc
      h ≤ z.im := hz
      _ ≤ |(z - (μ.point i : ℂ)).im| := by simpa using le_abs_self z.im
      _ ≤ ‖z - (μ.point i : ℂ)‖ := Complex.abs_im_le_norm _
  unfold cauchy
  calc
    _ ≤ ∑ i, ‖(μ.mass i : ℂ) / (z - μ.point i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, μ.mass i / h := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (μ.mass_nonneg i)]
      exact div_le_div_of_nonneg_left (μ.mass_nonneg i) hh (hd i)
    _ = 1 / h := by rw [← Finset.sum_div, μ.sum_mass]

theorem gamma_semigroup_add {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (x : ℝ) :
    μ.gamma (h + s) x = ∫ y, zq127 s (x - y) * μ.gamma h y := by
  let u : ℂ → ℝ := fun w => -(μ.cauchy (cayley x s w + h * I)).im
  have hu : HarmonicOnNhd u (ball 0 1) := by
    intro w hw
    have hwn : ‖w‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
    have hc := zq129 x hs hwn
    have hcz : 0 < (cayley x s w + h * I).im := by simpa using add_pos hc hh
    have hw1 : w ≠ 1 := by intro he; simp [he] at hwn
    have hca : AnalyticAt ℂ (fun w => cayley x s w + h * I) w := by
      have ha := zq104 x s hw1
      fun_prop
    exact ((μ.analyticAt_cauchy_upper hcz).comp
      (f := fun w => cayley x s w + h * I) hca).harmonicAt_im.neg
  have hb : ∀ w ∈ ball (0 : ℂ) 1, |u w| ≤ 1 / h := by
    intro w hw
    have hwn : ‖w‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
    have hc := zq129 x hs hwn
    change |-(μ.cauchy (cayley x s w + h * I)).im| ≤ 1 / h
    rw [abs_neg]
    apply (Complex.abs_im_le_norm _).trans
    apply μ.norm_cauchy_le hh
    simpa using (le_add_of_nonneg_left hc.le : h ≤ (cayley x s w).im + h)
  have hl : ∀ᵐ t, Tendsto (fun j => u ((zq136 j : ℂ) * zq128 t)) atTop
      (𝓝 (μ.gamma h (x + s * t))) := by
    apply ae_of_all
    intro t
    have hz : 0 < (((x + s * t : ℝ) : ℂ) + h * I).im := by simpa using hh
    have ht := (zq72 x s t zq81).add_const ((h : ℂ) * I)
    have hc := ((μ.analyticAt_cauchy_upper hz).continuousAt.tendsto.comp ht)
    have hi := (Complex.continuous_im.tendsto _ |>.comp hc).neg
    simpa only [u, Function.comp_def, μ.neg_im_cauchy] using hi
  have he' := zq45 hu hb zq136 zq108
    (fun t => μ.gamma h (x + s * t)) hl
  have hu0 : u 0 = μ.gamma (h + s) x := by
    change -(μ.cauchy (cayley x s 0 + (h : ℂ) * I)).im = μ.gamma (h + s) x
    rw [zq141, show (x : ℂ) + s * I + h * I = (x : ℂ) + (h + s) * I by ring]
    simpa only [Complex.ofReal_add] using μ.neg_im_cauchy (h + s) x
  rw [hu0, ← zq54 hs x (μ.gamma h)] at he'
  rw [← he']
  apply integral_congr_ae
  filter_upwards with y
  rw [show x - y = -(y - x) by ring, zq103]

theorem gamma_semigroup {h s : ℝ} (hh : 0 < h) (hs : h < s) (x : ℝ) :
    μ.gamma s x = ∫ y, zq127 (s - h) (x - y) * μ.gamma h y := by
  simpa only [show h + (s - h) = s by ring] using μ.gamma_semigroup_add hh (sub_pos.mpr hs) x

end Erdos1132.AtomicProbability

end

-- Erdos1132.Shared.TruncatedPotential
/- # Harmonic representation of a truncated potential

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open MeasureTheory Set Complex
open scoped BigOperators

namespace Erdos1132

theorem zq5 {η d : ℝ} (hη : 0 ≤ η) (hd : d ≠ 0) :
    (∫ s in η..1, 1 / (d ^ 2 + s ^ 2)) ≤ Real.pi / (2 * |d|) := by
  have hd' : 0 < |d| := abs_pos.mpr hd
  have he : (fun s : ℝ => 1 / (d ^ 2 + s ^ 2)) =
      fun s => (Real.pi / |d|) * zq127 |d| s := by
    funext s
    unfold zq127
    rw [sq_abs]
    field_simp
    ring
  rw [he, intervalIntegral.integral_const_mul]
  have hi := zq10 hd' 0 η 1
  simp only [sub_zero] at hi
  rw [hi]
  have h0 : 0 ≤ Real.arctan (η / |d|) := Real.arctan_nonneg.mpr (div_nonneg hη hd'.le)
  have h1 := Real.arctan_lt_pi_div_two (1 / |d|)
  field_simp
  nlinarith [Real.pi_pos]

theorem zq31 {η s x y v : ℝ} (hη : 0 < η) (hs : η ≤ s) :
    1 / ((x - v) ^ 2 + s ^ 2) ≤
      (1 + |x - y| / η) ^ 2 / ((y - v) ^ 2 + s ^ 2) := by
  let z : ℂ := (x - v : ℝ) + s * I
  let w : ℂ := (y - v : ℝ) + s * I
  have hn : η ≤ ‖z‖ := by
    apply hs.trans
    simpa [z, abs_of_nonneg (hη.le.trans hs)] using Complex.abs_im_le_norm z
  have hw : ‖w‖ ≤ ‖z‖ + |x - y| := by
    have he : w = z + ((y - x : ℝ) : ℂ) := by dsimp [w, z]; push_cast; ring
    rw [he]
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] using norm_add_le z ((y - x : ℝ) : ℂ)
  have hd : |x - y| ≤ (|x - y| / η) * ‖z‖ := by
    calc
      _ = (|x - y| / η) * η := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)
  have hw' : ‖w‖ ≤ (1 + |x - y| / η) * ‖z‖ := by nlinarith
  have hsq : ‖w‖ ^ 2 ≤ (1 + |x - y| / η) ^ 2 * ‖z‖ ^ 2 := by
    nlinarith [norm_nonneg w, norm_nonneg z, sq_nonneg ((1 + |x - y| / η) * ‖z‖ - ‖w‖)]
  have hposx : 0 < (x - v) ^ 2 + s ^ 2 := by nlinarith
  have hposy : 0 < (y - v) ^ 2 + s ^ 2 := by nlinarith
  apply (div_le_div_iff₀ hposx hposy).mpr
  simp only [Complex.sq_norm] at hsq
  simpa [z, w, normSq_apply, ← pow_two] using hsq

namespace AtomicProbability

variable {n : ℕ} (μ : AtomicProbability n)

def truncatedPotential (η x : ℝ) : ℝ := (2 / Real.pi) * ∫ s in η..1, μ.gamma s x / s

theorem gamma_div {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    μ.gamma s x / s = ∑ i, μ.mass i / ((x - μ.point i) ^ 2 + s ^ 2) := by
  unfold gamma
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

theorem continuousOn_gamma_div {η : ℝ} (hη : 0 < η) (x : ℝ) :
    ContinuousOn (fun s => μ.gamma s x / s) (Ici η) := by
  have hc : ContinuousOn (fun s => ∑ i, μ.mass i / ((x - μ.point i) ^ 2 + s ^ 2)) (Ici η) := by
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.div (by fun_prop) (fun s hs => ne_of_gt (by
      have : η ≤ s := hs
      nlinarith [sq_nonneg (x - μ.point i)]))
  apply hc.congr
  intro s hs
  exact μ.gamma_div (ne_of_gt (lt_of_lt_of_le hη hs)) x

theorem intervalIntegrable_gamma_div {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (x : ℝ) :
    IntervalIntegrable (fun s => μ.gamma s x / s) volume η 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hη1]
  exact (μ.continuousOn_gamma_div hη x).mono Icc_subset_Ici_self

theorem truncatedPotential_nonneg {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (x : ℝ) :
    0 ≤ μ.truncatedPotential η x := by
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg hη1
  intro s hs
  exact div_nonneg (μ.gamma_pos (lt_of_lt_of_le hη hs.1) x).le (hη.le.trans hs.1)

theorem truncatedPotential_local {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (x y : ℝ) :
    μ.truncatedPotential η x ≤ (1 + |x - y| / η) ^ 2 * μ.truncatedPotential η y := by
  unfold truncatedPotential
  rw [mul_left_comm ((1 + |x - y| / η) ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hη1 (μ.intervalIntegrable_gamma_div hη hη1 x)
    ((μ.intervalIntegrable_gamma_div hη hη1 y).const_mul _)
  intro s hs
  rw [μ.gamma_div (ne_of_gt (hη.trans_le hs.1)), μ.gamma_div (ne_of_gt (hη.trans_le hs.1)),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hb := mul_le_mul_of_nonneg_left (zq31 (x := x) (y := y)
    (v := μ.point i) hη hs.1) (μ.mass_nonneg i)
  convert! hb using 1 <;> ring

theorem truncatedPotential_le_absolute {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {x : ℝ} (hx : ∀ i, x ≠ μ.point i) :
    μ.truncatedPotential η x ≤ ∑ i, μ.mass i / |x - μ.point i| := by
  have hi (i : Fin n) : IntervalIntegrable
      (fun s => μ.mass i / ((x - μ.point i) ^ 2 + s ^ 2)) volume η 1 := by
    apply Continuous.intervalIntegrable
    exact continuous_const.div (by fun_prop) (fun s => ne_of_gt (by
      have := sq_pos_of_ne_zero (sub_ne_zero.mpr (hx i))
      nlinarith [sq_nonneg s]))
  have he : (∫ s in η..1, μ.gamma s x / s) =
      ∑ i, ∫ s in η..1, μ.mass i / ((x - μ.point i) ^ 2 + s ^ 2) := by
    rw [← intervalIntegral.integral_finsetSum (fun i _ => hi i)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hη1] at hs
    exact μ.gamma_div (ne_of_gt (hη.trans_le hs.1)) x
  rw [truncatedPotential, he, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he' : (∫ s in η..1, μ.mass i / ((x - μ.point i) ^ 2 + s ^ 2)) =
      μ.mass i * ∫ s in η..1, 1 / ((x - μ.point i) ^ 2 + s ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    ring
  rw [he']
  have hb := mul_le_mul_of_nonneg_left
    (zq5 hη.le (sub_ne_zero.mpr (hx i))) (μ.mass_nonneg i)
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 / Real.pi by positivity)
  convert! hb' using 1
  field_simp

end AtomicProbability
end Erdos1132

end

-- Erdos1132.Shared.LogKernel
/- # The logarithmic average of Poisson kernels

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open MeasureTheory Set

namespace Erdos1132

def zq145 (h η t : ℝ) : ℝ := (∫ s in Icc η 1, zq127 (s - h) t / s) / (-Real.log η)

theorem measurable_poissonKernel : Measurable (fun p : ℝ × ℝ => zq127 p.1 p.2) := by
  unfold zq127
  fun_prop

theorem zq109 {h : ℝ} (hh : 0 < h) (t : ℝ) :
    zq127 h t ≤ 1 / (Real.pi * h) := by
  unfold zq127
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [Real.pi_pos, sq_nonneg t]

theorem zq85 {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fun s : ℝ => 1 / s) (Icc η 1) := by
  apply ContinuousOn.integrableOn_Icc
  exact continuousOn_const.div continuousOn_id (fun s hs => ne_of_gt (hη.trans_le hs.1))

theorem zq86 {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    (∫ s in Icc η 1, 1 / s) = -Real.log η := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hη1,
    integral_one_div_of_pos hη zero_lt_one]
  simp

theorem zq32 {h η : ℝ} (hη : 0 < η) (hhη : h < η) :
    Integrable (fun p : ℝ × ℝ => zq127 (p.1 - h) p.2 / p.1)
      ((volume.restrict (Icc η 1)).prod volume) := by
  have hm : Measurable (fun p : ℝ × ℝ => zq127 (p.1 - h) p.2 / p.1) := by
    unfold zq127
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (zq42 (sub_pos.mpr (hhη.trans_le hs.1)).le).div_const s
  · apply (zq85 hη).congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsh : 0 < s - h := sub_pos.mpr (hhη.trans_le hs.1)
    have hs0 : 0 < s := hη.trans_le hs.1
    simp only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (zq105 hsh _).le hs0.le),
      integral_div, zq62 hsh]

theorem zq80 {h η : ℝ} (hη : 0 < η) (hhη : h < η) :
    Integrable (zq145 h η) :=
  (zq32 hη hhη).integral_prod_right.div_const _

theorem zq110 {h η : ℝ} (hη : 0 < η) (hhη : h < η) (hη1 : η < 1) (t : ℝ) :
    0 ≤ zq145 h η t := by
  apply div_nonneg _ (neg_nonneg.mpr (Real.log_nonpos hη.le hη1.le))
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact div_nonneg (zq105 (sub_pos.mpr (hhη.trans_le hs.1)) t).le (hη.le.trans hs.1)

theorem zq132 (h η t : ℝ) : zq145 h η (-t) = zq145 h η t := by
  simp only [zq145, zq103]

theorem zq95 {h η : ℝ} (hη : 0 < η) (hhη : h < η) (hη1 : η < 1) :
    (∫ t, zq145 h η t) = 1 := by
  simp only [zq145]
  rw [integral_div,
    ← integral_integral_swap (zq32 hη hhη)]
  have he : (∫ s in Icc η 1, ∫ t, zq127 (s - h) t / s) = -Real.log η := by
    rw [← zq86 hη hη1.le]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [integral_div, zq62 (sub_pos.mpr (hhη.trans_le hs.1))]
  rw [he, div_self (ne_of_gt (neg_pos.mpr (Real.log_neg hη hη1)))]

theorem zq74 {h η s : ℝ} (hη : 0 < η) (hhη : h < η) (hs : η ≤ s) (t : ℝ) :
    zq127 (s - h) t / s ≤ 1 / (Real.pi * (η - h) * η) := by
  have hs0 := hη.trans_le hs
  have hsh := sub_pos.mpr (hhη.trans_le hs)
  calc
    _ ≤ (1 / (Real.pi * (s - h))) / s :=
      div_le_div_of_nonneg_right (zq109 hsh t) hs0.le
    _ = 1 / (Real.pi * (s - h) * s) := by rw [div_div]
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
      · exact hs
      · exact hη.le
      · positivity)

theorem zq87 {h η : ℝ} (hη : 0 < η) (hhη : h < η) :
    Continuous (zq145 h η) := by
  apply Continuous.div_const
  apply continuous_of_dominated (bound := fun _ => 1 / (Real.pi * (η - h) * η))
  · intro t
    have hm : Measurable (fun s => zq127 (s - h) t / s) := by
      unfold zq127
      fun_prop
    exact hm.aestronglyMeasurable
  · intro t
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
      (zq105 (sub_pos.mpr (hhη.trans_le hs.1)) t).le (hη.le.trans hs.1))]
    exact zq74 hη hhη hs.1 t
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (zq43 (sub_pos.mpr (hhη.trans_le hs.1))).div_const s

end Erdos1132

end

-- Erdos1132.Shared.KernelOperator
/- # Integral operators for nonnegative convolution kernels

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open MeasureTheory Set Complex

namespace Erdos1132

theorem zq1 {h η : ℝ} (hη : 0 < η) (hhη : h < η) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ => zq127 (p.1 - h) (x - p.2) / p.1)
      ((volume.restrict (Icc η 1)).prod volume) := by
  have hm : Measurable (fun p : ℝ × ℝ => zq127 (p.1 - h) (x - p.2) / p.1) := by
    unfold zq127
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact ((zq42 (sub_pos.mpr (hhη.trans_le hs.1)).le).comp_sub_left x).div_const s
  · apply (zq85 hη).congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsh : 0 < s - h := sub_pos.mpr (hhη.trans_le hs.1)
    have hs0 : 0 < s := hη.trans_le hs.1
    simp only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (zq105 hsh _).le hs0.le),
      integral_div, integral_sub_left_eq_self, zq62 hsh]

theorem zq92 {h η : ℝ} (hη : 0 < η) (hhη : h < η) (x : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) :
    (∫ y, zq145 h η (x - y) * f y) =
      (∫ s in Icc η 1, (∫ y, zq127 (s - h) (x - y) * f y) / s) / (-Real.log η) := by
  have hbase := zq1 hη hhη x
  have hint : Integrable (fun p : ℝ × ℝ =>
      zq127 (p.1 - h) (x - p.2) / p.1 * f p.2)
      ((volume.restrict (Icc η 1)).prod volume) := by
    apply (hbase.norm.const_mul M).mono'
    · exact (hbase.aestronglyMeasurable.mul (hf.comp measurable_snd).aestronglyMeasurable)
    · apply ae_of_all
      intro p
      rw [norm_mul]
      calc
        _ ≤ ‖zq127 (p.1 - h) (x - p.2) / p.1‖ * M :=
          mul_le_mul_of_nonneg_left (hM p.2) (norm_nonneg _)
        _ = _ := mul_comm _ _
  have he (y : ℝ) : zq145 h η (x - y) * f y =
      (∫ s in Icc η 1, zq127 (s - h) (x - y) / s * f y) / (-Real.log η) := by
    rw [integral_mul_const, zq145]
    ring
  simp_rw [he]
  rw [integral_div, ← integral_integral_swap hint]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  ring

namespace AtomicProbability

variable {n : ℕ} (μ : AtomicProbability n)

theorem continuous_gamma {h : ℝ} (hh : 0 < h) : Continuous (μ.gamma h) := by
  unfold gamma
  apply continuous_finsetSum
  intro i _
  exact continuous_const.div (by fun_prop) (fun x => ne_of_gt (by positivity))

theorem gamma_le_one_div {h : ℝ} (hh : 0 < h) (x : ℝ) : μ.gamma h x ≤ 1 / h := by
  rw [← μ.neg_im_cauchy h x]
  calc
    _ ≤ |(μ.cauchy ((x : ℂ) + h * I)).im| := neg_le_abs _
    _ ≤ ‖μ.cauchy ((x : ℂ) + h * I)‖ := abs_im_le_norm _
    _ ≤ 1 / h := μ.norm_cauchy_le hh (by simp)

theorem truncatedPotential_operator {h η : ℝ} (hh : 0 < h) (hhη : h < η) (hη1 : η < 1) (x : ℝ) :
    μ.truncatedPotential η x =
      (2 / Real.pi) * (-Real.log η) * ∫ y, zq145 h η (x - y) * μ.gamma h y := by
  have hη : 0 < η := hh.trans hhη
  have hm := zq92 hη hhη x (μ.continuous_gamma hh).measurable
    (fun y => by rw [abs_of_pos (μ.gamma_pos hh y)]; exact μ.gamma_le_one_div hh y)
  rw [hm]
  have he : (∫ s in Icc η 1, (∫ y, zq127 (s - h) (x - y) * μ.gamma h y) / s) =
      ∫ s in η..1, μ.gamma s x / s := by
    rw [intervalIntegral.integral_of_le hη1.le, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [← μ.gamma_semigroup hh (hhη.trans_le hs.1)]
  rw [he, truncatedPotential]
  have hl : Real.log η ≠ 0 := (Real.log_neg hη hη1).ne
  field_simp

end AtomicProbability
end Erdos1132

end

-- Erdos1132.Shared.Chebyshev
/- # Chebyshev approximation to the Cauchy kernel

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

namespace Erdos1132

open Polynomial.Chebyshev

theorem zq68 (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1) 1) :
    ‖(T ℂ k).eval (t : ℂ)‖ ≤ 1 := by
  rw [← complex_ofReal_eval_T, Complex.norm_real, Real.norm_eq_abs,
    ← Real.cos_arccos ht.1 ht.2, T_real_cos]
  exact Real.abs_cos_le_one _

private theorem zq147 (x : ℝ) : Real.sinh |x| = |Real.sinh x| := by
  by_cases hx : 0 ≤ x
  · simp [abs_of_nonneg hx, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    simp [abs_of_nonpos hx', Real.sinh_neg,
      abs_of_nonpos (Real.sinh_nonpos_iff.mpr hx')]

theorem zq137 (z : ℂ) :
    ‖Complex.cos z‖ ^ 2 = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.cos_eq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.cos_ofReal_re,
    Complex.cosh_ofReal_re, Complex.cos_ofReal_im, Complex.cosh_ofReal_im,
    Complex.sin_ofReal_re, Complex.sinh_ofReal_re, Complex.sin_ofReal_im,
    Complex.sinh_ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im,
    Complex.mul_im, mul_zero, zero_mul, add_zero, sub_zero, zero_sub,
    mul_one]
  have h := congrArg (fun a : ℝ => a * Real.sinh z.im ^ 2)
    (Real.sin_sq_add_cos_sq z.re)
  nlinarith [Real.cosh_sq z.im]

theorem zq52 (z : ℂ) :
    Real.sinh |z.im| ≤ ‖Complex.cos z‖ := by
  rw [zq147]
  have h := zq137 z
  nlinarith [sq_abs (Real.sinh z.im), abs_nonneg (Real.sinh z.im),
    norm_nonneg (Complex.cos z), sq_nonneg (Real.cos z.re)]

theorem zq58 (z : ℂ) :
    |(Complex.cos z).im| ≤ Real.sinh |z.im| := by
  rw [Complex.cos_eq]
  simp only [Complex.sub_im, Complex.mul_im, Complex.cos_ofReal_re,
    Complex.cosh_ofReal_re, Complex.cos_ofReal_im, Complex.cosh_ofReal_im,
    Complex.sin_ofReal_re, Complex.sinh_ofReal_re, Complex.sin_ofReal_im,
    Complex.sinh_ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, add_zero, sub_zero, zero_sub, mul_one,
    abs_neg, abs_mul]
  rw [zq147]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)

theorem zq118 {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) : h / 2 ≤ Real.arsinh h := by
  have hp : 0 < 1 + h := by linarith
  have hs : 1 ≤ Real.sqrt (1 + h ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg h]
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have hfrac : h / 2 ≤ 1 - (1 + h)⁻¹ := by
    rw [show 1 - (1 + h)⁻¹ = h / (1 + h) by field_simp; ring]
    apply (le_div_iff₀ hp).mpr
    nlinarith
  exact hfrac.trans (hl.trans (Real.log_le_log hp (by linarith)))

/-- Exponential growth off the interval, in the form used for Cauchy cancellation. -/
theorem zq76 (k : ℕ) {z : ℂ} {h : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hz : h ≤ |z.im|) :
    Real.sinh ((k : ℝ) * h / 2) ≤ ‖(T ℂ k).eval z‖ := by
  obtain ⟨θ, rfl⟩ := Complex.cos_surjective z
  have hθ : h / 2 ≤ |θ.im| := by
    apply (zq118 hh hh1).trans
    rw [← Real.arsinh_sinh |θ.im|]
    exact Real.arsinh_le_arsinh.mpr (hz.trans (zq58 θ))
  rw [T_complex_cos]
  apply le_trans _ (zq52 ((k : ℤ) * θ))
  apply Real.sinh_le_sinh.mpr
  simp only [Int.cast_natCast, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, add_zero, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  nlinarith

end Erdos1132

end

-- Erdos1132.Shared.Cancellation
/- # Chebyshev approximation and signed Cauchy cancellation

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open scoped BigOperators
open Polynomial Finset

namespace Erdos1132.Nodes

variable {n : ℕ} (X : Nodes n)

theorem signedMass_cancellation_complex {p : ℂ[X]} (hp : p.degree < (n - 1 : ℕ)) :
    ∑ i, (X.signedMass i : ℂ) * p.eval (X.point i : ℂ) = 0 := by
  have hinj : Function.Injective (fun i => (X.point i : ℂ)) :=
    Complex.ofReal_injective.comp X.injective
  have hpn : p.degree < (n : ℕ) :=
    hp.trans_le (by exact_mod_cast Nat.sub_le n 1)
  have h := Lagrange.coeff_eq_sum hinj.injOn (s := univ) (P := p)
    (by simpa using hpn)
  have hc : p.coeff (n - 1) = 0 := Polynomial.coeff_eq_zero_of_degree_lt hp
  simp only [card_univ, Fintype.card_fin, hc] at h
  have hw : ∑ i, (X.weight i : ℂ) * p.eval (X.point i : ℂ) = 0 := by
    apply Eq.trans ?_ h.symm
    apply sum_congr rfl
    intro i _
    simp [weight, Lagrange.nodalWeight, prod_inv_distrib, div_eq_mul_inv, mul_comm]
  simp only [signedMass, Complex.ofReal_div, div_mul_eq_mul_div, ← sum_div, hw, zero_div]

/-- Polynomial cancellation applied to the divided difference at `z`. -/
theorem cauchy_polynomial_identity {p : ℂ[X]} (hp : p.degree ≤ (n - 1 : ℕ))
    {z : ℂ} (hz : ∀ i, z ≠ (X.point i : ℂ)) :
    p.eval z * X.signedCauchy z =
      ∑ i, (X.signedMass i : ℂ) / (z - X.point i) * p.eval (X.point i : ℂ) := by
  let q := p /ₘ (Polynomial.X - C z)
  have hq : q.degree < (n - 1 : ℕ) := by
    by_cases hp0 : p = 0
    · simp [q, hp0]
    · exact (degree_divByMonic_lt p (Polynomial.X - C z) hp0 (by simp)).trans_le hp
  have hc := X.signedMass_cancellation_complex hq
  have hi (i : Fin n) :
      (X.signedMass i : ℂ) / (z - X.point i) * p.eval (X.point i : ℂ) =
        p.eval z * ((X.signedMass i : ℂ) / (z - X.point i)) -
          (X.signedMass i : ℂ) * q.eval (X.point i : ℂ) := by
    have h := congrArg (Polynomial.eval (X.point i : ℂ))
      (modByMonic_add_div p (Polynomial.X - C z))
    rw [modByMonic_X_sub_C_eq_C_eval] at h
    simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X] at h
    have hzi := sub_ne_zero.mpr (hz i)
    field_simp
    linear_combination -(X.signedMass i : ℂ) * h
  simp_rw [hi]
  rw [sum_sub_distrib, hc, sub_zero, ← mul_sum]
  rfl

theorem cauchy_polynomial_bound (hn : 0 < n) {p : ℂ[X]}
    (hp : p.degree ≤ (n - 1 : ℕ)) (hb : ∀ i, ‖p.eval (X.point i : ℂ)‖ ≤ 1)
    {z : ℂ} {h : ℝ} (hh : 0 < h) (hz : h ≤ |z.im|) :
    ‖p.eval z‖ * ‖X.signedCauchy z‖ ≤ 1 / h := by
  have hzn (i : Fin n) : h ≤ ‖z - (X.point i : ℂ)‖ := by
    exact hz.trans (by simpa using Complex.abs_im_le_norm (z - (X.point i : ℂ)))
  have hzne (i : Fin n) : z ≠ (X.point i : ℂ) := by
    intro he
    simpa [he] using hh.trans_le (hzn i)
  rw [← norm_mul, X.cauchy_polynomial_identity hp hzne]
  calc
    ‖∑ i, (X.signedMass i : ℂ) / (z - X.point i) * p.eval (X.point i : ℂ)‖
        ≤ ∑ i, ‖(X.signedMass i : ℂ) / (z - X.point i) * p.eval (X.point i : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, X.mass i / h := by
      apply sum_le_sum
      intro i _
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, X.abs_signedMass hn]
      calc
        X.mass i / ‖z - (X.point i : ℂ)‖ * ‖p.eval (X.point i : ℂ)‖
            ≤ X.mass i / ‖z - (X.point i : ℂ)‖ :=
          mul_le_of_le_one_right (div_nonneg (X.mass_pos hn i).le (norm_nonneg _)) (hb i)
        _ ≤ X.mass i / h :=
          div_le_div_of_nonneg_left (X.mass_pos hn i).le hh (hzn i)
    _ = 1 / h := by rw [← sum_div, X.sum_mass hn]

theorem cauchy_chebyshev_bound (hn : 2 ≤ n) {z : ℂ} {h : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hz : h ≤ |z.im|) :
    ‖X.signedCauchy z‖ ≤ 1 / (h * Real.sinh ((n - 1 : ℕ) * h / 2)) := by
  have hp : (Polynomial.Chebyshev.T ℂ (n - 1 : ℕ)).degree ≤ (n - 1 : ℕ) := by
    simp [Polynomial.Chebyshev.degree_T]
  have hb := X.cauchy_polynomial_bound (by omega) hp
    (fun i => zq68 (n - 1) (X.mem_interval i)) hh hz
  have hl := zq76 (n - 1) hh.le hh1 hz
  have hs : 0 < Real.sinh ((n - 1 : ℕ) * h / 2) := by
    apply Real.sinh_pos_iff.mpr
    have hnn : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
    positivity
  have hm := (mul_le_mul_of_nonneg_right hl (norm_nonneg (X.signedCauchy z))).trans hb
  rw [← div_div]
  apply (le_div_iff₀ hs).mpr
  simpa [mul_comm] using hm

theorem cancellation_ratio_bound (hn : 2 ≤ n) {h x : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hx : x ∈ Set.Icc (-1) 1) :
    ‖X.signedCauchy ((x : ℂ) + h * Complex.I)‖ /
        (X.probability (by omega)).gamma h x ≤
      (4 + h ^ 2) / (h ^ 2 * Real.sinh ((n - 1 : ℕ) * h / 2)) := by
  have hg := (X.probability (by omega)).gamma_lower hh hx X.mem_interval
  have hb := X.cauchy_chebyshev_bound hn hh hh1
    (z := (x : ℂ) + h * Complex.I) (by simp [abs_of_pos hh])
  have hd : 0 < h / (4 + h ^ 2) := by positivity
  calc
    _ ≤ ‖X.signedCauchy ((x : ℂ) + h * Complex.I)‖ / (h / (4 + h ^ 2)) :=
      div_le_div_of_nonneg_left (norm_nonneg _) hd hg
    _ ≤ (1 / (h * Real.sinh ((n - 1 : ℕ) * h / 2))) / (h / (4 + h ^ 2)) :=
      div_le_div_of_nonneg_right hb hd.le
    _ = _ := by field_simp

end Erdos1132.Nodes

end

-- Erdos1132.Shared.Scales
/- # Row sizes, heights, and the cancellation error

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open Filter
open scoped Topology

namespace Erdos1132

def rowSize (n : ℕ) : ℝ := n + 2

def height (a : ℝ) (n : ℕ) : ℝ := rowSize n ^ (-a)

theorem zq122 (n : ℕ) : 2 ≤ rowSize n := by
  dsimp [rowSize]
  linarith [Nat.cast_nonneg n (α := ℝ)]

theorem zq139 (n : ℕ) : 0 < rowSize n := lt_of_lt_of_le (by norm_num) (zq122 n)

theorem zq115 : Tendsto rowSize atTop atTop := by
  exact tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop

theorem zq142 (a : ℝ) (n : ℕ) : 0 < height a n := Real.rpow_pos_of_pos (zq139 n) _

theorem zq126 {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : height a n ≤ 1 := by
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [zq122 n]) (neg_nonpos.mpr ha)

theorem zq130 {a : ℝ} (ha : 0 < a) (n : ℕ) : height a n < 1 := by
  exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith [zq122 n]) (neg_neg_of_pos ha)

theorem zq116 {a b : ℝ} (hab : b < a) (n : ℕ) : height a n < height b n := by
  exact Real.rpow_lt_rpow_of_exponent_lt (by linarith [zq122 n]) (neg_lt_neg hab)

theorem zq123 {a : ℝ} (ha : 0 < a) : Tendsto (height a) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp zq115

theorem zq133 (a b : ℝ) (n : ℕ) : height a n / height b n = height (a - b) n := by
  dsimp [height]
  rw [← Real.rpow_sub (zq139 n)]
  congr 1
  ring

theorem zq78 {a b : ℝ} (hab : b < a) :
    Tendsto (fun n => height a n / height b n) atTop (𝓝 0) := by
  simp_rw [zq133]
  exact zq123 (sub_pos.mpr hab)

theorem zq120 (a : ℝ) (n : ℕ) : -Real.log (height a n) = a * Real.log (rowSize n) := by
  rw [height, Real.log_rpow (zq139 n)]
  ring

theorem zq96 (a : ℝ) (n : ℕ) :
    rowSize n * height a n = rowSize n ^ (1 - a) := by
  rw [sub_eq_add_neg, Real.rpow_add (zq139 n), Real.rpow_one]
  rfl

theorem zq55 {a : ℝ} (ha : a < 1) :
    Tendsto (fun n => rowSize n ^ (2 * a) * Real.exp (-(rowSize n ^ (1 - a)) / 4))
      atTop (𝓝 0) := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp zq115
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (2 * a / (1 - a)) (1 / 4) (by norm_num)).comp ht
  convert! hl using 1
  funext n
  dsimp only [Function.comp_apply]
  rw [← Real.rpow_mul (zq139 n).le,
    mul_div_cancel₀ _ (sub_ne_zero.mpr ha.ne' )]
  congr 2
  ring

theorem zq82 {t : ℝ} (ht : 1 ≤ t) : Real.exp t / 4 ≤ Real.sinh t := by
  have he : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hn : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.sinh_eq]
  linarith


/-- A uniform error bound for every row with `n + 2` distinct nodes. -/
def zq107 (a : ℝ) (n : ℕ) : ℝ :=
  20 * (rowSize n ^ (2 * a) * Real.exp (-(rowSize n ^ (1 - a)) / 4))

theorem zq39 {a : ℝ} (ha : a < 1) :
    Tendsto (zq107 a) atTop (𝓝 0) := by
  convert! (zq55 ha).const_mul 20 using 1
  norm_num

theorem cancellationError_nonneg (a : ℝ) (n : ℕ) : 0 ≤ zq107 a n := by
  exact mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg (zq139 n).le _) (Real.exp_pos _).le)

theorem zq11 {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∀ᶠ n in atTop, ∀ X : Nodes (n + 2), ∀ (x : ℝ), x ∈ Set.Icc (-1) 1 →
      ‖X.signedCauchy ((x : ℂ) + height a n * Complex.I)‖ /
        (X.probability (by omega)).gamma (height a n) x ≤ zq107 a n := by
  have ht : Tendsto (fun n => rowSize n ^ (1 - a) / 4) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr ha1)).comp zq115).atTop_div_const (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn X x hx
  let h := height a n
  have hh : 0 < h := zq142 a n
  have hh1 : h ≤ 1 := zq126 ha.le n
  have heq : rowSize n ^ (1 - a) / 4 = rowSize n * h / 4 := by
    rw [zq96]
  have harg : rowSize n ^ (1 - a) / 4 ≤ ((n + 2 - 1 : ℕ) : ℝ) * h / 2 := by
    rw [heq]
    have he : ((n + 2 - 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_cast
    rw [he]
    dsimp [rowSize]
    nlinarith [Nat.cast_nonneg n (α := ℝ)]
  have hs := (zq82 hn).trans (Real.sinh_le_sinh.mpr harg)
  have hden : 0 < h ^ 2 * (Real.exp (rowSize n ^ (1 - a) / 4) / 4) := by positivity
  have hb := X.cancellation_ratio_bound (by omega) hh hh1 hx
  apply hb.trans
  calc
    (4 + h ^ 2) / (h ^ 2 * Real.sinh (((n + 2 - 1 : ℕ) : ℝ) * h / 2))
      ≤ (4 + h ^ 2) / (h ^ 2 * (Real.exp (rowSize n ^ (1 - a) / 4) / 4)) :=
        div_le_div_of_nonneg_left (by positivity) hden (mul_le_mul_of_nonneg_left hs (sq_nonneg h))
    _ ≤ 5 / (h ^ 2 * (Real.exp (rowSize n ^ (1 - a) / 4) / 4)) :=
      div_le_div_of_nonneg_right (by nlinarith) hden.le
    _ = zq107 a n := by
      have hp : h ^ 2 = (rowSize n ^ (2 * a))⁻¹ := by
        dsimp only [h, height]
        rw [← Real.rpow_mul_natCast (zq139 n).le,
          show (-a) * (2 : ℕ) = -(2 * a) by norm_num; ring,
          Real.rpow_neg (zq139 n).le]
      rw [hp, zq107, show -(rowSize n ^ (1 - a)) / 4 = -(rowSize n ^ (1 - a) / 4) by ring,
        Real.exp_neg]
      field_simp
      ring

end Erdos1132

end

-- Erdos1132.Shared.KernelConcentration
/- # Concentration of Poisson and logarithmic kernels

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos1132

theorem zq73 {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  have hf : Continuous (fun s : ℝ => 1 / (1 + s ^ 2)) :=
    continuous_const.div (by fun_prop) (fun s => ne_of_gt (by positivity))
  have he := integral_one_div_one_add_sq (a := 0) (b := t)
  simp only [Real.arctan_zero, sub_zero] at he
  rw [← he]
  calc
    _ ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on ht (hf.intervalIntegrable 0 t) intervalIntegrable_const
      intro s _
      exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg s])
    _ = t := by simp

theorem zq47 {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    (∫ t in (Icc (-δ) δ)ᶜ, zq127 h t) ≤ 2 * h / (Real.pi * δ) := by
  rw [setIntegral_compl measurableSet_Icc (zq42 hh.le), zq62 hh,
    zq26 hh (by linarith)]
  rw [neg_div, Real.arctan_neg]
  have hi := Real.arctan_inv_of_pos (div_pos hδ hh)
  rw [inv_div] at hi
  have hb := zq73 (div_nonneg hh.le hδ.le)
  rw [hi] at hb
  have hb' := (le_div_iff₀ hδ).mp hb
  apply (le_div_iff₀ (mul_pos Real.pi_pos hδ)).mpr
  field_simp
  nlinarith

theorem zq71 {h η : ℝ} (hη : 0 < η) (hhη : h < η)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (∫ t in E, zq145 h η t) =
      (∫ s in Icc η 1, (∫ t in E, zq127 (s - h) t) / s) / (-Real.log η) := by
  have he := zq92 hη hhη 0 (f := E.indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator hE) (M := 1) (fun y => by
      by_cases hy : y ∈ E <;> simp [hy])
  simp only [zero_sub, zq132, zq103] at he
  have hid (f : ℝ → ℝ) : (fun y => f y * E.indicator (fun _ => (1 : ℝ)) y) = E.indicator f := by
    funext y
    by_cases hy : y ∈ E <;> simp [hy]
  simp_rw [hid, integral_indicator hE] at he
  exact he

theorem zq83 {h η δ : ℝ} (hh : 0 ≤ h) (hη : 0 < η)
    (hhη : h < η) (hη1 : η < 1) (hδ : 0 < δ) :
    (∫ t in (Icc (-δ) δ)ᶜ, zq145 h η t) ≤
      (2 / (Real.pi * δ)) / (-Real.log η) := by
  rw [zq71 hη hhη measurableSet_Icc.compl]
  apply div_le_div_of_nonneg_right _ (neg_nonneg.mpr (Real.log_nonpos hη.le hη1.le))
  have hint : IntegrableOn (fun s => (∫ t in (Icc (-δ) δ)ᶜ, zq127 (s - h) t) / s)
      (Icc η 1) := by
    have hm := (zq32 hη hhη).mono_measure
      (μ := (volume.restrict (Icc η 1)).prod (volume.restrict (Icc (-δ) δ)ᶜ))
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have hi := hm.integral_prod_left
    change Integrable _ (volume.restrict (Icc η 1))
    simpa only [integral_div] using hi
  calc
    _ ≤ ∫ _ in Icc η 1, 2 / (Real.pi * δ) := by
      apply setIntegral_mono_on hint (integrable_const _) measurableSet_Icc
      intro s hs
      have hs0 := hη.trans_le hs.1
      have hp := zq47 (sub_pos.mpr (hhη.trans_le hs.1)) hδ
      calc
        _ ≤ (2 * (s - h) / (Real.pi * δ)) / s := div_le_div_of_nonneg_right hp hs0.le
        _ ≤ 2 / (Real.pi * δ) := by
          apply (div_le_iff₀ hs0).mpr
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ (mul_pos Real.pi_pos hδ).le
          linarith
    _ ≤ 2 / (Real.pi * δ) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      have hc : 0 ≤ 2 / (Real.pi * δ) := by positivity
      nlinarith

theorem zq59 {a b δ : ℝ} (hb : 0 < b) (hba : b < a)
    (hδ : 0 < δ) :
    Tendsto (fun n => ∫ t in (Icc (-δ) δ)ᶜ, zq145 (height a n) (height b n) t)
      atTop (𝓝 0) := by
  have hl : Tendsto (fun n => -Real.log (height b n)) atTop atTop := by
    simp_rw [zq120]
    exact (Real.tendsto_log_atTop.comp zq115).const_mul_atTop hb
  have hu : Tendsto (fun n => (2 / (Real.pi * δ)) / (-Real.log (height b n))) atTop (𝓝 0) :=
    hl.const_div_atTop _
  apply squeeze_zero (fun n => integral_nonneg fun t =>
    zq110 (zq142 b n) (zq116 hba n) (zq130 hb n) t)
    (fun n => zq83 (zq142 a n).le (zq142 b n)
      (zq116 hba n) (zq130 hb n) hδ) hu

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.PoissonLocalization
/- # Localization of the boundary event

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos1132

theorem zq27 {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    Tendsto (fun n => ∫ t in (Icc (-δ) δ)ᶜ, zq127 (height a n) t) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => integral_nonneg fun t => (zq105 (zq142 a n) t).le)
    (fun n => zq47 (zq142 a n) hδ)
  simpa using ((zq123 ha).const_mul 2).div_const (Real.pi * δ)

theorem zq50 {h R : ℝ} (hh : 0 < h) (hR : 0 < R) (x : ℝ) :
    (∫ y in (Icc (x - R * h) (x + R * h))ᶜ, zq127 h (x - y)) ≤ 2 / (Real.pi * R) := by
  have he := integral_sub_left_eq_self
    ((Icc (-(R * h)) (R * h))ᶜ.indicator (zq127 h)) volume x
  rw [integral_indicator measurableSet_Icc.compl] at he
  have he' : (∫ y in (Icc (x - R * h) (x + R * h))ᶜ, zq127 h (x - y)) =
      ∫ t in (Icc (-(R * h)) (R * h))ᶜ, zq127 h t := by
    rw [← he, ← integral_indicator measurableSet_Icc.compl]
    apply integral_congr_ae
    filter_upwards with y
    have hmem : y ∈ Icc (x - R * h) (x + R * h) ↔ x - y ∈ Icc (-(R * h)) (R * h) := by
      constructor <;> intro hy <;> constructor <;> linarith [hy.1, hy.2]
    simp only [Set.indicator, Set.mem_compl_iff, ← hmem]

  rw [he']
  have hb := zq47 hh (mul_pos hR hh)
  convert! hb using 1
  field_simp

theorem zq29 {q : ℝ} (hq : 0 < q) :
    ∃ R > 0, 2 / (Real.pi * R) < q / 4 := by
  refine ⟨1 + 8 / (Real.pi * q), by positivity, ?_⟩
  apply (div_lt_iff₀ (show 0 < Real.pi * (1 + 8 / (Real.pi * q)) by positivity)).mpr
  field_simp
  nlinarith [Real.pi_pos]

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.IntervalProbability
/- # Stability of the centered interval probability

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Filter Complex Metric
open scoped Topology

namespace Erdos1132

theorem zq56 (a b u : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (z : ℂ) :
    zq111 (u + γ * a) (u + γ * b) z =
      zq111 a b ((z - u) / γ) := by
  unfold zq111
  congr 2
  have hc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ
  have he (v : ℝ) : (z - u) / γ - v = (z - (u + γ * v : ℝ)) / γ := by
    push_cast
    field_simp
    ring
  rw [he a, he b, div_div_div_cancel_right₀ hc]

theorem zq40 {K : ℝ} (hK : 0 < K) :
    zq111 (-K) K (-I) = 2 / Real.pi * Real.arctan K := by
  have he : zq128 K = -exp ((2 * Real.arctan K : ℝ) * I) := by
    have h := zq70 K
    simpa [circleMap, zq140, Complex.ofReal_add, add_mul, exp_add,
      Complex.exp_pi_mul_I] using h.symm
  have hq : (-I - ((-K : ℝ) : ℂ)) / (-I - (K : ℂ)) = -zq128 K := by
    unfold zq128
    push_cast
    rw [show -I - (K : ℂ) = -((K : ℂ) + I) by ring, div_neg_eq_neg_div]
    congr 1
    ring
  rw [zq111, hq, he, neg_neg, arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).mpr]
  · ring
  · constructor
    · linarith [Real.arctan_pos.mpr hK, Real.pi_pos]
    · linarith [Real.arctan_lt_pi_div_two K]

theorem zq18 {K : ℝ} (hK : 1 < K) :
    1 / 2 < zq111 (-K) K (-I) := by
  rw [zq40 (lt_trans zero_lt_one hK)]
  have h := Real.arctan_strictMono hK
  rw [Real.arctan_one] at h
  have hp := Real.pi_pos
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ hp).mpr
  nlinarith

theorem zq19 {K : ℝ} (hK : 1 < K) :
    ∃ q > 0, ∃ δ > 0, ∀ z : ℂ, ‖z + I‖ < δ →
      (1 + q) / 2 < zq111 (-K) K z := by
  have hp := zq18 hK
  let q := zq111 (-K) K (-I) - 1 / 2
  have hq : 0 < q := sub_pos.mpr hp
  have hab : -K < K := by linarith
  have hc : ContinuousAt (zq111 (-K) K) (-I) := by
    exact (zq3 (z := -I) hab analyticAt_id (by simp)).1.continuousAt
  have he : ∀ᶠ z in 𝓝 (-I), (1 + q) / 2 < zq111 (-K) K z :=
    hc.eventually (lt_mem_nhds (show (1 + q) / 2 < zq111 (-K) K (-I) by
      dsimp only [q]
      linarith))
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨q, hq, δ, hδ, fun z hz => hd ?_⟩
  simpa [dist_eq_norm, sub_neg_eq_add] using hz

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.BoundaryEvents
/- # Boundary events for a positive Cauchy transform

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Complex

namespace Erdos1132

theorem zq79 {p : ℝ → ℝ} (hp : Integrable p) (hp0 : ∀ y, 0 ≤ p y)
    (hp1 : ∫ y, p y = 1) {A B E T Z : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hE : MeasurableSet E) (hT : MeasurableSet T)
    (hZ : volume Z = 0) {q : ℝ}
    (ha : (1 + q) / 2 < ∫ y in A, p y) (hb : (1 + q) / 2 < ∫ y in B, p y)
    (he : (∫ y in Eᶜ, p y) < q / 4) (ht : (∫ y in Tᶜ, p y) < q / 4) (hq : 0 ≤ q) :
    ∃ y, y ∈ E ∧ y ∈ T ∧ y ∈ A ∧ y ∈ B ∧ y ∉ Z := by
  classical
  by_contra hn
  have hi : (∫ y in A, p y) + (∫ y in B, p y) ≤
      1 + (∫ y in Eᶜ, p y) + (∫ y in Tᶜ, p y) := by
    rw [← integral_indicator hA, ← integral_indicator hB, ← integral_indicator hE.compl,
      ← integral_indicator hT.compl, ← hp1,
      ← integral_add (hp.indicator hA) (hp.indicator hB),
      ← integral_add hp (hp.indicator hE.compl),
      ← integral_add (f := fun y => p y + Eᶜ.indicator p y) (hp.add (hp.indicator hE.compl)) (hp.indicator hT.compl)]
    apply integral_mono_ae ((hp.indicator hA).add (hp.indicator hB))
      ((hp.add (hp.indicator hE.compl)).add (hp.indicator hT.compl))
    have hz : ∀ᵐ y : ℝ, y ∉ Z := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hZ
    filter_upwards [hz] with y hy
    have hnot : ¬(y ∈ E ∧ y ∈ T ∧ y ∈ A ∧ y ∈ B) := fun hh => hn ⟨y, hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, hy⟩
    by_cases hya : y ∈ A <;> by_cases hyb : y ∈ B <;>
      by_cases hye : y ∈ E <;> by_cases hyt : y ∈ T <;>
      simp [hya, hyb, hye, hyt] at hnot ⊢ <;> linarith [hp0 y]
  linarith

theorem zq7 {m g : ℂ} {γ : ℝ} (hγ : 0 < γ) (hm : -m.im = γ) :
    ‖(m + g - (m.re : ℂ)) / γ + I‖ = ‖g‖ / γ := by
  have hc : m = (m.re : ℂ) - γ * I := by
    apply Complex.ext <;> simp; linarith
  have he : (m + g - (m.re : ℂ)) / γ + I = g / γ := by
    have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
    rw [hc]
    simp only [sub_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero]
    field_simp
    ring
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ]

namespace AtomicProbability

variable {n : ℕ} (μ : AtomicProbability n)

def intervalEvent (u v : ℝ) : Set ℝ := {y | u < μ.boundary y ∧ μ.boundary y < v}

theorem measurable_boundary : Measurable μ.boundary := by
  unfold boundary
  fun_prop

theorem measurable_intervalEvent (u v : ℝ) : MeasurableSet (μ.intervalEvent u v) :=
  (measurableSet_lt measurable_const μ.measurable_boundary).inter
    (measurableSet_lt μ.measurable_boundary measurable_const)

theorem intervalEvent_probability {u v h : ℝ} (huv : u < v) (hh : 0 < h) (x : ℝ) :
    (∫ y in μ.intervalEvent u v, zq127 h (x - y)) =
      zq111 u v (μ.cauchy ((x : ℂ) + h * I)) := by
  rw [← μ.boundary_harmonic_measure huv hh x, ← integral_indicator (μ.measurable_intervalEvent u v)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : u < μ.boundary y ∧ μ.boundary y < v <;> simp [intervalEvent, hy]

end AtomicProbability

namespace Nodes

variable {n : ℕ} (X : Nodes n)

theorem boundary_plus (hn : 2 ≤ n) (y : ℝ) :
    (X.plusProbability hn).boundary y = (X.probability (by omega)).boundary y + X.signedBoundary y := by
  simp [AtomicProbability.boundary, plusProbability, probability, signedBoundary, add_div,
    Finset.sum_add_distrib]

theorem boundary_minus (hn : 2 ≤ n) (y : ℝ) :
    (X.minusProbability hn).boundary y = (X.probability (by omega)).boundary y - X.signedBoundary y := by
  simp [AtomicProbability.boundary, minusProbability, probability, signedBoundary, sub_div,
    Finset.sum_sub_distrib]

theorem signedBoundary_small_on_intersection (hn : 2 ≤ n) {u K γ y : ℝ}
    (hp : y ∈ (X.plusProbability hn).intervalEvent (u - K * γ) (u + K * γ))
    (hm : y ∈ (X.minusProbability hn).intervalEvent (u - K * γ) (u + K * γ)) :
    |X.signedBoundary y| < K * γ := by
  change u - K * γ < _ ∧ _ < u + K * γ at hp hm
  rw [X.boundary_plus hn y] at hp
  rw [X.boundary_minus hn y] at hm
  exact abs_lt.mpr ⟨by linarith [hp.1, hm.2], by linarith [hm.1, hp.2]⟩

theorem split_event_probabilities (hn : 2 ≤ n) {K q δ h x : ℝ}
    (hK : 0 < K) (hh : 0 < h)
    (hst : ∀ z : ℂ, ‖z + I‖ < δ → (1 + q) / 2 < zq111 (-K) K z)
    (hsmall : ‖X.signedCauchy ((x : ℂ) + h * I)‖ /
      (X.probability (by omega)).gamma h x < δ) :
    let γ := (X.probability (by omega)).gamma h x
    let u := ((X.probability (by omega)).cauchy ((x : ℂ) + h * I)).re
    ((1 + q) / 2 < ∫ y in (X.plusProbability hn).intervalEvent (u - K * γ) (u + K * γ),
      zq127 h (x - y)) ∧
    ((1 + q) / 2 < ∫ y in (X.minusProbability hn).intervalEvent (u - K * γ) (u + K * γ),
      zq127 h (x - y)) := by
  let μ := X.probability (by omega)
  let m := μ.cauchy ((x : ℂ) + h * I)
  let γ := μ.gamma h x
  have hγ : 0 < γ := μ.gamma_pos hh x
  have hm : -m.im = γ := μ.neg_im_cauchy h x
  have hp := hst ((m + X.signedCauchy ((x : ℂ) + h * I) - m.re) / γ)
    (by rw [zq7 hγ hm]; exact hsmall)
  have hm' := hst ((m + (-X.signedCauchy ((x : ℂ) + h * I)) - m.re) / γ)
    (by rw [zq7 hγ hm, norm_neg]; exact hsmall)
  have he (z : ℂ) : zq111 (m.re - K * γ) (m.re + K * γ) z =
      zq111 (-K) K ((z - m.re) / γ) := by
    simpa only [mul_neg, mul_comm γ, neg_mul, sub_eq_add_neg] using
      zq56 (-K) K m.re hγ.ne' z
  constructor
  · rw [(X.plusProbability hn).intervalEvent_probability (by nlinarith) hh x,
      he, X.cauchy_plus hn]
    exact hp
  · rw [(X.minusProbability hn).intervalEvent_probability (by nlinarith) hh x,
      he, X.cauchy_minus hn]
    exact hm'

end Nodes
end Erdos1132

end

-- Erdos1132.Shared.ApproximateIdentity
/- # Convergence of approximate identities

Main paper: shared analytic tools for §§2–6.
-/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology

namespace Erdos1132

/-- Concentration at zero tests against every bounded function continuous at zero. -/
theorem zq25 {k : ℕ → ℝ → ℝ}
    (hk : ∀ n t, 0 ≤ k n t) (hi : ∀ n, Integrable (k n))
    (hm : ∀ n, ∫ t, k n t = 1)
    (ht : ∀ δ > 0, Tendsto (fun n => ∫ t in (Icc (-δ) δ)ᶜ, k n t) atTop (𝓝 0))
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ t, |f t| ≤ M)
    (hc : ContinuousAt f 0) :
    Tendsto (fun n => ∫ t, k n t * f t) atTop (𝓝 (f 0)) := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hb 0)
  have hif (n : ℕ) : Integrable (fun t => k n t * f t) :=
    (hi n).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hb)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (by positivity)
  let d := δ / 2
  have hd0 : 0 < d := by dsimp [d]; positivity
  let B := 2 * M + 1
  have hB : 0 < B := by dsimp [B]; linarith
  filter_upwards [(ht d hd0).eventually (gt_mem_nhds (show (0 : ℝ) < ε / (2 * B) by positivity))]
    with n hn
  have hid : Integrable (fun t => k n t * (f t - f 0)) :=
    (hif n).sub ((hi n).mul_const (f 0)) |>.congr (ae_of_all _ fun t => by dsimp; ring)
  have hie : Integrable ((Icc (-d) d)ᶜ.indicator (k n)) := (hi n).indicator measurableSet_Icc.compl
  have hbound : ∀ t, ‖k n t * (f t - f 0)‖ ≤
      (ε / 2) * k n t + B * (Icc (-d) d)ᶜ.indicator (k n) t := by
    intro t
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk n t), Real.norm_eq_abs]
    by_cases ht' : t ∈ Icc (-d) d
    · have hdist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        dsimp [d] at ht'
        constructor <;> linarith [ht'.1, ht'.2]
      have hsmall : |f t - f 0| < ε / 2 := by simpa [Real.dist_eq] using hd hdist
      simp only [indicator_of_notMem (show t ∉ (Icc (-d) d)ᶜ by simpa), mul_zero, add_zero]
      nlinarith [hk n t]
    · have hdif : |f t - f 0| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hb t, hb 0])
      rw [indicator_of_mem (show t ∈ (Icc (-d) d)ᶜ from ht')]
      dsimp only [B]
      nlinarith [hk n t]
  have heq : (∫ t, k n t * (f t - f 0)) = (∫ t, k n t * f t) - f 0 := by
    simp_rw [mul_sub]
    rw [integral_sub (hif n) ((hi n).mul_const _), integral_mul_const, hm, one_mul]
  have he : ‖(∫ t, k n t * f t) - f 0‖ ≤ ε / 2 + B * ∫ t in (Icc (-d) d)ᶜ, k n t := by
    rw [← heq]
    calc
      _ ≤ ∫ t, ‖k n t * (f t - f 0)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, (ε / 2) * k n t + B * (Icc (-d) d)ᶜ.indicator (k n) t :=
        integral_mono hid.norm (((hi n).const_mul _).add (hie.const_mul _)) hbound
      _ = _ := by
        rw [integral_add ((hi n).const_mul _) (hie.const_mul _), integral_const_mul,
          integral_const_mul, integral_indicator measurableSet_Icc.compl, hm, mul_one]
  rw [dist_eq_norm]
  apply he.trans_lt
  have hn' : B * (∫ t in (Icc (-d) d)ᶜ, k n t) < ε / 2 := by
    have := mul_lt_mul_of_pos_left hn hB
    convert! this using 1; field_simp
  linarith

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.SetOverlap
/- # Translation overlap of finite-measure sets

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology symmDiff ENNReal

namespace Erdos1132

def zq143 (E : Set ℝ) (t : ℝ) : ℝ := ∫ y in E, E.indicator (fun _ => (1 : ℝ)) (y - t)

def zq135 (t : ℝ) : C(ℝ, ℝ) := ⟨fun y => y - t, by fun_prop⟩

theorem zq48 : Continuous zq135 := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × ℝ => p.2 - p.1)
  fun_prop

theorem zq6 (t : ℝ) : MeasurePreserving (zq135 t) volume volume := by
  simpa only [zq135, ContinuousMap.coe_mk, sub_eq_add_neg] using measurePreserving_add_right volume (-t)

theorem zq66 {E : Set ℝ} (hE : MeasurableSet E) : Measurable (zq143 E) := by
  have hm : Measurable (fun p : ℝ × ℝ => E.indicator (fun _ => (1 : ℝ)) (p.2 - p.1)) :=
    (measurable_const.indicator hE).comp (measurable_snd.sub measurable_fst)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem zq125 {E : Set ℝ} (hE : MeasurableSet E) (t : ℝ) :
    zq143 E t = volume.real (E ∩ (zq135 t ⁻¹' E)) := by
  have he : (fun y => E.indicator (fun _ => (1 : ℝ)) (y - t)) =
      (zq135 t ⁻¹' E).indicator (fun _ => (1 : ℝ)) := by
    funext y
    by_cases hy : y - t ∈ E <;> simp [zq135, hy]
  rw [zq143, he, setIntegral_indicator (hE.preimage (zq135 t).continuous.measurable)]
  simp

theorem zq113 {E : Set ℝ} (hE : MeasurableSet E) : zq143 E 0 = volume.real E := by
  rw [zq125 hE]
  simp [zq135]

theorem zq100 (E : Set ℝ) (t : ℝ) : 0 ≤ zq143 E t := by
  apply integral_nonneg
  intro y
  exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem zq124 {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ⊤) (t : ℝ) :
    zq143 E t ≤ volume.real E := by
  rw [zq125 hE]
  exact measureReal_mono inter_subset_left hfin

theorem zq17 {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ⊤) :
    ContinuousAt (zq143 E) 0 := by
  have ht := tendsto_measure_symmDiff_preimage_nhds_zero
    (zq48.tendsto 0) (.of_forall zq6)
    (zq6 0) hE.nullMeasurableSet hfin
  have ht' : Tendsto (fun t => volume.real ((zq135 t ⁻¹' E) ∆ E)) (𝓝 0) (𝓝 0) := by
    have he := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp ht
    simpa [Measure.real, zq135, Function.comp_def] using he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun t => norm_nonneg _) _ ht'
  intro t
  have hpre : MeasurableSet (zq135 t ⁻¹' E) := hE.preimage (zq135 t).continuous.measurable
  have hpfin : volume (zq135 t ⁻¹' E) ≠ ⊤ := by
    rwa [(zq6 t).measure_preimage hE.nullMeasurableSet]
  have hdsfin : volume ((zq135 t ⁻¹' E) ∆ E) ≠ ⊤ :=
    measure_ne_top_of_subset symmDiff_subset_union (measure_union_lt_top hpfin.lt_top hfin.lt_top).ne
  rw [Real.norm_eq_abs, zq113 hE, zq125 hE]
  calc
    _ ≤ volume.real ((E ∩ (zq135 t ⁻¹' E)) ∆ E) :=
      abs_measureReal_sub_le_measureReal_symmDiff' (hE.inter hpre).nullMeasurableSet
        hE.nullMeasurableSet (measure_ne_top_of_subset inter_subset_left hfin) hfin
    _ ≤ _ := measureReal_mono (by intro y hy; simp only [mem_symmDiff, mem_inter_iff] at *; tauto) hdsfin

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.SetEnergy
/- # Kernel energies and leakage from measurable sets

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos1132

def zq134 (k : ℝ → ℝ) (E : Set ℝ) : ℝ := ∫ x in E, ∫ y in E, k (x - y)

def zq131 (k : ℝ → ℝ) (E : Set ℝ) (x : ℝ) : ℝ := ∫ y in Eᶜ, k (x - y)

theorem zq46 {k : ℝ → ℝ} (hk : Measurable k) (E : Set ℝ) :
    Measurable (zq131 k E) := by
  exact (hk.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem zq38 {k : ℝ → ℝ} {F : Set ℝ} (hF : MeasurableSet F) (x : ℝ) :
    (∫ y in F, k (x - y)) = ∫ t, k t * F.indicator (fun _ => (1 : ℝ)) (x - t) := by
  have he := integral_sub_left_eq_self
    (fun t => k t * F.indicator (fun _ => (1 : ℝ)) (x - t)) volume x
  simp only [sub_sub_cancel] at he
  rw [← he, ← integral_indicator hF]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ F <;> simp [hy]

theorem zq24 {k : ℝ → ℝ} (hk : Integrable k)
    {E F : Set ℝ} (hEfin : volume E ≠ ⊤) (hF : MeasurableSet F) :
    Integrable (fun p : ℝ × ℝ => k p.2 * F.indicator (fun _ => (1 : ℝ)) (p.1 - p.2))
      ((volume.restrict E).prod volume) := by
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEfin
  apply (hk.comp_snd (volume.restrict E)).mul_bdd (c := 1)
  · exact ((measurable_const.indicator hF).comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  · apply ae_of_all
    intro p
    by_cases hp : p.1 - p.2 ∈ F <;> simp [hp]

theorem zq53 {k : ℝ → ℝ} (hk : Integrable k)
    {E : Set ℝ} (hE : MeasurableSet E) (hEfin : volume E ≠ ⊤) :
    zq134 k E = ∫ t, k t * zq143 E t := by
  unfold zq134
  simp_rw [zq38 hE]
  rw [integral_integral_swap (zq24 hk hEfin hE)]
  simp only [integral_const_mul, zq143]

theorem zq20 {k : ℝ → ℝ} (hk : Integrable k)
    {E F : Set ℝ} (hEfin : volume E ≠ ⊤) (hF : MeasurableSet F) :
    IntegrableOn (fun x => ∫ y in F, k (x - y)) E := by
  change Integrable _ (volume.restrict E)
  have hi := (zq24 hk hEfin hF).integral_prod_left
  simpa only [← zq38 hF] using hi

theorem zq63 {k : ℝ → ℝ} (hk : Integrable k) (hm : ∫ t, k t = 1)
    {E : Set ℝ} (hE : MeasurableSet E) (hEfin : volume E ≠ ⊤) :
    (∫ x in E, zq131 k E x) = volume.real E - zq134 k E := by
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEfin
  have he (x : ℝ) : zq131 k E x = 1 - ∫ y in E, k (x - y) := by
    rw [zq131, setIntegral_compl hE (hk.comp_sub_left x), integral_sub_left_eq_self, hm]
  simp_rw [he]
  rw [integral_sub (integrable_const _) (zq20 hk hEfin hE)]
  simp [zq134]

theorem zq88 {k : ℕ → ℝ → ℝ}
    (hk : ∀ n t, 0 ≤ k n t) (hi : ∀ n, Integrable (k n))
    (hm : ∀ n, ∫ t, k n t = 1)
    (ht : ∀ δ > 0, Tendsto (fun n => ∫ t in (Icc (-δ) δ)ᶜ, k n t) atTop (𝓝 0))
    {E : Set ℝ} (hE : MeasurableSet E) (hEfin : volume E ≠ ⊤) :
    Tendsto (fun n => zq134 (k n) E) atTop (𝓝 (volume.real E)) := by
  simp_rw [zq53 (hi _) hE hEfin]
  rw [← zq113 hE]
  exact zq25 hk hi hm ht (zq66 hE)
    (fun t => by rw [abs_of_nonneg (zq100 E t)]; exact zq124 hE hEfin t)
    (zq17 hE hEfin)

theorem zq75 {k : ℕ → ℝ → ℝ}
    (hk : ∀ n t, 0 ≤ k n t) (hi : ∀ n, Integrable (k n))
    (hm : ∀ n, ∫ t, k n t = 1)
    (ht : ∀ δ > 0, Tendsto (fun n => ∫ t in (Icc (-δ) δ)ᶜ, k n t) atTop (𝓝 0))
    {E : Set ℝ} (hE : MeasurableSet E) (hEfin : volume E ≠ ⊤) :
    Tendsto (fun n => ∫ x in E, zq131 (k n) E x) atTop (𝓝 0) := by
  simp_rw [zq63 (hi _) (hm _) hE hEfin]
  simpa using (zq88 hk hi hm ht hE hEfin).const_sub (volume.real E)

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.SymmetricEnergy
/- # Symmetrization of a positive ratio kernel

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory

namespace Erdos1132

/-- Symmetrizing a positive ratio can only increase the energy of a symmetric kernel. -/
theorem zq60 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (k : α → α → ℝ) (w : α → ℝ)
    (hk : ∀ x y, 0 ≤ k x y) (hs : ∀ x y, k x y = k y x)
    (hw : ∀ x, 0 < w x)
    (hi : Integrable (fun p : α × α => k p.1 p.2) (μ.prod μ))
    (hr : Integrable (fun p : α × α => k p.1 p.2 * (w p.2 / w p.1)) (μ.prod μ)) :
    (∫ p : α × α, k p.1 p.2 ∂μ.prod μ) ≤
      ∫ p : α × α, k p.1 p.2 * (w p.2 / w p.1) ∂μ.prod μ := by
  have hp (x y : α) : 2 * k x y ≤
      k x y * (w y / w x) + k y x * (w x / w y) := by
    have ha : 2 ≤ w y / w x + w x / w y := by
      calc
        2 ≤ (w y * w y + w x * w x) / (w x * w y) := by
          apply (le_div_iff₀ (mul_pos (hw x) (hw y))).mpr
          nlinarith [sq_nonneg (w x - w y)]
        _ = w y / w x + w x / w y := by
          field_simp
    rw [← hs x y]
    nlinarith [mul_le_mul_of_nonneg_left ha (hk x y)]
  have hm := integral_mono (hi.const_mul 2) (hr.add hr.swap)
    (fun p => hp p.1 p.2)
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul, integral_add hr hr.swap] at hm
  change 2 * (∫ p : α × α, k p.1 p.2 ∂μ.prod μ) ≤
    (∫ p : α × α, k p.1 p.2 * (w p.2 / w p.1) ∂μ.prod μ) +
    (∫ p : α × α, (fun q : α × α => k q.1 q.2 * (w q.2 / w q.1)) p.swap
      ∂μ.prod μ) at hm
  have heq := integral_prod_swap (μ := μ) (ν := μ)
    (fun p : α × α => k p.1 p.2 * (w p.2 / w p.1))
  rw [heq] at hm
  linarith

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.EnergyComparison
/- # Comparison of the ratio energy and set energy

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set

namespace Erdos1132

theorem zq8 {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {E F : Set ℝ} (hE : E ⊆ Icc (-1) 1) (hF : F ⊆ Icc (-1) 1) :
    Integrable f ((volume.restrict E).prod (volume.restrict F)) := by
  have hi : IntegrableOn f ((Icc (-1) 1 : Set ℝ) ×ˢ Icc (-1) 1) (volume.prod volume) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hf.continuousOn
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  exact hi.mono_measure (Measure.prod_mono (Measure.restrict_mono hE le_rfl)
    (Measure.restrict_mono hF le_rfl))

theorem zq65 {E : Set ℝ} (hE : E ⊆ Icc (-1) 1) : volume E ≠ ⊤ :=
  measure_ne_top_of_subset hE isCompact_Icc.measure_ne_top

theorem zq102 {k : ℝ → ℝ} (hc : Continuous k) (hs : ∀ t, k (-t) = k t)
    {E F : Set ℝ} (hE : E ⊆ Icc (-1) 1) (hF : F ⊆ Icc (-1) 1) :
    (∫ x in E, ∫ y in F, k (x - y)) = ∫ y in F, ∫ x in E, k (y - x) := by
  have hc' : Continuous (fun p : ℝ × ℝ => k (p.1 - p.2)) := hc.comp (continuous_fst.sub continuous_snd)
  rw [integral_integral_swap (zq8 hc' hE hF)]
  congr 1
  funext y
  congr 1
  funext x
  rw [show x - y = -(y - x) by ring, hs]

theorem zq67 {k : ℝ → ℝ} (hi : Integrable k) (hk : ∀ t, 0 ≤ k t)
    (hm : ∫ t, k t = 1) (E : Set ℝ) (x : ℝ) : (∫ y in E, k (x - y)) ≤ 1 := by
  have he := setIntegral_le_integral (s := E) (hi.comp_sub_left x) (ae_of_all _ fun y => hk (x - y))
  simpa only [integral_sub_left_eq_self, hm] using he

theorem zq57 {k : ℝ → ℝ} (hi : Integrable k) (hk : ∀ t, 0 ≤ k t)
    (hm : ∫ t, k t = 1) {E F : Set ℝ} (hEfin : volume E ≠ ⊤) (hF : MeasurableSet F) :
    (∫ x in E, ∫ y in F, k (x - y)) ≤ volume.real E := by
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEfin
  calc
    _ ≤ ∫ _ in E, (1 : ℝ) := integral_mono
      (zq20 hi hEfin hF) (integrable_const _) (zq67 hi hk hm F)
    _ = _ := by simp

theorem zq34 {k : ℝ → ℝ} (hc : Continuous k) (hi : Integrable k)
    (hk : ∀ t, 0 ≤ k t) (hs : ∀ t, k (-t) = k t) (hm : ∫ t, k t = 1)
    {E F : Set ℝ} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEint : E ⊆ Icc (-1) 1) (hFE : F ⊆ E) :
    |zq134 k E - zq134 k F| ≤ 2 * volume.real (E \ F) := by
  have hEfin := zq65 hEint
  have hFfin := measure_ne_top_of_subset hFE hEfin
  have hDfin := measure_ne_top_of_subset (sdiff_subset : E \ F ⊆ E) hEfin
  have hFint := hFE.trans hEint
  have hDint := (sdiff_subset : E \ F ⊆ E).trans hEint
  have hsplit₁ := integral_inter_add_sdiff hF (zq20 hi hEfin hE)
  rw [inter_eq_right.mpr hFE] at hsplit₁
  have hsplit₂ : (∫ x in F, ∫ y in F, k (x - y)) + (∫ x in F, ∫ y in E \ F, k (x - y)) =
      ∫ x in F, ∫ y in E, k (x - y) := by
    rw [← integral_add (zq20 hi hFfin hF)
      (zq20 hi hFfin (hE.diff hF))]
    apply integral_congr_ae
    filter_upwards with x
    simpa only [inter_eq_right.mpr hFE] using integral_inter_add_sdiff (s := E) hF (hi.comp_sub_left x).integrableOn
  have h₁ := zq57 hi hk hm hDfin hE
  have h₂ : (∫ x in F, ∫ y in E \ F, k (x - y)) ≤ volume.real (E \ F) := by
    rw [zq102 hc hs hFint hDint]
    exact zq57 hi hk hm hDfin hF
  have hn₁ : 0 ≤ ∫ x in E \ F, ∫ y in E, k (x - y) :=
    integral_nonneg fun x => integral_nonneg fun y => hk _
  have hn₂ : 0 ≤ ∫ x in F, ∫ y in E \ F, k (x - y) :=
    integral_nonneg fun x => integral_nonneg fun y => hk _
  unfold zq134
  apply abs_le.mpr
  constructor <;> linarith

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.ChangingSets
/- # Kernel energies on changing measurable sets

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos1132

def goodSet (k : ℝ → ℝ) (E : Set ℝ) (d : ℝ) : Set ℝ := E ∩ {x | zq131 k E x < d}

theorem zq121 (k : ℝ → ℝ) (E : Set ℝ) (d : ℝ) : goodSet k E d ⊆ E := inter_subset_left

theorem zq93 {k : ℝ → ℝ} (hk : Measurable k) {E : Set ℝ} (hE : MeasurableSet E) (d : ℝ) :
    MeasurableSet (goodSet k E d) :=
  hE.inter (measurableSet_lt (zq46 hk E) measurable_const)

theorem zq99 {k : ℝ → ℝ} (hk : Measurable k) (hi : Integrable k) (hk0 : ∀ t, 0 ≤ k t)
    {E : Set ℝ} (hE : MeasurableSet E) (hEfin : volume E ≠ ⊤) {d : ℝ} (hd : 0 < d) :
    volume.real (E \ goodSet k E d) ≤ (∫ x in E, zq131 k E x) / d := by
  have hl : Integrable (zq131 k E) (volume.restrict E) :=
    zq20 hi hEfin hE.compl
  have hmark : d * (volume.restrict E).real {x | d ≤ zq131 k E x} ≤
      ∫ x in E, zq131 k E x := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (volume.restrict E) fun x => integral_nonneg fun y => hk0 (x - y)) hl d
  have he : (volume.restrict E).real {x | d ≤ zq131 k E x} =
      volume.real (E \ goodSet k E d) := by
    simp only [Measure.real]
    rw [Measure.restrict_apply
      (measurableSet_le measurable_const (zq46 hk E))]
    congr 2
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, goodSet, not_and, not_lt]
    tauto
  rw [he] at hmark
  exact (le_div_iff₀ hd).mpr (by simpa [mul_comm] using hmark)

theorem zq64 {k : ℕ → ℝ → ℝ} (hkm : ∀ n, Measurable (k n))
    (hk : ∀ n t, 0 ≤ k n t) (hi : ∀ n, Integrable (k n))
    (hm : ∀ n, ∫ t, k n t = 1)
    (ht : ∀ δ > 0, Tendsto (fun n => ∫ t in (Icc (-δ) δ)ᶜ, k n t) atTop (𝓝 0))
    {E : Set ℝ} (hE : MeasurableSet E) (hEfin : volume E ≠ ⊤) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n => volume.real (E \ goodSet (k n) E d)) atTop (𝓝 0) := by
  have he := (zq75 hk hi hm ht hE hEfin).div_const d
  apply squeeze_zero (fun n => measureReal_nonneg) (fun n =>
    zq99 (hkm n) (hi n) (hk n) hE hEfin hd)
  simpa using he

theorem zq51 {E : Set ℝ} (hEfin : volume E ≠ ⊤) {F : ℕ → Set ℝ}
    (hF : ∀ n, MeasurableSet (F n)) (hFE : ∀ n, F n ⊆ E)
    (ht : Tendsto (fun n => volume.real (E \ F n)) atTop (𝓝 0)) :
    Tendsto (fun n => volume.real (F n)) atTop (𝓝 (volume.real E)) := by
  have he := ht.const_sub (volume.real E)
  convert! he using 1
  · funext n
    rw [measureReal_sdiff (hFE n) (hF n) hEfin]
    ring
  · simp

theorem zq13 {k : ℕ → ℝ → ℝ}
    (hc : ∀ n, Continuous (k n)) (hk : ∀ n t, 0 ≤ k n t) (hi : ∀ n, Integrable (k n))
    (hs : ∀ n t, k n (-t) = k n t) (hm : ∀ n, ∫ t, k n t = 1)
    (ht : ∀ δ > 0, Tendsto (fun n => ∫ t in (Icc (-δ) δ)ᶜ, k n t) atTop (𝓝 0))
    {E : Set ℝ} (hE : MeasurableSet E) (hEint : E ⊆ Icc (-1) 1) {F : ℕ → Set ℝ}
    (hF : ∀ n, MeasurableSet (F n)) (hFE : ∀ n, F n ⊆ E)
    (hsmall : Tendsto (fun n => volume.real (E \ F n)) atTop (𝓝 0)) :
    Tendsto (fun n => zq134 (k n) (F n)) atTop (𝓝 (volume.real E)) := by
  have hdiff : Tendsto (fun n => zq134 (k n) (F n) - zq134 (k n) E) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using hsmall.const_mul 2)
    simpa only [Real.norm_eq_abs, abs_sub_comm] using
      zq34 (hc n) (hi n) (hk n) (hs n) (hm n) hE (hF n) hEint (hFE n)
  have he := hdiff.add (zq88 hk hi hm ht hE (zq65 hEint))
  simpa using he

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.LocalLowBound
/- # A local lower estimate under a low Lebesgue bound

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Complex

namespace Erdos1132.Nodes

variable {n : ℕ} (X : Nodes n)

theorem absoluteTransform_eq_lebesgue_mul (hn : 0 < n) {y : ℝ} (hy : ∀ i, y ≠ X.point i) :
    X.absoluteTransform y = X.lebesgue y * |X.signedBoundary y| := by
  have hg : X.signedBoundary y ≠ 0 := by
    rw [X.signedBoundary_eq hn hy]
    exact one_div_ne_zero (mul_ne_zero (X.totalWeight_pos hn).ne' (X.nodePolynomial_ne_zero hy))
  have he := X.lebesgue_transform hn hy
  exact ((eq_div_iff (abs_ne_zero.mpr hg)).mp he).symm

theorem truncatedPotential_low_bound (hn : 2 ≤ n) {h η K q δ R L x : ℝ}
    (hh : 0 < h) (hhη : h < η) (hη1 : η < 1) (hK : 0 < K) (hq : 0 < q)
    (hR : 0 < R) (hRt : 2 / (Real.pi * R) < q / 4) (hL : 0 ≤ L)
    (hst : ∀ z : ℂ, ‖z + I‖ < δ → (1 + q) / 2 < zq111 (-K) K z)
    (hsmall : ‖X.signedCauchy ((x : ℂ) + h * I)‖ /
      (X.probability (by omega)).gamma h x < δ)
    {E : Set ℝ} (hE : MeasurableSet E) (hlow : ∀ y ∈ E, X.lebesgue y ≤ L)
    (hx : x ∈ goodSet (zq127 h) E (q / 4)) :
    (X.probability (by omega)).truncatedPotential η x ≤
      (1 + R * h / η) ^ 2 * L * K * (X.probability (by omega)).gamma h x := by
  let μ := X.probability (by omega)
  let γ := μ.gamma h x
  let u := (μ.cauchy ((x : ℂ) + h * I)).re
  have hγ : 0 < γ := μ.gamma_pos hh x
  have hη := hh.trans hhη
  have hev := X.split_event_probabilities hn hK hh hst hsmall
  obtain ⟨y, hyE, hyT, hyP, hyM, hyZ⟩ := zq79
    ((zq42 hh.le).comp_sub_left x)
    (fun y => (zq105 hh (x - y)).le)
    (by rw [integral_sub_left_eq_self, zq62 hh])
    ((X.plusProbability hn).measurable_intervalEvent (u - K * γ) (u + K * γ))
    ((X.minusProbability hn).measurable_intervalEvent (u - K * γ) (u + K * γ)) hE measurableSet_Icc
    (Z := range X.point) ((Set.finite_range X.point).measure_zero volume)
    hev.1 hev.2 hx.2 ((zq50 hh hR x).trans_lt hRt) hq.le
  have hyn : ∀ i, y ≠ X.point i := fun i he => hyZ ⟨i, he.symm⟩
  have hg : |X.signedBoundary y| < K * γ := X.signedBoundary_small_on_intersection hn hyP hyM
  have hdist : |x - y| ≤ R * h := abs_le.mpr ⟨by linarith [hyT.2], by linarith [hyT.1]⟩
  have hfac : (1 + |x - y| / η) ^ 2 ≤ (1 + R * h / η) ^ 2 := by
    gcongr
  calc
    μ.truncatedPotential η x ≤ (1 + |x - y| / η) ^ 2 * μ.truncatedPotential η y :=
      μ.truncatedPotential_local hη hη1.le x y
    _ ≤ (1 + R * h / η) ^ 2 * μ.truncatedPotential η y :=
      mul_le_mul_of_nonneg_right hfac (μ.truncatedPotential_nonneg hη hη1.le y)
    _ ≤ (1 + R * h / η) ^ 2 * X.absoluteTransform y :=
      mul_le_mul_of_nonneg_left (μ.truncatedPotential_le_absolute hη hη1.le hyn) (sq_nonneg _)
    _ = (1 + R * h / η) ^ 2 * (X.lebesgue y * |X.signedBoundary y|) := by
      rw [X.absoluteTransform_eq_lebesgue_mul (by omega) hyn]
    _ ≤ (1 + R * h / η) ^ 2 * (L * (K * γ)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact mul_le_mul (hlow y hyE) hg.le (abs_nonneg _) hL
    _ = _ := by ring

end Erdos1132.Nodes

end

-- Erdos1132.AlmostEverywhere.ProofParameters
/- # Parameters for the positive-measure contradiction

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open Filter
open scoped Topology

namespace Erdos1132

theorem zq49 {c : ℝ} (hc : 0 < c) (hcπ : c < 2 / Real.pi) :
    ∃ K b a : ℝ, 1 < K ∧ 0 < b ∧ b < a ∧ a < 1 ∧ Real.pi * c * K / (2 * b) < 1 := by
  have hpc : Real.pi * c < 2 := by
    have := (lt_div_iff₀ Real.pi_pos).mp hcπ
    nlinarith
  have hbound : 1 < 2 / (Real.pi * c) := (lt_div_iff₀ (mul_pos Real.pi_pos hc)).mpr (by simpa)
  obtain ⟨K, hK, hKu⟩ := exists_between hbound
  have hK0 : 0 < K := lt_trans zero_lt_one hK
  have hprod : Real.pi * c * K / 2 < 1 := by
    have := (lt_div_iff₀ (mul_pos Real.pi_pos hc)).mp hKu
    nlinarith
  obtain ⟨b, hb, hb1⟩ := exists_between hprod
  have hb0 : 0 < b := (by positivity : 0 < Real.pi * c * K / 2).trans hb
  obtain ⟨a, hba, ha1⟩ := exists_between hb1
  refine ⟨K, b, a, hK, hb0, hba, ha1, ?_⟩
  exact (div_lt_one (by positivity)).mpr (by linarith)

def zq97 (R a b : ℝ) (n : ℕ) : ℝ := (1 + R * height a n / height b n) ^ 2

def zq101 (c K R a b : ℝ) (n : ℕ) : ℝ :=
  (Real.pi * c * K / (2 * b)) * zq97 R a b n

theorem zq33 (R : ℝ) {a b : ℝ} (hba : b < a) :
    Tendsto (zq97 R a b) atTop (𝓝 1) := by
  have he := (((zq78 hba).const_mul R).const_add 1).pow 2
  convert! he using 1
  · funext n
    unfold zq97
    ring
  · norm_num

theorem zq36 (c K R : ℝ) {a b : ℝ} (hba : b < a) :
    Tendsto (zq101 c K R a b) atTop (𝓝 (Real.pi * c * K / (2 * b))) := by
  convert! (zq33 R hba).const_mul (Real.pi * c * K / (2 * b)) using 1
  simp

theorem zq114 (n : ℕ) : 0 < Real.log (rowSize n) :=
  Real.log_pos (by linarith [zq122 n])

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.RatioEnergy
/- # The positive Cauchy-transform ratio energy

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set

namespace Erdos1132

theorem zq9 {k w : ℝ → ℝ}
    (hc : Continuous k) (hi : Integrable k) (hk : ∀ t, 0 ≤ k t)
    (hs : ∀ t, k (-t) = k t) (hwc : Continuous w) (hw : ∀ x, 0 < w x)
    {M : ℝ} (hM : ∀ x, |w x| ≤ M) {E : Set ℝ}
    (hE : MeasurableSet E) (hEint : E ⊆ Icc (-1) 1) {θ : ℝ}
    (hb : ∀ x ∈ E, (∫ y, k (x - y) * w y) / w x ≤ θ) :
    zq134 k E ≤ θ * volume.real E := by
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr (zq65 hEint)
  have hkc : Continuous (fun p : ℝ × ℝ => k (p.1 - p.2)) := hc.comp (continuous_fst.sub continuous_snd)
  have hrc : Continuous (fun p : ℝ × ℝ => k (p.1 - p.2) * (w p.2 / w p.1)) :=
    hkc.mul ((hwc.comp continuous_snd).div (hwc.comp continuous_fst) (fun p => (hw p.1).ne'))
  have hik := zq8 hkc hEint hEint
  have hir := zq8 hrc hEint hEint
  have he := zq60 (volume.restrict E) (fun x y => k (x - y)) w
    (fun x y => hk (x - y)) (fun x y => by rw [show x - y = -(y - x) by ring, hs]) hw hik hir
  rw [integral_prod _ hik, integral_prod _ hir] at he
  apply he.trans
  have hbound : ∀ x ∈ E, (∫ y in E, k (x - y) * (w y / w x)) ≤ θ := by
    intro x hx
    have hiy : Integrable (fun y => k (x - y) * w y) :=
      (hi.comp_sub_left x).mul_bdd hwc.aestronglyMeasurable (ae_of_all _ hM)
    have hnon : ∀ y, 0 ≤ k (x - y) * w y := fun y => mul_nonneg (hk _) (hw y).le
    have hsub := setIntegral_le_integral (s := E) hiy (ae_of_all _ hnon)
    calc
      _ = (∫ y in E, k (x - y) * w y) / w x := by
        rw [← integral_div]
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ ≤ (∫ y, k (x - y) * w y) / w x := div_le_div_of_nonneg_right hsub (hw x).le
      _ ≤ θ := hb x hx
  calc
    _ ≤ ∫ _ in E, θ := by
      apply setIntegral_mono_on hir.integral_prod_left (integrable_const _) hE
      exact hbound
    _ = _ := by simp [mul_comm]

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.LowSetEnergy
/- # The energy bound on a low-value set

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Complex

namespace Erdos1132

theorem zq112 (n : ℕ) (X : Nodes (n + 2)) {a b c K q δ R : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 ≤ c) (hK : 0 < K) (hq : 0 < q)
    (hR : 0 < R) (hRt : 2 / (Real.pi * R) < q / 4)
    (hst : ∀ z : ℂ, ‖z + I‖ < δ → (1 + q) / 2 < zq111 (-K) K z)
    {E : Set ℝ} (hE : MeasurableSet E) (hEint : E ⊆ Icc (-1) 1)
    (hsmall : ∀ x ∈ E, ‖X.signedCauchy ((x : ℂ) + height a n * I)‖ /
      (X.probability (by omega)).gamma (height a n) x < δ)
    (hlow : ∀ y ∈ E, X.lebesgue y ≤ c * Real.log (rowSize n)) :
    zq134 (zq145 (height a n) (height b n))
      (goodSet (zq127 (height a n)) E (q / 4)) ≤
    zq101 c K R a b n * volume.real (goodSet (zq127 (height a n)) E (q / 4)) := by
  let h := height a n
  let η := height b n
  let μ := X.probability (by omega)
  have hh : 0 < h := zq142 a n
  have hη : 0 < η := zq142 b n
  have hhη : h < η := zq116 hba n
  have hη1 : η < 1 := zq130 hb n
  apply zq9 (zq87 hη hhη) (zq80 hη hhη)
    (zq110 hη hhη hη1) (zq132 h η) (μ.continuous_gamma hh) (μ.gamma_pos hh)
    (fun y => by rw [abs_of_pos (μ.gamma_pos hh y)]; exact μ.gamma_le_one_div hh y)
    (zq93 (zq43 hh).measurable hE _)
    ((zq121 _ _ _).trans hEint)
  intro x hx
  have hlow' := X.truncatedPotential_low_bound (by omega) hh hhη hη1 hK hq hR hRt
    (mul_nonneg hc (zq114 n).le) hst (hsmall x hx.1) hE hlow hx
  rw [μ.truncatedPotential_operator hh hhη hη1 x] at hlow'
  change (2 / Real.pi) * (-Real.log (height b n)) *
    (∫ y, zq145 h η (x - y) * μ.gamma h y) ≤
    (1 + R * h / η) ^ 2 * (c * Real.log (rowSize n)) * K * μ.gamma h x at hlow'
  rw [zq120] at hlow'
  have hd : 0 < (2 / Real.pi) * (b * Real.log (rowSize n)) := by
    have := zq114 n
    positivity
  apply (div_le_iff₀ (μ.gamma_pos hh x)).mpr
  calc
    _ ≤ ((1 + R * h / η) ^ 2 * (c * Real.log (rowSize n)) * K * μ.gamma h x) /
        ((2 / Real.pi) * (b * Real.log (rowSize n))) := by
      apply (le_div_iff₀ hd).mpr
      nlinarith [hlow']
    _ = zq101 c K R a b n * μ.gamma h x := by
      have hl := (zq114 n).ne'
      unfold zq101 zq97
      dsimp only [h, η]
      field_simp

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.UniformLowSet
/- # The null-set contradiction and the set corollary

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Filter Complex
open scoped Topology

namespace Erdos1132

/-- No positive-measure set supports a uniform bound below the sharp constant infinitely often. -/
theorem zq90 (X : ∀ n, Nodes (n + 2)) {c : ℝ}
    (hc : 0 < c) (hcπ : c < 2 / Real.pi) {E : Set ℝ}
    (hE : MeasurableSet E) (hEint : E ⊆ Icc (-1) 1)
    (hlow : ∃ᶠ n in atTop, ∀ x ∈ E, (X n).lebesgue x ≤ c * Real.log (rowSize n)) :
    volume E = 0 := by
  by_contra hpos
  have hEfin := zq65 hEint
  have hEpos : 0 < volume.real E := ENNReal.toReal_pos hpos hEfin
  obtain ⟨K, b, a, hK, hb, hba, ha1, hcoef⟩ := zq49 hc hcπ
  have ha : 0 < a := hb.trans hba
  have hK0 : 0 < K := zero_lt_one.trans hK
  obtain ⟨q, hq, δ, hδ, hstable⟩ := zq19 hK
  obtain ⟨R, hR, hRt⟩ := zq29 hq
  let F (n : ℕ) := goodSet (zq127 (height a n)) E (q / 4)
  let k (n : ℕ) := zq145 (height a n) (height b n)
  have hFm : ∀ n, MeasurableSet (F n) := fun n =>
    zq93 (zq43 (zq142 a n)).measurable hE _
  have hFE : ∀ n, F n ⊆ E := fun n => zq121 _ _ _
  have hsmall : Tendsto (fun n => volume.real (E \ F n)) atTop (𝓝 0) :=
    zq64
      (fun n => (zq43 (zq142 a n)).measurable)
      (fun n t => (zq105 (zq142 a n) t).le)
      (fun n => zq42 (zq142 a n).le)
      (fun n => zq62 (zq142 a n))
      (fun δ hδ => zq27 ha hδ) hE hEfin (by positivity)
  have zq148 := zq51 hEfin hFm hFE hsmall
  have henergy : Tendsto (fun n => zq134 (k n) (F n)) atTop (𝓝 (volume.real E)) :=
    zq13
      (fun n => zq87 (zq142 b n) (zq116 hba n))
      (fun n => zq110 (zq142 b n) (zq116 hba n) (zq130 hb n))
      (fun n => zq80 (zq142 b n) (zq116 hba n))
      (fun n => zq132 _ _)
      (fun n => zq95 (zq142 b n) (zq116 hba n) (zq130 hb n))
      (fun δ hδ => zq59 hb hba hδ) hE hEint hFm hFE hsmall
  have zq146 := (zq36 c K R hba).mul zq148
  have he : ∃ᶠ n in atTop, zq134 (k n) (F n) ≤
      zq101 c K R a b n * volume.real (F n) := by
    apply (hlow.and_eventually ((zq11 ha ha1).and
      ((zq39 ha1).eventually (gt_mem_nhds hδ)))).mono
    rintro n ⟨hnlow, hn, hδn⟩
    apply zq112 n (X n) hb hba hc.le hK0 hq hR hRt hstable hE hEint _ hnlow
    intro x hx
    exact (hn (X n) x (hEint hx)).trans_lt hδn
  have hcontr := le_of_tendsto_of_tendsto_of_frequently henergy zq146 he
  nlinarith

/-- Every positive-measure set contains a point above the lower bound in every sufficiently large row. -/
theorem zq12 (X : ∀ n, Nodes (n + 2)) {c : ℝ}
    (hc : 0 < c) (hcπ : c < 2 / Real.pi) {E : Set ℝ}
    (hE : MeasurableSet E) (hEint : E ⊆ Icc (-1) 1) (hEpos : 0 < volume E) :
    ∀ᶠ n in atTop, ∃ x ∈ E, c * Real.log (rowSize n) < (X n).lebesgue x := by
  by_contra hnot
  have hlow : ∃ᶠ n in atTop, ∀ x ∈ E, (X n).lebesgue x ≤ c * Real.log (rowSize n) := by
    simpa only [not_eventually, not_exists, not_and, not_lt] using hnot
  exact (ne_of_gt hEpos) (zq90 X hc hcπ hE hEint hlow)

end Erdos1132

end

-- Erdos1132.AlmostEverywhere.Main
/- # The sharp almost-everywhere lower bound

Main paper: §3, Theorem 1(ii), and the positive-measure corollary in §7.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos1132

def zq119 (X : ∀ n, Nodes (n + 2)) (c : ℝ) (N : ℕ) : Set ℝ :=
  Icc (-1) 1 ∩ {x | ∀ n, N ≤ n → (X n).lebesgue x ≤ c * Real.log (rowSize n)}

theorem zq35 (X : ∀ n, Nodes (n + 2)) (c : ℝ) (N : ℕ) :
    MeasurableSet (zq119 X c N) := by
  apply measurableSet_Icc.inter
  rw [show {x | ∀ n, N ≤ n → (X n).lebesgue x ≤ c * Real.log (rowSize n)} =
      ⋂ n : ℕ, {x | N ≤ n → (X n).lebesgue x ≤ c * Real.log (rowSize n)} by ext; simp]
  apply MeasurableSet.iInter
  intro n
  by_cases hn : N ≤ n
  · simpa only [hn, true_implies] using measurableSet_le (X n).measurable_lebesgue measurable_const
  · simp only [hn, false_implies, Set.ofPred_true]
    exact MeasurableSet.univ

theorem zq91 (X : ∀ n, Nodes (n + 2)) {c : ℝ}
    (hc : 0 < c) (hcπ : c < 2 / Real.pi) (N : ℕ) : volume (zq119 X c N) = 0 := by
  apply zq90 X hc hcπ (zq35 X c N) inter_subset_left
  apply Filter.Eventually.frequently
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  exact hx.2 n hn

theorem zq14 (X : ∀ n, Nodes (n + 2)) {c : ℝ}
    (hc : 0 < c) (hcπ : c < 2 / Real.pi) :
    ∀ᵐ x : ℝ, x ∈ Icc (-1) 1 → ∃ᶠ n in atTop, c * Real.log (rowSize n) < (X n).lebesgue x := by
  have he : ∀ᵐ x : ℝ, ∀ N, x ∉ zq119 X c N := by
    apply ae_all_iff.mpr
    intro N
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using zq91 X hc hcπ N
  filter_upwards [he] with x hx hxI
  by_contra hn
  rw [not_frequently] at hn
  have hn' : ∀ᶠ n in atTop, (X n).lebesgue x ≤ c * Real.log (rowSize n) := by
    simpa only [not_lt] using hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hn'
  exact hx N ⟨hxI, hN⟩

/-- Every coefficient below `2 / π` is exceeded infinitely often at almost every interior point. -/
theorem zq37 (X : ∀ n, Nodes (n + 2)) :
    ∀ᵐ x ∂volume.restrict (Ioo (-1) 1), ∀ c < 2 / Real.pi,
      ∃ᶠ n in atTop, c * Real.log (rowSize n) < (X n).lebesgue x := by
  have hr : ∀ r : ℚ, ∀ᵐ x : ℝ, x ∈ Icc (-1) 1 →
      0 < (r : ℝ) → (r : ℝ) < 2 / Real.pi →
        ∃ᶠ n in atTop, (r : ℝ) * Real.log (rowSize n) < (X n).lebesgue x := by
    intro r
    by_cases hr0 : 0 < (r : ℝ)
    · by_cases hrπ : (r : ℝ) < 2 / Real.pi
      · filter_upwards [zq14 X hr0 hrπ] with x hx hxI _ _
        exact hx hxI
      · exact ae_of_all _ fun _ _ _ h => (hrπ h).elim
    · exact ae_of_all _ fun _ _ h _ => (hr0 h).elim
  have hr' := ae_all_iff.mpr hr
  filter_upwards [ae_restrict_of_ae hr', ae_restrict_mem measurableSet_Ioo] with x hx hxI
  intro c hc
  obtain ⟨r, hcr, hrπ⟩ := exists_rat_btwn (show max c 0 < 2 / Real.pi from
    max_lt hc (by positivity))
  have hr0 : 0 < (r : ℝ) := (le_max_right c 0).trans_lt hcr
  have hcr' : c < (r : ℝ) := (le_max_left c 0).trans_lt hcr
  apply (hx r ⟨hxI.1.le, hxI.2.le⟩ hr0 hrπ).mono
  intro n hn
  exact (mul_lt_mul_of_pos_right hcr' (zq114 n)).trans hn

/-- The almost-everywhere assertion of Theorem 1(ii), with the limsup in the extended reals. -/
theorem zq28 (X : ∀ n, Nodes (n + 2)) :
    ∀ᵐ x ∂volume.restrict (Ioo (-1) 1),
      ((2 / Real.pi : ℝ) : EReal) ≤
        limsup (fun n => (((X n).lebesgue x / Real.log (rowSize n) : ℝ) : EReal)) atTop := by
  filter_upwards [zq37 X] with x hx
  apply (le_limsup_iff).mpr
  intro y hy
  obtain ⟨r, hyr, hr⟩ := EReal.exists_rat_btwn_of_lt hy
  apply (hx (r : ℝ) (EReal.coe_lt_coe_iff.mp hr)).mono
  intro n hn
  exact hyr.trans (EReal.coe_lt_coe_iff.mpr ((lt_div_iff₀ (zq114 n)).mpr hn))

/-- Theorem 1(ii): the sharp almost-everywhere lower bound for an arbitrary triangular array.
Rows `0` and `1` use Lean's totalized logarithm and division; `limsup_nat_add`
discards these two rows. See `zq28` for rows of size at least two. -/
theorem ae_lebesgue_limsup (X : ∀ n, Nodes n) :
    ∀ᵐ x ∂volume.restrict (Ioo (-1) 1),
      ((2 / Real.pi : ℝ) : EReal) ≤
        limsup (fun n => (((X n).lebesgue x / Real.log (n : ℝ) : ℝ) : EReal)) atTop := by
  filter_upwards [zq28 (fun n => X (n + 2))] with x hx
  rw [← limsup_nat_add (fun n => (((X n).lebesgue x / Real.log (n : ℝ) : ℝ) : EReal)) 2]
  simpa only [rowSize, Nat.cast_add, Nat.cast_ofNat] using hx

/-- The sharp strict lower bounds in the original convention of `n` nodes in row `n`. -/
theorem zq2 (X : ∀ n, Nodes n) :
    ∀ᵐ x ∂volume.restrict (Ioo (-1) 1), ∀ c < 2 / Real.pi,
      ∃ᶠ (n : ℕ) in atTop, c * Real.log (n : ℝ) < (X n).lebesgue x := by
  filter_upwards [zq37 (fun n => X (n + 2))] with x hx
  intro c hc
  apply (tendsto_add_atTop_nat 2).frequently
  simpa only [rowSize, Nat.cast_add, Nat.cast_ofNat] using hx c hc

/-- The positive-measure set corollary with exactly `n` nodes in row `n`. -/
theorem eventually_exists_lower_bound_unshifted (X : ∀ n, Nodes n) {c : ℝ}
    (hc : 0 < c) (hcπ : c < 2 / Real.pi) {E : Set ℝ}
    (hE : MeasurableSet E) (hEint : E ⊆ Icc (-1) 1) (hEpos : 0 < volume E) :
    ∀ᶠ (n : ℕ) in atTop, ∃ x ∈ E, c * Real.log (n : ℝ) < (X n).lebesgue x := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (zq12 (fun n => X (n + 2)) hc hcπ hE hEint hEpos)
  apply eventually_atTop.mpr
  refine ⟨N + 2, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 :=
    ⟨n - 2, (Nat.sub_add_cancel (by omega)).symm⟩
  simpa only [rowSize, Nat.cast_add, Nat.cast_ofNat] using hN m (by omega)

end Erdos1132

end

/- ## Specialization to the Formal Conjectures statement -/

open Erdos1132 Filter MeasureTheory Finset

namespace Erdos1132Verification

private def zq138 (x : ℕ → ℝ) (hx : Function.Injective x)
    (hi : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) : Nodes n :=
  ⟨fun i => x i, fun _ _ h => Fin.ext (hx h), fun i => hi i⟩

private lemma zq98 {n : ℕ} (i : Fin n) (f : ℕ → ℝ) :
    ∏ j ∈ (univ : Finset (Fin n)).erase i, f j =
      ∏ j ∈ (range n).erase i.val, f j := by
  have h := prod_map (univ.erase i) Fin.valEmbedding f
  simpa only [map_erase, Fin.map_valEmbedding_univ, Fin.valEmbedding_apply, Nat.Iio_eq_range] using h.symm

private lemma zq117 (x : ℕ → ℝ) (hx : Function.Injective x)
    (hi : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) (t : ℝ) :
    (zq138 x hx hi n).lebesgue t = lebesgueFunction n x t := by
  rw [Nodes.lebesgue, lebesgueFunction, Finset.sum_range]
  apply sum_congr rfl
  intro i _
  congr 1
  simp only [Nodes.cardinal, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, zq138,
    prod_mul_distrib, prod_inv_distrib, lagrangeBasis, div_eq_mul_inv]
  rw [zq98 i (fun j => x i - x j), zq98 i (fun j => t - x j)]
  exact mul_comm _ _

end Erdos1132Verification

open Erdos1132Verification in
theorem OMA.solution : type_of% @Erdos1132.erdos_1132.parts.ii := by
  intro x hi hx
  filter_upwards [zq2 (zq138 x hx hi)] with t ht
  intro ε hε
  have h := ht (2 / Real.pi - ε) (sub_lt_self _ hε)
  exact h.mono fun n hn => by simpa only [zq117] using hn.le
