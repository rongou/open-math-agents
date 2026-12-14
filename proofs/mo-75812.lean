import OMAStatements.S_mo_75812

/-
Crux (neck_construction). There exists a real K ≥ 1 such that for every natural
n ≥ 2 there exist a compact metric space Y with its Borel sigma algebra, a
nonempty closed subset S of Y with connected complement, a compact second
countable smooth Riemannian three-manifold X with its Riemannian length
distance and Borel sigma algebra, and an isometric equivalence from the metric
double of Y along S onto X. Let Ω be the image of Y \ S in the first copy.
Write ν for geometricMeasure 3 Y, μ for geometricMeasure 3 X and E(f) for the
μ-integral of the squared norm of the manifold derivative of f.

We need ν(univ) < ∞, ν.real(univ) ≤ K/2, K⁻¹ ≤ ν.real(Y \ S), and
geometricMeasure 2 Y S ≤ ofReal (K/n³). For every y in Y and every real
0 < r < 1 we need K⁻¹ r³ ≤ ν.real(ball y r) ≤ (K/2) r³.

For every real-valued C¹ function f on X, the squared derivative norm must be
integrable. For each s ∈ {true, false}, let Ωₛ be Ω or its complement, respectively.
For every s there must exist two compactly supported C¹ functions F₁,F₂ : ℝ³ → ℝ
such that ∫ over Ωₛ of f⁶ ≤ K ∑ᵢ ∫ over ℝ³ of Fᵢ⁶ and, for each i ∈ {1,2},
∫ over ℝ³ of ‖DFᵢ‖² ≤ K (∫ f² + E(f)).
For every such f there must be endpoints bₛᵢ and real functions uₛᵢ, gₛᵢ, for every
s ∈ {true, false} and i ∈ Fin (n³), with bₛᵢ ≥ a := 1/(64 n³). For every
t ∈ [a,bₛᵢ], gₛᵢ is continuous on that interval and uₛᵢ has derivative gₛᵢ(t) at t.
For all i the two values u_true,i(a), u_false,i(a) agree. The sum over s and i
of ∫_a^bₛᵢ t² gₛᵢ(t)² dt is at most K E(f). For each s, the integral over Ωₛ of
(f - (1/n³) ∑ᵢ uₛᵢ(bₛᵢ))² is at most K E(f).

Candidate construction. Remove n³ disjoint balls of radius a, centered at a
regular grid in a fixed Euclidean coordinate neighborhood of a compact
three-manifold. Double the complement along the boundary spheres. Use radial inversion for the common collar charts and the
inversion-invariant length factor 1 + (a/r)² near each common sphere, cut off
to the flat metric before r = 3a. Take Ω to be one sheet interior and uₛᵢ to be
the spherical means of f on that sheet around the i-th deleted ball. Choose
each endpoint by comparing the spherical mean with the mean over an outer
annulus with radii 1/(8n) and 1/(4n).
-/


open scoped Topology Interval
open MeasureTheory Set

private theorem radial_energy {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {u g : ℝ → ℝ} (hg : ContinuousOn g [[a, b]])
    (hu : ∀ t ∈ [[a, b]], HasDerivAt u (g t) t) :
    a * (u b - u a) ^ 2 ≤ ∫ t in a..b, t ^ 2 * g t ^ 2 := by
  let d := u b - u a
  let c := a * d
  have ht (t : ℝ) (h : t ∈ [[a, b]]) : 0 < t := by
    rw [uIcc_of_le hab] at h
    exact ha.trans_le h.1
  have hinv : ContinuousOn (fun t : ℝ => t⁻¹) [[a, b]] :=
    continuousOn_id.inv₀ (fun t h => (ht t h).ne')
  have hR : (∫ t in a..b, (t⁻¹) ^ 2) = a⁻¹ - b⁻¹ := by
    calc
      (∫ t in a..b, (t⁻¹) ^ 2) = ∫ t in a..b, t ^ (-2 : ℤ) := by
        congr 1
        funext t
        rw [zpow_neg, zpow_ofNat, inv_pow]
      _ = a⁻¹ - b⁻¹ := by
        rw [integral_zpow (n := -2) (Or.inr ⟨by norm_num, fun h => (lt_irrefl 0) (ht 0 h)⟩)]
        norm_num
        ring
  have hE : IntervalIntegrable (fun t => t ^ 2 * g t ^ 2) volume a b :=
    ((continuousOn_id.pow 2).mul (hg.pow 2)).intervalIntegrable
  have hlin : IntervalIntegrable (fun t => (2 * c) * g t) volume a b :=
    (continuousOn_const.mul hg).intervalIntegrable
  have hquad : IntervalIntegrable (fun t : ℝ => c ^ 2 * (t⁻¹) ^ 2) volume a b :=
    (continuousOn_const.mul (hinv.pow 2)).intervalIntegrable
  have hD : (∫ t in a..b, g t) = d :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hu hg.intervalIntegrable
  have hn : 0 ≤ ∫ t in a..b, (t * g t - c * t⁻¹) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab fun _ => sq_nonneg _
  have heq : (∫ t in a..b, (t * g t - c * t⁻¹) ^ 2) =
      ∫ t in a..b, (t ^ 2 * g t ^ 2 - (2 * c) * g t) + c ^ 2 * (t⁻¹) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t h
    have hi : t * t⁻¹ = 1 := mul_inv_cancel₀ (ht t h).ne'
    calc
      (t * g t - c * t⁻¹) ^ 2 =
          t ^ 2 * g t ^ 2 - (2 * c) * g t * (t * t⁻¹) + c ^ 2 * (t⁻¹) ^ 2 := by ring
      _ = _ := by rw [hi, mul_one]
  rw [heq, intervalIntegral.integral_add (hE.sub hlin) hquad,
    intervalIntegral.integral_sub hE hlin, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hD, hR] at hn
  have hap : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have hb : 0 < b := ha.trans_le hab
  have hc : c ^ 2 * (a⁻¹ - b⁻¹) ≤ a * d ^ 2 := by
    calc
      c ^ 2 * (a⁻¹ - b⁻¹) ≤ c ^ 2 * a⁻¹ :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr hb.le)) (sq_nonneg _)
      _ = a * d ^ 2 := by
        change (a * d) ^ 2 * a⁻¹ = _
        calc
          _ = (a * a⁻¹) * (a * d ^ 2) := by ring
          _ = _ := by rw [hap, one_mul]
  change a * d ^ 2 ≤ _
  linarith only [hn, hc, show (2 * c) * d = 2 * (a * d ^ 2) by dsimp [c]; ring]

private noncomputable def waist (n : ℕ) : ℝ := 1 / (64 * (n : ℝ) ^ 3)

private noncomputable def sampleMean {n : ℕ} (v : Fin (n ^ 3) → ℝ) : ℝ :=
  (∑ i, v i) / (n : ℝ) ^ 3

private theorem sampleMean_sub_sq {n : ℕ} (hn : 0 < n)
    (v w : Fin (n ^ 3) → ℝ) :
    (sampleMean v - sampleMean w) ^ 2 ≤
      (∑ i, (v i - w i) ^ 2) / (n : ℝ) ^ 3 := by
  let N : ℝ := (n : ℝ) ^ 3
  have hN : 0 < N := pow_pos (Nat.cast_pos.mpr hn) _
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin (n ^ 3) => v i - w i) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow] at h
  change (∑ i : Fin (n ^ 3), (v i - w i)) ^ 2 ≤ (∑ i : Fin (n ^ 3), (v i - w i) ^ 2) * N at h
  unfold sampleMean
  change ((∑ i, v i) / N - (∑ i, w i) / N) ^ 2 ≤ _
  rw [← sub_div, ← Finset.sum_sub_distrib, div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hN)).2
  refine h.trans_eq ?_
  change _ = ((∑ i : Fin (n ^ 3), (v i - w i) ^ 2) / N) * N ^ 2
  field_simp

private theorem profile_means {n : ℕ} (hn : 0 < n)
    (u v g h : Fin (n ^ 3) → ℝ → ℝ) (b c : Fin (n ^ 3) → ℝ)
    (hb : ∀ i, waist n ≤ b i) (hc : ∀ i, waist n ≤ c i)
    (hu : ∀ i, ∀ t ∈ [[waist n, b i]], HasDerivAt (u i) (g i t) t)
    (hv : ∀ i, ∀ t ∈ [[waist n, c i]], HasDerivAt (v i) (h i t) t)
    (hg : ∀ i, ContinuousOn (g i) [[waist n, b i]])
    (hh : ∀ i, ContinuousOn (h i) [[waist n, c i]])
    (hjoin : ∀ i, u i (waist n) = v i (waist n)) :
    (sampleMean (fun i => u i (b i)) - sampleMean (fun i => v i (c i))) ^ 2 ≤
      128 * ∑ i, ((∫ t in waist n..b i, t ^ 2 * g i t ^ 2) +
        (∫ t in waist n..c i, t ^ 2 * h i t ^ 2)) := by
  have ha : 0 < waist n := by unfold waist; positivity
  have hnR : 0 < (n : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hn) _
  apply (sampleMean_sub_sq hn _ _).trans
  apply (div_le_iff₀ hnR).2
  have hi (i : Fin (n ^ 3)) :
      (u i (b i) - v i (c i)) ^ 2 ≤ 2 / waist n *
        ((∫ t in waist n..b i, t ^ 2 * g i t ^ 2) +
          (∫ t in waist n..c i, t ^ 2 * h i t ^ 2)) := by
    have hp := radial_energy ha (hb i) (hg i) (hu i)
    have hq := radial_energy ha (hc i) (hh i) (hv i)
    rw [← hjoin i] at hq
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ha).2
    nlinarith only [hp, hq,
      mul_nonneg ha.le (sq_nonneg (u i (b i) + v i (c i) - 2 * u i (waist n)))]
  calc
    _ ≤ ∑ i, 2 / waist n *
          ((∫ t in waist n..b i, t ^ 2 * g i t ^ 2) +
            (∫ t in waist n..c i, t ^ 2 * h i t ^ 2)) :=
      Finset.sum_le_sum fun i _ => hi i
    _ = _ := by
      rw [← Finset.mul_sum]
      have he : 2 / waist n = 128 * (n : ℝ) ^ 3 := by
        unfold waist
        rw [div_div_eq_mul_div, div_one]
        ring
      rw [he]
      ring

private theorem integral_sq_le_centered {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hV : 0 < μ.real univ) (hf : Integrable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (c : ℝ) :
    (∫ x, f x ^ 2 ∂μ) ≤ (∫ x, (f x - c) ^ 2 ∂μ) + (∫ x, f x ∂μ) ^ 2 / μ.real univ := by
  have hlin : Integrable (fun x => (2 * c) * f x) μ := hf.const_mul _
  have hconst : Integrable (fun _ : X => c ^ 2) μ := integrable_const _
  have hcalc : (∫ x, (f x - c) ^ 2 ∂μ) =
      (∫ x, f x ^ 2 ∂μ) - (2 * c) * (∫ x, f x ∂μ) + μ.real univ * c ^ 2 := by
    calc
      _ = ∫ x, (f x ^ 2 - (2 * c) * f x) + c ^ 2 ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
      _ = _ := by
        have hsum := integral_add (hf2.sub hlin) hconst
        simp only [Pi.sub_apply] at hsum
        rw [hsum, integral_sub hf2 hlin, integral_const_mul, integral_const, smul_eq_mul]
  rw [hcalc]
  have hkey : (2 * c) * (∫ x, f x ∂μ) - μ.real univ * c ^ 2 ≤
      (∫ x, f x ∂μ) ^ 2 / μ.real univ := by
    apply (le_div_iff₀ hV).2
    nlinarith only [sq_nonneg ((∫ x, f x ∂μ) - μ.real univ * c)]
  linarith only [hkey]

open OMA.S_mo_75812
open scoped Bundle ContDiff ENNReal Manifold
open Bundle

universe u

private noncomputable def gradSq3 {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Model 3) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model 3) x)]
    (f : X → ℝ) (x : X) : ℝ :=
  ‖mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) f x‖ ^ 2

private noncomputable def energy {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [ChartedSpace (Model 3) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model 3) x)] (f : X → ℝ) : ℝ :=
  ∫ x, gradSq3 f x ∂geometricMeasure 3 X

private def side {X : Type*} (Ω : Set X) (s : Bool) : Set X :=
  if s then Ω else Ωᶜ

private structure Profiles (n : ℕ) {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [ChartedSpace (Model 3) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model 3) x)]
    (K : ℝ) (Ω : Set X) (f : X → ℝ) where
  endpoint : Bool → Fin (n ^ 3) → ℝ
  profile : Bool → Fin (n ^ 3) → ℝ → ℝ
  slope : Bool → Fin (n ^ 3) → ℝ → ℝ
  endpoint_ge (s i) : waist n ≤ endpoint s i
  slope_cont (s i) : ContinuousOn (slope s i) [[waist n, endpoint s i]]
  slope_deriv (s i) (t) :
    t ∈ [[waist n, endpoint s i]] → HasDerivAt (profile s i) (slope s i t) t
  at_waist (i) : profile true i (waist n) = profile false i (waist n)
  radial_energy_bound :
    (∑ i, ((∫ t in waist n..endpoint true i, t ^ 2 * slope true i t ^ 2) +
      (∫ t in waist n..endpoint false i, t ^ 2 * slope false i t ^ 2))) ≤ K * energy f
  side_variance (s) :
    (∫ x in side Ω s,
      (f x - sampleMean (fun i => profile s i (endpoint s i))) ^ 2 ∂geometricMeasure 3 X)
      ≤ K * energy f

private noncomputable def euclideanSobolevConstant : ℝ :=
  (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Model 3)) 2 : ℝ) ^ 2

private theorem euclideanSobolevConstant_nonneg : 0 ≤ euclideanSobolevConstant :=
  sq_nonneg _

private theorem euclidean_sobolev (F : Model 3 → ℝ) (hF : ContDiff ℝ 1 F)
    (hFc : HasCompactSupport F) :
    (∫ x, F x ^ 6) ^ ((3 : ℝ)⁻¹) ≤
      euclideanSobolevConstant * (∫ x, ‖fderiv ℝ F x‖ ^ 2) := by
  have hderiv : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  have hfderiv : MemLp (fderiv ℝ F) 2 volume :=
    hderiv.memLp_of_hasCompactSupport (hFc.fderiv (𝕜 := ℝ))
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure (Model 3)) hF hFc
    (p := 2) (p' := 6) (by norm_num) (by norm_num [finrank_euclideanSpace_fin])
    (by norm_num [finrank_euclideanSpace_fin])
  have ht : (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Model 3)) 2 *
      eLpNorm (fderiv ℝ F) 2 volume : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hfderiv.eLpNorm_ne_top
  have h' := ENNReal.toReal_mono ht h
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
    toReal_eLpNorm hF.continuous.aestronglyMeasurable,
    toReal_eLpNorm hderiv.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hF.continuous.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hderiv.aestronglyMeasurable] at h'
  have h6 (x : Model 3) : ‖F x‖ ^ (6 : ℝ) = F x ^ 6 := by
    rw [Real.rpow_ofNat, Real.norm_eq_abs]
    exact Even.pow_abs (by decide : Even 6) _
  norm_num only [ENNReal.toReal_ofNat, ENNReal.coe_toReal, NNReal.coe_ofNat, h6,
    Real.rpow_ofNat, one_div] at h'
  have hl : 0 ≤ ∫ x, F x ^ 6 := integral_nonneg fun _ =>
    Even.pow_nonneg (by decide : Even 6) _
  have hr : 0 ≤ ∫ x, ‖fderiv ℝ F x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hs := pow_le_pow_left₀ (Real.rpow_nonneg hl _) h' 2
  rw [mul_pow, ← Real.rpow_mul_natCast hl, ← Real.rpow_mul_natCast hr] at hs
  simpa only [Nat.cast_ofNat, show (1 / 6 : ℝ) * 2 = 3⁻¹ by norm_num,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one, euclideanSobolevConstant] using hs


private def SobolevExtensions {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K T : ℝ) (S : Set X) (f : X → ℝ) : Prop :=
  ∃ F : Option Unit → Model 3 → ℝ,
    (∀ i, ContDiff ℝ 1 (F i) ∧ HasCompactSupport (F i)) ∧
    (∫ x in S, f x ^ 6 ∂μ) ≤ K * ((∫ z, F none z ^ 6) + (∫ z, F (some ()) z ^ 6)) ∧
    ∀ i, (∫ z, ‖fderiv ℝ (F i) z‖ ^ 2) ≤ K * T

private structure NeckGeometry (n : ℕ) (K : ℝ) (X : Type u)
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] [ChartedSpace (Model 3) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model 3) x)] where
  region : Set X
  region_open : IsOpen region
  region_connected : IsConnected region
  finite_volume : geometricMeasure 3 X univ < ⊤
  total_volume_le : (geometricMeasure 3 X).real univ ≤ K
  region_volume_ge : K⁻¹ ≤ (geometricMeasure 3 X).real region
  region_volume_le : (geometricMeasure 3 X).real region ≤ (geometricMeasure 3 X).real univ / 2
  seam_area : geometricMeasure 2 X (frontier region) ≤ ENNReal.ofReal (K / (n : ℝ) ^ 3)
  balls (x : X) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    K⁻¹ * r ^ 3 ≤ (geometricMeasure 3 X).real (Metric.eball x (ENNReal.ofReal r)) ∧
    (geometricMeasure 3 X).real (Metric.eball x (ENNReal.ofReal r)) ≤ K * r ^ 3
  gradient_integrable (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) 1 f) :
    Integrable (gradSq3 f) (geometricMeasure 3 X)
  extension (s : Bool) (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) 1 f) :
    SobolevExtensions (geometricMeasure 3 X) K ((∫ x, f x ^ 2 ∂geometricMeasure 3 X) + energy f)
      (side region s) f
  profiles (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) 1 f) :
    Nonempty (Profiles n K region f)

namespace NeckDouble

open Metric

noncomputable section

variable {Y : Type*} [MetricSpace Y] (S : Set Y) [Nonempty S]

abbrev Double := GlueSpace (isometry_subtype_coe (s := S)) (isometry_subtype_coe (s := S))

def left : Y → Double S := toGlueL _ _
def right : Y → Double S := toGlueR _ _

theorem left_isometry : Isometry (left S) := toGlueL_isometry _ _
theorem right_isometry : Isometry (right S) := toGlueR_isometry _ _

theorem cover (z : Double S) : (∃ y, left S y = z) ∨ ∃ y, right S y = z := by
  obtain ⟨z, rfl⟩ := Quotient.exists_rep z
  cases z with
  | inl y => exact Or.inl ⟨y, rfl⟩
  | inr y => exact Or.inr ⟨y, rfl⟩

theorem union_ranges : range (left S) ∪ range (right S) = univ := by
  apply eq_univ_of_forall
  exact cover S

instance [CompactSpace Y] : CompactSpace (Double S) :=
  ⟨union_ranges S ▸
    (isCompact_range (left_isometry S).continuous).union
      (isCompact_range (right_isometry S).continuous)⟩

theorem cross_dist_ge (x y : Y) : dist x y ≤ dist (left S x) (right S y) := by
  change dist x y ≤ (⨅ z : S, dist x (z : Y) + dist y (z : Y)) + 0
  rw [add_zero]
  exact le_ciInf fun z => by simpa only [dist_comm y (z : Y)] using dist_triangle x (z : Y) y

theorem infDist_cross_le (x y : Y) : infDist x S ≤ dist (left S x) (right S y) := by
  change infDist x S ≤ (⨅ z : S, dist x (z : Y) + dist y (z : Y)) + 0
  rw [add_zero]
  exact le_ciInf fun z => (infDist_le_dist_of_mem z.property).trans
    (le_add_of_nonneg_right dist_nonneg)

theorem same_on_seam {y : Y} (hy : y ∈ S) : left S y = right S y :=
  congrFun (toGlue_commute (isometry_subtype_coe (s := S)) isometry_subtype_coe) ⟨y, hy⟩

theorem left_eq_right_iff (hS : IsClosed S) {x y : Y} :
    left S x = right S y ↔ x = y ∧ x ∈ S := by
  have hne : S.Nonempty := ⟨(Classical.choice ‹Nonempty S› : S).val, (Classical.choice ‹Nonempty S› : S).property⟩
  constructor
  · intro e
    have h := cross_dist_ge S x y
    have h' := infDist_cross_le S x y
    rw [e, dist_self] at h h'
    exact ⟨dist_le_zero.mp h, (hS.mem_iff_infDist_zero hne).mpr (le_antisymm h' infDist_nonneg)⟩
  · rintro ⟨rfl, hx⟩
    exact same_on_seam S hx

def region : Set (Double S) := (range (right S))ᶜ

theorem region_eq_image (hS : IsClosed S) : region S = left S '' Sᶜ := by
  ext z
  constructor
  · intro hz
    rcases cover S z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨x, (fun hx => hz ⟨x, (same_on_seam S hx).symm⟩), rfl⟩
    · exact (hz ⟨y, rfl⟩).elim
  · rintro ⟨x, hx, rfl⟩ ⟨y, hy⟩
    exact hx ((left_eq_right_iff S hS).1 hy.symm).2

theorem region_open [CompactSpace Y] : IsOpen (region S) :=
  (isCompact_range (right_isometry S).continuous).isClosed.isOpen_compl

theorem region_connected (hS : IsClosed S) (hSc : IsConnected Sᶜ) :
    IsConnected (region S) := region_eq_image S hS ▸ hSc.image _ (left_isometry S).continuous.continuousOn

theorem frontier_subset [CompactSpace Y] (hS : IsClosed S) :
    frontier (region S) ⊆ left S '' S := by
  intro z hz
  rw [frontier, (region_open S).interior_eq] at hz
  have h₁ : z ∈ range (left S) :=
    closure_minimal (by rw [region_eq_image S hS]; exact image_subset_range _ _)
      (isCompact_range (left_isometry S).continuous).isClosed hz.1
  have h₂ : z ∈ range (right S) := by simpa only [region, mem_compl_iff, not_not] using hz.2
  obtain ⟨x, rfl⟩ := h₁
  obtain ⟨y, hy⟩ := h₂
  exact ⟨x, ((left_eq_right_iff S hS).1 hy.symm).2, rfl⟩

theorem ball_cover_left (x : Y) (r : ℝ) : ball (left S x) r ⊆
    left S '' ball x r ∪ right S '' ball x r := by
  intro z hz
  rcases cover S z with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact Or.inl ⟨y, by simpa only [mem_ball, (left_isometry S).dist_eq] using hz, rfl⟩
  · exact Or.inr ⟨y, mem_ball'.mpr ((cross_dist_ge S x y).trans_lt (mem_ball'.mp hz)), rfl⟩

theorem ball_cover_right (x : Y) (r : ℝ) : ball (right S x) r ⊆
    left S '' ball x r ∪ right S '' ball x r := by
  intro z hz
  rcases cover S z with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact Or.inl ⟨y, (cross_dist_ge S y x).trans_lt (mem_ball.mp hz), rfl⟩
  · exact Or.inr ⟨y, by simpa only [mem_ball, (right_isometry S).dist_eq] using hz, rfl⟩

instance : MeasurableSpace (Double S) := borel _
instance : BorelSpace (Double S) := ⟨rfl⟩

theorem geometricMeasure_isometry {X Z : Type*} [EMetricSpace X] [EMetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z]
    {f : X → Z} (hf : Isometry f) (d : ℕ) (A : Set X) :
    geometricMeasure d Z (f '' A) = geometricMeasure d X A := by
  simp only [geometricMeasure, Measure.smul_apply, smul_eq_mul]
  rw [hf.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg d))]

variable [MeasurableSpace Y] [BorelSpace Y]

theorem area_frontier [CompactSpace Y] (hS : IsClosed S) (d : ℕ) :
    geometricMeasure d (Double S) (frontier (region S)) ≤ geometricMeasure d Y S := by
  rw [← geometricMeasure_isometry (left_isometry S) d S]
  exact measure_mono (frontier_subset S hS)

theorem region_measure (hS : IsClosed S) (d : ℕ) :
    geometricMeasure d (Double S) (region S) = geometricMeasure d Y Sᶜ := by
  rw [region_eq_image S hS, geometricMeasure_isometry (left_isometry S)]

theorem total_measure [CompactSpace Y] (hS : IsClosed S) (d : ℕ) :
    geometricMeasure d (Double S) univ = geometricMeasure d Y Sᶜ + geometricMeasure d Y univ := by
  let μ := geometricMeasure d (Double S)
  have hright : μ (range (right S)) = geometricMeasure d Y univ := by
    rw [← image_univ, geometricMeasure_isometry (right_isometry S)]
  have hmeas : MeasurableSet (region S) := (region_open S).measurableSet
  have h := measure_add_measure_compl (μ := μ) hmeas
  rw [← h, show (region S)ᶜ = range (right S) by simp only [region, compl_compl], hright]
  exact congrArg (· + geometricMeasure d Y univ) (region_measure S hS d)

theorem ball_measure (d : ℕ) (z : Double S) (r : ℝ) :
    ∃ y : Y, geometricMeasure d Y (ball y r) ≤ geometricMeasure d (Double S) (ball z r) ∧
      geometricMeasure d (Double S) (ball z r) ≤ 2 * geometricMeasure d Y (ball y r) := by
  let μ := geometricMeasure d (Double S)
  have upper (x : Y) (w : Double S) (h : ball w r ⊆
      left S '' ball x r ∪ right S '' ball x r) : μ (ball w r) ≤ 2 * geometricMeasure d Y (ball x r) := by
    refine (measure_mono h).trans ((measure_union_le _ _).trans_eq ?_)
    change μ (left S '' ball x r) + μ (right S '' ball x r) = _
    rw [geometricMeasure_isometry (left_isometry S), geometricMeasure_isometry (right_isometry S), two_mul]
  rcases cover S z with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · refine ⟨y, ?_, upper y _ (ball_cover_left S y r)⟩
    rw [← geometricMeasure_isometry (left_isometry S) d (ball y r)]
    apply measure_mono
    rintro _ ⟨x, hx, rfl⟩
    simpa only [mem_ball, (left_isometry S).dist_eq] using hx
  · refine ⟨y, ?_, upper y _ (ball_cover_right S y r)⟩
    rw [← geometricMeasure_isometry (right_isometry S) d (ball y r)]
    apply measure_mono
    rintro _ ⟨x, hx, rfl⟩
    simpa only [mem_ball, (right_isometry S).dist_eq] using hx

end

end NeckDouble

open Metric EuclideanGeometry Filter

namespace NeckDouble

noncomputable section

variable {Y : Type*} [MetricSpace Y] (S : Set Y) [Nonempty S]

def fold : Double S → Y :=
  Quotient.lift (Sum.elim id id) <| by
    intro x y h
    have he : (Quotient.mk _ x : Double S) = Quotient.mk _ y := Quotient.sound h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact (left_isometry S).injective he
      | inr y =>
        have hd := cross_dist_ge S x y
        change left S x = right S y at he
        rw [he, dist_self] at hd
        exact dist_le_zero.mp hd
    | inr x =>
      cases y with
      | inl y =>
        have hd := cross_dist_ge S y x
        change right S x = left S y at he
        rw [he, dist_self] at hd
        exact (dist_le_zero.mp hd).symm
      | inr y => exact (right_isometry S).injective he

@[simp] theorem fold_left (y : Y) : fold S (left S y) = y := rfl

@[simp] theorem fold_right (y : Y) : fold S (right S y) = y := rfl

theorem fold_lipschitz : LipschitzWith 1 (fold S) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rcases cover S x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases cover S y with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · simp only [fold_left, NNReal.coe_one, one_mul, (left_isometry S).dist_eq]
    exact le_rfl
  · simpa using cross_dist_ge S x y
  · simpa only [fold_right, fold_left, NNReal.coe_one, one_mul, dist_comm x y,
      dist_comm (right S x) (left S y)] using cross_dist_ge S y x
  · simp only [fold_right, NNReal.coe_one, one_mul, (right_isometry S).dist_eq]
    exact le_rfl

theorem fold_continuous : Continuous (fold S) := (fold_lipschitz S).continuous

private theorem continuousOn_of_closed_cover {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {f : A → B} {U L R : Set A}
    (hL : IsClosed L) (hR : IsClosed R) (hcover : U ⊆ L ∪ R)
    (hfL : ContinuousOn f (U ∩ L)) (hfR : ContinuousOn f (U ∩ R)) :
    ContinuousOn f U := by
  rw [continuousOn_iff_continuous_restrict]
  rw [← continuousOn_univ]
  have hUnion : (univ : Set U) = (Subtype.val ⁻¹' L) ∪ (Subtype.val ⁻¹' R) := by
    ext x
    simp only [mem_univ, mem_union, mem_preimage, true_iff]
    exact hcover x.property
  rw [hUnion]
  apply ContinuousOn.union_of_isClosed _ _ (hL.preimage continuous_subtype_val)
    (hR.preimage continuous_subtype_val)
  · exact hfL.comp continuous_subtype_val.continuousOn (fun x hx => ⟨x.property, hx⟩)
  · exact hfR.comp continuous_subtype_val.continuousOn (fun x hx => ⟨x.property, hx⟩)

variable [CompactSpace Y]

theorem continuousOn_of_sheets {B : Type*} [TopologicalSpace B]
    {f : Double S → B} {U : Set Y}
    (hl : ContinuousOn (f ∘ left S) U) (hr : ContinuousOn (f ∘ right S) U) :
    ContinuousOn f (fold S ⁻¹' U) := by
  apply continuousOn_of_closed_cover
    (isCompact_range (left_isometry S).continuous).isClosed
    (isCompact_range (right_isometry S).continuous).isClosed
    (by rw [union_ranges S]; exact subset_univ _)
  · apply (hl.comp (fold_continuous S).continuousOn (fun _ hz => hz.1)).congr
    rintro z ⟨hz, y, rfl⟩
    rfl
  · apply (hr.comp (fold_continuous S).continuousOn (fun _ hz => hz.1)).congr
    rintro z ⟨hz, y, rfl⟩
    rfl

def piece (f g : Y → Model 3) (z : Double S) : Model 3 := by
  classical
  exact if z ∈ range (left S) then f (fold S z) else g (fold S z)

theorem piece_left (f g : Y → Model 3) (y : Y) : piece S f g (left S y) = f y := by
  simp [piece]

theorem piece_right (hS : IsClosed S) (f g : Y → Model 3) {y : Y}
    (h : y ∈ S → f y = g y) : piece S f g (right S y) = g y := by
  by_cases hy : right S y ∈ range (left S)
  · obtain ⟨x, hx⟩ := hy
    obtain ⟨rfl, hy'⟩ := (left_eq_right_iff S hS).mp hx
    simpa only [piece, if_pos (show right S x ∈ range (left S) from ⟨x, hx⟩), fold_right] using h hy'
  · simp [piece, hy]

end
end NeckDouble

namespace NeckDouble

noncomputable section

abbrev Exterior (a : ℝ) := {z : Model 3 // a ≤ ‖z‖}

def outerCollar (a : ℝ) : Set (Exterior a) := {z | ‖z.val‖ < 2 * a}

def annulus (a : ℝ) : Set (Model 3) := {z | a / 2 < ‖z‖ ∧ ‖z‖ < 2 * a}

theorem annulus_open (a : ℝ) : IsOpen (annulus a) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem inv_norm (a : ℝ) (z : Model 3) :
    ‖inversion (0 : Model 3) a z‖ = a ^ 2 / ‖z‖ := by
  simpa only [dist_zero_right] using dist_inversion_center (0 : Model 3) z a

private theorem inv_eq {a : ℝ} {z : Model 3} (hz : ‖z‖ = a) :
    inversion (0 : Model 3) a z = z :=
  inversion_of_mem_sphere (by rwa [Metric.mem_sphere, dist_zero_right])

private theorem inv_lt {a : ℝ} (ha : 0 < a) {z : Model 3} (hz : a < ‖z‖) :
    ‖inversion (0 : Model 3) a z‖ < a := by
  rw [inv_norm, div_lt_iff₀ (ha.trans hz), pow_two]
  exact mul_lt_mul_of_pos_left hz ha

private theorem mem_annulus_outer {a : ℝ} (ha : 0 < a) {z : Model 3}
    (h₁ : a ≤ ‖z‖) (h₂ : ‖z‖ < 2*a) : z ∈ annulus a :=
  ⟨(by linarith : a/2 < a).trans_le h₁, h₂⟩

private theorem mem_annulus_inv {a : ℝ} (ha : 0 < a) {z : Model 3}
    (h₁ : a ≤ ‖z‖) (h₂ : ‖z‖ < 2*a) : inversion (0 : Model 3) a z ∈ annulus a := by
  have hn : 0 < ‖z‖ := ha.trans_le h₁
  change a/2 < ‖inversion 0 a z‖ ∧ ‖inversion 0 a z‖ < 2*a
  rw [inv_norm, lt_div_iff₀ hn, div_lt_iff₀ hn]
  constructor
  · nlinarith only [mul_lt_mul_of_pos_left h₂ (by positivity : 0 < a/2)]
  · nlinarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*a), sq_pos_of_pos ha]

private theorem inv_mem_outer {a : ℝ} (ha : 0 < a) {z : Model 3}
    (h₁ : a/2 < ‖z‖) (h₂ : ‖z‖ ≤ a) :
    a ≤ ‖inversion (0 : Model 3) a z‖ ∧ ‖inversion (0 : Model 3) a z‖ < 2*a := by
  have hn : 0 < ‖z‖ := (by positivity : 0 < a/2).trans h₁
  rw [inv_norm, le_div_iff₀ hn, div_lt_iff₀ hn]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h₂ ha.le]
  · nlinarith only [mul_lt_mul_of_pos_left h₁ (by positivity : 0 < 2*a)]

variable {Y : Type*} [MetricSpace Y] (S : Set Y) [Nonempty S] [CompactSpace Y]

structure Collar (a : ℝ) where
  partialChart : OpenPartialHomeomorph Y (Exterior a)
  target_eq : partialChart.target = outerCollar a
  seam_iff (y : Y) (hy : y ∈ partialChart.source) :
    y ∈ S ↔ ‖(partialChart y).val‖ = a

namespace Collar

variable {S} {a : ℝ} (C : Collar S a)

def coords (y : Y) : Model 3 := (C.partialChart y).val

theorem coords_ge (y : Y) : a ≤ ‖C.coords y‖ := (C.partialChart y).property

theorem coords_lt {y : Y} (hy : y ∈ C.partialChart.source) : ‖C.coords y‖ < 2*a := by
  have h := C.partialChart.map_source hy
  rwa [C.target_eq] at h

theorem coords_cont : ContinuousOn C.coords C.partialChart.source :=
  continuous_subtype_val.comp_continuousOn C.partialChart.continuousOn

def fromCoords (z : Model 3) : Y :=
  if h : a ≤ ‖z‖ then C.partialChart.symm ⟨z, h⟩ else (Classical.choice ‹Nonempty S›).val

theorem fromCoords_of_ge {z : Model 3} (h : a ≤ ‖z‖) :
    C.fromCoords z = C.partialChart.symm ⟨z, h⟩ := dif_pos h

theorem fromCoords_mem {z : Model 3} (h : a ≤ ‖z‖) (hz : ‖z‖ < 2*a) :
    C.fromCoords z ∈ C.partialChart.source := by
  rw [C.fromCoords_of_ge h]
  apply C.partialChart.map_target
  rwa [C.target_eq]

theorem coords_fromCoords {z : Model 3} (h : a ≤ ‖z‖) (hz : ‖z‖ < 2*a) :
    C.coords (C.fromCoords z) = z := by
  rw [C.fromCoords_of_ge h, coords, C.partialChart.right_inv]
  rwa [C.target_eq]

theorem fromCoords_coords {y : Y} (hy : y ∈ C.partialChart.source) :
    C.fromCoords (C.coords y) = y := by
  rw [C.fromCoords_of_ge (C.coords_ge y)]
  exact C.partialChart.left_inv hy

theorem fromCoords_cont :
    ContinuousOn C.fromCoords {z | a ≤ ‖z‖ ∧ ‖z‖ < 2*a} := by
  rw [continuousOn_iff_continuous_restrict]
  let f : {z : Model 3 // a ≤ ‖z‖ ∧ ‖z‖ < 2*a} → Exterior a :=
    fun z => ⟨z, z.property.1⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hg := C.partialChart.continuousOn_symm.comp_continuous hf
    (fun z => by rw [C.target_eq]; exact z.property.2)
  apply hg.congr
  intro z
  exact (C.fromCoords_of_ge z.property.1).symm

def forward : Double S → Model 3 :=
  piece S C.coords (inversion (0 : Model 3) a ∘ C.coords)

theorem forward_left (y : Y) : C.forward (left S y) = C.coords y :=
  piece_left S _ _ y

theorem forward_right (hS : IsClosed S) {y : Y} (hy : y ∈ C.partialChart.source) :
    C.forward (right S y) = inversion (0 : Model 3) a (C.coords y) := by
  apply piece_right S hS
  intro h
  exact (inv_eq ((C.seam_iff y hy).mp h)).symm

def backward (z : Model 3) : Double S :=
  if a ≤ ‖z‖ then left S (C.fromCoords z)
  else right S (C.fromCoords (inversion (0 : Model 3) a z))

theorem backward_outer {z : Model 3} (h : a ≤ ‖z‖) :
    C.backward z = left S (C.fromCoords z) := if_pos h

theorem backward_inner (hS : IsClosed S) {z : Model 3}
    (h : ‖z‖ ≤ a) (hz : ‖z‖ < 2*a) :
    C.backward z = right S (C.fromCoords (inversion (0 : Model 3) a z)) := by
  rcases h.lt_or_eq with h | h
  · exact if_neg h.not_ge
  · rw [inv_eq h, C.backward_outer h.ge]
    apply same_on_seam
    exact (C.seam_iff _ (C.fromCoords_mem h.ge hz)).mpr (by change ‖C.coords (C.fromCoords z)‖ = a; rw [C.coords_fromCoords h.ge hz, h])

def chart (ha : 0 < a) (hS : IsClosed S) : OpenPartialHomeomorph (Double S) (Model 3) where
  toFun := C.forward
  invFun := C.backward
  source := fold S ⁻¹' C.partialChart.source
  target := annulus a
  map_source' := by
    intro x hx
    rcases cover S x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · change y ∈ C.partialChart.source at hx
      rw [C.forward_left]
      exact mem_annulus_outer ha (C.coords_ge y) (C.coords_lt hx)
    · change y ∈ C.partialChart.source at hx
      rw [C.forward_right hS hx]
      exact mem_annulus_inv ha (C.coords_ge y) (C.coords_lt hx)
  map_target' := by
    intro z hz
    by_cases h : a ≤ ‖z‖
    · rw [C.backward_outer h]
      exact C.fromCoords_mem h hz.2
    · rw [backward, if_neg h]
      obtain ⟨h₁, h₂⟩ := inv_mem_outer ha hz.1 (le_of_not_ge h)
      exact C.fromCoords_mem h₁ h₂
  left_inv' := by
    intro x hx
    rcases cover S x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · change y ∈ C.partialChart.source at hx
      rw [C.forward_left, C.backward_outer (C.coords_ge y), C.fromCoords_coords hx]
    · change y ∈ C.partialChart.source at hx
      rw [C.forward_right hS hx]
      have h := C.coords_ge y
      have h' : ‖inversion (0 : Model 3) a (C.coords y)‖ ≤ a := by
        rcases h.lt_or_eq with h | h
        · exact (inv_lt ha h).le
        · rw [inv_eq h.symm]
          exact h.ge
      rw [C.backward_inner hS h' (h'.trans_lt (by linarith)),
        inversion_inversion _ ha.ne', C.fromCoords_coords hx]
  right_inv' := by
    intro z hz
    by_cases h : a ≤ ‖z‖
    · rw [C.backward_outer h, C.forward_left, C.coords_fromCoords h hz.2]
    · rw [backward, if_neg h]
      obtain ⟨h₁, h₂⟩ := inv_mem_outer ha hz.1 (le_of_not_ge h)
      rw [C.forward_right hS (C.fromCoords_mem h₁ h₂), C.coords_fromCoords h₁ h₂,
        inversion_inversion _ ha.ne']
  open_source := C.partialChart.open_source.preimage (fold_continuous S)
  open_target := annulus_open a
  continuousOn_toFun := by
    apply continuousOn_of_sheets S
    · exact C.coords_cont.congr (fun y _ => C.forward_left y)
    · apply (continuousOn_const.inversion continuousOn_const C.coords_cont _).congr
      · exact fun y hy => C.forward_right hS hy
      · exact fun y _ => norm_pos_iff.mp (ha.trans_le (C.coords_ge y))
  continuousOn_invFun := by
    apply continuousOn_of_closed_cover (L := {z | a ≤ ‖z‖}) (R := {z | ‖z‖ ≤ a})
      (isClosed_le continuous_const continuous_norm) (isClosed_le continuous_norm continuous_const)
      (fun z _ => le_total a ‖z‖)
    · have h : ContinuousOn C.fromCoords (annulus a ∩ {z | a ≤ ‖z‖}) :=
        C.fromCoords_cont.mono (fun z hz => ⟨hz.2, hz.1.2⟩)
      exact ((left_isometry S).continuous.comp_continuousOn h).congr
        (fun z hz => C.backward_outer hz.2)
    · have hi : ContinuousOn (inversion (0 : Model 3) a) (annulus a ∩ {z | ‖z‖ ≤ a}) :=
        continuousOn_const.inversion continuousOn_const continuousOn_id
          (fun z hz => norm_pos_iff.mp ((by positivity : 0 < a/2).trans hz.1.1))
      have h := C.fromCoords_cont.comp hi (fun z hz => inv_mem_outer ha hz.1.1 hz.2)
      exact ((right_isometry S).continuous.comp_continuousOn h).congr
        (fun z hz => C.backward_inner hS hz.2 hz.1.2)

end Collar

end
end NeckDouble

namespace NeckDouble

noncomputable section

variable {Y : Type*} [MetricSpace Y] (S : Set Y) [Nonempty S] [CompactSpace Y]

def sheet (s : Bool) : Y → Double S := if s then left S else right S

theorem sheet_isometry (s : Bool) : Isometry (sheet S s) := by
  cases s
  · exact right_isometry S
  · exact left_isometry S

@[simp] theorem fold_sheet (s : Bool) (y : Y) : fold S (sheet S s y) = y := by
  cases s <;> rfl

theorem sheet_cover (s : Bool) (z : Double S) :
    z ∈ range (sheet S s) ∨ z ∈ range (sheet S (!s)) := by
  cases s
  · exact (cover S z).symm
  · exact cover S z

theorem sheet_eq_other_iff (hS : IsClosed S) (s : Bool) {x y : Y} :
    sheet S s x = sheet S (!s) y ↔ x = y ∧ x ∈ S := by
  cases s
  · change right S x = left S y ↔ _
    simpa only [eq_comm] using
      (left_eq_right_iff S hS (x := y) (y := x)).trans
        (and_congr_right (fun h => by rw [h]))
  · exact left_eq_right_iff S hS

theorem sheet_image_of_subset (hS : IsClosed S) (s : Bool) {U : Set Y} (hU : U ⊆ Sᶜ) :
    sheet S s '' U = fold S ⁻¹' U ∩ (range (sheet S (!s)))ᶜ := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨by simpa, ?_⟩
    rintro ⟨x, hx⟩
    exact hU hy ((sheet_eq_other_iff S hS s).mp hx.symm).2
  · rintro ⟨hz, hz'⟩
    rcases sheet_cover S s z with ⟨y, rfl⟩ | hz''
    · exact ⟨y, by simpa only [mem_preimage, fold_sheet] using hz, rfl⟩
    · exact (hz' hz'').elim

def liftChart (hS : IsClosed S) (s : Bool) (e : OpenPartialHomeomorph Y (Model 3))
    (he : e.source ⊆ Sᶜ) : OpenPartialHomeomorph (Double S) (Model 3) where
  toFun := e ∘ fold S
  invFun := sheet S s ∘ e.symm
  source := sheet S s '' e.source
  target := e.target
  map_source' := by rintro _ ⟨y, hy, rfl⟩; simpa only [Function.comp_apply, fold_sheet] using e.map_source hy
  map_target' := fun z hz => ⟨e.symm z, e.map_target hz, rfl⟩
  left_inv' := by rintro _ ⟨y, hy, rfl⟩; simp only [Function.comp_apply, fold_sheet, e.left_inv hy]
  right_inv' := by intro z hz; simp only [Function.comp_apply, fold_sheet, e.right_inv hz]
  open_source := by
    rw [sheet_image_of_subset S hS s he]
    exact (e.open_source.preimage (fold_continuous S)).inter
      (isCompact_range (sheet_isometry S (!s)).continuous).isClosed.isOpen_compl
  open_target := e.open_target
  continuousOn_toFun := e.continuousOn.comp (fold_continuous S).continuousOn (by
    rintro _ ⟨y, hy, rfl⟩
    simpa only [fold_sheet] using hy)
  continuousOn_invFun := (sheet_isometry S s).continuous.comp_continuousOn e.continuousOn_symm

theorem liftChart_symm_apply (hS : IsClosed S) (s : Bool) (e : OpenPartialHomeomorph Y (Model 3))
    (he : e.source ⊆ Sᶜ) (z : Model 3) :
    (liftChart S hS s e he).symm z = sheet S s (e.symm z) := rfl

theorem Collar.chart_apply (C : Collar S a) (ha : 0 < a) (hS : IsClosed S) (x : Double S) :
    C.chart ha hS x = C.forward x := rfl

theorem Collar.chart_symm_apply (C : Collar S a) (ha : 0 < a) (hS : IsClosed S) (z : Model 3) :
    (C.chart ha hS).symm z = C.backward z := rfl

theorem Collar.chart_source (C : Collar S a) (ha : 0 < a) (hS : IsClosed S) :
    (C.chart ha hS).source = fold S ⁻¹' C.partialChart.source := rfl

end
end NeckDouble

open scoped Manifold

noncomputable def chartsOfCover {M J : Type*} [TopologicalSpace M]
    (e : J → OpenPartialHomeomorph M (Model 3)) (h : ∀ x, ∃ j, x ∈ (e j).source) :
    ChartedSpace (Model 3) M where
  atlas := range e
  chartAt x := e (Classical.choose (h x))
  mem_chart_source x := Classical.choose_spec (h x)
  chart_mem_atlas _ := mem_range_self _

theorem smoothChartsOfCover {M J : Type*} [TopologicalSpace M]
    (e : J → OpenPartialHomeomorph M (Model 3)) (h : ∀ x, ∃ j, x ∈ (e j).source)
    (hd : ∀ i j, ContDiffOn ℝ ∞ ((e i).symm.trans (e j)) ((e i).symm.trans (e j)).source) :
    letI := chartsOfCover e h
    IsManifold 𝓘(ℝ, Model 3) ∞ M := by
  letI := chartsOfCover e h
  have hg : HasGroupoid M (contDiffGroupoid ∞ 𝓘(ℝ, Model 3)) := by
    constructor
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
    simpa using And.intro (hd i j) (hd j i)
  letI := hg
  exact IsManifold.mk

namespace NeckDouble

noncomputable section

variable {Y : Type*} [MetricSpace Y] (S : Set Y) [Nonempty S] [CompactSpace Y]
variable (hS : IsClosed S)

theorem ContDiff_lift_lift (s t : Bool) {e f : OpenPartialHomeomorph Y (Model 3)}
    (he : e.source ⊆ Sᶜ) (hf : f.source ⊆ Sᶜ)
    (hd : ContDiffOn ℝ ∞ (e.symm.trans f) (e.symm.trans f).source) :
    let T := (liftChart S hS s e he).symm.trans (liftChart S hS t f hf)
    ContDiffOn ℝ ∞ T T.source := by
  dsimp only
  apply hd.congr_mono
  · intro z _
    change f (fold S (sheet S s (e.symm z))) = f (e.symm z)
    rw [fold_sheet]
  · intro z hz
    obtain ⟨hz, y, hy, h⟩ := hz
    change z ∈ e.target ∧ e.symm z ∈ f.source
    refine ⟨hz, ?_⟩
    have hh : sheet S t y = sheet S s (e.symm z) := h
    have hval := congrArg (fold S) hh
    simp only [fold_sheet] at hval
    simpa only [← hval] using hy

theorem ContDiff_lift_collar (s : Bool) {e : OpenPartialHomeomorph Y (Model 3)}
    (he : e.source ⊆ Sᶜ) {a : ℝ} (ha : 0 < a) (C : Collar S a) (c : Model 3)
    (hc : ∀ y ∈ e.source ∩ C.partialChart.source, C.coords y = e y - c) :
    let T := (liftChart S hS s e he).symm.trans (C.chart ha hS)
    ContDiffOn ℝ ∞ T T.source := by
  dsimp only
  let T := (liftChart S hS s e he).symm.trans (C.chart ha hS)
  change ContDiffOn ℝ ∞ T T.source
  have hmem (z : Model 3) (hz : z ∈ T.source) :
      z ∈ e.target ∧ e.symm z ∈ C.partialChart.source := by
    have h₁ : z ∈ e.target := hz.1
    have h₂ : fold S (sheet S s (e.symm z)) ∈ C.partialChart.source := hz.2
    exact ⟨h₁, by simpa only [fold_sheet] using h₂⟩
  have hcoords (z : Model 3) (hz : z ∈ T.source) : C.coords (e.symm z) = z-c := by
    obtain ⟨h₁, h₂⟩ := hmem z hz
    rw [hc _ ⟨e.map_target h₁, h₂⟩, e.right_inv h₁]
  cases s
  · have h : ContDiffOn ℝ ∞ (fun z : Model 3 => inversion 0 a (z-c)) T.source := by
      apply contDiffOn_const.inversion contDiffOn_const
        ((contDiff_id.sub contDiff_const).contDiffOn)
      intro z hz
      change z - c ≠ 0
      rw [← hcoords z hz]
      exact norm_pos_iff.mp (ha.trans_le (C.coords_ge _))
    exact h.congr (fun z hz => by
      change C.forward (right S (e.symm z)) = _
      rw [C.forward_right hS (hmem z hz).2, hcoords z hz])
  · exact ((contDiff_id.sub (contDiff_const (c := c))).contDiffOn :
      ContDiffOn ℝ ∞ (fun z : Model 3 => z-c) T.source).congr
        (fun z hz => by
          change C.forward (left S (e.symm z)) = _
          rw [C.forward_left, hcoords z hz]
          rfl)

theorem ContDiff_collar_lift (s : Bool) {e : OpenPartialHomeomorph Y (Model 3)}
    (he : e.source ⊆ Sᶜ) {a : ℝ} (ha : 0 < a) (C : Collar S a) (c : Model 3)
    (hc : ∀ y ∈ e.source ∩ C.partialChart.source, C.coords y = e y - c) :
    let T := (C.chart ha hS).symm.trans (liftChart S hS s e he)
    ContDiffOn ℝ ∞ T T.source := by
  dsimp only
  let T := (C.chart ha hS).symm.trans (liftChart S hS s e he)
  change ContDiffOn ℝ ∞ T T.source
  have hm (z : Model 3) (hz : z ∈ T.source) :
      z ∈ annulus a ∧ ∃ y ∈ e.source, C.backward z = sheet S s y := by
    obtain ⟨hz, y, hy, h⟩ := hz
    exact ⟨hz, y, hy, h.symm⟩
  have hbase (z : Model 3) (hz : z ∈ T.source) :
      ∃ y ∈ e.source ∩ C.partialChart.source, C.backward z = sheet S s y := by
    obtain ⟨h₁, y, hy, h⟩ := hm z hz
    refine ⟨y, ⟨hy, ?_⟩, h⟩
    have hh : fold S (C.backward z) ∈ C.partialChart.source := (C.chart ha hS).map_target h₁
    simpa only [h, fold_sheet] using hh
  have hcoords (z : Model 3) (hz : z ∈ T.source) :
      C.coords (fold S (C.backward z)) = T z - c := by
    obtain ⟨y, hy, hy'⟩ := hbase z hz
    exact hc _ (by simpa only [hy', fold_sheet] using hy)
  cases s
  · have h : ContDiffOn ℝ ∞ (fun z : Model 3 => inversion 0 a z + c) T.source := by
      apply ContDiffOn.add _ contDiffOn_const
      exact contDiffOn_const.inversion contDiffOn_const contDiffOn_id (fun z hz =>
        norm_pos_iff.mp ((by positivity : 0 < a/2).trans (hm z hz).1.1))
    apply h.congr
    intro z hz
    obtain ⟨y, hy, hy'⟩ := hbase z hz
    have hright : z = inversion (0 : Model 3) a (C.coords y) := by
      have hh := (C.chart ha hS).right_inv (hm z hz).1
      change C.forward (C.backward z) = z at hh
      rw [hy'] at hh
      change C.forward (right S y) = z at hh
      rw [C.forward_right hS hy.2] at hh
      exact hh.symm
    have hxy := hcoords z hz
    rw [hy', fold_sheet] at hxy
    change T z = inversion (0 : Model 3) a z + c
    conv_rhs => rw [hright, inversion_inversion _ ha.ne', hxy, sub_add_cancel]
  · apply ((contDiff_id.add (contDiff_const (c := c))).contDiffOn :
      ContDiffOn ℝ ∞ (fun z : Model 3 => z+c) T.source).congr
    intro z hz
    obtain ⟨y, hy, hy'⟩ := hbase z hz
    have hh := (C.chart ha hS).right_inv (hm z hz).1
    change C.forward (C.backward z) = z at hh
    rw [hy'] at hh
    change C.forward (left S y) = z at hh
    rw [C.forward_left] at hh
    have hxy := hcoords z hz
    rw [hy', fold_sheet, hh] at hxy
    change T z = z + c
    conv_rhs => rw [hxy, sub_add_cancel]

end
end NeckDouble

namespace NeckDouble

noncomputable section

variable {Y J L : Type*} [MetricSpace Y] (S : Set Y) [Nonempty S] [CompactSpace Y]
variable (hS : IsClosed S) {a : ℝ} (ha : 0 < a)
variable (e : J → OpenPartialHomeomorph Y (Model 3)) (C : L → Collar S a)
variable (he : ∀ j, (e j).source ⊆ Sᶜ)

def doubleCharts : Bool × J ⊕ L → OpenPartialHomeomorph (Double S) (Model 3) :=
  Sum.elim (fun p => liftChart S hS p.1 (e p.2) (he p.2))
    (fun l => (C l).chart ha hS)

theorem doubleCharts_cover
    (hecov : ∀ y ∉ S, ∃ j, y ∈ (e j).source)
    (hCcov : ∀ y ∈ S, ∃ l, y ∈ (C l).partialChart.source) :
    ∀ z, ∃ j, z ∈ (doubleCharts S hS ha e C he j).source := by
  intro z
  by_cases hz : fold S z ∈ S
  · obtain ⟨i, hi⟩ := hCcov _ hz
    exact ⟨Sum.inr i, hi⟩
  · obtain ⟨j, hj⟩ := hecov _ hz
    rcases cover S z with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨Sum.inl (true, j), y, hj, rfl⟩
    · exact ⟨Sum.inl (false, j), y, hj, rfl⟩

theorem doubleCharts_smooth
    (hee : ∀ i j, ContDiffOn ℝ ∞ ((e i).symm.trans (e j)) ((e i).symm.trans (e j)).source)
    (hCC : Pairwise (fun i j => Disjoint (C i).partialChart.source (C j).partialChart.source))
    (heC : ∀ j l, ∃ c : Model 3, ∀ y ∈ (e j).source ∩ (C l).partialChart.source,
      (C l).coords y = e j y - c) :
    ∀ i j, let T := (doubleCharts S hS ha e C he i).symm.trans (doubleCharts S hS ha e C he j)
      ContDiffOn ℝ ∞ T T.source := by
  rintro (⟨s, i⟩ | i) (⟨t, j⟩ | j)
  · exact ContDiff_lift_lift S hS s t (he i) (he j) (hee i j)
  · obtain ⟨c, hc⟩ := heC i j
    exact ContDiff_lift_collar S hS s (he i) ha (C j) c hc
  · obtain ⟨c, hc⟩ := heC j i
    exact ContDiff_collar_lift S hS t (he j) ha (C i) c hc
  · dsimp only
    let T := ((C i).chart ha hS).symm.trans ((C j).chart ha hS)
    change ContDiffOn ℝ ∞ T T.source
    by_cases h : i = j
    · subst j
      apply contDiff_id.contDiffOn.congr
      intro z hz
      exact ((C i).chart ha hS).right_inv hz.1
    · intro z hz
      have h₁ : fold S ((C i).backward z) ∈ (C i).partialChart.source :=
        ((C i).chart ha hS).map_target hz.1
      have h₂ : fold S ((C i).backward z) ∈ (C j).partialChart.source := hz.2
      exact (disjoint_left.mp (hCC h) h₁ h₂).elim

theorem doubleManifold
    (hecov : ∀ y ∉ S, ∃ j, y ∈ (e j).source)
    (hCcov : ∀ y ∈ S, ∃ l, y ∈ (C l).partialChart.source)
    (hee : ∀ i j, ContDiffOn ℝ ∞ ((e i).symm.trans (e j)) ((e i).symm.trans (e j)).source)
    (hCC : Pairwise (fun i j => Disjoint (C i).partialChart.source (C j).partialChart.source))
    (heC : ∀ j l, ∃ c : Model 3, ∀ y ∈ (e j).source ∩ (C l).partialChart.source,
      (C l).coords y = e j y - c) :
    letI := chartsOfCover (doubleCharts S hS ha e C he)
      (doubleCharts_cover S hS ha e C he hecov hCcov)
    IsManifold 𝓘(ℝ, Model 3) ∞ (Double S) :=
  smoothChartsOfCover _ _ (doubleCharts_smooth S hS ha e C he hee hCC heC)

end
end NeckDouble

namespace NeckPunctures

noncomputable section

variable {Z : Type*} [MetricSpace Z] [CompactSpace Z]
variable {J : Type*} [Fintype J]

structure Configuration (Z J : Type*) [MetricSpace Z] where
  chart : OpenPartialHomeomorph Z (Model 3)
  radius : ℝ
  radius_pos : 0 < radius
  center : J → Model 3
  separated : Pairwise (fun i j => 4 * radius ≤ dist (center i) (center j))
  in_target (j : J) : closedBall (center j) (2 * radius) ⊆ chart.target

namespace Configuration

variable (P : Configuration Z J)

def holes (r : ℝ) : Set Z := ⋃ j, P.chart.symm '' ball (P.center j) r

def closedHoles (r : ℝ) : Set Z := ⋃ j, P.chart.symm '' closedBall (P.center j) r

abbrev Sheet := ↥(P.holes P.radius)ᶜ

theorem holes_open : IsOpen (P.holes P.radius) := by
  apply isOpen_iUnion
  intro j
  have hsub : ball (P.center j) P.radius ⊆ P.chart.target := by
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [P.radius_pos]))).trans
      (P.in_target j)
  rw [← inter_eq_right.mpr hsub]
  exact P.chart.symm.isOpen_image_source_inter isOpen_ball

instance : CompactSpace P.Sheet := isCompact_iff_compactSpace.mp P.holes_open.isClosed_compl.isCompact

theorem closedHoles_closed {r : ℝ} (hr : r ≤ 2 * P.radius) : IsClosed (P.closedHoles r) := by
  apply isClosed_iUnion_of_finite
  intro j
  exact ((isCompact_closedBall _ _).image_of_continuousOn
    (P.chart.continuousOn_symm.mono ((closedBall_subset_closedBall hr).trans (P.in_target j)))).isClosed

theorem holes_subset_closedHoles {r : ℝ} (hr : P.radius ≤ r) :
    P.holes P.radius ⊆ P.closedHoles r := by
  intro x hx
  obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨j, y, (ball_subset_closedBall.trans (closedBall_subset_closedBall hr)) hy, rfl⟩

def seam : Set P.Sheet := Subtype.val ⁻¹' P.closedHoles P.radius

theorem seam_closed : IsClosed P.seam :=
  (P.closedHoles_closed (by linarith [P.radius_pos])).preimage continuous_subtype_val

theorem separated_from_collar {i j : J} (hij : i ≠ j) {z : Model 3}
    (hz : dist z (P.center i) ≤ 2 * P.radius) : 2 * P.radius ≤ dist z (P.center j) := by
  have h := (P.separated hij).trans (dist_triangle_left (P.center i) (P.center j) z)
  linarith

theorem coord_in_holes {x : Z} (hx : x ∈ P.chart.source) :
    x ∈ P.holes P.radius ↔ ∃ j, dist (P.chart x) (P.center j) < P.radius := by
  constructor
  · rintro hx'
    obtain ⟨j, z, hz, hzx⟩ := mem_iUnion.mp hx'
    have hzt : z ∈ P.chart.target :=
      P.in_target j (mem_closedBall.mpr (by linarith [mem_ball.mp hz, P.radius_pos]))
    exact ⟨j, by rw [← hzx, P.chart.right_inv hzt]; exact hz⟩
  · rintro ⟨j, hz⟩
    exact mem_iUnion.mpr ⟨j, P.chart x, hz, P.chart.left_inv hx⟩

theorem coord_in_closedHoles {x : Z} (hx : x ∈ P.chart.source) {r : ℝ} (hr : r ≤ 2 * P.radius) :
    x ∈ P.closedHoles r ↔ ∃ j, dist (P.chart x) (P.center j) ≤ r := by
  constructor
  · rintro hx'
    obtain ⟨j, z, hz, hzx⟩ := mem_iUnion.mp hx'
    have hzt : z ∈ P.chart.target := P.in_target j ((closedBall_subset_closedBall hr) hz)
    exact ⟨j, by rw [← hzx, P.chart.right_inv hzt]; exact hz⟩
  · rintro ⟨j, hz⟩
    exact mem_iUnion.mpr ⟨j, P.chart x, hz, P.chart.left_inv hx⟩

theorem coord_ge {x : P.Sheet} (hx : x.val ∈ P.chart.source) (j : J) :
    P.radius ≤ ‖P.chart x.val - P.center j‖ := by
  rw [← dist_eq_norm, ← not_lt]
  intro h
  exact x.property ((P.coord_in_holes hx).2 ⟨j, h⟩)

theorem translated_target {i : J} {z : Model 3} (hz : ‖z‖ ≤ 2 * P.radius) :
    z + P.center i ∈ P.chart.target := by
  apply P.in_target i
  simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_right] using hz

theorem translated_avoids_holes {i : J} {z : Model 3}
    (ha : P.radius ≤ ‖z‖) (hz : ‖z‖ ≤ 2 * P.radius) :
    P.chart.symm (z + P.center i) ∈ (P.holes P.radius)ᶜ := by
  have ht := P.translated_target (i := i) hz
  intro h
  obtain ⟨j, hj⟩ := (P.coord_in_holes (P.chart.map_target ht)).mp h
  rw [P.chart.right_inv ht] at hj
  have hi : dist (z + P.center i) (P.center i) = ‖z‖ := by rw [dist_eq_norm, add_sub_cancel_right]
  by_cases hij : i = j
  · subst j
    linarith only [ha, hi, hj]
  · have hsep := P.separated_from_collar hij (hz := hi.trans_le hz)
    linarith only [hsep, hj, P.radius_pos]

theorem seam_nonempty [Nonempty J] : Nonempty P.seam := by
  let j : J := Classical.choice ‹Nonempty J›
  let z : Model 3 := P.radius • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hn : ‖z‖ = P.radius := by
    simp [z, norm_smul, EuclideanSpace.norm_single, abs_of_pos P.radius_pos]
  have hz : ‖z‖ ≤ 2 * P.radius := by linarith [P.radius_pos]
  let x : P.Sheet := ⟨P.chart.symm (z + P.center j), P.translated_avoids_holes hn.ge hz⟩
  refine ⟨⟨x, ?_⟩⟩
  apply mem_iUnion.mpr
  exact ⟨j, z + P.center j, by simpa [mem_closedBall, dist_eq_norm, hn], rfl⟩

def collarSource (i : J) : Set P.Sheet :=
  Subtype.val ⁻¹' (P.chart.source ∩ P.chart ⁻¹' ball (P.center i) (2 * P.radius))

theorem collarSource_open (i : J) : IsOpen (P.collarSource i) := by
  unfold collarSource
  exact (P.chart.continuousOn.isOpen_inter_preimage P.chart.open_source isOpen_ball).preimage
    continuous_subtype_val

theorem collarSource_disjoint : Pairwise (fun i j => Disjoint (P.collarSource i) (P.collarSource j)) := by
  intro i j hij
  refine disjoint_left.mpr ?_
  intro x hx hy
  have h₁ : dist (P.chart x.val) (P.center i) < 2 * P.radius := hx.2
  have h₂ : dist (P.chart x.val) (P.center j) < 2 * P.radius := hy.2
  exact (not_lt_of_ge (P.separated_from_collar hij h₁.le)) h₂

def collarForward (i : J) (x : P.Sheet) : NeckDouble.Exterior P.radius := by
  classical
  exact if hx : x.val ∈ P.chart.source then ⟨P.chart x.val - P.center i, P.coord_ge hx i⟩
    else ⟨P.radius • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
      simp [norm_smul, EuclideanSpace.norm_single, abs_of_pos P.radius_pos]⟩

def collarBackward [Nonempty J] (i : J) (z : NeckDouble.Exterior P.radius) : P.Sheet :=
  if hz : ‖z.val‖ < 2 * P.radius then
    ⟨P.chart.symm (z.val + P.center i), P.translated_avoids_holes z.property hz.le⟩
  else (Classical.choice P.seam_nonempty).val

theorem collarForward_eq {i : J} {x : P.Sheet} (hx : x.val ∈ P.chart.source) :
    (P.collarForward i x).val = P.chart x.val - P.center i := by
  simp [collarForward, hx]

theorem collarBackward_eq [Nonempty J] {i : J} {z : NeckDouble.Exterior P.radius}
    (hz : z ∈ NeckDouble.outerCollar P.radius) :
    (P.collarBackward i z).val = P.chart.symm (z.val + P.center i) := by
  have hz' : ‖z.val‖ < 2 * P.radius := hz
  simp [collarBackward, hz']

def collarChart [Nonempty J] (i : J) : OpenPartialHomeomorph P.Sheet (NeckDouble.Exterior P.radius) where
  toFun := P.collarForward i
  invFun := P.collarBackward i
  source := P.collarSource i
  target := NeckDouble.outerCollar P.radius
  map_source' := by
    intro x hx
    change ‖(P.collarForward i x).val‖ < 2 * P.radius
    rw [P.collarForward_eq hx.1, ← dist_eq_norm]
    exact hx.2
  map_target' := by
    intro z hz
    have ht := P.translated_target (i := i) (show ‖z.val‖ < 2 * P.radius from hz).le
    change (P.collarBackward i z).val ∈ P.chart.source ∩ P.chart ⁻¹' ball _ _
    rw [P.collarBackward_eq hz]
    refine ⟨P.chart.map_target ht, ?_⟩
    change dist (P.chart (P.chart.symm (z.val + P.center i))) (P.center i) < 2 * P.radius
    rw [P.chart.right_inv ht, dist_eq_norm, add_sub_cancel_right]
    exact hz
  left_inv' := by
    intro x hx
    have ht : P.collarForward i x ∈ NeckDouble.outerCollar P.radius := by
      change ‖(P.collarForward i x).val‖ < 2 * P.radius
      rw [P.collarForward_eq hx.1, ← dist_eq_norm]
      exact hx.2
    apply Subtype.ext
    rw [P.collarBackward_eq ht, P.collarForward_eq hx.1, sub_add_cancel, P.chart.left_inv hx.1]
  right_inv' := by
    intro z hz
    have ht := P.translated_target (i := i) (show ‖z.val‖ < 2 * P.radius from hz).le
    have hs : (P.collarBackward i z).val ∈ P.chart.source := by
      rw [P.collarBackward_eq hz]
      exact P.chart.map_target ht
    apply Subtype.ext
    rw [P.collarForward_eq hs, P.collarBackward_eq hz, P.chart.right_inv ht, add_sub_cancel_right]
  open_source := P.collarSource_open i
  open_target := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  continuousOn_toFun := by
    apply (Topology.IsEmbedding.subtypeVal).continuousOn_iff.mpr
    refine ((P.chart.continuousOn.comp continuous_subtype_val.continuousOn
      (fun _ hx => hx.1)).sub (continuousOn_const (c := P.center i))).congr ?_
    exact fun _ hx => P.collarForward_eq hx.1
  continuousOn_invFun := by
    apply (Topology.IsEmbedding.subtypeVal).continuousOn_iff.mpr
    refine (P.chart.continuousOn_symm.comp
      (show Continuous (fun z : NeckDouble.Exterior P.radius => z.val + P.center i) from
        continuous_subtype_val.add continuous_const).continuousOn ?_).congr ?_
    · exact fun z hz => P.translated_target (i := i) (show ‖z.val‖ < 2 * P.radius from hz).le
    · exact fun _ hz => P.collarBackward_eq hz

def collar [Nonempty J] (i : J) : NeckDouble.Collar P.seam P.radius where
  partialChart := P.collarChart i
  target_eq := rfl
  seam_iff x hx := by
    change x.val ∈ P.closedHoles P.radius ↔ ‖(P.collarForward i x).val‖ = P.radius
    have hs : x.val ∈ P.chart.source := hx.1
    have hi : dist (P.chart x.val) (P.center i) < 2 * P.radius := hx.2
    rw [P.collarForward_eq hs, ← dist_eq_norm, P.coord_in_closedHoles hs (by linarith [P.radius_pos])]
    constructor
    · rintro ⟨j, hj⟩
      have hij : i = j := by
        by_contra h
        linarith only [P.separated_from_collar h hi.le, hj, P.radius_pos]
      subst j
      exact le_antisymm hj (by simpa only [dist_eq_norm] using P.coord_ge hs i)
    · intro h
      exact ⟨i, h.le⟩

theorem seam_covered [Nonempty J] {x : P.Sheet} (hx : x ∈ P.seam) :
    ∃ i, x ∈ (P.collar i).partialChart.source := by
  obtain ⟨j, y, hy, hxy⟩ := mem_iUnion.mp hx
  have ht := P.in_target j (closedBall_subset_closedBall (by linarith [P.radius_pos]) hy)
  have hs : x.val ∈ P.chart.source := hxy ▸ P.chart.map_target ht
  refine ⟨j, hs, ?_⟩
  change dist (P.chart x.val) (P.center j) < 2 * P.radius
  rw [← hxy, P.chart.right_inv ht]
  linarith only [mem_closedBall.mp hy, P.radius_pos]

end Configuration

end

end NeckPunctures

namespace NeckPunctures

noncomputable section

variable {Z : Type*} [MetricSpace Z] [CompactSpace Z]
variable {J L : Type*} [Fintype J] [Nonempty J]

namespace Configuration

variable (P : Configuration Z J)

def interiorBackward (e : OpenPartialHomeomorph Z (Model 3)) (z : Model 3) : P.Sheet := by
  classical
  exact if hz : e.symm z ∈ (P.holes P.radius)ᶜ then ⟨e.symm z, hz⟩
    else (Classical.choice P.seam_nonempty).val

theorem interiorBackward_eq (e : OpenPartialHomeomorph Z (Model 3)) {z : Model 3}
    (hz : e.symm z ∈ (P.holes P.radius)ᶜ) :
    (P.interiorBackward e z).val = e.symm z := by
  simp [interiorBackward, hz]

def interiorChart (e : OpenPartialHomeomorph Z (Model 3)) {U : Set Z} (hU : IsOpen U)
    (hsub : U ⊆ (P.holes P.radius)ᶜ) : OpenPartialHomeomorph P.Sheet (Model 3) where
  toFun := e ∘ Subtype.val
  invFun := P.interiorBackward e
  source := Subtype.val ⁻¹' (e.source ∩ U)
  target := e.target ∩ e.symm ⁻¹' U
  map_source' := by
    intro x hx
    refine ⟨e.map_source hx.1, ?_⟩
    change e.symm (e x.val) ∈ U
    rw [e.left_inv hx.1]
    exact hx.2
  map_target' := by
    intro z hz
    change (P.interiorBackward e z).val ∈ e.source ∩ U
    rw [P.interiorBackward_eq e (hsub hz.2)]
    exact ⟨e.map_target hz.1, hz.2⟩
  left_inv' := by
    intro x hx
    apply Subtype.ext
    change (P.interiorBackward e (e x.val)).val = x.val
    have h : e.symm (e x.val) ∈ (P.holes P.radius)ᶜ := by
      rw [e.left_inv hx.1]
      exact x.property
    rw [P.interiorBackward_eq e h, e.left_inv hx.1]
  right_inv' := by
    intro z hz
    change e (P.interiorBackward e z).val = z
    rw [P.interiorBackward_eq e (hsub hz.2), e.right_inv hz.1]
  open_source := (e.open_source.inter hU).preimage continuous_subtype_val
  open_target := e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
  continuousOn_toFun :=
    e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx.1)
  continuousOn_invFun := (Topology.IsEmbedding.subtypeVal).continuousOn_iff.mpr
    ((e.continuousOn_symm.mono inter_subset_left).congr
      (fun _ hz => P.interiorBackward_eq e (hsub hz.2)))

theorem interiorChart_trans_smooth (e f : OpenPartialHomeomorph Z (Model 3))
    {U V : Set Z} (hU : IsOpen U) (hV : IsOpen V)
    (hUA : U ⊆ (P.holes P.radius)ᶜ) (hVA : V ⊆ (P.holes P.radius)ᶜ)
    (hd : ContDiffOn ℝ ∞ (e.symm.trans f) (e.symm.trans f).source) :
    let T := (P.interiorChart e hU hUA).symm.trans (P.interiorChart f hV hVA)
    ContDiffOn ℝ ∞ T T.source := by
  dsimp only
  refine (hd.mono ?_).congr ?_
  · intro z hz
    refine ⟨hz.1.1, ?_⟩
    have hf : (P.interiorBackward e z).val ∈ f.source := hz.2.1
    rwa [P.interiorBackward_eq e (hUA hz.1.2)] at hf
  · intro z hz
    change f (P.interiorBackward e z).val = f (e.symm z)
    rw [P.interiorBackward_eq e (hUA hz.1.2)]

def baseCharts (e : L → OpenPartialHomeomorph Z (Model 3)) :
    Option L → OpenPartialHomeomorph P.Sheet (Model 3)
  | none => P.interiorChart P.chart (P.closedHoles_closed (by linarith [P.radius_pos])).isOpen_compl
      (compl_subset_compl.mpr (P.holes_subset_closedHoles le_rfl))
  | some i => P.interiorChart (e i) (P.closedHoles_closed le_rfl).isOpen_compl
      (compl_subset_compl.mpr (P.holes_subset_closedHoles (by linarith [P.radius_pos])))

theorem baseCharts_avoid_seam (e : L → OpenPartialHomeomorph Z (Model 3)) (i : Option L) :
    (P.baseCharts e i).source ⊆ P.seamᶜ := by
  cases i with
  | none => exact fun _ hx => hx.2
  | some i =>
    intro x hx hxs
    apply hx.2
    obtain ⟨j, y, hy, he⟩ := mem_iUnion.mp hxs
    exact mem_iUnion.mpr ⟨j, y, closedBall_subset_closedBall (by linarith [P.radius_pos]) hy, he⟩

theorem baseCharts_cover (e : L → OpenPartialHomeomorph Z (Model 3))
    (he : ∀ x, ∃ i, x ∈ (e i).source) (x : P.Sheet) (hx : x ∉ P.seam) :
    ∃ i, x ∈ (P.baseCharts e i).source := by
  by_cases h : x.val ∈ P.closedHoles (2 * P.radius)
  · obtain ⟨j, y, hy, heq⟩ := mem_iUnion.mp h
    have ht : y ∈ P.chart.target := P.in_target j hy
    exact ⟨none, heq ▸ P.chart.map_target ht, hx⟩
  · obtain ⟨i, hi⟩ := he x.val
    exact ⟨some i, hi, h⟩

theorem baseCharts_smooth [ChartedSpace (Model 3) Z] [IsManifold 𝓘(ℝ, Model 3) ∞ Z]
    (e : L → OpenPartialHomeomorph Z (Model 3)) (he : ∀ i, e i ∈ atlas (Model 3) Z)
    (hp : P.chart ∈ atlas (Model 3) Z) (i j : Option L) :
    let T := (P.baseCharts e i).symm.trans (P.baseCharts e j)
    ContDiffOn ℝ ∞ T T.source := by
  have hs {g h : OpenPartialHomeomorph Z (Model 3)}
      (hg : g ∈ atlas (Model 3) Z) (hh : h ∈ atlas (Model 3) Z) :
      ContDiffOn ℝ ∞ (g.symm.trans h) (g.symm.trans h).source := by
    have hd := StructureGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, Model 3)) hg hh
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hd
    simpa using hd.1
  have h₁ := (P.closedHoles_closed (r := P.radius) (by linarith [P.radius_pos])).isOpen_compl
  have h₂ := (P.closedHoles_closed (r := 2 * P.radius) le_rfl).isOpen_compl
  have h₃ := compl_subset_compl.mpr (P.holes_subset_closedHoles le_rfl)
  have h₄ := compl_subset_compl.mpr
    (P.holes_subset_closedHoles (r := 2 * P.radius) (by linarith [P.radius_pos]))
  cases i <;> cases j
  · exact P.interiorChart_trans_smooth _ _ h₁ h₁ h₃ h₃ (hs hp hp)
  · exact P.interiorChart_trans_smooth _ _ h₁ h₂ h₃ h₄ (hs hp (he _))
  · exact P.interiorChart_trans_smooth _ _ h₂ h₁ h₄ h₃ (hs (he _) hp)
  · exact P.interiorChart_trans_smooth _ _ h₂ h₂ h₄ h₄ (hs (he _) (he _))

theorem baseCharts_collar_compat (e : L → OpenPartialHomeomorph Z (Model 3))
    (i : Option L) (j : J) :
    ∃ c : Model 3, ∀ x ∈ (P.baseCharts e i).source ∩ (P.collar j).partialChart.source,
      (P.collar j).coords x = P.baseCharts e i x - c := by
  refine ⟨P.center j, ?_⟩
  intro x hx
  cases i with
  | none => exact P.collarForward_eq hx.1.1
  | some i =>
    exfalso
    apply hx.1.2
    refine mem_iUnion.mpr ⟨j, P.chart x.val, ?_, P.chart.left_inv hx.2.1⟩
    exact ball_subset_closedBall hx.2.2

def doubleAtlas (e : L → OpenPartialHomeomorph Z (Model 3)) (he : ∀ x, ∃ i, x ∈ (e i).source) :
    ChartedSpace (Model 3) (letI := P.seam_nonempty; NeckDouble.Double P.seam) :=
  letI := P.seam_nonempty
  chartsOfCover
    (NeckDouble.doubleCharts _ P.seam_closed P.radius_pos (P.baseCharts e) P.collar
      (P.baseCharts_avoid_seam e))
    (NeckDouble.doubleCharts_cover _ P.seam_closed P.radius_pos (P.baseCharts e) P.collar
      (P.baseCharts_avoid_seam e) (P.baseCharts_cover e he) (fun _ => P.seam_covered))

theorem doubleSmooth [ChartedSpace (Model 3) Z] [IsManifold 𝓘(ℝ, Model 3) ∞ Z]
    (e : L → OpenPartialHomeomorph Z (Model 3)) (he : ∀ x, ∃ i, x ∈ (e i).source)
    (hea : ∀ i, e i ∈ atlas (Model 3) Z) (hp : P.chart ∈ atlas (Model 3) Z) :
    letI := P.seam_nonempty
    letI := P.doubleAtlas e he
    IsManifold 𝓘(ℝ, Model 3) ∞ (NeckDouble.Double P.seam) :=
  letI := P.seam_nonempty
  NeckDouble.doubleManifold _ P.seam_closed P.radius_pos (P.baseCharts e) P.collar
    (P.baseCharts_avoid_seam e) (P.baseCharts_cover e he) (fun _ => P.seam_covered)
    (P.baseCharts_smooth e hea hp) P.collarSource_disjoint (P.baseCharts_collar_compat e)

end Configuration

end

end NeckPunctures
namespace NeckGrid

noncomputable section

def position {n : ℕ} (i : Fin 3 → Fin n) : Model 3 :=
  WithLp.toLp 2 (fun d => (i d : ℝ) / n - 1 / 2)

def holeRadius (n : ℕ) : ℝ := (64 * (n : ℝ) ^ 3)⁻¹

def index (n : ℕ) : (Fin 3 → Fin n) ≃ Fin (n ^ 3) :=
  Fintype.equivFinOfCardEq (by simp)

theorem distance_ge {n : ℕ} (hn : 0 < n) {i j : Fin 3 → Fin n} (hij : i ≠ j) :
    (n : ℝ)⁻¹ ≤ dist (position i) (position j) := by
  obtain ⟨d, hd⟩ : ∃ d, i d ≠ j d := Function.ne_iff.mp hij
  refine le_trans ?_ (PiLp.dist_apply_le (position i) (position j) d)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  change (n : ℝ)⁻¹ ≤ dist ((i d : ℝ) / n - 1 / 2) ((j d : ℝ) / n - 1 / 2)
  rw [Real.dist_eq]
  have he : (i d : ℝ) / n - 1 / 2 - ((j d : ℝ) / n - 1 / 2) =
      ((i d : ℝ) - (j d : ℝ)) / n := by ring
  rw [he, abs_div, abs_of_pos hnR, inv_eq_one_div, div_le_div_iff_of_pos_right hnR]
  have hne : (i d).val ≠ (j d).val := fun h => hd (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · have hk : (i d).val + 1 ≤ (j d).val := h
    have hk' : (i d : ℝ) + 1 ≤ (j d : ℝ) := by exact_mod_cast hk
    exact le_abs.mpr (Or.inr (by linarith))
  · have hk : (j d).val + 1 ≤ (i d).val := h
    have hk' : (j d : ℝ) + 1 ≤ (i d : ℝ) := by exact_mod_cast hk
    exact le_abs.mpr (Or.inl (by linarith))

theorem separated_holes {n : ℕ} (hn : 2 ≤ n) :
    Pairwise fun i j : Fin 3 → Fin n => 32 * holeRadius n ≤ dist (position i) (position j) := by
  intro i j hij
  refine le_trans ?_ (distance_ge (by omega) hij)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  rw [holeRadius, ← div_eq_mul_inv, inv_eq_one_div]
  apply (div_le_div_iff₀ (by positivity) hn0).mpr
  nlinarith only [hnR, mul_le_mul_of_nonneg_left hnR hn0.le,
    mul_le_mul_of_nonneg_left hnR (sq_nonneg (n : ℝ))]

theorem coordinate_bounds {n : ℕ} (i : Fin 3 → Fin n) (d : Fin 3) :
    -(1 / 2) ≤ position i d ∧ position i d < 1 / 2 := by
  have hn : 0 < n := Nat.zero_lt_of_lt (i d).isLt
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi : (i d : ℝ) < n := by exact_mod_cast (i d).isLt
  change -(1 / 2) ≤ (i d : ℝ) / n - 1 / 2 ∧ (i d : ℝ) / n - 1 / 2 < 1 / 2
  constructor
  · have : 0 ≤ (i d : ℝ) / n := by positivity
    linarith
  · have : (i d : ℝ) / n < 1 := (div_lt_one₀ hnR).mpr hi
    linarith

end

end NeckGrid

namespace NeckExample

noncomputable section

abbrev AmbientModel := EuclideanSpace ℝ (ULift.{u} (Fin 4))

theorem ambient_finrank : Module.finrank ℝ AmbientModel.{u} = 3 + 1 := by simp

abbrev Ambient := sphere (0 : AmbientModel.{u}) 1

local instance : Fact (Module.finrank ℝ AmbientModel.{u} = 3 + 1) := ⟨ambient_finrank⟩

def pole : Ambient.{u} := ⟨EuclideanSpace.single (ULift.up (0 : Fin 4)) (1 : ℝ), by simp⟩

def gridConfiguration (n : ℕ) (hn : 2 ≤ n) :
    NeckPunctures.Configuration Ambient.{u} (Fin 3 → Fin n) where
  chart := stereographic' 3 pole.{u}
  radius := NeckGrid.holeRadius n
  radius_pos := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    unfold NeckGrid.holeRadius
    positivity
  center := NeckGrid.position
  separated := by
    intro i j h
    have ha : 0 ≤ NeckGrid.holeRadius n := by unfold NeckGrid.holeRadius; positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num) ha).trans (NeckGrid.separated_holes hn h)
  in_target i := by rw [stereographic'_target]; exact subset_univ _

theorem gridConfiguration_chart_mem_atlas (n : ℕ) (hn : 2 ≤ n) :
    (gridConfiguration.{u} n hn).chart ∈ atlas (Model 3) Ambient.{u} := ⟨pole.{u}, rfl⟩

def GridDouble (n : ℕ) (hn : 2 ≤ n) :=
  letI : Nonempty (Fin 3 → Fin n) := ⟨fun _ => ⟨0, by omega⟩⟩
  letI := (gridConfiguration.{u} n hn).seam_nonempty
  NeckDouble.Double (gridConfiguration.{u} n hn).seam

noncomputable instance gridDoubleMetric (n : ℕ) (hn : 2 ≤ n) : MetricSpace (GridDouble.{u} n hn) :=
  letI : Nonempty (Fin 3 → Fin n) := ⟨fun _ => ⟨0, by omega⟩⟩
  letI := (gridConfiguration.{u} n hn).seam_nonempty
  inferInstanceAs (MetricSpace (NeckDouble.Double (gridConfiguration.{u} n hn).seam))

instance gridDoubleCompact (n : ℕ) (hn : 2 ≤ n) : CompactSpace (GridDouble.{u} n hn) :=
  letI : Nonempty (Fin 3 → Fin n) := ⟨fun _ => ⟨0, by omega⟩⟩
  letI := (gridConfiguration.{u} n hn).seam_nonempty
  inferInstanceAs (CompactSpace (NeckDouble.Double (gridConfiguration.{u} n hn).seam))

instance gridDoubleCharts (n : ℕ) (hn : 2 ≤ n) :
    ChartedSpace (Model 3) (GridDouble.{u} n hn) :=
  letI : Nonempty (Fin 3 → Fin n) := ⟨fun _ => ⟨0, by omega⟩⟩
  (gridConfiguration.{u} n hn).doubleAtlas (chartAt (Model 3)) (fun x => ⟨x, mem_chart_source _ _⟩)

instance gridDoubleSmooth (n : ℕ) (hn : 2 ≤ n) :
    IsManifold 𝓘(ℝ, Model 3) ∞ (GridDouble.{u} n hn) :=
  letI : Nonempty (Fin 3 → Fin n) := ⟨fun _ => ⟨0, by omega⟩⟩
  (gridConfiguration.{u} n hn).doubleSmooth (chartAt (Model 3)) (fun x => ⟨x, mem_chart_source _ _⟩)
    (chart_mem_atlas _) (gridConfiguration_chart_mem_atlas.{u} n hn)

end

end NeckExample

theorem preconnected_remove_open {Z : Type*} [TopologicalSpace Z] {K U F : Set Z}
    (hK : IsPreconnected K) (hU : IsOpen U) (hF : IsPreconnected F)
    (hFK : F ⊆ K \ U) (hcl : closure U ⊆ U ∪ F) :
    IsPreconnected (K \ U) := by
  classical
  intro V W hV hW hcover hhitV hhitW
  by_contra h
  have hsub : F ⊆ V ∨ F ⊆ W := by
    by_contra hn
    obtain ⟨hnv, hnw⟩ := not_or.mp hn
    obtain ⟨v, hv, hv'⟩ := not_subset.mp hnv
    obtain ⟨w, hw, hw'⟩ := not_subset.mp hnw
    have hfv : (F ∩ V).Nonempty := ⟨w, hw, (hcover (hFK hw)).resolve_right hw'⟩
    have hfw : (F ∩ W).Nonempty := ⟨v, hv, (hcover (hFK hv)).resolve_left hv'⟩
    obtain ⟨z, hz, hz'⟩ := hF V W hV hW (hFK.trans hcover) hfv hfw
    exact h ⟨z, hFK hz, hz'⟩
  have aux (V W : Set Z) (hV : IsOpen V) (hW : IsOpen W) (hcover : K \ U ⊆ V ∪ W)
      (hVhit : ((K \ U) ∩ V).Nonempty) (hWhit : ((K \ U) ∩ W).Nonempty)
      (hf : F ⊆ V) (h : ¬ ((K \ U) ∩ (V ∩ W)).Nonempty) : False := by
    have hw' (w : Z) (hw : w ∈ (K \ U) ∩ W) : w ∉ closure U := by
      intro hc
      rcases hcl hc with hu | hf'
      · exact hw.1.2 hu
      · exact h ⟨w, hw.1, hf hf', hw.2⟩
    have hc' : K ⊆ (V ∪ U) ∪ (W \ closure U) := by
      intro k hk
      by_cases hu : k ∈ U
      · exact Or.inl (Or.inr hu)
      rcases hcover ⟨hk, hu⟩ with hv | hw
      · exact Or.inl (Or.inl hv)
      · exact Or.inr ⟨hw, hw' k ⟨⟨hk, hu⟩, hw⟩⟩
    obtain ⟨v, hv, hv'⟩ := hVhit
    obtain ⟨w, hw, hw'W⟩ := hWhit
    obtain ⟨z, hz, hzV, hzW, hzcl⟩ := hK (V ∪ U) (W \ closure U) (hV.union hU)
      (hW.sdiff isClosed_closure) hc' ⟨v, hv.1, Or.inl hv'⟩
      ⟨w, hw.1, hw'W, hw' w ⟨hw, hw'W⟩⟩
    have hzu : z ∉ U := fun hu => hzcl (subset_closure hu)
    exact h ⟨z, ⟨hz, hzu⟩, hzV.resolve_right hzu, hzW⟩
  rcases hsub with hv | hw
  · exact aux V W hV hW hcover hhitV hhitW hv h
  · exact aux W V hW hV (by simpa only [union_comm] using hcover) hhitW hhitV hw
      (by simpa only [inter_comm W V] using h)

namespace NeckPunctures.Configuration

noncomputable section

variable {Z J : Type*} [MetricSpace Z] [CompactSpace Z] [Fintype J]
    (P : Configuration Z J)

theorem preconnected_outside_open_holes [PreconnectedSpace Z] {r : ℝ}
    (hr : 0 < r) (hr' : r < 2 * P.radius) :
    IsPreconnected (P.holes r)ᶜ := by
  classical
  let U := fun j => P.chart.symm '' ball (P.center j) r
  let F := fun j => P.chart.symm '' sphere (P.center j) r
  have hh (j : J) : closedBall (P.center j) r ⊆ P.chart.target :=
    (closedBall_subset_closedBall hr'.le).trans (P.in_target j)
  have hu (j : J) : IsOpen (U j) := by
    change IsOpen (P.chart.symm '' ball _ _)
    rw [← inter_eq_right.mpr (ball_subset_closedBall.trans (hh j))]
    exact P.chart.symm.isOpen_image_source_inter isOpen_ball
  have hF (j : J) : IsPreconnected (F j) := by
    have hn : 1 < Module.rank ℝ (Model 3) := by
      rw [← Module.finrank_eq_rank]
      norm_num [Model]
    exact (isPathConnected_sphere hn _ hr.le).isConnected.isPreconnected.image _
      (P.chart.continuousOn_symm.mono (sphere_subset_closedBall.trans (hh j)))
  have hcl (j : J) : closure (U j) ⊆ U j ∪ F j := by
    have hc : IsClosed (P.chart.symm '' closedBall (P.center j) r) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (P.chart.continuousOn_symm.mono (hh j))).isClosed
    refine (closure_minimal (image_mono ball_subset_closedBall) hc).trans ?_
    rw [← image_union]
    apply image_mono
    intro z hz
    obtain hz := mem_closedBall.mp hz
    exact hz.lt_or_eq.imp mem_ball.mpr Metric.mem_sphere.mpr
  have hdis (i j : J) (z : Z) (hz : z ∈ F i) (hz' : z ∈ U j) : False := by
    obtain ⟨v, hv, rfl⟩ := hz
    obtain ⟨w, hw, he⟩ := hz'
    have e := P.chart.symm.injOn (hh j (ball_subset_closedBall hw))
      (hh i (sphere_subset_closedBall hv)) he
    subst w
    by_cases hij : i = j
    · subst j
      exact (ne_of_lt hw) hv
    · have hv' : dist v (P.center i) ≤ 2 * P.radius := (Metric.mem_sphere.mp hv).le.trans hr'.le
      exact (not_lt_of_ge (P.separated_from_collar hij hv')) (hw.trans hr')
  have aux (s : Finset J) : IsPreconnected {z : Z | ∀ j ∈ s, z ∉ U j} := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.notMem_empty, false_implies, implies_true, setOf_true] using
        (isPreconnected_univ : IsPreconnected (univ : Set Z))
    | insert j s hjs ih =>
        have he : {z : Z | ∀ i ∈ insert j s, z ∉ U i} =
            {z : Z | ∀ i ∈ s, z ∉ U i} \ U j := by
          ext z
          simp [Finset.forall_mem_insert, and_comm]
        rw [he]
        exact preconnected_remove_open ih (hu j) (hF j)
          (fun z hz => ⟨fun i _ hi => hdis j i z hz hi, fun hj => hdis j j z hz hj⟩) (hcl j)
  have he : {z : Z | ∀ j ∈ (Finset.univ : Finset J), z ∉ U j} = (P.holes r)ᶜ := by
    ext z
    simp only [mem_setOf_eq, Finset.mem_univ, forall_const, holes, mem_compl_iff, mem_iUnion, not_exists, U]
  exact he ▸ aux Finset.univ

end
end NeckPunctures.Configuration

namespace NeckPunctures.Configuration

noncomputable section

variable {Z J : Type*} [MetricSpace Z] [CompactSpace Z] [Fintype J] [PreconnectedSpace Z]
    (P : Configuration Z J)

theorem outside_chart_not_in_holes {x : Z} (hx : x ∉ P.chart.source) {r : ℝ}
    (hr : r ≤ 2 * P.radius) : x ∉ P.holes r := by
  intro h
  obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp h
  exact hx (P.chart.map_target
    (P.in_target j ((closedBall_subset_closedBall hr) (ball_subset_closedBall hz))))

theorem outside_chart_not_in_closed_holes {x : Z} (hx : x ∉ P.chart.source) :
    x ∉ P.closedHoles P.radius := by
  intro h
  obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp h
  exact hx (P.chart.map_target
    (P.in_target j ((closedBall_subset_closedBall (by linarith [P.radius_pos])) hz)))

theorem connected_outside_closed_holes {p : Z} (hp : p ∉ P.chart.source) :
    IsConnected (P.closedHoles P.radius)ᶜ := by
  let L := Ioo P.radius (2 * P.radius)
  let U := fun r : L => (P.holes r.val)ᶜ
  have hEq : (P.closedHoles P.radius)ᶜ = ⋃ r : L, U r := by
    ext x
    constructor
    · intro h
      by_cases hx : x ∈ P.chart.source
      · have hg (j : J) : P.radius < dist (P.chart x) (P.center j) := by
          apply lt_of_not_ge
          intro hj
          exact h ((P.coord_in_closedHoles hx (by linarith [P.radius_pos])).2 ⟨j, hj⟩)
        have hε : ∀ᶠ r in 𝓝[>] P.radius, ∀ j, r < dist (P.chart x) (P.center j) :=
          Filter.eventually_all.2 fun j => (eventually_lt_nhds (hg j)).filter_mono nhdsWithin_le_nhds
        obtain ⟨r, hr, hrt, hrg⟩ := (eventually_mem_nhdsWithin.and
          (((eventually_lt_nhds (show P.radius < 2 * P.radius by linarith [P.radius_pos])).filter_mono
            nhdsWithin_le_nhds).and hε)).exists
        refine mem_iUnion.mpr ⟨⟨r, hr, hrt⟩, ?_⟩
        intro hh
        obtain ⟨j, z, hz, he⟩ := mem_iUnion.mp hh
        have hzt := P.in_target j (closedBall_subset_closedBall hrt.le (ball_subset_closedBall hz))
        rw [← he, P.chart.right_inv hzt] at hrg
        exact (not_lt_of_ge (hrg j).le) hz
      · obtain ⟨r, hr, hr'⟩ := exists_between (show P.radius < 2 * P.radius by linarith [P.radius_pos])
        exact mem_iUnion.mpr ⟨⟨r, hr, hr'⟩, P.outside_chart_not_in_holes hx hr'.le⟩
    · intro hx hh
      obtain ⟨r, hr⟩ := mem_iUnion.mp hx
      obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hh
      exact hr (mem_iUnion.mpr ⟨j, z, (mem_closedBall.mp hz).trans_lt r.property.1, rfl⟩)
  rw [hEq]
  refine ⟨⟨p, ?_⟩, isPreconnected_iUnion ⟨p, ?_⟩ fun r => ?_⟩
  · obtain ⟨r, hr, hr'⟩ := exists_between (show P.radius < 2 * P.radius by linarith [P.radius_pos])
    exact mem_iUnion.mpr ⟨⟨r, hr, hr'⟩, P.outside_chart_not_in_holes hp hr'.le⟩
  · exact mem_iInter.mpr fun r => P.outside_chart_not_in_holes hp r.property.2.le
  · exact P.preconnected_outside_open_holes (P.radius_pos.trans r.property.1) r.property.2

theorem connected_sheet_interior {p : Z} (hp : p ∉ P.chart.source) :
    IsConnected P.seamᶜ := by
  let Q := (P.closedHoles P.radius)ᶜ
  have hs : Q ⊆ (P.holes P.radius)ᶜ := compl_subset_compl.mpr (P.holes_subset_closedHoles le_rfl)
  let f : Q → P.Sheet := fun x => ⟨x.val, hs x.property⟩
  have h : IsConnected Q := P.connected_outside_closed_holes hp
  letI : ConnectedSpace Q := isConnected_iff_connectedSpace.mp h
  have he : range f = P.seamᶜ := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => by rw [← hy]; exact y.property, fun hx => ⟨⟨x.val, hx⟩, rfl⟩⟩
  rw [← he]
  exact isConnected_range (continuous_subtype_val.subtype_mk _)

end
end NeckPunctures.Configuration

namespace NeckMetric

noncomputable section

abbrev E := Model 3
abbrev BForm := E →L[ℝ] E →L[ℝ] ℝ
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

abbrev F (x : M) := TangentSpace 𝓘(ℝ, E) x

def toCoords (x y : M) : F y →L[ℝ] E :=
  (trivializationAt E F x).continuousLinearMapAt ℝ y

def fromCoords (x y : M) : E →L[ℝ] F y :=
  (trivializationAt E F x).symmL ℝ y

theorem from_to_coords (x y : M) (hy : y ∈ (chartAt E x).source) (v : F y) :
    fromCoords x y (toCoords x y v) = v := by
  apply Trivialization.symmL_continuousLinearMapAt
  rwa [TangentBundle.trivializationAt_baseSet]

theorem to_from_coords (x y : M) (hy : y ∈ (chartAt E x).source) (v : E) :
    toCoords x y (fromCoords x y v) = v := by
  apply Trivialization.continuousLinearMapAt_symmL
  rwa [TangentBundle.trivializationAt_baseSet]

def chartInner (b : M → M → BForm) (x : M) : F x →L[ℝ] F x →L[ℝ] ℝ := by
  change BForm
  exact (b x x).bilinearComp (show E →L[ℝ] E from toCoords x x)
    (show E →L[ℝ] E from toCoords x x)

theorem chartInner_apply (b : M → M → BForm) (x : M) (v w : F x) :
    chartInner b x v w = b x x (toCoords x x v) (toCoords x x w) := rfl

theorem chartInner_inCoordinates (b : M → M → BForm) (x y : M)
    (hy : y ∈ (chartAt E x).source) :
    (trivializationAt BForm (fun y : M => F y →L[ℝ] F y →L[ℝ] ℝ) x
      ⟨y, chartInner b y⟩).2 =
      (b y y).bilinearComp ((toCoords y y).comp (fromCoords x y))
        ((toCoords y y).comp (fromCoords x y)) := by
  have hb : y ∈ (trivializationAt E F x).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have hb' : y ∈ (trivializationAt (E →L[ℝ] ℝ) (fun y : M => F y →L[ℝ] ℝ) x).baseSet := by
    simp [hom_trivializationAt, hb, hy]
  ext v w
  rw [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  change ((trivializationAt (E →L[ℝ] ℝ) (fun z : M => F z →L[ℝ] ℝ) x).continuousLinearMapAt ℝ y
      (chartInner b y (fromCoords x y v))) w = _
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb',
    hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  simp [chartInner_apply, toCoords, fromCoords]

def ofChartForms (b : M → M → BForm)
    (hsmooth : ∀ x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, BForm) ∞ (b x) x)
    (hsymm : ∀ x v w, b x x v w = b x x w v)
    (hpos : ∀ x, ∃ c > (0 : ℝ), ∀ v, c * ‖v‖ ^ 2 ≤ b x x v v)
    (hcompat : ∀ x y, y ∈ (chartAt E x).source →
      (b y y).bilinearComp ((toCoords y y).comp (fromCoords x y))
        ((toCoords y y).comp (fromCoords x y)) = b x y) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (F : M → Type) where
  inner := chartInner b
  symm x v w := by simpa only [chartInner_apply] using hsymm x (toCoords x x v) (toCoords x x w)
  pos x v hv := by
    obtain ⟨c, hc, hb⟩ := hpos x
    have hn : toCoords x x v ≠ 0 := by
      intro h
      apply hv
      rw [← from_to_coords x x (mem_chart_source _ _) v, h, map_zero]
    rw [chartInner_apply]
    exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hn))).trans_le (hb _)
  isVonNBounded x := by
    obtain ⟨c, hc, hb⟩ := hpos x
    refine ((NormedSpace.isVonNBounded_closedBall ℝ E (1 + c⁻¹)).image (fromCoords x x)).subset ?_
    intro v hv
    have hv' : c * ‖toCoords x x v‖ ^ 2 < 1 :=
      (hb _).trans_lt (by simpa only [mem_setOf_eq, chartInner_apply] using hv)
    have hn : ‖toCoords x x v‖ ≤ 1 + c⁻¹ := by
      apply le_of_not_gt
      intro h
      have hc' : 0 < c⁻¹ := inv_pos.mpr hc
      have h₁ : 1 < ‖toCoords x x v‖ := by linarith
      have h₂ : c⁻¹ < ‖toCoords x x v‖ := by linarith
      have h₃ : c⁻¹ < ‖toCoords x x v‖ ^ 2 := by
        simpa only [one_mul, pow_two] using mul_lt_mul h₁ h₂.le hc' (by positivity)
      rw [inv_eq_one_div, div_lt_iff₀ hc, mul_comm] at h₃
      exact (not_lt_of_ge hv'.le) h₃
    exact ⟨toCoords x x v, by simpa using hn, from_to_coords x x (mem_chart_source _ _) v⟩
  contMDiff x := by
    rw [contMDiffAt_section]
    apply (hsmooth x).congr_of_eventuallyEq
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source _ _)] with y hy
    rw [chartInner_inCoordinates b x y hy, hcompat x y hy]

end

end NeckMetric

open Filter
open scoped RealInnerProductSpace

namespace NeckMetric
noncomputable section

variable {M J : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

theorem toCoords_self (y : M) : toCoords y y = ContinuousLinearMap.id ℝ E := by
  rw [toCoords, TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ _),
    mfderiv_extChartAt_self]
  rfl

theorem fromCoords_eq (x y : M) (hy : y ∈ (chartAt E x).source) :
    fromCoords x y =
      fderiv ℝ ((chartAt E y) ∘ (chartAt E x).symm) (chartAt E x y) := by
  rw [fromCoords, TangentBundle.symmL_trivializationAt_eq_core hy,
    tangentBundleCore_coordChange_achart]
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

theorem scaledInner_apply (a : ℝ) (v w : E) :
    ((a ^ 2) • (innerSL ℝ (E := E) : BForm)) v w = a ^ 2 * ⟪v, w⟫ := rfl

theorem weighted_inner {a b : ℝ} (T : E →L[ℝ] E)
    (h : ∀ v, a * ‖T v‖ = b * ‖v‖) (v w : E) :
    a ^ 2 * ⟪T v, T w⟫ = b ^ 2 * ⟪v, w⟫ := by
  have hh (z : E) : a ^ 2 * ‖T z‖ ^ 2 = b ^ 2 * ‖z‖ ^ 2 := by
    rw [← mul_pow, ← mul_pow, h]
  have hs := hh (v + w)
  rw [map_add, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    real_inner_add_add_self, real_inner_add_add_self] at hs
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hs
  linarith only [hs, hh v, hh w]

variable (c : J → OpenPartialHomeomorph M E) (choose : M → J)
  (hc : ∀ x, chartAt E x = c (choose x)) (weight : J → E → ℝ)

def conformalForms (x y : M) : BForm :=
  (weight (choose x) (c (choose x) y) ^ 2) • innerSL ℝ (E := E)

def conformalMetric
    (hs : ∀ i, ContDiffOn ℝ ∞ (weight i) (c i).target)
    (hp : ∀ i z, z ∈ (c i).target → 0 < weight i z)
    (hw : ∀ i j y, y ∈ (c i).source → y ∈ (c j).source → ∀ v : E,
      weight j (c j y) * ‖fderiv ℝ (c j ∘ (c i).symm) (c i y) v‖ =
        weight i (c i y) * ‖v‖) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (F : M → Type) := by
  apply ofChartForms (conformalForms c choose weight)
  · intro x
    have hm : x ∈ (c (choose x)).source := hc x ▸ mem_chart_source E x
    have hh : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c (choose x)) x := by
      rw [← hc x]
      exact contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
    have hh' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (weight (choose x) ∘ c (choose x)) x :=
      ((hs _).contDiffAt ((c _).open_target.mem_nhds ((c _).map_source hm))).contMDiffAt.comp x hh
    exact (hh'.pow 2).smul contMDiffAt_const
  · intro x v w
    dsimp only [conformalForms]
    rw [scaledInner_apply, scaledInner_apply, real_inner_comm v w]
  · intro x
    have hm : x ∈ (c (choose x)).source := hc x ▸ mem_chart_source E x
    exact ⟨_, sq_pos_of_pos (hp _ _ ((c _).map_source hm)), fun v => by
      change _ ≤ (_ • (innerSL ℝ (E := E) : BForm)) v v
      rw [scaledInner_apply, real_inner_self_eq_norm_sq]⟩
  · intro x y hy
    have hx : y ∈ (c (choose x)).source := hc x ▸ hy
    have hy' : y ∈ (c (choose y)).source := hc y ▸ mem_chart_source E y
    rw [toCoords_self, fromCoords_eq _ _ hy, hc x, hc y]
    ext v w
    let T := fderiv ℝ (c (choose y) ∘ (c (choose x)).symm) (c (choose x) y)
    change weight (choose y) (c (choose y) y) ^ 2 * ⟪T v, T w⟫ =
      weight (choose x) (c (choose x) y) ^ 2 * ⟪v, w⟫
    exact weighted_inner _ (hw _ _ y hx hy') v w

end
end NeckMetric

namespace NeckCollar

noncomputable section

def rawFactor (a : ℝ) (z : Model 3) : ℝ := 1 + (a / ‖z‖) ^ 2

def cutoff (a : ℝ) (ha : 0 < a) : ContDiffBump (0 : Model 3) :=
  ⟨2 * a, 3 * a, by positivity, by linarith⟩

def factor (a : ℝ) (ha : 0 < a) (z : Model 3) : ℝ :=
  1 + cutoff a ha z * (a / ‖z‖) ^ 2

theorem factor_near (a : ℝ) (ha : 0 < a) {z : Model 3} (hz : ‖z‖ ≤ 2 * a) :
    factor a ha z = rawFactor a z := by
  have hm : z ∈ closedBall 0 (cutoff a ha).rIn := by
    rwa [mem_closedBall, dist_zero_right]
  rw [factor, (cutoff a ha).one_of_mem_closedBall hm, one_mul]
  rfl

theorem factor_far (a : ℝ) (ha : 0 < a) {z : Model 3} (hz : 3 * a ≤ ‖z‖) :
    factor a ha z = 1 := by
  have hd : (cutoff a ha).rOut ≤ dist z 0 := by
    rwa [dist_zero_right]
  rw [factor, (cutoff a ha).zero_of_le_dist hd, zero_mul, add_zero]

theorem factor_bounds (a : ℝ) (ha : 0 < a) {z : Model 3} (hz : a ≤ ‖z‖) :
    1 ≤ factor a ha z ∧ factor a ha z ≤ 2 := by
  have hcut : 0 ≤ cutoff a ha z := (cutoff a ha).nonneg
  have hcut' : cutoff a ha z ≤ 1 := (cutoff a ha).le_one
  have hq : a / ‖z‖ ≤ 1 := (div_le_one₀ (ha.trans_le hz)).mpr hz
  have hq0 : 0 ≤ a / ‖z‖ := div_nonneg ha.le (norm_nonneg _)
  have hq2 : (a / ‖z‖) ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hq0 hq 2
  have hlow := mul_nonneg hcut (sq_nonneg (a / ‖z‖))
  have hu := mul_le_mul hcut' hq2 (sq_nonneg (a / ‖z‖)) (by norm_num : 0 ≤ (1 : ℝ))
  exact ⟨by dsimp [factor]; linarith only [hlow], by dsimp [factor]; linarith only [hu]⟩

theorem factor_smooth (a : ℝ) (ha : 0 < a) :
    ContDiffOn ℝ ∞ (factor a ha) ({0}ᶜ : Set (Model 3)) := by
  apply contDiffOn_const.add
  apply (cutoff a ha).contDiff.contDiffOn.mul
  refine (contDiffOn_const.div ?_ ?_).pow 2
  · exact contDiffOn_id.norm ℝ (by simp)
  · intro z hz
    exact norm_ne_zero_iff.mpr hz

theorem inversion_smooth (a : ℝ) :
    ContDiffOn ℝ ∞ (inversion (0 : Model 3) a) ({0}ᶜ : Set (Model 3)) :=
  contDiffOn_const.inversion contDiffOn_const contDiffOn_id (by simp)

theorem inversion_norm (a : ℝ) {z : Model 3} :
    ‖inversion (0 : Model 3) a z‖ = a ^ 2 / ‖z‖ := by
  simpa only [dist_zero_right] using dist_inversion_center (0 : Model 3) z a

theorem inversion_deriv_norm (a : ℝ) {z : Model 3} (hz : z ≠ 0) (v : Model 3) :
    ‖fderiv ℝ (inversion (0 : Model 3) a) z v‖ = (a / ‖z‖) ^ 2 * ‖v‖ := by
  rw [(hasFDerivAt_inversion (R := a) hz).fderiv]
  simp only [ContinuousLinearMap.smul_apply, norm_smul, dist_zero_right, Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg (a / ‖z‖))]
  congr 1
  exact (_ : Model 3 ≃ₗᵢ[ℝ] Model 3).norm_map v

theorem rawFactor_inversion (a : ℝ) (ha : 0 < a) {z : Model 3} (hz : z ≠ 0) :
    rawFactor a (inversion (0 : Model 3) a z) * (a / ‖z‖) ^ 2 = rawFactor a z := by
  simp only [rawFactor, inversion_norm]
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  field_simp
  <;> ring

theorem inversion_preserves_weighted_norm (a : ℝ) (ha : 0 < a) {z : Model 3}
    (hz : z ≠ 0) (v : Model 3) :
    rawFactor a (inversion (0 : Model 3) a z) *
      ‖fderiv ℝ (inversion (0 : Model 3) a) z v‖ = rawFactor a z * ‖v‖ := by
  rw [inversion_deriv_norm a hz, ← mul_assoc, rawFactor_inversion a ha hz]

end

end NeckCollar

open Filter

namespace NeckMetric
noncomputable section

variable {M : Type*} [TopologicalSpace M]

def WeightedTransition (e f : OpenPartialHomeomorph M (Model 3))
    (u w : Model 3 → ℝ) : Prop :=
  ∀ z ∈ (e.symm.trans f).source, ∀ v : Model 3,
    w (f (e.symm z)) * ‖fderiv ℝ (f ∘ e.symm) z v‖ = u z * ‖v‖

theorem transition_mem {e f : OpenPartialHomeomorph M (Model 3)} {x : M}
    (he : x ∈ e.source) (hf : x ∈ f.source) :
    e x ∈ (e.symm.trans f).source :=
  ⟨e.map_source he, by change e.symm (e x) ∈ f.source; rwa [e.left_inv he]⟩

theorem transition_deriv_congr {e f : OpenPartialHomeomorph M (Model 3)}
    {g : Model 3 → Model 3} (h : EqOn (f ∘ e.symm) g (e.symm.trans f).source)
    {z : Model 3} (hz : z ∈ (e.symm.trans f).source) :
    fderiv ℝ (f ∘ e.symm) z = fderiv ℝ g z := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(e.symm.trans f).open_source.mem_nhds hz] with z hz
  exact h hz

theorem WeightedTransition.self (e : OpenPartialHomeomorph M (Model 3)) (u : Model 3 → ℝ) :
    WeightedTransition e e u u := by
  intro z hz v
  have hh : EqOn (e ∘ e.symm) id (e.symm.trans e).source := fun z hz => e.right_inv hz.1
  rw [transition_deriv_congr hh hz, fderiv_id, ContinuousLinearMap.id_apply]
  rw [e.right_inv hz.1]

theorem WeightedTransition.symm {e f : OpenPartialHomeomorph M (Model 3)}
    {u w : Model 3 → ℝ} (h : WeightedTransition e f u w)
    (he : ContDiffOn ℝ ∞ (e.symm.trans f) (e.symm.trans f).source)
    (hf : ContDiffOn ℝ ∞ (f.symm.trans e) (f.symm.trans e).source) :
    WeightedTransition f e w u := by
  intro z hz v
  let y := f.symm z
  have hyf : y ∈ f.source := f.map_target hz.1
  have hye : y ∈ e.source := hz.2
  let a := e ∘ f.symm
  let b := f ∘ e.symm
  have haw : a z ∈ (e.symm.trans f).source := transition_mem hye hyf
  have ha : DifferentiableAt ℝ a z :=
    (hf.contDiffAt ((f.symm.trans e).open_source.mem_nhds hz)).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ b (a z) :=
    (he.contDiffAt ((e.symm.trans f).open_source.mem_nhds haw)).differentiableAt (by simp)
  have hh : b ∘ a =ᶠ[𝓝 z] id := by
    filter_upwards [(f.symm.trans e).open_source.mem_nhds hz] with t ht
    change f (e.symm (e (f.symm t))) = t
    have ht' : f.symm t ∈ e.source := ht.2
    rw [e.left_inv ht', f.right_inv ht.1]
  have hinv := hh.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hb ha, fderiv_id] at hinv
  have hv : fderiv ℝ b (a z) (fderiv ℝ a z v) = v :=
    DFunLike.congr_fun hinv v
  have hw := h (a z) haw (fderiv ℝ a z v)
  change w (b (a z)) * ‖fderiv ℝ b (a z) (fderiv ℝ a z v)‖ = _ at hw
  have hz' : b (a z) = z := hh.eq_of_nhds
  rw [hv, hz'] at hw
  exact hw.symm

end
end NeckMetric

namespace NeckDouble
noncomputable section
open NeckMetric

variable {Y : Type*} [MetricSpace Y] (S : Set Y) [Nonempty S] [CompactSpace Y]
  (hS : IsClosed S)

theorem weighted_lift_lift (s : Bool) {e f : OpenPartialHomeomorph Y (Model 3)}
    (he : e.source ⊆ Sᶜ) (hf : f.source ⊆ Sᶜ) {u w : Model 3 → ℝ}
    (h : WeightedTransition e f u w) :
    WeightedTransition (liftChart S hS s e he) (liftChart S hS s f hf) u w := by
  let E := liftChart S hS s e he
  let F := liftChart S hS s f hf
  have hm {z : Model 3} (hz : z ∈ (E.symm.trans F).source) :
      z ∈ (e.symm.trans f).source := by
    obtain ⟨hz, y, hy, h⟩ := hz
    have hh := congrArg (fold S) (show sheet S s y = sheet S s (e.symm z) from h)
    simp only [fold_sheet] at hh
    refine ⟨hz, ?_⟩
    change e.symm z ∈ f.source
    rwa [← hh]
  have heq : EqOn (F ∘ E.symm) (f ∘ e.symm) (E.symm.trans F).source := by
    intro z _
    change f (fold S (sheet S s (e.symm z))) = _
    rw [fold_sheet]
    rfl
  intro z hz v
  rw [transition_deriv_congr heq hz]
  change w ((F ∘ E.symm) z) * _ = _
  rw [heq hz]
  exact h z (hm hz) v

theorem weighted_lift_opposite (s : Bool) {e f : OpenPartialHomeomorph Y (Model 3)}
    (he : e.source ⊆ Sᶜ) (hf : f.source ⊆ Sᶜ) (u w : Model 3 → ℝ) :
    WeightedTransition (liftChart S hS s e he) (liftChart S hS (!s) f hf) u w := by
  intro z hz _
  obtain ⟨hz, y, hy, h⟩ := hz
  have hh : sheet S s (e.symm z) = sheet S (!s) y := h.symm
  exact (he (e.map_target hz) ((sheet_eq_other_iff S hS s).mp hh).2).elim

theorem weighted_lift_collar (s : Bool) {e : OpenPartialHomeomorph Y (Model 3)}
    (he : e.source ⊆ Sᶜ) {a : ℝ} (ha : 0 < a) (C : Collar S a) (c : Model 3)
    {u : Model 3 → ℝ}
    (hc : ∀ y ∈ e.source ∩ C.partialChart.source, C.coords y = e y - c)
    (hw : ∀ y ∈ e.source ∩ C.partialChart.source,
      u (e y) = NeckCollar.rawFactor a (C.coords y)) :
    WeightedTransition (liftChart S hS s e he) (C.chart ha hS) u
      (NeckCollar.rawFactor a) := by
  let T := (liftChart S hS s e he).symm.trans (C.chart ha hS)
  have hmem (z : Model 3) (hz : z ∈ T.source) :
      z ∈ e.target ∧ e.symm z ∈ C.partialChart.source := by
    have h₁ : z ∈ e.target := hz.1
    have h₂ : fold S (sheet S s (e.symm z)) ∈ C.partialChart.source := hz.2
    exact ⟨h₁, by simpa only [fold_sheet] using h₂⟩
  have hcoords (z : Model 3) (hz : z ∈ T.source) : C.coords (e.symm z) = z - c := by
    obtain ⟨h₁, h₂⟩ := hmem z hz
    rw [hc _ ⟨e.map_target h₁, h₂⟩, e.right_inv h₁]
  have hweight (z : Model 3) (hz : z ∈ T.source) : u z = NeckCollar.rawFactor a (z - c) := by
    obtain ⟨h₁, h₂⟩ := hmem z hz
    simpa only [e.right_inv h₁, hcoords z hz] using hw _ ⟨e.map_target h₁, h₂⟩
  cases s
  · let E := liftChart S hS false e he
    have heq : EqOn (C.chart ha hS ∘ E.symm) (fun z => inversion 0 a (z - c)) T.source := by
      intro z hz
      change C.forward (right S (e.symm z)) = _
      rw [C.forward_right hS (hmem z hz).2, hcoords z hz]
    intro z hz v
    have hn : z - c ≠ 0 := by
      rw [← hcoords z hz]
      exact norm_pos_iff.mp (ha.trans_le (C.coords_ge _))
    have hd : fderiv ℝ (fun z => inversion (0 : Model 3) a (z - c)) z =
        fderiv ℝ (inversion (0 : Model 3) a) (z - c) := by
      have h := (hasFDerivAt_inversion (R := a) hn).comp z (hasFDerivAt_sub_const c)
      change fderiv ℝ (inversion (0 : Model 3) a ∘ fun x => x - c) z = _
      simpa only [← (hasFDerivAt_inversion (R := a) hn).fderiv,
        ContinuousLinearMap.comp_id] using h.fderiv
    change NeckCollar.rawFactor a ((C.chart ha hS ∘ E.symm) z) *
      ‖fderiv ℝ (C.chart ha hS ∘ E.symm) z v‖ = u z * ‖v‖
    rw [transition_deriv_congr heq hz, heq hz, hd, hweight z hz]
    exact NeckCollar.inversion_preserves_weighted_norm a ha hn v
  · let E := liftChart S hS true e he
    have heq : EqOn (C.chart ha hS ∘ E.symm) (fun z => z - c) T.source := by
      intro z hz
      change C.forward (left S (e.symm z)) = _
      rw [C.forward_left, hcoords z hz]
    intro z hz v
    change NeckCollar.rawFactor a ((C.chart ha hS ∘ E.symm) z) *
      ‖fderiv ℝ (C.chart ha hS ∘ E.symm) z v‖ = u z * ‖v‖
    rw [transition_deriv_congr heq hz, heq hz,
      (hasFDerivAt_sub_const (x := z) c).fderiv, ContinuousLinearMap.id_apply, hweight z hz]

end
end NeckDouble

namespace NeckDouble
noncomputable section
open NeckMetric

variable {Y J L : Type*} [MetricSpace Y] (S : Set Y) [Nonempty S] [CompactSpace Y]
variable (hS : IsClosed S) {a : ℝ} (ha : 0 < a)
variable (e : J → OpenPartialHomeomorph Y (Model 3)) (C : L → Collar S a)
variable (he : ∀ j, (e j).source ⊆ Sᶜ)
variable (u : J → Model 3 → ℝ)

def doubleWeights : Bool × J ⊕ L → Model 3 → ℝ :=
  Sum.elim (fun p => u p.2) (fun _ => NeckCollar.rawFactor a)

theorem doubleCharts_weighted
    (hee : ∀ i j, ContDiffOn ℝ ∞ ((e i).symm.trans (e j)) ((e i).symm.trans (e j)).source)
    (hww : ∀ i j, WeightedTransition (e i) (e j) (u i) (u j))
    (hCC : Pairwise (fun i j => Disjoint (C i).partialChart.source (C j).partialChart.source))
    (heC : ∀ j l, ∃ c : Model 3, ∀ y ∈ (e j).source ∩ (C l).partialChart.source,
      (C l).coords y = e j y - c)
    (huC : ∀ j l, ∀ y ∈ (e j).source ∩ (C l).partialChart.source,
      u j (e j y) = NeckCollar.rawFactor a ((C l).coords y)) :
    ∀ i j, WeightedTransition (doubleCharts S hS ha e C he i)
      (doubleCharts S hS ha e C he j) (doubleWeights (a := a) u i) (doubleWeights (a := a) u j) := by
  rintro (⟨s, i⟩ | i) (⟨t, j⟩ | j)
  · by_cases h : s = t
    · subst t
      exact weighted_lift_lift S hS s (he i) (he j) (hww i j)
    · have ht : t = !s := by cases s <;> cases t <;> simp_all
      subst t
      exact weighted_lift_opposite S hS s (he i) (he j) (u i) (u j)
  · obtain ⟨c, hc⟩ := heC i j
    exact weighted_lift_collar S hS s (he i) ha (C j) c hc (huC i j)
  · obtain ⟨c, hc⟩ := heC j i
    exact (weighted_lift_collar S hS t (he j) ha (C i) c hc (huC j i)).symm
      (ContDiff_lift_collar S hS t (he j) ha (C i) c hc)
      (ContDiff_collar_lift S hS t (he j) ha (C i) c hc)
  · by_cases h : i = j
    · subst j
      exact WeightedTransition.self _ _
    · intro z hz v
      have h₁ : fold S ((C i).backward z) ∈ (C i).partialChart.source :=
        ((C i).chart ha hS).map_target hz.1
      have h₂ : fold S ((C i).backward z) ∈ (C j).partialChart.source := hz.2
      exact (disjoint_left.mp (hCC h) h₁ h₂).elim

end
end NeckDouble



namespace NeckStereo
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v : E} (hv : ‖v‖ = 1)

def antipode : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 where
  toFun x := -x
  invFun x := -x
  left_inv x := neg_neg x
  right_inv x := neg_neg x
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

theorem stereo_antipode {z : (ℝ ∙ v)ᗮ} (hz : z ≠ 0) :
    stereographic hv (-((stereographic hv).symm z)) =
      -inversion (0 : (ℝ ∙ v)ᗮ) 2 z := by
  let r : ℝ := ‖z‖ ^ 2
  have hr : 0 < r := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hr' : 0 < r + 4 := by linarith
  have hin : ⟪v, (z : E)⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self v) z.property
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hcoeff : (2 : ℝ) / (1 + (r + 4)⁻¹ * (r - 4)) * ((r + 4)⁻¹ * 4) =
      4 / r := by
    have h : 1 + (r + 4)⁻¹ * (r - 4) = 2 * r / (r + 4) := by
      field_simp
      <;> ring
    rw [h]
    field_simp
    <;> ring
  rw [stereographic_apply]
  change (2 / (1 - ⟪v, -((stereoInvFun hv z : sphere (0 : E) 1) : E)⟫)) •
      (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (-((stereoInvFun hv z : sphere (0 : E) 1) : E)) = _
  rw [stereoInvFun_apply]
  simp only [Submodule.coe_norm, ← show ‖z‖ ^ 2 = r from rfl,
    inner_neg_right, real_inner_smul_right, inner_add_right, hin, hvv,
    mul_zero, zero_add, mul_one, sub_neg_eq_add, map_neg, map_smul, map_add,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,
    smul_zero, add_zero, smul_neg, smul_smul]
  change -(((2 / (1 + (r + 4)⁻¹ * (r - 4))) * ((r + 4)⁻¹ * 4)) • z) = _
  rw [hcoeff]
  congr 1
  simp only [inversion, dist_zero_right, sub_zero, zero_add, div_pow]
  norm_num
  rfl

end
end NeckStereo

namespace NeckStereo
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem map_inversion {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (r : ℝ) (z : E) :
    U (inversion (0 : E) r z) = inversion (0 : F) r (U z) := by
  simp [inversion, dist_zero_right]

variable {v : E} (hv : ‖v‖ = 1)
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (U : (ℝ ∙ v)ᗮ ≃ₗᵢ[ℝ] F)

def primary : OpenPartialHomeomorph (sphere (0 : E) 1) F :=
  stereographic hv ≫ₕ U.toHomeomorph.toOpenPartialHomeomorph

def secondary : OpenPartialHomeomorph (sphere (0 : E) 1) F :=
  antipode.toOpenPartialHomeomorph ≫ₕ primary hv U

theorem primary_target : (primary hv U).target = Set.univ := by simp [primary]

theorem primary_source : (primary hv U).source = {⟨v, by simp [hv]⟩}ᶜ := by
  simp [primary]

theorem secondary_target : (secondary hv U).target = Set.univ := by
  simp [secondary, primary]

theorem secondary_source : (secondary hv U).source = {(-⟨v, by simp [hv]⟩ : sphere (0 : E) 1)}ᶜ := by
  rw [secondary, OpenPartialHomeomorph.trans_source, primary_source]
  ext x
  simp only [Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_preimage, mem_compl_iff,
    mem_singleton_iff]
  change (-x ≠ _) ↔ x ≠ -_
  exact not_congr neg_eq_iff_eq_neg

theorem secondary_apply (x : sphere (0 : E) 1) :
    secondary hv U x = primary hv U (-x) := rfl

theorem secondary_symm_apply (z : F) :
    (secondary hv U).symm z = -((primary hv U).symm z) := rfl

theorem secondary_primary_symm {z : F} (hz : z ≠ 0) :
    secondary hv U ((primary hv U).symm z) = -inversion 0 2 z := by
  have hz' : U.symm z ≠ 0 := by simpa using hz
  change U (stereographic hv (-((stereographic hv).symm (U.symm z)))) = _
  rw [stereo_antipode hv hz', map_neg, map_inversion, U.apply_symm_apply]

theorem primary_secondary_symm {z : F} (hz : z ≠ 0) :
    primary hv U ((secondary hv U).symm z) = -inversion 0 2 z :=
  secondary_primary_symm hv U hz

end
end NeckStereo

namespace NeckStereo
noncomputable section

variable {A : Type*} [TopologicalSpace A]

def withinBall (c : OpenPartialHomeomorph A (Model 3)) :
    OpenPartialHomeomorph A (Model 3) :=
  ((c.symm).restrOpen (ball 0 3) isOpen_ball).symm

theorem withinBall_apply (c : OpenPartialHomeomorph A (Model 3)) (x : A) :
    withinBall c x = c x := rfl

theorem withinBall_symm_apply (c : OpenPartialHomeomorph A (Model 3)) (z : Model 3) :
    (withinBall c).symm z = c.symm z := rfl

theorem withinBall_target (c : OpenPartialHomeomorph A (Model 3)) :
    (withinBall c).target = c.target ∩ ball 0 3 := rfl

theorem withinBall_source (c : OpenPartialHomeomorph A (Model 3)) :
    (withinBall c).source = c.source ∩ c ⁻¹' ball 0 3 := rfl

theorem withinBall_mem_source {c : OpenPartialHomeomorph A (Model 3)} {x : A}
    (hx : x ∈ c.source) (hn : ‖c x‖ < 3) : x ∈ (withinBall c).source :=
  ⟨hx, by simpa [mem_ball, dist_zero_right] using hn⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (p : sphere (0 : E) 1)
variable (U : (ℝ ∙ (p : E))ᗮ ≃ₗᵢ[ℝ] Model 3)

theorem primary_antipode : primary (norm_eq_of_mem_sphere p) U (-p) = 0 := by
  change U (stereographic (norm_eq_of_mem_sphere p) (-p)) = 0
  rw [stereographic_apply_neg, map_zero]

theorem coord_ne_of_both {x : sphere (0 : E) 1}
    (h₁ : x ∈ (primary (norm_eq_of_mem_sphere p) U).source)
    (h₂ : x ∈ (secondary (norm_eq_of_mem_sphere p) U).source) :
    primary (norm_eq_of_mem_sphere p) U x ≠ 0 := by
  have hn : p ≠ -p := ne_neg_of_mem_unit_sphere ℝ p
  have hm : -p ∈ (primary (norm_eq_of_mem_sphere p) U).source := by
    rw [primary_source]
    exact hn.symm
  intro h
  have hx := (primary (norm_eq_of_mem_sphere p) U).injOn h₁ hm (h.trans (primary_antipode p U).symm)
  rw [hx, secondary_source, mem_compl_iff, mem_singleton_iff] at h₂
  exact h₂ (show -p = -p from rfl)

theorem restricted_cover (x : sphere (0 : E) 1) :
    x ∈ (withinBall (primary (norm_eq_of_mem_sphere p) U)).source ∨
    x ∈ (withinBall (secondary (norm_eq_of_mem_sphere p) U)).source := by
  let e := primary (norm_eq_of_mem_sphere p) U
  let f := secondary (norm_eq_of_mem_sphere p) U
  have hn : p ≠ -p := ne_neg_of_mem_unit_sphere ℝ p
  by_cases hx : x = p
  · subst x
    right
    apply withinBall_mem_source
    · rw [secondary_source]
      exact hn
    · rw [secondary_apply, primary_antipode, norm_zero]
      norm_num
  have he : x ∈ e.source := by simpa [e, primary_source] using hx
  by_cases hr : ‖e x‖ < 3
  · exact Or.inl (withinBall_mem_source he hr)
  right
  have hf : x ∈ f.source := by
    dsimp [f]
    rw [secondary_source]
    intro hx
    exact hr (by simpa [e, mem_singleton_iff.mp hx, primary_antipode])
  apply withinBall_mem_source hf
  have hq : f x = -inversion 0 2 (e x) := by
    have h := secondary_primary_symm (norm_eq_of_mem_sphere p) U (coord_ne_of_both p U he hf)
    change f (e.symm (e x)) = _ at h
    rwa [e.left_inv he] at h
  rw [hq, norm_neg, show ‖inversion (0 : Model 3) 2 (e x)‖ = (2 : ℝ) ^ 2 / ‖e x‖ by
    simpa only [dist_zero_right] using dist_inversion_center (0 : Model 3) (e x) (2 : ℝ)]
  exact (div_lt_iff₀ (by linarith : 0 < ‖e x‖)).mpr (by norm_num; linarith)

end
end NeckStereo

namespace NeckCollar
noncomputable section

def baseCutoff : ContDiffBump (0 : Model 3) :=
  ⟨1, 5 / 4, by norm_num, by norm_num⟩

def baseFactor (z : Model 3) : ℝ :=
  1 + (1 - baseCutoff z) * (2 / ‖z‖) ^ 2

theorem baseFactor_near {z : Model 3} (hz : ‖z‖ ≤ 1) : baseFactor z = 1 := by
  have h : z ∈ closedBall 0 baseCutoff.rIn := by simpa [mem_closedBall, dist_zero_right, baseCutoff]
  rw [baseFactor, baseCutoff.one_of_mem_closedBall h]
  ring

theorem baseFactor_far {z : Model 3} (hz : 5 / 4 ≤ ‖z‖) : baseFactor z = rawFactor 2 z := by
  have h : baseCutoff.rOut ≤ dist z 0 := by simpa [dist_zero_right, baseCutoff]
  rw [baseFactor, baseCutoff.zero_of_le_dist h, sub_zero, one_mul]
  rfl

theorem rawFactor_smooth (a : ℝ) : ContDiffOn ℝ ∞ (rawFactor a) ({0}ᶜ : Set (Model 3)) := by
  apply contDiffOn_const.add
  refine (contDiffOn_const.div (contDiffOn_id.norm ℝ (by simp)) ?_).pow 2
  exact fun z hz => norm_ne_zero_iff.mpr hz

theorem baseFactor_smooth : ContDiff ℝ ∞ baseFactor := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (mem_ball_self (show (0 : ℝ) < 1 by norm_num) : (0 : Model 3) ∈ ball 0 1)] with z hz
    exact baseFactor_near (by simpa only [dist_zero_right] using (show dist z 0 < (1 : ℝ) from hz).le)
  · have h : ContDiffOn ℝ ∞ baseFactor ({0}ᶜ : Set (Model 3)) := by
      apply contDiffOn_const.add
      apply (contDiffOn_const.sub baseCutoff.contDiff.contDiffOn).mul
      refine (contDiffOn_const.div (contDiffOn_id.norm ℝ (by simp)) ?_).pow 2
      exact fun z hz => norm_ne_zero_iff.mpr hz
    exact h.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)

theorem baseFactor_bounds (z : Model 3) : 1 ≤ baseFactor z ∧ baseFactor z ≤ 5 := by
  by_cases h : ‖z‖ ≤ 1
  · rw [baseFactor_near h]
    norm_num
  have hc : 0 ≤ 1 - baseCutoff z := sub_nonneg.mpr baseCutoff.le_one
  have hc' : 1 - baseCutoff z ≤ 1 := sub_le_self _ baseCutoff.nonneg
  have hn : 0 < ‖z‖ := by linarith
  have hd : 2 / ‖z‖ ≤ (2 : ℝ) := (div_le_iff₀ hn).2 (by linarith)
  have hd' : 0 ≤ (2 : ℝ) / ‖z‖ := by positivity
  have hs := pow_le_pow_left₀ hd' hd 2
  unfold baseFactor
  refine ⟨le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _)), ?_⟩
  nlinarith only [mul_le_mul hc' hs (sq_nonneg ((2 : ℝ) / ‖z‖)) (by norm_num : (0 : ℝ) ≤ 1)]

theorem rawFactor_pos (a : ℝ) (z : Model 3) : 0 < rawFactor a z :=
  zero_lt_one.trans_le (le_add_of_nonneg_right (sq_nonneg _))

end
end NeckCollar

namespace NeckStereo
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (p : sphere (0 : E) 1)
variable (U : (ℝ ∙ (p : E))ᗮ ≃ₗᵢ[ℝ] Model 3)

def pairChart (i : Bool) : OpenPartialHomeomorph (sphere (0 : E) 1) (Model 3) :=
  withinBall (if i then primary (norm_eq_of_mem_sphere p) U
    else secondary (norm_eq_of_mem_sphere p) U)

theorem pairChart_target (i : Bool) : (pairChart p U i).target = ball 0 3 := by
  cases i <;> simp [pairChart, withinBall_target, primary_target, secondary_target]

theorem pairChart_trans_ne (i : Bool) {z : Model 3}
    (hz : z ∈ ((pairChart p U i).symm.trans (pairChart p U (!i))).source) : z ≠ 0 := by
  let x := (pairChart p U i).symm z
  have hx₁ : x ∈ (pairChart p U i).source := (pairChart p U i).map_target hz.1
  have hx₂ : x ∈ (pairChart p U (!i)).source := hz.2
  have heq : pairChart p U i x = z := (pairChart p U i).right_inv hz.1
  rw [← heq]
  cases i
  · have h₁ : -x ∈ (primary (norm_eq_of_mem_sphere p) U).source := by
      have hh : x ∈ (secondary (norm_eq_of_mem_sphere p) U).source := hx₁.1
      exact hh.2
    have h₂ : -x ∈ (secondary (norm_eq_of_mem_sphere p) U).source := by
      have hp' : x ∈ (primary (norm_eq_of_mem_sphere p) U).source := hx₂.1
      have hp : x ≠ p := by simpa [primary_source] using hp'
      rw [secondary_source, mem_compl_iff, mem_singleton_iff]
      exact fun h => hp (neg_injective h)
    exact coord_ne_of_both p U h₁ h₂
  · exact coord_ne_of_both p U hx₁.1 hx₂.1

theorem pairChart_trans_formula (i : Bool) :
    Set.EqOn (pairChart p U (!i) ∘ (pairChart p U i).symm)
      (fun z => -inversion 0 2 z)
      ((pairChart p U i).symm.trans (pairChart p U (!i))).source := by
  intro z hz
  have hz0 := pairChart_trans_ne p U i hz
  cases i
  · exact primary_secondary_symm _ U hz0
  · exact secondary_primary_symm _ U hz0

theorem pairChart_trans_bounds (i : Bool) {z : Model 3}
    (hz : z ∈ ((pairChart p U i).symm.trans (pairChart p U (!i))).source) :
    4 / 3 < ‖z‖ ∧ 4 / 3 < ‖-inversion (0 : Model 3) 2 z‖ := by
  let w := -inversion (0 : Model 3) 2 z
  have hz' : z ∈ (pairChart p U i).target := hz.1
  have hw : w ∈ (pairChart p U (!i)).target := by
    have hh := pairChart_trans_formula p U i hz
    change (pairChart p U (!i)) ((pairChart p U i).symm z) = w at hh
    rw [← hh]
    exact (pairChart p U (!i)).map_source hz.2
  rw [pairChart_target] at hz' hw
  have hz₃ : ‖z‖ < 3 := by simpa only [mem_ball, dist_zero_right] using hz'
  have hw₃ : ‖w‖ < 3 := by simpa only [mem_ball, dist_zero_right] using hw
  have hn := pairChart_trans_ne p U i hz
  have hn' : 0 < ‖z‖ := norm_pos_iff.mpr hn
  have heq : ‖w‖ = (4 : ℝ) / ‖z‖ := by
    dsimp [w]
    rw [norm_neg, NeckCollar.inversion_norm]
    norm_num
  constructor
  · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).2
    rw [heq] at hw₃
    have := (div_lt_iff₀ hn').1 hw₃
    linarith
  · rw [heq]
    apply (lt_div_iff₀ hn').2
    linarith

end
end NeckStereo

namespace NeckStereo
noncomputable section
open NeckMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (p : sphere (0 : E) 1)
variable (U : (ℝ ∙ (p : E))ᗮ ≃ₗᵢ[ℝ] Model 3)

theorem pairChart_smooth (i j : Bool) :
    let T := (pairChart p U i).symm.trans (pairChart p U j)
    ContDiffOn ℝ ∞ T T.source := by
  dsimp only
  by_cases h : i = j
  · subst j
    apply contDiff_id.contDiffOn.congr
    exact fun z hz => (pairChart p U i).right_inv hz.1
  have h' : j = !i := by cases i <;> cases j <;> simp_all
  subst j
  apply ((NeckCollar.inversion_smooth 2).neg.mono (fun z hz => pairChart_trans_ne p U i hz)).congr
  exact pairChart_trans_formula p U i

theorem pairChart_weighted (u : Bool → Model 3 → ℝ)
    (hu : ∀ i z, 5 / 4 ≤ ‖z‖ → u i z = NeckCollar.rawFactor 2 z) (i j : Bool) :
    WeightedTransition (pairChart p U i) (pairChart p U j) (u i) (u j) := by
  by_cases h : i = j
  · subst j
    exact WeightedTransition.self _ _
  have h' : j = !i := by cases i <;> cases j <;> simp_all
  subst j
  let e := pairChart p U i
  let f := pairChart p U (!i)
  intro z hz v
  have heq := pairChart_trans_formula p U i
  have hn := pairChart_trans_ne p U i hz
  obtain ⟨hr, ht⟩ := pairChart_trans_bounds p U i hz
  change u (!i) ((f ∘ e.symm) z) * ‖fderiv ℝ (f ∘ e.symm) z v‖ = u i z * ‖v‖
  rw [transition_deriv_congr heq hz, heq hz, hu _ _ (by linarith only [ht]), hu _ _ (by linarith only [hr])]
  have hd := (hasFDerivAt_inversion (R := 2) hn).neg.fderiv
  change fderiv ℝ (fun t => -inversion 0 2 t) z = _ at hd
  rw [hd, ← (hasFDerivAt_inversion (R := 2) hn).fderiv, ContinuousLinearMap.neg_apply, norm_neg]
  simp only [NeckCollar.rawFactor, norm_neg]
  exact NeckCollar.inversion_preserves_weighted_norm 2 (by norm_num) hn v

end
end NeckStereo

namespace NeckDouble
noncomputable section
open NeckMetric

variable {Y J L : Type*} [MetricSpace Y] (S : Set Y) [Nonempty S] [CompactSpace Y]
variable (hS : IsClosed S) {a : ℝ} (ha : 0 < a)
variable (e : J → OpenPartialHomeomorph Y (Model 3)) (C : L → Collar S a)
variable (he : ∀ j, (e j).source ⊆ Sᶜ)
variable (hecov : ∀ y ∉ S, ∃ j, y ∈ (e j).source)
variable (hCcov : ∀ y ∈ S, ∃ l, y ∈ (C l).partialChart.source)
variable (hee : ∀ i j, ContDiffOn ℝ ∞ ((e i).symm.trans (e j)) ((e i).symm.trans (e j)).source)
variable (hCC : Pairwise (fun i j => Disjoint (C i).partialChart.source (C j).partialChart.source))
variable (heC : ∀ j l, ∃ c : Model 3, ∀ y ∈ (e j).source ∩ (C l).partialChart.source,
  (C l).coords y = e j y - c)
variable (u : J → Model 3 → ℝ)

def doubleConformalMetric
    (hs : ∀ i, ContDiffOn ℝ ∞ (u i) (e i).target)
    (hp : ∀ i z, z ∈ (e i).target → 0 < u i z)
    (hww : ∀ i j, WeightedTransition (e i) (e j) (u i) (u j))
    (huC : ∀ j l, ∀ y ∈ (e j).source ∩ (C l).partialChart.source,
      u j (e j y) = NeckCollar.rawFactor a ((C l).coords y)) :
    letI := chartsOfCover (doubleCharts S hS ha e C he)
      (doubleCharts_cover S hS ha e C he hecov hCcov)
    letI := doubleManifold S hS ha e C he hecov hCcov hee hCC heC
    ContMDiffRiemannianMetric 𝓘(ℝ, Model 3) ∞ (Model 3)
      (fun x : Double S => TangentSpace 𝓘(ℝ, Model 3) x) := by
  let c := doubleCharts S hS ha e C he
  let cov := doubleCharts_cover S hS ha e C he hecov hCcov
  letI := chartsOfCover c cov
  letI := doubleManifold S hS ha e C he hecov hCcov hee hCC heC
  let w := doubleWeights (L := L) (a := a) u
  refine conformalMetric c (fun x => Classical.choose (cov x)) (fun _ => rfl) w ?_ ?_ ?_
  · rintro (⟨s, i⟩ | l)
    · exact hs i
    · apply (NeckCollar.rawFactor_smooth a).mono
      intro z hz
      change a / 2 < ‖z‖ ∧ ‖z‖ < 2 * a at hz
      exact norm_pos_iff.mp ((by positivity : 0 < a / 2).trans hz.1)
  · rintro (⟨s, i⟩ | l) z hz
    · exact hp i z hz
    · exact NeckCollar.rawFactor_pos a z
  · intro i j y hi hj v
    have hh := doubleCharts_weighted S hS ha e C he u hee hww hCC heC huC i j
      (c i y) (transition_mem hi hj) v
    rwa [(c i).left_inv hi] at hh

end
end NeckDouble

namespace NeckPunctures.Configuration
noncomputable section
open NeckMetric

variable {Z J : Type*} [MetricSpace Z] [CompactSpace Z] [Fintype J] [Nonempty J]
variable (P : Configuration Z J)

theorem interiorChart_trans_weighted (e f : OpenPartialHomeomorph Z (Model 3))
    {U V : Set Z} (hU : IsOpen U) (hV : IsOpen V)
    (hUA : U ⊆ (P.holes P.radius)ᶜ) (hVA : V ⊆ (P.holes P.radius)ᶜ)
    {u w : Model 3 → ℝ} (hd : WeightedTransition e f u w) :
    WeightedTransition (P.interiorChart e hU hUA) (P.interiorChart f hV hVA) u w := by
  let E := P.interiorChart e hU hUA
  let F := P.interiorChart f hV hVA
  have heq : EqOn (F ∘ E.symm) (f ∘ e.symm) (E.symm.trans F).source := by
    intro z hz
    change f (P.interiorBackward e z).val = f (e.symm z)
    rw [P.interiorBackward_eq e (hUA hz.1.2)]
  intro z hz v
  have ht : z ∈ (e.symm.trans f).source := by
    refine ⟨hz.1.1, ?_⟩
    have hf : (P.interiorBackward e z).val ∈ f.source := hz.2.1
    change e.symm z ∈ f.source
    rwa [P.interiorBackward_eq e (hUA hz.1.2)] at hf
  change w ((F ∘ E.symm) z) * _ = _
  rw [transition_deriv_congr heq hz, heq hz]
  exact hd z ht v

theorem baseCharts_cover_pair (e : OpenPartialHomeomorph Z (Model 3))
    (he : ∀ x, x ∈ P.chart.source ∨ x ∈ e.source) (x : P.Sheet) (hx : x ∉ P.seam) :
    ∃ i, x ∈ (P.baseCharts (fun _ : Unit => e) i).source := by
  rcases he x.val with h | h
  · exact ⟨none, h, hx⟩
  · by_cases ht : x.val ∈ P.closedHoles (2 * P.radius)
    · obtain ⟨j, y, hy, hxy⟩ := mem_iUnion.mp ht
      exact ⟨none, hxy ▸ P.chart.map_target (P.in_target j hy), hx⟩
    · exact ⟨some (), h, ht⟩

end
end NeckPunctures.Configuration

open Manifold Bundle

section RiemannianGluing

variable {M : Type*} [MetricSpace M] [ChartedSpace (Model 3) M]
  [IsManifold 𝓘(ℝ, Model 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model 3) x)]
  [IsRiemannianManifold 𝓘(ℝ, Model 3) M]

theorem path_meets_common_closed {M : Type*} [TopologicalSpace M] {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = univ) {γ : ℝ → M}
    (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 ∈ A) (h1 : γ 1 ∈ B) :
    ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ A ∩ B := by
  by_contra! h
  have hs : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image _ hγ
  have hdis : Disjoint Aᶜ Bᶜ := by rw [disjoint_iff_inter_eq_empty, ← compl_union, hcov, compl_univ]
  have hsub : γ '' Icc 0 1 ⊆ Aᶜ ∪ Bᶜ := by
    rintro z ⟨t, ht, rfl⟩
    exact not_and_or.mp (h t ht)
  rcases hs.subset_or_subset hA.isOpen_compl hB.isOpen_compl hdis hsub with ha | hb
  · exact ha (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)) h0
  · exact hb (mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one)) h1

theorem riemannian_cross_iInf {A B : Set M} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : A ∪ B = univ) [Nonempty (A ∩ B : Set M)] {x y : M} (hx : x ∈ A) (hy : y ∈ B) :
    dist x y = ⨅ z : (A ∩ B : Set M), dist x z.val + dist y z.val := by
  let D := ⨅ z : (A ∩ B : Set M), dist x z.val + dist y z.val
  refine le_antisymm (le_ciInf fun z => ?_) ?_
  · simpa only [dist_comm y z.val] using dist_triangle x z.val y
  · apply le_of_forall_gt
    intro r hr
    have hr' : riemannianEDist 𝓘(ℝ, Model 3) x y < ENNReal.ofReal r := by
      rw [← IsRiemannianManifold.out, edist_dist, ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hr)]
      simpa only [max_eq_left dist_nonneg] using hr
    obtain ⟨γ, hγ0, hγ1, hγ, hl⟩ := exists_lt_of_riemannianEDist_lt hr'
    obtain ⟨t, ht, hts⟩ := path_meets_common_closed hA hB hcov hγ.continuousOn
      (hγ0 ▸ hx) (hγ1 ▸ hy)
    have h0 := riemannianEDist_le_pathELength (I := 𝓘(ℝ, Model 3))
      (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hγ0 rfl ht.1
    have h1 := riemannianEDist_le_pathELength (I := 𝓘(ℝ, Model 3))
      (hγ.mono (Icc_subset_Icc ht.1 le_rfl)) rfl hγ1 ht.2
    have hp : edist x (γ t) + edist (γ t) y < ENNReal.ofReal r := by
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Model 3)),
        IsRiemannianManifold.out (I := 𝓘(ℝ, Model 3))]
      exact (add_le_add h0 h1).trans_lt ((pathELength_add ht.1 ht.2).trans_lt hl)
    have hp' : dist x (γ t) + dist (γ t) y < r := by
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
        ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hr)] at hp
      simpa only [max_eq_left (add_nonneg dist_nonneg dist_nonneg)] using hp
    refine (ciInf_le ⟨0, forall_mem_range.2 (fun z : ↥(A ∩ B : Set M) => add_nonneg (dist_nonneg (x := x) (y := z.val)) (dist_nonneg (x := y) (y := z.val)))⟩
      (⟨γ t, hts⟩ : ↥(A ∩ B : Set M))).trans_lt ?_
    simpa only [dist_comm y (γ t)] using hp'

theorem riemannian_dist_map_le (f : M → M)
    (hf : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) 1 f)
    (hn : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, Model 3) x),
      ‖mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) f x v‖ ≤ ‖v‖) (x y : M) :
    edist (f x) (f y) ≤ edist x y := by
  simp only [IsRiemannianManifold.out (I := 𝓘(ℝ, Model 3))]
  apply le_of_forall_gt
  intro r hr
  obtain ⟨γ, hx, hy, hγ, hl, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  have hg : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 3) 1 (f ∘ γ) (Icc 0 1) :=
    (hf.comp hγ).contMDiffOn
  refine (riemannianEDist_le_pathELength hg (by simp [hx]) (by simp [hy]) zero_le_one).trans_lt ?_
  refine lt_of_le_of_lt ?_ hl
  simp only [pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_mono
  intro t
  dsimp only
  rw [mfderiv_comp t (hf.mdifferentiable one_ne_zero _) (hγ.mdifferentiable one_ne_zero _),
    ContinuousLinearMap.comp_apply]
  exact ENNReal.coe_le_coe.mpr (hn _ _)

theorem riemannian_involutive_isometry (f : M → M) (hi : Function.Involutive f)
    (hf : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) 1 f)
    (hn : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, Model 3) x),
      ‖mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) f x v‖ ≤ ‖v‖) :
    Isometry f := by
  intro x y
  have h := riemannian_dist_map_le f hf hn
  exact le_antisymm (h x y) (by simpa only [hi x, hi y] using h (f x) (f y))

end RiemannianGluing

theorem finite_edist_of_preconnected {M : Type*} [EMetricSpace M] [PreconnectedSpace M]
    (x y : M) : edist x y ≠ ⊤ := by
  let S := {z : M | edist x z ≠ ⊤}
  have close (u v : M) (h : v ∈ eball u 1) : edist u v ≠ ⊤ :=
    by
      have hv : edist v u < 1 := h
      rw [edist_comm] at hv
      exact hv.ne_top
  have ho : IsOpen S := EMetric.isOpen_iff.mpr fun u hu =>
    ⟨1, by norm_num, fun v hv =>
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu, close u v hv⟩) (edist_triangle x u v)⟩
  have hc : IsOpen Sᶜ := EMetric.isOpen_iff.mpr fun u hu =>
    ⟨1, by norm_num, fun v hv hv' => hu
      (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hv', (edist_comm u v) ▸ close u v hv⟩)
        (edist_triangle x v u))⟩
  have hS := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc, ho⟩
    (show S.Nonempty from ⟨x, by simp [S]⟩)
  change y ∈ S
  rw [hS]
  exact mem_univ y

namespace RiemannianGluing

noncomputable section

variable {M : Type*} [MetricSpace M] [ChartedSpace (Model 3) M]
  [IsManifold 𝓘(ℝ, Model 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model 3) x)]
  [IsRiemannianManifold 𝓘(ℝ, Model 3) M]

variable (A B : Set M) [Nonempty (A ∩ B : Set M)]

abbrev boundaryOn : Set A := Subtype.val ⁻¹' B

def boundaryEquiv : boundaryOn A B ≃ ↥(A ∩ B : Set M) where
  toFun z := ⟨z.val.val, z.val.property, z.property⟩
  invFun z := ⟨⟨z.val, z.property.1⟩, z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance boundaryOn_nonempty : Nonempty (boundaryOn A B) :=
  ⟨(boundaryEquiv A B).symm (Classical.choice inferInstance)⟩

theorem dist_double_to_ambient (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (τ : M → M) (hτ : Isometry τ) (hm : MapsTo τ A B)
    (hf : ∀ z ∈ A ∩ B, τ z = z) (x y : Sum A A) :
    dist (Sum.elim Subtype.val (τ ∘ Subtype.val) x)
      (Sum.elim Subtype.val (τ ∘ Subtype.val) y) =
    @dist (NeckDouble.Double (boundaryOn A B)) inferInstance (Quotient.mk _ x) (Quotient.mk _ y) := by
  have hcross (x y : A) :
      dist x.val (τ y.val) =
        dist (NeckDouble.left (boundaryOn A B) x) (NeckDouble.right (boundaryOn A B) y) := by
    rw [riemannian_cross_iInf hA hB hcover x.property (hm y.property)]
    change (⨅ z : ↥(A ∩ B : Set M), dist x.val z.val + dist (τ y.val) z.val) =
      (⨅ z : boundaryOn A B, dist x z.val + dist y z.val) + 0
    simp only [add_zero]
    symm
    refine (boundaryEquiv A B).iInf_congr ?_
    intro z
    have hz : z.val.val ∈ A ∩ B := ⟨z.val.property, z.property⟩
    change dist x.val z.val.val + dist (τ y.val) z.val.val =
      dist x.val z.val.val + dist y.val z.val.val
    have h := hτ.dist_eq y.val z.val.val
    rw [hf _ hz] at h
    rw [h]
  rcases x with x | x <;> rcases y with y | y
  · exact ((NeckDouble.left_isometry (boundaryOn A B)).dist_eq x y).symm
  · exact hcross x y
  · exact (dist_comm _ _).trans ((hcross y x).trans (dist_comm _ _))
  · exact (hτ.dist_eq x.val y.val).trans
      ((NeckDouble.right_isometry (boundaryOn A B)).dist_eq x y).symm

def toAmbient (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (τ : M → M) (hτ : Isometry τ) (hm : MapsTo τ A B) (hf : ∀ z ∈ A ∩ B, τ z = z) :
    NeckDouble.Double (boundaryOn A B) → M :=
  Quotient.lift (Sum.elim Subtype.val (τ ∘ Subtype.val)) fun x y h => by
    have he : (Quotient.mk _ x : NeckDouble.Double (boundaryOn A B)) =
      Quotient.mk _ y := Quotient.sound h
    apply dist_eq_zero.mp
    rw [dist_double_to_ambient A B hA hB hcover τ hτ hm hf, he]
    exact @dist_self (NeckDouble.Double (boundaryOn A B)) inferInstance (Quotient.mk _ y)

theorem toAmbient_isometry (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (τ : M → M) (hτ : Isometry τ) (hm : MapsTo τ A B) (hf : ∀ z ∈ A ∩ B, τ z = z) :
    Isometry (toAmbient A B hA hB hcover τ hτ hm hf) := by
  apply Isometry.of_dist_eq
  intro x y
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  obtain ⟨y, rfl⟩ := Quotient.exists_rep y
  exact dist_double_to_ambient A B hA hB hcover τ hτ hm hf x y

def ambientDouble (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (τ : M → M) (hτ : Isometry τ) (hm : MapsTo τ A B) (hf : ∀ z ∈ A ∩ B, τ z = z)
    (hB' : B ⊆ τ '' A) : NeckDouble.Double (boundaryOn A B) ≃ᵢ M := by
  let f := toAmbient A B hA hB hcover τ hτ hm hf
  have hi := toAmbient_isometry A B hA hB hcover τ hτ hm hf
  have hs : Function.Surjective f := by
    intro x
    have h : x ∈ A ∪ B := hcover.symm ▸ mem_univ x
    rcases h with h | h
    · exact ⟨NeckDouble.left (boundaryOn A B) ⟨x, h⟩, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hB' h
      exact ⟨NeckDouble.right (boundaryOn A B) ⟨y, hy⟩, rfl⟩
  exact ⟨Equiv.ofBijective f ⟨hi.injective, hs⟩, hi⟩

end
end RiemannianGluing


namespace NeckExample
noncomputable section
open NeckMetric

local instance : Fact (Module.finrank ℝ AmbientModel.{u} = 3 + 1) := ⟨ambient_finrank⟩

set_option maxHeartbeats 1000000 in
def gridIsometry : (ℝ ∙ (pole.{u} : AmbientModel.{u}))ᗮ ≃ₗᵢ[ℝ] Model 3 :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere pole.{u})).repr

set_option maxHeartbeats 1000000 in
abbrev gridChart := NeckStereo.pairChart pole.{u} gridIsometry.{u}

set_option maxHeartbeats 1000000 in
theorem radius_le {n : ℕ} (hn : 2 ≤ n) : NeckGrid.holeRadius n ≤ 1 / 512 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold NeckGrid.holeRadius
  rw [← one_div, div_le_iff₀ (by positivity)]
  nlinarith only [pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) h 3]

set_option maxHeartbeats 1000000 in
theorem grid_norm {n : ℕ} (i : Fin 3 → Fin n) : ‖NeckGrid.position i‖ ≤ 7 / 8 := by
  have h (d : Fin 3) : (NeckGrid.position i d) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_le]
    exact ⟨(NeckGrid.coordinate_bounds i d).1, (NeckGrid.coordinate_bounds i d).2.le⟩
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun d _ => h d)
  rw [← EuclideanSpace.real_norm_sq_eq] at hs
  norm_num at hs
  nlinarith only [hs, norm_nonneg (NeckGrid.position i)]

set_option maxHeartbeats 1000000 in
theorem support_norm {n : ℕ} (hn : 2 ≤ n) (i : Fin 3 → Fin n) {z : Model 3}
    (hz : ‖z - NeckGrid.position i‖ ≤ 3 * NeckGrid.holeRadius n) : ‖z‖ < 1 := by
  have h := norm_add_le (z - NeckGrid.position i) (NeckGrid.position i)
  rw [sub_add_cancel] at h
  linarith only [h, grid_norm i, radius_le hn, hz]

set_option maxHeartbeats 1000000 in
def conformalGrid (n : ℕ) (hn : 2 ≤ n) : NeckPunctures.Configuration Ambient.{u} (Fin 3 → Fin n) where
  chart := gridChart.{u} true
  radius := (gridConfiguration.{u} n hn).radius
  radius_pos := (gridConfiguration.{u} n hn).radius_pos
  center := (gridConfiguration.{u} n hn).center
  separated := (gridConfiguration.{u} n hn).separated
  in_target i z hz := by
    rw [NeckStereo.pairChart_target, mem_ball, dist_zero_right]
    have hd := mem_closedBall.mp hz
    change dist z (NeckGrid.position i) ≤ 2 * NeckGrid.holeRadius n at hd
    rw [dist_eq_norm] at hd
    have h₀ := (gridConfiguration.{u} n hn).radius_pos
    change 0 < NeckGrid.holeRadius n at h₀
    exact (support_norm hn i (hd.trans (by linarith))).trans (by norm_num)

variable (n : ℕ) (hn : 2 ≤ n)
variable [Nonempty (Fin 3 → Fin n)]

set_option maxHeartbeats 1000000 in
abbrev Conf := conformalGrid.{u} n hn
set_option maxHeartbeats 1000000 in
abbrev gridInterior := (Conf.{u} n hn).baseCharts (fun _ : Unit => gridChart.{u} false)

set_option maxHeartbeats 1000000 in
theorem gridInterior_cover :
    ∀ y ∉ (Conf.{u} n hn).seam, ∃ i, y ∈ (gridInterior.{u} n hn i).source :=
  (Conf.{u} n hn).baseCharts_cover_pair _ (NeckStereo.restricted_cover pole.{u} gridIsometry.{u})

set_option maxHeartbeats 1000000 in
def gridWeight : Bool → Model 3 → ℝ
  | false => NeckCollar.baseFactor
  | true => fun z => NeckCollar.baseFactor z +
      ∑ j : Fin 3 → Fin n, (NeckCollar.factor (Conf.{u} n hn).radius (Conf.{u} n hn).radius_pos
        (z - (Conf.{u} n hn).center j) - 1)

set_option maxHeartbeats 1000000 in
def gridInteriorWeight : Option Unit → Model 3 → ℝ
  | none => gridWeight.{u} n hn true
  | some _ => gridWeight.{u} n hn false

set_option maxHeartbeats 1000000 in
theorem gridWeight_far (i : Bool) (z : Model 3) (hz : 5 / 4 ≤ ‖z‖) :
    gridWeight.{u} n hn i z = NeckCollar.rawFactor 2 z := by
  cases i
  · exact NeckCollar.baseFactor_far hz
  · simp only [gridWeight, NeckCollar.baseFactor_far hz, add_eq_left]
    apply Finset.sum_eq_zero
    intro j _
    rw [NeckCollar.factor_far, sub_self]
    apply le_of_not_gt
    intro h
    have hd : ‖z - NeckGrid.position j‖ ≤ 3 * NeckGrid.holeRadius n := h.le
    linarith only [support_norm hn j hd, hz]

set_option maxHeartbeats 1000000 in
theorem gridWeight_near (j : Fin 3 → Fin n) {z : Model 3}
    (hz : ‖z - (Conf.{u} n hn).center j‖ ≤ 2 * (Conf.{u} n hn).radius) :
    gridWeight.{u} n hn true z = NeckCollar.rawFactor (Conf.{u} n hn).radius (z - (Conf.{u} n hn).center j) := by
  let P := Conf.{u} n hn
  have h3 : ‖z - NeckGrid.position j‖ ≤ 3 * NeckGrid.holeRadius n :=
    hz.trans (by change 2 * P.radius ≤ 3 * P.radius; linarith [P.radius_pos])
  simp only [gridWeight, NeckCollar.baseFactor_near (support_norm hn j h3).le]
  rw [Finset.sum_eq_single j]
  · rw [NeckCollar.factor_near _ _ hz]
    ring
  · intro i _ hi
    rw [NeckCollar.factor_far, sub_self]
    change 3 * P.radius ≤ ‖z - P.center i‖
    rw [← dist_eq_norm]
    have hji := NeckGrid.separated_holes hn hi.symm
    change 32 * P.radius ≤ dist (P.center j) (P.center i) at hji
    have ht := dist_triangle (P.center j) z (P.center i)
    have hz' : dist (P.center j) z ≤ 2 * P.radius := by
      rw [dist_comm, dist_eq_norm]
      exact hz
    linarith only [hji, ht, hz', P.radius_pos]
  · simp

set_option maxHeartbeats 1000000 in
theorem gridWeight_smooth (i : Option Unit) :
    ContDiffOn ℝ ∞ (gridInteriorWeight.{u} n hn i) (gridInterior.{u} n hn i).target := by
  cases i with
  | some i => exact NeckCollar.baseFactor_smooth.contDiffOn
  | none =>
    let P := Conf.{u} n hn
    change ContDiffOn ℝ ∞ (gridWeight.{u} n hn true) (gridInterior.{u} n hn none).target
    unfold gridWeight
    apply NeckCollar.baseFactor_smooth.contDiffOn.add
    apply ContDiffOn.sum
    intro j _
    apply ContDiffOn.sub _ contDiffOn_const
    apply (NeckCollar.factor_smooth P.radius P.radius_pos).comp
      (contDiffOn_id.sub (contDiffOn_const (c := P.center j)))
    intro z hz
    have hy : (P.chart.symm z) ∈ (P.holes P.radius)ᶜ :=
      (compl_subset_compl.mpr (P.holes_subset_closedHoles le_rfl)) hz.2
    have hd := P.coord_ge (x := ⟨P.chart.symm z, hy⟩) (P.chart.map_target hz.1) j
    change P.radius ≤ ‖P.chart (P.chart.symm z) - P.center j‖ at hd
    rw [P.chart.right_inv hz.1] at hd
    exact norm_pos_iff.mp (P.radius_pos.trans_le hd)

set_option maxHeartbeats 1000000 in
theorem gridWeight_pos (i : Option Unit) (z : Model 3) :
    0 < gridInteriorWeight.{u} n hn i z := by
  have hb := (NeckCollar.baseFactor_bounds z).1
  cases i
  · change 0 < gridWeight.{u} n hn true z
    unfold gridWeight
    apply zero_lt_one.trans_le
    refine hb.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => ?_))
    unfold NeckCollar.factor
    have hcut : 0 ≤ NeckCollar.cutoff (Conf.{u} n hn).radius (Conf.{u} n hn).radius_pos
        (z - (Conf.{u} n hn).center j) :=
      (NeckCollar.cutoff (Conf.{u} n hn).radius (Conf.{u} n hn).radius_pos).nonneg
    linarith only [mul_nonneg hcut (sq_nonneg ((Conf.{u} n hn).radius / ‖z - (Conf.{u} n hn).center j‖))]
  · exact zero_lt_one.trans_le hb

set_option maxHeartbeats 1000000 in
theorem gridInterior_smooth (i j : Option Unit) :
    let T := (gridInterior.{u} n hn i).symm.trans (gridInterior.{u} n hn j)
    ContDiffOn ℝ ∞ T T.source := by
  let P := Conf.{u} n hn
  have h₁ := (P.closedHoles_closed (r := P.radius) (by linarith [P.radius_pos])).isOpen_compl
  have h₂ := (P.closedHoles_closed (r := 2 * P.radius) le_rfl).isOpen_compl
  have h₃ := compl_subset_compl.mpr (P.holes_subset_closedHoles le_rfl)
  have h₄ := compl_subset_compl.mpr
    (P.holes_subset_closedHoles (r := 2 * P.radius) (by linarith [P.radius_pos]))
  cases i <;> cases j
  · exact P.interiorChart_trans_smooth _ _ h₁ h₁ h₃ h₃ (NeckStereo.pairChart_smooth pole.{u} gridIsometry.{u} true true)
  · exact P.interiorChart_trans_smooth _ _ h₁ h₂ h₃ h₄ (NeckStereo.pairChart_smooth pole.{u} gridIsometry.{u} true false)
  · exact P.interiorChart_trans_smooth _ _ h₂ h₁ h₄ h₃ (NeckStereo.pairChart_smooth pole.{u} gridIsometry.{u} false true)
  · exact P.interiorChart_trans_smooth _ _ h₂ h₂ h₄ h₄ (NeckStereo.pairChart_smooth pole.{u} gridIsometry.{u} false false)

set_option maxHeartbeats 1000000 in
theorem gridInterior_weighted (i j : Option Unit) :
    WeightedTransition (gridInterior.{u} n hn i) (gridInterior.{u} n hn j)
      (gridInteriorWeight.{u} n hn i) (gridInteriorWeight.{u} n hn j) := by
  let P := Conf.{u} n hn
  have h₁ := (P.closedHoles_closed (r := P.radius) (by linarith [P.radius_pos])).isOpen_compl
  have h₂ := (P.closedHoles_closed (r := 2 * P.radius) le_rfl).isOpen_compl
  have h₃ := compl_subset_compl.mpr (P.holes_subset_closedHoles le_rfl)
  have h₄ := compl_subset_compl.mpr
    (P.holes_subset_closedHoles (r := 2 * P.radius) (by linarith [P.radius_pos]))
  have h := NeckStereo.pairChart_weighted pole.{u} gridIsometry.{u} _ (gridWeight_far.{u} n hn)
  cases i <;> cases j
  · exact P.interiorChart_trans_weighted _ _ h₁ h₁ h₃ h₃ (h true true)
  · exact P.interiorChart_trans_weighted _ _ h₁ h₂ h₃ h₄ (h true false)
  · exact P.interiorChart_trans_weighted _ _ h₂ h₁ h₄ h₃ (h false true)
  · exact P.interiorChart_trans_weighted _ _ h₂ h₂ h₄ h₄ (h false false)

set_option maxHeartbeats 1000000 in
theorem gridInterior_collarWeight (i : Option Unit) (j : Fin 3 → Fin n)
    (y : (Conf.{u} n hn).Sheet)
    (hy : y ∈ (gridInterior.{u} n hn i).source ∩ ((Conf.{u} n hn).collar j).partialChart.source) :
    gridInteriorWeight.{u} n hn i (gridInterior.{u} n hn i y) =
      NeckCollar.rawFactor (Conf.{u} n hn).radius (((Conf.{u} n hn).collar j).coords y) := by
  let P := Conf.{u} n hn
  cases i with
  | none =>
    change gridWeight.{u} n hn true (P.chart y.val) = _
    rw [show (P.collar j).coords y = P.chart y.val - P.center j from P.collarForward_eq hy.1.1]
    apply gridWeight_near.{u}
    rw [← dist_eq_norm]
    exact (show dist (P.chart y.val) (P.center j) < 2 * P.radius from hy.2.2).le
  | some i =>
    exfalso
    apply hy.1.2
    refine mem_iUnion.mpr ⟨j, P.chart y.val, ?_, P.chart.left_inv hy.2.1⟩
    exact ball_subset_closedBall hy.2.2

set_option maxHeartbeats 1000000 in
abbrev conformalDouble := letI := (Conf.{u} n hn).seam_nonempty; NeckDouble.Double (Conf.{u} n hn).seam

set_option maxHeartbeats 1000000 in
def conformalAtlas : ChartedSpace (Model 3) (conformalDouble.{u} n hn) :=
  let P := Conf.{u} n hn
  letI := P.seam_nonempty
  let e := gridInterior.{u} n hn
  let he := P.baseCharts_avoid_seam (fun _ : Unit => gridChart.{u} false)
  chartsOfCover (NeckDouble.doubleCharts _ P.seam_closed P.radius_pos e P.collar he)
    (NeckDouble.doubleCharts_cover _ P.seam_closed P.radius_pos e P.collar he
      (gridInterior_cover.{u} n hn) (fun _ => P.seam_covered))

set_option maxHeartbeats 1000000 in
theorem conformalSmooth :
    letI := conformalAtlas.{u} n hn
    IsManifold 𝓘(ℝ, Model 3) ∞ (conformalDouble.{u} n hn) :=
  let P := Conf.{u} n hn
  letI := P.seam_nonempty
  NeckDouble.doubleManifold _ P.seam_closed P.radius_pos (gridInterior.{u} n hn) P.collar
    (P.baseCharts_avoid_seam _) (gridInterior_cover.{u} n hn) (fun _ => P.seam_covered)
    (gridInterior_smooth.{u} n hn) P.collarSource_disjoint (P.baseCharts_collar_compat _)

set_option maxHeartbeats 1000000 in
def gridRiemannianMetric :
    letI := conformalAtlas.{u} n hn
    letI := conformalSmooth.{u} n hn
    ContMDiffRiemannianMetric 𝓘(ℝ, Model 3) ∞ (Model 3)
      (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
  let P := Conf.{u} n hn
  letI := P.seam_nonempty
  NeckDouble.doubleConformalMetric _ P.seam_closed P.radius_pos (gridInterior.{u} n hn) P.collar
    (P.baseCharts_avoid_seam _) (gridInterior_cover.{u} n hn) (fun _ => P.seam_covered)
    (gridInterior_smooth.{u} n hn) P.collarSource_disjoint (P.baseCharts_collar_compat _)
    (gridInteriorWeight.{u} n hn) (gridWeight_smooth.{u} n hn) (fun i z _ => gridWeight_pos.{u} n hn i z)
    (gridInterior_weighted.{u} n hn) (gridInterior_collarWeight.{u} n hn)

end
end NeckExample


namespace NeckMetric
noncomputable section

variable {M J : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

def euclideanNorm (v : E) : ℝ := ‖v‖

theorem mfderiv_coord_eq {c : OpenPartialHomeomorph M E} {x : M}
    (hc : c ∈ atlas E M) (hx : x ∈ c.source) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x = fderiv ℝ (c ∘ (chartAt E x).symm) (chartAt E x x) := by
  have hd := mdifferentiableAt_atlas (I := 𝓘(ℝ, E)) hc hx
  rw [hd.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

variable (c : J → OpenPartialHomeomorph M E) (choose : M → J)
  (hc : ∀ x, chartAt E x = c (choose x)) (weight : J → E → ℝ)
  (hs : ∀ i, ContDiffOn ℝ ∞ (weight i) (c i).target)
  (hp : ∀ i z, z ∈ (c i).target → 0 < weight i z)
  (hw : ∀ i j y, y ∈ (c i).source → y ∈ (c j).source → ∀ v : E,
    weight j (c j y) * ‖fderiv ℝ (c j ∘ (c i).symm) (c i y) v‖ =
      weight i (c i y) * ‖v‖)

set_option maxHeartbeats 1000000 in
theorem norm_conformal_chart {i : J} {x : M} (ha : c i ∈ atlas E M) (hx : x ∈ (c i).source)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    letI : RiemannianBundle (F : M → Type) := ⟨(conformalMetric c choose hc weight hs hp hw).toRiemannianMetric⟩
    ‖v‖ = weight i (c i x) * euclideanNorm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c i) x v) := by
  let g := conformalMetric c choose hc weight hs hp hw
  letI : RiemannianBundle (F : M → Type) := ⟨g.toRiemannianMetric⟩
  have hm : x ∈ (c (choose x)).source := hc x ▸ mem_chart_source E x
  have h := hw (choose x) i x hm hx v
  trans weight (choose x) (c (choose x) x) * euclideanNorm v
  swap
  · rw [mfderiv_coord_eq ha hx, hc x]
    exact h.symm
  apply (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (hp _ _ ((c _).map_source hm)).le
      (norm_nonneg _)) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [← real_inner_self_eq_norm_sq]
  change chartInner (conformalForms c choose weight) x v v = _
  rw [chartInner_apply, toCoords_self]
  let w : E := v
  change weight (choose x) (c (choose x) x) ^ 2 * ⟪w, w⟫ =
    (weight (choose x) (c (choose x) x) * ‖w‖) ^ 2
  rw [real_inner_self_eq_norm_sq, mul_pow]

end
end NeckMetric

namespace NeckMetric
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem contMDiffAt_of_coord {f : M → M} {x : M} {c d : OpenPartialHomeomorph M E}
    (hc : c ∈ atlas E M) (hd : d ∈ atlas E M) (hx : x ∈ c.source)
    (hmap : MapsTo f c.source d.source) (T : E → E) (hT : ContDiffAt ℝ 1 T (c x))
    (hEq : EqOn (d ∘ f) (T ∘ c) c.source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f x := by
  have h₁ := contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1) hc) hx
  have h₂ := contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1) hd) (d.map_source (hmap hx))
  have h₂' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 d.symm (T (c x)) := by
    have h := hEq hx
    change d (f x) = T (c x) at h
    rwa [← h]
  apply (h₂'.comp x (hT.contMDiffAt.comp x h₁)).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  change f y = d.symm (T (c y))
  rw [← show d (f y) = T (c y) from hEq hy, d.left_inv (hmap hy)]

theorem tangent_map_of_coord {f : M → M} {x : M} {c d : OpenPartialHomeomorph M E}
    (hc : c ∈ atlas E M) (hd : d ∈ atlas E M) (hx : x ∈ c.source)
    (hmap : MapsTo f c.source d.source) (T : E → E) (hT : ContDiffAt ℝ 1 T (c x))
    (hEq : EqOn (d ∘ f) (T ∘ c) c.source) (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) d (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v) =
      fderiv ℝ T (c x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x v) := by
  have hf := (contMDiffAt_of_coord hc hd hx hmap T hT hEq).mdifferentiableAt one_ne_zero
  have heq : d ∘ f =ᶠ[𝓝 x] T ∘ c :=
    Filter.eventuallyEq_of_mem (c.open_source.mem_nhds hx) (fun y hy => hEq hy)
  have he := heq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  rw [mfderiv_comp x (mdifferentiableAt_atlas hd (hmap hx)) hf,
    mfderiv_comp x (hT.contMDiffAt.mdifferentiableAt one_ne_zero) (mdifferentiableAt_atlas hc hx),
    mfderiv_eq_fderiv] at he
  exact DFunLike.congr_fun he v

end
end NeckMetric

namespace NeckDouble
noncomputable section

variable {Y : Type*} [MetricSpace Y] (S : Set Y) [Nonempty S] (hS : IsClosed S)

def swap : Double S → Double S :=
  Quotient.lift (Sum.elim (right S) (left S)) <| by
    intro x y h
    have he : (Quotient.mk _ x : Double S) = Quotient.mk _ y := Quotient.sound h
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg (right S) ((left_isometry S).injective he)
    · obtain ⟨rfl, hx⟩ := (left_eq_right_iff S hS).1 he
      exact (same_on_seam S hx).symm
    · obtain ⟨rfl, hx⟩ := (left_eq_right_iff S hS).1 he.symm
      exact same_on_seam S hx
    · exact congrArg (left S) ((right_isometry S).injective he)

@[simp] theorem swap_left (y : Y) : swap S hS (left S y) = right S y := rfl

@[simp] theorem swap_right (y : Y) : swap S hS (right S y) = left S y := rfl

theorem swap_involutive : Function.Involutive (swap S hS) := by
  intro z
  rcases cover S z with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rfl

theorem swap_fold (z : Double S) : fold S (swap S hS z) = fold S z := by
  rcases cover S z with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rfl

theorem swap_on_seam {z : Double S} (hz : z ∈ range (left S) ∩ range (right S)) :
    swap S hS z = z := by
  obtain ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩ := hz
  exact (same_on_seam S ((left_eq_right_iff S hS).1 hy.symm).2).symm

instance [PreconnectedSpace Y] : PreconnectedSpace (Double S) where
  isPreconnected_univ := by
    rw [← union_ranges S]
    let x : S := Classical.choice inferInstance
    apply IsPreconnected.union (x := left S x.val)
    · exact ⟨x.val, rfl⟩
    · exact ⟨x.val, (same_on_seam S x.property).symm⟩
    · exact isPreconnected_range (left_isometry S).continuous
    · exact isPreconnected_range (right_isometry S).continuous

variable [CompactSpace Y]

theorem swap_mem_lift (s : Bool) {e : OpenPartialHomeomorph Y (Model 3)}
    (he : e.source ⊆ Sᶜ) :
    MapsTo (swap S hS) (liftChart S hS s e he).source (liftChart S hS (!s) e he).source := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy, by cases s <;> rfl⟩

theorem swap_lift_formula (s : Bool) {e : OpenPartialHomeomorph Y (Model 3)}
    (he : e.source ⊆ Sᶜ) :
    EqOn (liftChart S hS (!s) e he ∘ swap S hS)
      (liftChart S hS s e he) (liftChart S hS s e he).source := by
  rintro _ ⟨y, hy, rfl⟩
  cases s <;> rfl

theorem swap_mem_collar {a : ℝ} (ha : 0 < a) (C : Collar S a) :
    MapsTo (swap S hS) (C.chart ha hS).source (C.chart ha hS).source := by
  intro z hz
  change fold S (swap S hS z) ∈ C.partialChart.source
  rwa [swap_fold]

theorem swap_collar_formula {a : ℝ} (ha : 0 < a) (C : Collar S a) :
    EqOn (C.chart ha hS ∘ swap S hS) (inversion 0 a ∘ C.chart ha hS) (C.chart ha hS).source := by
  intro z hz
  have hz' : fold S z ∈ C.partialChart.source := hz
  rcases cover S z with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · change C.forward (right S y) = inversion 0 a (C.forward (left S y))
    rw [C.forward_left, C.forward_right hS (show y ∈ C.partialChart.source from hz')]
  · change C.forward (left S y) = inversion 0 a (C.forward (right S y))
    rw [C.forward_left, C.forward_right hS (show y ∈ C.partialChart.source from hz'), inversion_inversion _ ha.ne']

end
end NeckDouble

namespace NeckDouble
noncomputable section
open NeckMetric

variable {Y J L : Type*} [MetricSpace Y] (S : Set Y) [Nonempty S] [CompactSpace Y]
variable (hS : IsClosed S) {a : ℝ} (ha : 0 < a)
variable (e : J → OpenPartialHomeomorph Y (Model 3)) (C : L → Collar S a)
variable (he : ∀ j, (e j).source ⊆ Sᶜ)
variable (hecov : ∀ y ∉ S, ∃ j, y ∈ (e j).source)
variable (hCcov : ∀ y ∈ S, ∃ l, y ∈ (C l).partialChart.source)
variable (hee : ∀ i j, ContDiffOn ℝ ∞ ((e i).symm.trans (e j)) ((e i).symm.trans (e j)).source)
variable (hCC : Pairwise (fun i j => Disjoint (C i).partialChart.source (C j).partialChart.source))
variable (heC : ∀ j l, ∃ c : Model 3, ∀ y ∈ (e j).source ∩ (C l).partialChart.source,
  (C l).coords y = e j y - c)
variable (u : J → Model 3 → ℝ)
variable (hs : ∀ i, ContDiffOn ℝ ∞ (u i) (e i).target)
variable (hp : ∀ i z, z ∈ (e i).target → 0 < u i z)
variable (hww : ∀ i j, WeightedTransition (e i) (e j) (u i) (u j))
variable (huC : ∀ j l, ∀ y ∈ (e j).source ∩ (C l).partialChart.source,
  u j (e j y) = NeckCollar.rawFactor a ((C l).coords y))

set_option maxHeartbeats 1000000 in
include hee hCC heC in
theorem norm_doubleChart (i : Bool × J ⊕ L) (z : Double S)
    (hz : z ∈ (doubleCharts S hS ha e C he i).source)
    (v : Model 3) :
    letI := chartsOfCover (doubleCharts S hS ha e C he)
      (doubleCharts_cover S hS ha e C he hecov hCcov)
    letI := doubleManifold S hS ha e C he hecov hCcov hee hCC heC
    letI : RiemannianBundle (fun x : Double S => TangentSpace 𝓘(ℝ, Model 3) x) := ⟨(doubleConformalMetric S hS ha e C he hecov hCcov hee hCC heC u hs hp hww huC).toRiemannianMetric⟩
    ‖(show TangentSpace 𝓘(ℝ, Model 3) z from v)‖ = doubleWeights (L := L) (a := a) u i (doubleCharts S hS ha e C he i z) *
      euclideanNorm (mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) (doubleCharts S hS ha e C he i) z v) := by
  letI := chartsOfCover (doubleCharts S hS ha e C he)
      (doubleCharts_cover S hS ha e C he hecov hCcov)
  letI := doubleManifold S hS ha e C he hecov hCcov hee hCC heC
  let c := doubleCharts S hS ha e C he
  let cov := doubleCharts_cover S hS ha e C he hecov hCcov
  exact norm_conformal_chart c (fun x => Classical.choose (cov x)) (fun _ => rfl)
    (doubleWeights (L := L) (a := a) u) (by
      rintro (⟨s, j⟩ | l)
      · exact hs j
      · apply (NeckCollar.rawFactor_smooth a).mono
        intro w hw
        change a / 2 < ‖w‖ ∧ ‖w‖ < 2 * a at hw
        exact norm_pos_iff.mp ((by positivity : 0 < a / 2).trans hw.1))
    (by
      rintro (⟨s, j⟩ | l) w hw
      · exact hp j w hw
      · exact NeckCollar.rawFactor_pos a w)
    (by
      intro i j y hi hj v
      have hh := doubleCharts_weighted S hS ha e C he u hee hww hCC heC huC i j
        (c i y) (transition_mem hi hj) v
      rwa [(c i).left_inv hi] at hh)
    (mem_range_self i) hz v

set_option maxHeartbeats 1000000 in
include hee hCC heC in
theorem swap_contMDiff :
    letI := chartsOfCover (doubleCharts S hS ha e C he)
      (doubleCharts_cover S hS ha e C he hecov hCcov)
    letI := doubleManifold S hS ha e C he hecov hCcov hee hCC heC
    ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) 1 (swap S hS) := by
  letI := chartsOfCover (doubleCharts S hS ha e C he)
      (doubleCharts_cover S hS ha e C he hecov hCcov)
  letI := doubleManifold S hS ha e C he hecov hCcov hee hCC heC
  let c := doubleCharts S hS ha e C he
  have ha' (j : Bool × J ⊕ L) : c j ∈ atlas (Model 3) (Double S) := mem_range_self j
  intro z
  obtain ⟨⟨s, i⟩ | l, hz⟩ := doubleCharts_cover S hS ha e C he hecov hCcov z
  · exact contMDiffAt_of_coord (ha' (Sum.inl (s, i))) (ha' (Sum.inl (!s, i))) hz
      (swap_mem_lift S hS s (he i)) id contDiffAt_id (swap_lift_formula S hS s (he i))
  · have ho : c (.inr l) z ≠ 0 := by
      have hm : c (.inr l) z ∈ annulus a := (c (.inr l)).map_source hz
      exact norm_pos_iff.mp ((by positivity : 0 < a / 2).trans hm.1)
    exact contMDiffAt_of_coord (ha' (.inr l)) (ha' (.inr l)) hz
      (swap_mem_collar S hS ha (C l)) (inversion 0 a)
      (((NeckCollar.inversion_smooth a).contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds ho)).of_le (by simp))
      (swap_collar_formula S hS ha (C l))

set_option maxHeartbeats 1000000 in
include hee hCC heC in
theorem swap_norm :
    letI := chartsOfCover (doubleCharts S hS ha e C he)
      (doubleCharts_cover S hS ha e C he hecov hCcov)
    letI := doubleManifold S hS ha e C he hecov hCcov hee hCC heC
    letI : RiemannianBundle (fun x : Double S => TangentSpace 𝓘(ℝ, Model 3) x) := ⟨(doubleConformalMetric S hS ha e C he hecov hCcov hee hCC heC u hs hp hww huC).toRiemannianMetric⟩
    ∀ (z : Double S) (v : TangentSpace 𝓘(ℝ, Model 3) z),
      ‖mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) (swap S hS) z v‖ = ‖v‖ := by
  letI := chartsOfCover (doubleCharts S hS ha e C he)
      (doubleCharts_cover S hS ha e C he hecov hCcov)
  letI := doubleManifold S hS ha e C he hecov hCcov hee hCC heC
  letI : RiemannianBundle (fun x : Double S => TangentSpace 𝓘(ℝ, Model 3) x) := ⟨(doubleConformalMetric S hS ha e C he hecov hCcov hee hCC heC u hs hp hww huC).toRiemannianMetric⟩
  let c := doubleCharts S hS ha e C he
  have ha' (j : Bool × J ⊕ L) : c j ∈ atlas (Model 3) (Double S) := mem_range_self j
  let normEq := norm_doubleChart S hS ha e C he hecov hCcov hee hCC heC u hs hp hww huC
  intro z v
  obtain ⟨⟨s, i⟩ | l, hz⟩ := doubleCharts_cover S hS ha e C he hecov hCcov z
  · have hmap := swap_mem_lift S hS s (he i)
    have heq := swap_lift_formula S hS s (he i)
    have hnorm := normEq (.inl (!s, i)) (swap S hS z) (hmap hz)
      (mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) (swap S hS) z v)
    dsimp only at hnorm
    rw [normEq (.inl (s, i)) z hz v, hnorm]
    have hT := tangent_map_of_coord (ha' (.inl (s, i))) (ha' (.inl (!s, i))) hz
      hmap id contDiffAt_id heq v
    rw [fderiv_id] at hT
    rw [hT]
    change u i (c (.inl (!s, i)) (swap S hS z)) * _ = u i (c (.inl (s, i)) z) * _
    rw [show c (.inl (!s, i)) (swap S hS z) = c (.inl (s, i)) z from heq hz]
    rfl
  · have ho : c (.inr l) z ≠ 0 := by
      have hm : c (.inr l) z ∈ annulus a := (c (.inr l)).map_source hz
      exact norm_pos_iff.mp ((by positivity : 0 < a / 2).trans hm.1)
    have hmap := swap_mem_collar S hS ha (C l)
    have heq := swap_collar_formula S hS ha (C l)
    have hnorm := normEq (.inr l) (swap S hS z) (hmap hz)
      (mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) (swap S hS) z v)
    dsimp only at hnorm
    rw [normEq (.inr l) z hz v, hnorm]
    have hT := tangent_map_of_coord (ha' (.inr l)) (ha' (.inr l)) hz hmap
      (inversion 0 a)
      (((NeckCollar.inversion_smooth a).contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds ho)).of_le (by simp))
      heq v
    rw [hT]
    change NeckCollar.rawFactor a (c (.inr l) (swap S hS z)) * _ = NeckCollar.rawFactor a (c (.inr l) z) * _
    rw [show c (.inr l) (swap S hS z) = inversion 0 a (c (.inr l) z) from heq hz]
    exact NeckCollar.inversion_preserves_weighted_norm a ha ho _

end
end NeckDouble

namespace NeckExample
noncomputable section

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

local instance : PreconnectedSpace Ambient.{u} :=
  isPreconnected_iff_preconnectedSpace.mp ((isPathConnected_sphere
    (show 1 < Module.rank ℝ AmbientModel.{u} by rw [← Module.finrank_eq_rank, ambient_finrank]; norm_num)
    (0 : AmbientModel.{u}) zero_le_one).isConnected.isPreconnected)

theorem gridSheet_preconnected : PreconnectedSpace (Conf.{u} n hn).Sheet :=
  isPreconnected_iff_preconnectedSpace.mp
    ((Conf.{u} n hn).preconnected_outside_open_holes (Conf.{u} n hn).radius_pos
      (by linarith [(Conf.{u} n hn).radius_pos]))

theorem gridSheet_interior_connected : IsConnected (Conf.{u} n hn).seamᶜ := by
  apply (Conf.{u} n hn).connected_sheet_interior (p := pole.{u})
  intro h
  have hp : pole.{u} ∈ (NeckStereo.primary (norm_eq_of_mem_sphere pole.{u}) gridIsometry.{u}).source := h.1
  rw [NeckStereo.primary_source] at hp
  exact hp (mem_singleton _)

set_option maxHeartbeats 1000000 in
abbrev gridLengthEMetric : EMetricSpace (conformalDouble.{u} n hn) := by
  letI := (Conf.{u} n hn).seam_nonempty
  letI := conformalAtlas.{u} n hn
  letI := conformalSmooth.{u} n hn
  let g := gridRiemannianMetric.{u} n hn
  letI : RiemannianBundle (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (Model 3)
      (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  exact EMetricSpace.ofRiemannianMetric 𝓘(ℝ, Model 3) (conformalDouble.{u} n hn)

set_option maxHeartbeats 1000000 in
abbrev gridLengthMetric : MetricSpace (conformalDouble.{u} n hn) := by
  letI := (Conf.{u} n hn).seam_nonempty
  letI := gridSheet_preconnected.{u} n hn
  letI : PreconnectedSpace (conformalDouble.{u} n hn) :=
    inferInstanceAs (PreconnectedSpace (NeckDouble.Double (Conf.{u} n hn).seam))
  letI := gridLengthEMetric.{u} n hn
  exact EMetricSpace.toMetricSpace finite_edist_of_preconnected

set_option maxHeartbeats 1000000 in
theorem gridLengthRiemannian :
    letI := gridLengthMetric.{u} n hn
    letI := conformalAtlas.{u} n hn
    letI := conformalSmooth.{u} n hn
    letI : RiemannianBundle (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
      ⟨(gridRiemannianMetric.{u} n hn).toRiemannianMetric⟩
    IsRiemannianManifold 𝓘(ℝ, Model 3) (conformalDouble.{u} n hn) := by
  letI := gridLengthMetric.{u} n hn
  letI := conformalAtlas.{u} n hn
  letI := conformalSmooth.{u} n hn
  letI : RiemannianBundle (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
    ⟨(gridRiemannianMetric.{u} n hn).toRiemannianMetric⟩
  exact ⟨fun _ _ => rfl⟩

set_option maxHeartbeats 1000000 in
theorem gridLength_swap_isometry :
    letI := (Conf.{u} n hn).seam_nonempty
    letI := gridLengthMetric.{u} n hn
    Isometry (NeckDouble.swap (Conf.{u} n hn).seam (Conf.{u} n hn).seam_closed) := by
  let P := Conf.{u} n hn
  letI := P.seam_nonempty
  letI := gridLengthMetric.{u} n hn
  letI := conformalAtlas.{u} n hn
  letI := conformalSmooth.{u} n hn
  letI : RiemannianBundle (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
    ⟨(gridRiemannianMetric.{u} n hn).toRiemannianMetric⟩
  letI := gridLengthRiemannian.{u} n hn
  apply riemannian_involutive_isometry _ (NeckDouble.swap_involutive _ _)
  · exact NeckDouble.swap_contMDiff _ P.seam_closed P.radius_pos (gridInterior.{u} n hn) P.collar
      (P.baseCharts_avoid_seam _) (gridInterior_cover.{u} n hn) (fun _ => P.seam_covered)
      (gridInterior_smooth.{u} n hn) P.collarSource_disjoint (P.baseCharts_collar_compat _)
  · intro z v
    exact (NeckDouble.swap_norm _ P.seam_closed P.radius_pos (gridInterior.{u} n hn) P.collar
      (P.baseCharts_avoid_seam _) (gridInterior_cover.{u} n hn) (fun _ => P.seam_covered)
      (gridInterior_smooth.{u} n hn) P.collarSource_disjoint (P.baseCharts_collar_compat _)
      (gridInteriorWeight.{u} n hn) (gridWeight_smooth.{u} n hn) (fun i z _ => gridWeight_pos.{u} n hn i z)
      (gridInterior_weighted.{u} n hn) (gridInterior_collarWeight.{u} n hn) z v).le

end
end NeckExample

namespace NeckExample
noncomputable section

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

abbrev gridLeft : Set (conformalDouble.{u} n hn) :=
  letI := (Conf.{u} n hn).seam_nonempty
  range (NeckDouble.left (Conf.{u} n hn).seam)

abbrev gridRight : Set (conformalDouble.{u} n hn) :=
  letI := (Conf.{u} n hn).seam_nonempty
  range (NeckDouble.right (Conf.{u} n hn).seam)

abbrev gridSheet := ↥(gridLeft.{u} n hn)

def gridSheetMetric : MetricSpace (gridSheet.{u} n hn) :=
  letI := gridLengthMetric.{u} n hn
  inferInstance

abbrev gridSeam : Set (gridSheet.{u} n hn) :=
  RiemannianGluing.boundaryOn (gridLeft.{u} n hn) (gridRight.{u} n hn)

theorem gridLeft_closed : letI := gridLengthMetric.{u} n hn; IsClosed (gridLeft.{u} n hn) := by
  letI := (Conf.{u} n hn).seam_nonempty
  exact (isCompact_range (NeckDouble.left_isometry (Conf.{u} n hn).seam).continuous).isClosed

theorem gridRight_closed : letI := gridLengthMetric.{u} n hn; IsClosed (gridRight.{u} n hn) := by
  letI := (Conf.{u} n hn).seam_nonempty
  exact (isCompact_range (NeckDouble.right_isometry (Conf.{u} n hn).seam).continuous).isClosed

instance gridSheetCompact : letI := gridSheetMetric.{u} n hn; CompactSpace (gridSheet.{u} n hn) :=
  isCompact_iff_compactSpace.mp (gridLeft_closed.{u} n hn).isCompact

theorem gridSeam_closed : letI := gridSheetMetric.{u} n hn; IsClosed (gridSeam.{u} n hn) :=
  (gridRight_closed.{u} n hn).preimage continuous_subtype_val

instance gridCommon_nonempty : Nonempty (gridLeft.{u} n hn ∩ gridRight.{u} n hn : Set _) := by
  letI := (Conf.{u} n hn).seam_nonempty
  let z : (Conf.{u} n hn).seam := Classical.choice inferInstance
  exact ⟨⟨NeckDouble.left _ z.val, ⟨z.val, rfl⟩,
    ⟨z.val, (NeckDouble.same_on_seam _ z.property).symm⟩⟩⟩

set_option maxHeartbeats 1000000 in
def gridIdentify :
    letI := gridLengthMetric.{u} n hn
    letI := gridSheetMetric.{u} n hn
    NeckDouble.Double (gridSeam.{u} n hn) ≃ᵢ conformalDouble.{u} n hn := by
  let P := Conf.{u} n hn
  letI := P.seam_nonempty
  letI := gridLengthMetric.{u} n hn
  letI := conformalAtlas.{u} n hn
  letI := conformalSmooth.{u} n hn
  letI : RiemannianBundle (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
    ⟨(gridRiemannianMetric.{u} n hn).toRiemannianMetric⟩
  letI := gridLengthRiemannian.{u} n hn
  refine RiemannianGluing.ambientDouble (gridLeft.{u} n hn) (gridRight.{u} n hn)
    (gridLeft_closed.{u} n hn) (gridRight_closed.{u} n hn) (NeckDouble.union_ranges P.seam)
    (NeckDouble.swap P.seam P.seam_closed) (gridLength_swap_isometry.{u} n hn) ?_ ?_ ?_
  · rintro z ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · exact fun _ => NeckDouble.swap_on_seam P.seam P.seam_closed
  · rintro z ⟨y, rfl⟩
    exact ⟨NeckDouble.left _ y, ⟨y, rfl⟩, rfl⟩

theorem gridSeam_compl_connected : letI := gridSheetMetric.{u} n hn; IsConnected (gridSeam.{u} n hn)ᶜ := by
  let P := Conf.{u} n hn
  letI := P.seam_nonempty
  letI := gridSheetMetric.{u} n hn
  let i : P.Sheet → gridSheet.{u} n hn := fun y => ⟨NeckDouble.left P.seam y, ⟨y, rfl⟩⟩
  have hc : Continuous i := (NeckDouble.left_isometry P.seam).continuous.subtype_mk _
  have hEq : i '' P.seamᶜ = (gridSeam.{u} n hn)ᶜ := by
    ext z
    obtain ⟨z, ⟨y, rfl⟩⟩ := z
    change (∃ t ∈ P.seamᶜ, i t = i y) ↔ NeckDouble.left P.seam y ∉ range (NeckDouble.right P.seam)
    constructor
    · rintro ⟨t, ht, he⟩ ⟨w, hw⟩
      have hty := (NeckDouble.left_isometry P.seam).injective (congrArg Subtype.val he)
      subst t
      exact ht ((NeckDouble.left_eq_right_iff P.seam P.seam_closed).1 hw.symm).2
    · intro h
      refine ⟨y, ?_, rfl⟩
      exact fun hy => h ⟨y, (NeckDouble.same_on_seam P.seam hy).symm⟩
  exact hEq ▸ (gridSheet_interior_connected.{u} n hn).image _ hc.continuousOn

end
end NeckExample

section

open scoped NNReal
open Manifold Metric

namespace NeckMetric
noncomputable section

variable {M : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

theorem gradNorm_eq_coord {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f)
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {x : M} (hx : x ∈ e.source)
    {w : ℝ} (hw : 0 < w)
    (hn : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖v‖ = w * ‖(show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v)‖) :
    ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x‖ = w⁻¹ * ‖fderiv ℝ (f ∘ e.symm) (e x)‖ := by
  let A := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x
  let B := fderiv ℝ (f ∘ e.symm) (e x)
  let T : TangentSpace 𝓘(ℝ, E) x → E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x
  have he' := mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, E)) he
  have hA (v : TangentSpace 𝓘(ℝ, E) x) : (show ℝ from A v) = B (T v) := by
    have h : ((f ∘ e.symm) ∘ e) =ᶠ[𝓝 x] f := by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      exact congrArg f (e.left_inv hy)
    have h' := h.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ))
    rw [mfderiv_comp x ((hf.mdifferentiable one_ne_zero _).comp _
      (he'.mdifferentiableAt_symm (e.map_source hx))) (he'.mdifferentiableAt hx),
      mfderiv_eq_fderiv] at h'
    exact (DFunLike.congr_fun h' v).symm
  have hnorm (v : TangentSpace 𝓘(ℝ, E) x) : ‖A v‖ = ‖B (T v)‖ := by
    rw [norm_tangentSpace_vectorSpace]
    exact congrArg norm (hA v)
  change ‖A‖ = w⁻¹ * ‖B‖
  apply le_antisymm
  · apply A.opNorm_le_bound (mul_nonneg (inv_nonneg.mpr hw.le) (norm_nonneg _))
    intro v
    rw [hnorm, hn v]
    calc
      ‖B (T v)‖ ≤ ‖B‖ * ‖T v‖ := B.le_opNorm _
      _ = (w⁻¹ * ‖B‖) * (w * ‖T v‖) := by field_simp
  · have hle : ‖B‖ ≤ w * ‖A‖ := by
      apply B.opNorm_le_bound (mul_nonneg hw.le (norm_nonneg A))
      intro v
      obtain ⟨u, hu⟩ := he'.mfderiv_surjective hx v
      change T u = v at hu
      rw [← hu, ← hnorm]
      calc
        ‖A u‖ ≤ ‖A‖ * ‖u‖ := A.le_opNorm u
        _ = (w * ‖A‖) * ‖T u‖ := by rw [hn u]; change _ = _ * ‖T u‖; ring
    calc
      w⁻¹ * ‖B‖ ≤ w⁻¹ * (w * ‖A‖) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hw.le)
      _ = ‖A‖ := by rw [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]

theorem continuous_gradNorm_of_chart_cover {J : Type*} {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f)
    (c : J → OpenPartialHomeomorph M E) (hA : ∀ j, c j ∈ atlas E M)
    (hcov : ∀ x, ∃ j, x ∈ (c j).source)
    (w : J → E → ℝ)
    (hC : ∀ j, ContinuousOn (w j) (c j).target)
    (hP : ∀ j z, z ∈ (c j).target → 0 < w j z)
    (hn : ∀ j (x : M), x ∈ (c j).source → ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖v‖ = w j (c j x) * ‖(show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c j) x v)‖) :
    Continuous (fun x => ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x‖) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨j, hj⟩ := hcov x
  let e := c j
  have hd : ContDiffOn ℝ 1 (f ∘ e.symm) e.target :=
    (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1) (hA j)))).contDiffOn
  have hderiv := hd.continuousOn_fderiv_of_isOpen e.open_target le_rfl
  have hinv : ContinuousOn (fun z => (w j z)⁻¹) e.target :=
    (hC j).inv₀ (fun z hz => (hP j z hz).ne')
  have H := ((hinv.mul hderiv.norm).comp e.continuousOn e.mapsTo).continuousAt
    (e.open_source.mem_nhds hj)
  apply H.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hj] with y hy
  exact gradNorm_eq_coord hf (hA j) hy (hP j _ (e.map_source hy)) (hn j y hy)

end
end NeckMetric

namespace NeckMetric
noncomputable section

variable {M M' E E' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]
  [EMetricSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [RiemannianBundle (fun x : M' => TangentSpace 𝓘(ℝ, E') x)]
  [IsRiemannianManifold 𝓘(ℝ, E') M']

theorem edist_le_pathELength {a b : ℝ} {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b)) (hab : a ≤ b) :
    edist (γ a) (γ b) ≤ pathELength 𝓘(ℝ, E) γ a b := by
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  exact riemannianEDist_le_pathELength hγ rfl rfl hab

omit [IsRiemannianManifold 𝓘(ℝ, E) M] [IsRiemannianManifold 𝓘(ℝ, E') M'] in
theorem pathELength_comp_le {a b : ℝ} {γ : ℝ → M} {f : M → M'} {s : Set M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b))
    (hm : MapsTo γ (Icc a b) s)
    (hf : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x)
    (K : ℝ≥0)
    (hK : ∀ x ∈ s, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v‖ₑ ≤ (K : ℝ≥0∞) * ‖v‖ₑ) :
    pathELength 𝓘(ℝ, E') (f ∘ γ) a b ≤ K * pathELength 𝓘(ℝ, E) γ a b := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have hd := ((hγ t ht').contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp t (hf _ (hm ht')) hd, ContinuousLinearMap.comp_apply]
  exact hK _ (hm ht') _

omit [IsRiemannianManifold 𝓘(ℝ, E') M'] in
theorem inverseChart_lipschitzOn_convex {e : OpenPartialHomeomorph M E}
    (he : e ∈ atlas E M) {s : Set E} (hsub : s ⊆ e.target) (hconv : Convex ℝ s)
    (K : ℝ≥0)
    (hK : ∀ z ∈ s, ∀ v : TangentSpace 𝓘(ℝ, E) z,
      ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z v‖ₑ ≤ (K : ℝ≥0∞) * ‖v‖ₑ) :
    LipschitzOnWith K e.symm s := by
  intro x hx y hy
  let η := ContinuousAffineMap.lineMap (R := ℝ) x y
  have hm : MapsTo η (Icc 0 1) s := by
    change Icc (0 : ℝ) 1 ⊆ (⇑η) ⁻¹' s
    rw [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
    exact hconv.segment_subset hx hy
  have hη : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Icc 0 1) :=
    η.contDiff.contMDiff.contMDiffOn
  have hc := contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1) he)
  have hγ := hc.comp hη (hm.mono_right hsub)
  have hp := edist_le_pathELength hγ zero_le_one
  simp only [Function.comp_apply, η, ContinuousAffineMap.coe_lineMap_eq,
    AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at hp
  refine hp.trans ((pathELength_comp_le hη hm (fun z hz =>
    mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, E)) he (hsub hz)) K hK).trans_eq ?_)
  congr 1
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  simp only [mfderivWithin_eq_fderivWithin, enorm_tangentSpace_vectorSpace]
  exact lintegral_fderiv_lineMap_eq_edist

omit [IsRiemannianManifold 𝓘(ℝ, E') M'] in
theorem locally_lipschitzOn_open_of_mfderiv_le
    {f : M → M'} {s : Set M} (hs : IsOpen s)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') 1 f s)
    (K : ℝ≥0) (hK : ∀ x ∈ s, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v‖ₑ ≤ (K : ℝ≥0∞) * ‖v‖ₑ)
    [IsRiemannianManifold 𝓘(ℝ, E') M'] :
    ∀ x ∈ s, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ s ∧ LipschitzOnWith K f U := by
  intro x hx
  obtain ⟨R₀, hR₀, hsub₀⟩ := EMetric.mem_nhds_iff.mp (hs.mem_nhds hx)
  let R := min R₀ 1
  have hR : 0 < R := lt_min hR₀ (by norm_num)
  have hsub : Metric.eball x R ⊆ s :=
    (Metric.eball_subset_eball (min_le_left _ _)).trans hsub₀
  let ρ := R / 3
  have hρ : 0 < ρ := ENNReal.div_pos hR.ne' (by norm_num)
  have hρR : (ρ + ρ) + ρ = R := by
    dsimp [ρ]
    rw [← ENNReal.add_div, ← ENNReal.add_div, ← two_mul, ← add_one_mul]
    have ht : (2 : ℝ≥0∞) + 1 = 3 := by norm_num
    rw [ht, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  have hρle : ρ ≤ R := by rw [← hρR]; exact le_add_self
  refine ⟨Metric.eball x ρ, Metric.isOpen_eball, Metric.mem_eball_self hρ,
    (Metric.eball_subset_eball hρle).trans hsub, ?_⟩
  intro y hy z hz
  have hy' : edist y x < ρ := hy
  have hz' : edist x z < ρ := by rwa [edist_comm]
  have hyz : edist y z < ρ + ρ := (edist_triangle y x z).trans_lt
    (ENNReal.add_lt_add hy' hz')
  have hbound : ∀ p < ρ + ρ, edist y z < p →
      edist (f y) (f z) ≤ K * p := by
    intro p hp hdist
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))] at hdist
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hdist zero_lt_one
    have hm : MapsTo γ (Icc 0 1) s := by
      intro t ht
      apply hsub
      have hyt : edist y (γ t) ≤ pathELength 𝓘(ℝ, E) γ 0 1 := by
        rw [← hγ0]
        exact (edist_le_pathELength (hγ.contMDiffOn.mono (Icc_subset_Icc_right ht.2))
          ht.1).trans (pathELength_mono le_rfl ht.2)
      change edist (γ t) x < R
      rw [← hρR]
      refine (edist_triangle _ y _).trans_lt ?_
      rw [edist_comm (γ t)]
      exact ENNReal.add_lt_add (hyt.trans_lt (hlen.trans hp)) hy' 
    have hcomp := edist_le_pathELength (hf.comp hγ.contMDiffOn hm) zero_le_one
    rw [Function.comp_apply, Function.comp_apply, hγ0, hγ1] at hcomp
    exact hcomp.trans ((pathELength_comp_le hγ.contMDiffOn hm
      (fun t ht => ((hf t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt one_ne_zero)
      K hK).trans ((by gcongr)))
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  by_cases hzero : K = 0
  · obtain ⟨p, hp₁, hp₂⟩ := exists_between hyz
    exact (hbound p hp₂ hp₁).trans (by simp [hzero])
  · have hε' : 0 < ((ε : ℝ≥0∞) / K) :=
      ENNReal.div_pos (by exact_mod_cast hε.ne') ENNReal.coe_ne_top
    obtain ⟨p, hp₁, hp₂⟩ := exists_between
      (lt_min hyz (ENNReal.lt_add_right (ne_top_of_lt hyz) hε'.ne'))
    refine (hbound p (hp₂.trans_le (min_le_left _ _)) hp₁).trans ?_
    calc
      (K : ℝ≥0∞) * p ≤ K * (edist y z + ε / K) :=
        (by gcongr; exact hp₂.le.trans (min_le_right _ _))
      _ = K * edist y z + ε := by
        rw [mul_add, ENNReal.mul_div_cancel (by exact_mod_cast hzero) ENNReal.coe_ne_top]

end
end NeckMetric

namespace NeckMetric

theorem geometricMeasure_image_le {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} {s : Set X} (h : LipschitzOnWith K f s) (d : ℕ) :
    geometricMeasure d Y (f '' s) ≤ (K : ℝ≥0∞) ^ d * geometricMeasure d X s := by
  simp only [geometricMeasure, Measure.smul_apply, smul_eq_mul]
  have hh := h.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d)
  rw [ENNReal.rpow_natCast] at hh
  exact (mul_le_mul_right hh _).trans_eq (mul_left_comm _ _ _)

theorem geometricMeasure_image_le_of_locally_lipschitz {X Y : Type*}
    [EMetricSpace X] [EMetricSpace Y] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {t : Set X} {K : ℝ≥0} {f : X → Y}
    (h : ∀ x ∈ t, ∃ U, IsOpen U ∧ x ∈ U ∧ LipschitzOnWith K f (U ∩ t))
    (d : ℕ) {s : Set X} (hs : MeasurableSet s) (hst : s ⊆ t) :
    geometricMeasure d Y (f '' s) ≤ (K : ℝ≥0∞) ^ d * geometricMeasure d X s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  haveI : Nonempty s := ⟨⟨x, hx⟩⟩
  choose U hU hmem hLip using fun z : s => h z.val (hst z.property)
  have hcov : s ⊆ ⋃ z, U z := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hmem ⟨z, hz⟩⟩
  obtain ⟨j, hj⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover U hU hcov
  let A (n : ℕ) := U (j n) ∩ s
  have hA : ∀ n, MeasurableSet (A n) := fun n => (hU _).measurableSet.inter hs
  have hEq : ⋃ n, disjointed A n = s := by
    rw [iUnion_disjointed, show (⋃ n, A n) = (⋃ n, U (j n)) ∩ s from (iUnion_inter s _).symm]
    exact inter_eq_right.mpr hj
  have hd (n : ℕ) : LipschitzOnWith K f (disjointed A n) :=
    (hLip (j n)).mono ((disjointed_subset A n).trans (inter_subset_inter_right _ hst))
  conv_lhs => rw [← hEq, image_iUnion]
  refine (measure_iUnion_le _).trans ?_
  calc
    (∑' n, geometricMeasure d Y (f '' disjointed A n)) ≤
        ∑' n, (K : ℝ≥0∞) ^ d * geometricMeasure d X (disjointed A n) :=
      ENNReal.tsum_le_tsum (fun n => geometricMeasure_image_le (hd n) d)
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ← measure_iUnion (disjoint_disjointed A) (MeasurableSet.disjointed hA), hEq]

theorem geometricMeasure_euclidean_compare (d : ℕ) :
    ∃ a b : ℝ≥0∞, 0 < a ∧ b < ⊤ ∧
      ∀ s : Set (Model d), MeasurableSet s →
        a * volume s ≤ geometricMeasure d (Model d) s ∧
        geometricMeasure d (Model d) s ≤ b * volume s := by
  let c : ℝ≥0∞ := volume (Metric.ball (0 : Model d) 1) / (2 : ℝ≥0∞) ^ d
  let L : ℝ≥0 := ((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal)
  refine ⟨c, c * (L : ℝ≥0∞) ^ d, ?_, ?_, ?_⟩
  · exact ENNReal.div_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' (by finiteness)
  · apply ENNReal.mul_lt_top
    · exact ENNReal.div_lt_top ((measure_ball_lt_top (μ := volume) (x := (0 : Model d)) (r := 1)).ne) (show (2 : ℝ≥0∞) ^ d ≠ 0 by positivity)
    · exact ENNReal.pow_lt_top ENNReal.coe_lt_top
  intro s hs
  let f : Model d → (Fin d → ℝ) := WithLp.ofLp
  let g : (Fin d → ℝ) → Model d := WithLp.toLp 2
  have hf : LipschitzWith 1 f := PiLp.lipschitzWith_ofLp 2 _
  have hg : LipschitzWith L g := PiLp.lipschitzWith_toLp 2 _
  have hh : (Measure.hausdorffMeasure (d : ℝ) : Measure (Fin d → ℝ)) = volume := by
    simpa using (hausdorffMeasure_pi_real (ι := Fin d))
  have hfg : g '' (f '' s) = s := by
    rw [image_image]
    exact image_id s
  have hvol : volume (f '' s) = volume s := by
    rw [show f '' s = g ⁻¹' s by ext x; exact (WithLp.equiv 2 _).image_eq_preimage_symm s ▸ Iff.rfl]
    exact (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hs.nullMeasurableSet
  have hl := hf.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d) s
  have hu := hg.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d) (f '' s)
  rw [hh, hvol, ENNReal.coe_one, ENNReal.rpow_natCast, one_pow, one_mul] at hl
  rw [hh, hfg, hvol, ENNReal.rpow_natCast] at hu
  change c * volume s ≤ c * Measure.hausdorffMeasure (d : ℝ) s ∧
    c * Measure.hausdorffMeasure (d : ℝ) s ≤ c * (L : ℝ≥0∞) ^ d * volume s
  exact ⟨mul_le_mul_right hl _, (mul_le_mul_right hu _).trans_eq (mul_assoc _ _ _).symm⟩

end NeckMetric

namespace NeckStereo
noncomputable section
open EuclideanGeometry
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (p : sphere (0 : E) 1)
variable (U : (ℝ ∙ (p : E))ᗮ ≃ₗᵢ[ℝ] F)

theorem primary_antipode_generic : primary (norm_eq_of_mem_sphere p) U (-p) = 0 := by
  change U (stereographic (norm_eq_of_mem_sphere p) (-p)) = 0
  rw [stereographic_apply_neg, map_zero]

theorem coord_ne_of_both_generic {x : sphere (0 : E) 1}
    (h₁ : x ∈ (primary (norm_eq_of_mem_sphere p) U).source)
    (h₂ : x ∈ (secondary (norm_eq_of_mem_sphere p) U).source) :
    primary (norm_eq_of_mem_sphere p) U x ≠ 0 := by
  have hn : p ≠ -p := ne_neg_of_mem_unit_sphere ℝ p
  have hm : -p ∈ (primary (norm_eq_of_mem_sphere p) U).source := by
    rw [primary_source]
    exact hn.symm
  intro h
  have hx := (primary (norm_eq_of_mem_sphere p) U).injOn h₁ hm (h.trans (primary_antipode_generic p U).symm)
  rw [hx, secondary_source, mem_compl_iff, mem_singleton_iff] at h₂
  exact h₂ (show -p = -p from rfl)

theorem restricted_cover_generic (x : sphere (0 : E) 1) :
    (x ∈ (primary (norm_eq_of_mem_sphere p) U).source ∧ ‖primary (norm_eq_of_mem_sphere p) U x‖ < 3) ∨
    (x ∈ (secondary (norm_eq_of_mem_sphere p) U).source ∧ ‖secondary (norm_eq_of_mem_sphere p) U x‖ < 3) := by
  let e := primary (norm_eq_of_mem_sphere p) U
  let f := secondary (norm_eq_of_mem_sphere p) U
  have hn : p ≠ -p := ne_neg_of_mem_unit_sphere ℝ p
  by_cases hx : x = p
  · subst x
    right
    refine ⟨?_, ?_⟩
    · rw [secondary_source]
      exact hn
    · rw [secondary_apply, primary_antipode_generic, norm_zero]
      norm_num
  have he : x ∈ e.source := by simpa [e, primary_source] using hx
  by_cases hr : ‖e x‖ < 3
  · exact Or.inl (⟨he, hr⟩)
  right
  have hf : x ∈ f.source := by
    dsimp [f]
    rw [secondary_source]
    intro hx
    exact hr (by simpa [e, mem_singleton_iff.mp hx, primary_antipode_generic])
  refine ⟨hf, ?_⟩
  have hq : f x = -inversion 0 2 (e x) := by
    have h := secondary_primary_symm (norm_eq_of_mem_sphere p) U (coord_ne_of_both_generic p U he hf)
    change f (e.symm (e x)) = _ at h
    rwa [e.left_inv he] at h
  rw [hq, norm_neg, show ‖inversion (0 : F) 2 (e x)‖ = (2 : ℝ) ^ 2 / ‖e x‖ by
    simpa only [dist_zero_right] using dist_inversion_center (0 : F) (e x) (2 : ℝ)]
  exact (div_lt_iff₀ (by linarith : 0 < ‖e x‖)).mpr (by norm_num; linarith)

end
end NeckStereo

namespace NeckMetric
noncomputable section

theorem contDiffOn_ball_lipschitz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 1 f) (r : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L f (closedBall 0 r) := by
  have hc : Continuous (fun x => ‖fderiv ℝ f x‖) := (hf.continuous_fderiv one_ne_zero).norm
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : E) r).image hc).bddAbove
  let L : ℝ≥0 := Real.toNNReal M
  refine ⟨L, Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => hf.differentiable one_ne_zero x) ?_ (convex_closedBall _ _)⟩
  intro x hx
  change ‖fderiv ℝ f x‖ ≤ (L : ℝ)
  exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)

theorem unitSphere_area_finite :
    geometricMeasure 2 (Model 3) (sphere 0 1) < ⊤ := by
  let p : sphere (0 : Model 3) 1 := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
    simp [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_single]⟩
  letI : Fact (Module.finrank ℝ (Model 3) = 2 + 1) := ⟨by simp [Model]⟩
  let U : (ℝ ∙ (p : Model 3))ᗮ ≃ₗᵢ[ℝ] Model 2 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (ne_zero_of_mem_unit_sphere p)).repr
  let e := NeckStereo.primary (norm_eq_of_mem_sphere p) U
  let f := NeckStereo.secondary (norm_eq_of_mem_sphere p) U
  let A := closedBall (0 : Model 2) 3
  let g : Model 2 → Model 3 := fun z => (e.symm z).val
  let h : Model 2 → Model 3 := fun z => (f.symm z).val
  have hg : ContDiff ℝ 1 g := by
    change ContDiff ℝ 1 (stereoInvFunAux (p : Model 3) ∘
      ((ℝ ∙ (p : Model 3))ᗮ.subtypeL ∘ U.symm))
    exact contDiff_stereoInvFunAux.comp
      ((ℝ ∙ (p : Model 3))ᗮ.subtypeL.contDiff.comp U.symm.toContinuousLinearEquiv.contDiff)
  have hh : ContDiff ℝ 1 h := hg.neg
  obtain ⟨L, hL⟩ := contDiffOn_ball_lipschitz hg 3
  obtain ⟨Q, hQ⟩ := contDiffOn_ball_lipschitz hh 3
  obtain ⟨_, b, _, hb, hcomp⟩ := geometricMeasure_euclidean_compare 2
  have hA : geometricMeasure 2 (Model 2) A < ⊤ :=
    ((hcomp A isClosed_closedBall.measurableSet).2).trans_lt
      (ENNReal.mul_lt_top hb measure_closedBall_lt_top)
  have hcover : sphere (0 : Model 3) 1 ⊆ g '' A ∪ h '' A := by
    intro x hx
    let y : sphere (0 : Model 3) 1 := ⟨x, hx⟩
    rcases NeckStereo.restricted_cover_generic p U y with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨e y, by simpa [A, mem_closedBall, dist_zero_right] using h₂.le,
        congrArg Subtype.val (e.left_inv h₁)⟩
    · exact Or.inr ⟨f y, by simpa [A, mem_closedBall, dist_zero_right] using h₂.le,
        congrArg Subtype.val (f.left_inv h₁)⟩
  apply (measure_mono hcover).trans_lt
  apply (measure_union_le _ _).trans_lt
  apply ENNReal.add_lt_top.mpr
  exact ⟨(geometricMeasure_image_le hL 2).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hA),
    (geometricMeasure_image_le hQ 2).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hA)⟩

theorem sphere_area_le {r : ℝ} (hr : 0 < r) :
    geometricMeasure 2 (Model 3) (sphere 0 r) ≤ (ENNReal.ofReal r) ^ 2 *
      geometricMeasure 2 (Model 3) (sphere 0 1) := by
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hLip : LipschitzWith R (fun x : Model 3 => r • x) := by
    intro x y
    simp only [edist_dist, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, ENNReal.ofReal_mul hr.le]
    rw [← ENNReal.ofReal_coe_nnreal (p := R)]
    rfl
  have heq : (fun x : Model 3 => r • x) '' sphere 0 1 = sphere 0 r := by
    ext x
    simp only [mem_image, Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hy]
    · intro hx
      refine ⟨r⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hx, inv_mul_cancel₀ hr.ne']
  rw [← heq]
  have hR : (R : ℝ) = r := rfl
  simpa only [← ENNReal.ofReal_coe_nnreal (p := R), hR] using
    geometricMeasure_image_le (s := sphere 0 1) hLip.lipschitzOnWith 2

end
end NeckMetric

namespace NeckExample
noncomputable section
open NeckMetric

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

local instance confSeamNonempty : Nonempty (Conf.{u} n hn).seam := (Conf.{u} n hn).seam_nonempty
local instance confMetric : MetricSpace (conformalDouble.{u} n hn) := gridLengthMetric.{u} n hn
local instance confAtlas : ChartedSpace (Model 3) (conformalDouble.{u} n hn) := conformalAtlas.{u} n hn
local instance confSmooth : IsManifold 𝓘(ℝ, Model 3) ∞ (conformalDouble.{u} n hn) :=
  conformalSmooth.{u} n hn
local instance confBundle :
    RiemannianBundle (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
  ⟨(gridRiemannianMetric.{u} n hn).toRiemannianMetric⟩
local instance confRiemannian : IsRiemannianManifold 𝓘(ℝ, Model 3) (conformalDouble.{u} n hn) :=
  gridLengthRiemannian.{u} n hn
local instance confMeasurable : MeasurableSpace (conformalDouble.{u} n hn) :=
  borel (conformalDouble.{u} n hn)
local instance confBorel : BorelSpace (conformalDouble.{u} n hn) := ⟨rfl⟩

abbrev GridIndex (n : ℕ) := Bool × Option Unit ⊕ (Fin 3 → Fin n)

def gridDoubleChart (i : GridIndex n) :
    OpenPartialHomeomorph (conformalDouble.{u} n hn) (Model 3) :=
  let P := Conf.{u} n hn
  NeckDouble.doubleCharts P.seam P.seam_closed P.radius_pos (gridInterior.{u} n hn) P.collar
    (P.baseCharts_avoid_seam _) i

def gridDoubleWeight (i : GridIndex n) : Model 3 → ℝ :=
  NeckDouble.doubleWeights (a := (Conf.{u} n hn).radius) (gridInteriorWeight.{u} n hn) i

theorem gridDoubleChart_cover (x : conformalDouble.{u} n hn) :
    ∃ i, x ∈ (gridDoubleChart.{u} n hn i).source := by
  let P := Conf.{u} n hn
  exact NeckDouble.doubleCharts_cover P.seam P.seam_closed P.radius_pos
    (gridInterior.{u} n hn) P.collar (P.baseCharts_avoid_seam _) (gridInterior_cover.{u} n hn)
    (fun _ => P.seam_covered) x

theorem gridDoubleChart_atlas (i : GridIndex n) :
    gridDoubleChart.{u} n hn i ∈ atlas (Model 3) (conformalDouble.{u} n hn) :=
  mem_range_self i

set_option maxHeartbeats 1200000 in
theorem gridDouble_norm (i : GridIndex n) {x : conformalDouble.{u} n hn}
    (hx : x ∈ (gridDoubleChart.{u} n hn i).source) (v : TangentSpace 𝓘(ℝ, Model 3) x) :
    ‖v‖ = gridDoubleWeight.{u} n hn i (gridDoubleChart.{u} n hn i x) *
      ‖(show Model 3 from mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) (gridDoubleChart.{u} n hn i) x v)‖ := by
  let P := Conf.{u} n hn
  exact NeckDouble.norm_doubleChart P.seam P.seam_closed P.radius_pos
    (gridInterior.{u} n hn) P.collar (P.baseCharts_avoid_seam _) (gridInterior_cover.{u} n hn)
    (fun _ => P.seam_covered) (gridInterior_smooth.{u} n hn) P.collarSource_disjoint
    (P.baseCharts_collar_compat _) (gridInteriorWeight.{u} n hn) (gridWeight_smooth.{u} n hn)
    (fun j z _ => gridWeight_pos.{u} n hn j z) (gridInterior_weighted.{u} n hn)
    (gridInterior_collarWeight.{u} n hn) i x hx v

set_option maxHeartbeats 1200000 in
theorem gridDoubleWeight_bounds (i : GridIndex n) {z : Model 3}
    (hz : z ∈ (gridDoubleChart.{u} n hn i).target) :
    1 ≤ gridDoubleWeight.{u} n hn i z ∧ gridDoubleWeight.{u} n hn i z ≤ 6 := by
  let P := Conf.{u} n hn
  rcases i with ⟨s, j | j⟩ | j
  · change z ∈ (gridInterior.{u} n hn none).target at hz
    change 1 ≤ gridWeight.{u} n hn true z ∧ gridWeight.{u} n hn true z ≤ 6
    have hy : P.chart.symm z ∈ (P.holes P.radius)ᶜ :=
      (compl_subset_compl.mpr (P.holes_subset_closedHoles le_rfl)) hz.2
    have hrad (j : Fin 3 → Fin n) : P.radius ≤ ‖z - P.center j‖ := by
      have h := P.coord_ge (x := ⟨P.chart.symm z, hy⟩) (P.chart.map_target hz.1) j
      rwa [P.chart.right_inv hz.1] at h
    have hterm (k : Fin 3 → Fin n) :=
      NeckCollar.factor_bounds P.radius P.radius_pos (hrad k)
    have hb := NeckCollar.baseFactor_bounds z
    let bump (k : Fin 3 → Fin n) := NeckCollar.factor P.radius P.radius_pos (z - P.center k) - 1
    change 1 ≤ NeckCollar.baseFactor z + ∑ k, bump k ∧ NeckCollar.baseFactor z + ∑ k, bump k ≤ 6
    constructor
    · exact hb.1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ =>
        sub_nonneg.mpr (hterm k).1))
    · by_cases hnear : ∃ k : Fin 3 → Fin n, ‖z - P.center k‖ < 3 * P.radius
      · obtain ⟨k, hk⟩ := hnear
        rw [Finset.sum_eq_single k]
        · dsimp [bump]
          linarith only [hb.2, (hterm k).2]
        · intro l _ hl
          dsimp [bump]
          rw [NeckCollar.factor_far, sub_self]
          have hsep := NeckGrid.separated_holes hn hl.symm
          change 32 * P.radius ≤ dist (P.center k) (P.center l) at hsep
          have ht := dist_triangle (P.center k) z (P.center l)
          rw [dist_comm (P.center k) z, dist_eq_norm z (P.center k),
            dist_eq_norm z (P.center l)] at ht
          linarith only [hsep, ht, hk, P.radius_pos]
        · simp
      · push_neg at hnear
        rw [Finset.sum_eq_zero (fun k _ => show bump k = 0 by
          simp only [bump, NeckCollar.factor_far P.radius P.radius_pos (hnear k), sub_self])]
        linarith only [hb.2]
  · change 1 ≤ NeckCollar.baseFactor z ∧ NeckCollar.baseFactor z ≤ 6
    exact ⟨(NeckCollar.baseFactor_bounds z).1, (NeckCollar.baseFactor_bounds z).2.trans (by norm_num)⟩
  · change P.radius / 2 < ‖z‖ ∧ ‖z‖ < 2 * P.radius at hz
    change 1 ≤ NeckCollar.rawFactor P.radius z ∧ NeckCollar.rawFactor P.radius z ≤ 6
    have hz0 := (show 0 < P.radius / 2 by positivity [P.radius_pos]).trans hz.1
    have hq : P.radius / ‖z‖ ≤ 2 := (div_le_iff₀ hz0).mpr (by linarith only [hz.1])
    have hq0 := div_nonneg P.radius_pos.le hz0.le
    have hsq := pow_le_pow_left₀ hq0 hq 2
    unfold NeckCollar.rawFactor
    constructor <;> nlinarith only [hsq, sq_nonneg (P.radius / ‖z‖)]

set_option maxHeartbeats 1200000 in
theorem gridDoubleWeight_continuous (i : GridIndex n) :
    ContinuousOn (gridDoubleWeight.{u} n hn i) (gridDoubleChart.{u} n hn i).target := by
  rcases i with ⟨s, j⟩ | j
  · exact (gridWeight_smooth.{u} n hn j).continuousOn
  · apply ((NeckCollar.rawFactor_smooth (Conf.{u} n hn).radius).mono ?_).continuousOn
    intro z hz
    change (Conf.{u} n hn).radius / 2 < ‖z‖ ∧ _ at hz
    exact norm_pos_iff.mp ((by positivity [(Conf.{u} n hn).radius_pos] :
      0 < (Conf.{u} n hn).radius / 2).trans hz.1)

set_option maxHeartbeats 1200000 in
theorem grid_gradNorm_continuous {f : conformalDouble.{u} n hn → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) 1 f) :
    Continuous (fun x => ‖mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) f x‖) :=
  continuous_gradNorm_of_chart_cover hf (gridDoubleChart.{u} n hn) (gridDoubleChart_atlas.{u} n hn)
    (gridDoubleChart_cover.{u} n hn) (gridDoubleWeight.{u} n hn) (gridDoubleWeight_continuous.{u} n hn)
    (fun i _ hz => zero_lt_one.trans_le (gridDoubleWeight_bounds.{u} n hn i hz).1)
    (fun i _ hx => gridDouble_norm.{u} n hn i hx)

set_option maxHeartbeats 1200000 in
theorem gridDoubleChart_deriv (i : GridIndex n) {x : conformalDouble.{u} n hn}
    (hx : x ∈ (gridDoubleChart.{u} n hn i).source) (v : TangentSpace 𝓘(ℝ, Model 3) x) :
    ‖mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) (gridDoubleChart.{u} n hn i) x v‖ₑ ≤ ‖v‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_tangentSpace_vectorSpace]
  apply ENNReal.ofReal_le_ofReal
  rw [gridDouble_norm.{u} n hn i hx]
  exact le_mul_of_one_le_left (norm_nonneg _) (gridDoubleWeight_bounds.{u} n hn i
    ((gridDoubleChart.{u} n hn i).map_source hx)).1

set_option maxHeartbeats 1200000 in
theorem gridDoubleChart_symm_deriv (i : GridIndex n) {z : Model 3}
    (hz : z ∈ (gridDoubleChart.{u} n hn i).target) (v : TangentSpace 𝓘(ℝ, Model 3) z) :
    ‖mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) (gridDoubleChart.{u} n hn i).symm z v‖ₑ ≤ (6 : ℝ≥0∞) * ‖v‖ₑ := by
  let e := gridDoubleChart.{u} n hn i
  let w := mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) e.symm z v
  have he := mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, Model 3)) (gridDoubleChart_atlas.{u} n hn i)
  have hv : (show Model 3 from mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) e (e.symm z) w) = v :=
    DFunLike.congr_fun (he.comp_symm_deriv hz) v
  have hw := gridDouble_norm.{u} n hn i (e.map_target hz) w
  change ‖w‖ = gridDoubleWeight.{u} n hn i (e (e.symm z)) *
    ‖(show Model 3 from mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) e (e.symm z) w)‖ at hw
  have hnorm : ‖(show Model 3 from mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) e (e.symm z) w)‖ =
      ‖(show Model 3 from v)‖ := congrArg (fun t : Model 3 => ‖t‖) hv
  calc
    ‖w‖ₑ = ENNReal.ofReal (gridDoubleWeight.{u} n hn i z * ‖(show Model 3 from v)‖) := by
      rw [← ofReal_norm]
      apply congrArg ENNReal.ofReal
      exact hw.trans (congrArg₂ (· * ·) (congrArg (gridDoubleWeight.{u} n hn i) (e.right_inv hz)) hnorm)
    _ ≤ (6 : ℝ≥0∞) * ‖v‖ₑ := by
      rw [← ofReal_norm, norm_tangentSpace_vectorSpace,
        ENNReal.ofReal_mul (zero_le_one.trans (gridDoubleWeight_bounds.{u} n hn i hz).1)]
      have hle : ENNReal.ofReal (gridDoubleWeight.{u} n hn i z) ≤ (6 : ℝ≥0∞) :=
        (ENNReal.ofReal_le_ofReal (gridDoubleWeight_bounds.{u} n hn i hz).2).trans_eq (by norm_num)
      exact mul_le_mul_left hle _

set_option maxHeartbeats 1200000 in
theorem gridDoubleChart_lipschitzOn_convex (i : GridIndex n) {s : Set (Model 3)}
    (hsub : s ⊆ (gridDoubleChart.{u} n hn i).target) (hconv : Convex ℝ s) :
    LipschitzOnWith 6 (gridDoubleChart.{u} n hn i).symm s :=
  inverseChart_lipschitzOn_convex (gridDoubleChart_atlas.{u} n hn i) hsub hconv 6
    (fun z hz => by simpa using gridDoubleChart_symm_deriv.{u} n hn i (hsub hz))

set_option maxHeartbeats 1200000 in
theorem gridDoubleChart_volume_le (i : GridIndex n) (d : ℕ) {s : Set (Model 3)}
    (hs : MeasurableSet s) (hsub : s ⊆ (gridDoubleChart.{u} n hn i).target) :
    geometricMeasure d (conformalDouble.{u} n hn) ((gridDoubleChart.{u} n hn i).symm '' s) ≤
      (6 : ℝ≥0∞) ^ d * geometricMeasure d (Model 3) s := by
  let e := gridDoubleChart.{u} n hn i
  apply geometricMeasure_image_le_of_locally_lipschitz (t := e.target) (K := 6) _ d hs hsub
  intro z hz
  obtain ⟨r, hr, hsub'⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hz)
  exact ⟨ball z r, isOpen_ball, mem_ball_self hr,
    (gridDoubleChart_lipschitzOn_convex.{u} n hn i hsub' (convex_ball _ _)).mono inter_subset_left⟩

set_option maxHeartbeats 1200000 in
theorem gridDoubleChart_target_subset (i : GridIndex n) :
    (gridDoubleChart.{u} n hn i).target ⊆
      ball 0 (match i with | .inl _ => (3 : ℝ) | .inr _ => 2 * NeckGrid.holeRadius n) := by
  intro z hz
  rcases i with ⟨side, j | j⟩ | j
  · have hz' : z ∈ (gridChart.{u} true).target := hz.1
    exact NeckStereo.pairChart_target pole.{u} gridIsometry.{u} true ▸ hz'
  · have hz' : z ∈ (gridChart.{u} false).target := hz.1
    exact NeckStereo.pairChart_target pole.{u} gridIsometry.{u} false ▸ hz'
  · rw [mem_ball, dist_zero_right]
    exact hz.2

def gridVolumeConst (b : ℝ≥0∞) : ℝ≥0∞ :=
  6 ^ 3 * b * (4 * volume (ball (0 : Model 3) 3) + ENNReal.ofReal (Real.pi * 4 / 3))

theorem gridVolumeConst_lt_top {b : ℝ≥0∞} (hb : b < ⊤) : gridVolumeConst b < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hb)
    (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) measure_ball_lt_top, ENNReal.ofReal_lt_top⟩)

set_option maxHeartbeats 1200000 in
theorem grid_volume_le {b : ℝ≥0∞}
    (hcompare : ∀ s : Set (Model 3), MeasurableSet s →
      geometricMeasure 3 (Model 3) s ≤ b * volume s) :
    geometricMeasure 3 (conformalDouble.{u} n hn) univ ≤ gridVolumeConst b := by
  let V := volume (ball (0 : Model 3) 3)
  let c := ENNReal.ofReal (Real.pi * 4 / 3)
  let T (i : GridIndex n) := (gridDoubleChart.{u} n hn i).target
  have hcover : (univ : Set (conformalDouble.{u} n hn)) =
      ⋃ i, (gridDoubleChart.{u} n hn i).symm '' T i := by
    apply eq_univ_iff_forall.mpr _ |>.symm
    intro x
    obtain ⟨i, hi⟩ := gridDoubleChart_cover.{u} n hn x
    let e := gridDoubleChart.{u} n hn i
    exact mem_iUnion.mpr ⟨i, e x, e.map_source hi, e.left_inv hi⟩
  rw [hcover]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  have hd (i : GridIndex n) :
      geometricMeasure 3 (conformalDouble.{u} n hn) ((gridDoubleChart.{u} n hn i).symm '' T i) ≤
        (6 : ℝ≥0∞) ^ 3 * b *
          volume (ball (0 : Model 3) (match i with | .inl _ => 3 | .inr _ => 2 * NeckGrid.holeRadius n)) := by
    let e := gridDoubleChart.{u} n hn i
    refine (gridDoubleChart_volume_le.{u} n hn i 3 e.open_target.measurableSet Subset.rfl).trans ?_
    rw [mul_assoc]
    gcongr
    exact (hcompare (T i) e.open_target.measurableSet).trans
      (mul_le_mul_right (measure_mono (gridDoubleChart_target_subset.{u} n hn i)) _)
  refine (Finset.sum_le_sum (fun i _ => hd i)).trans ?_
  rw [← Finset.mul_sum, Fintype.sum_sum_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_option, Fintype.card_unit, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  have hsmall : (n : ℝ≥0∞) ^ 3 *
      volume (ball (0 : Model 3) (2 * NeckGrid.holeRadius n)) ≤ c := by
    rw [EuclideanSpace.volume_ball_fin_three]
    change _ * (_ * c) ≤ c
    rw [← mul_assoc, ← mul_pow]
    have hnr : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hr : (n : ℝ) * (2 * NeckGrid.holeRadius n) ≤ 1 := by
      unfold NeckGrid.holeRadius
      field_simp
      nlinarith only [pow_le_pow_left₀ zero_le_one hn' 2]
    have hnr' : (n : ℝ≥0∞) * ENNReal.ofReal (2 * NeckGrid.holeRadius n) ≤ 1 := by
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hnr.le, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hr
    simpa using (mul_le_mul_left (pow_le_pow_left' hnr' 3) c)
  have hinside : 4 * V + (n : ℝ≥0∞) ^ 3 *
      volume (ball (0 : Model 3) (2 * NeckGrid.holeRadius n)) ≤ 4 * V + c :=
    add_le_add le_rfl hsmall
  unfold gridVolumeConst
  convert mul_le_mul_right hinside ((6 : ℝ≥0∞) ^ 3 * b) using 1 <;>
    first | rfl | (push_cast; norm_num [V])

set_option maxHeartbeats 1200000 in
theorem grid_gradSq_integrable {f : conformalDouble.{u} n hn → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) 1 f) :
    Integrable (fun x => ‖mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) f x‖ ^ 2)
      (geometricMeasure 3 (conformalDouble.{u} n hn)) := by
  obtain ⟨_, b, _, hb, hcompare⟩ := geometricMeasure_euclidean_compare 3
  have hle := grid_volume_le.{u} n hn (fun s hs => (hcompare s hs).2)
  letI : IsFiniteMeasure (geometricMeasure 3 (conformalDouble.{u} n hn)) :=
    ⟨hle.trans_lt (gridVolumeConst_lt_top hb)⟩
  exact ((grid_gradNorm_continuous.{u} n hn hf).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

set_option maxHeartbeats 1200000 in
theorem grid_seam_subset :
    (Subtype.val : gridSheet.{u} n hn → conformalDouble.{u} n hn) '' gridSeam.{u} n hn ⊆
      ⋃ j : Fin 3 → Fin n, (gridDoubleChart.{u} n hn (.inr j)).symm ''
        sphere 0 (NeckGrid.holeRadius n) := by
  let P := Conf.{u} n hn
  rintro x ⟨⟨_, ⟨y, rfl⟩⟩, hx, rfl⟩
  change NeckDouble.left P.seam y ∈ range (NeckDouble.right P.seam) at hx
  obtain ⟨v, hv⟩ := hx
  have hy := ((NeckDouble.left_eq_right_iff P.seam P.seam_closed).mp hv.symm).2
  obtain ⟨j, hj⟩ := P.seam_covered hy
  let e := gridDoubleChart.{u} n hn (.inr j)
  have he : NeckDouble.left P.seam y ∈ e.source := hj
  refine mem_iUnion.mpr ⟨j, e (NeckDouble.left P.seam y), ?_, e.left_inv he⟩
  rw [Metric.mem_sphere, dist_zero_right]
  change ‖(P.collar j).forward (NeckDouble.left P.seam y)‖ = P.radius
  rw [(P.collar j).forward_left y]
  exact ((P.collar j).seam_iff y hj).mp hy

def gridAreaConst : ℝ≥0∞ := 6 ^ 2 * geometricMeasure 2 (Model 3) (sphere 0 1)

theorem gridAreaConst_lt_top : gridAreaConst < ⊤ :=
  ENNReal.mul_lt_top (by norm_num) unitSphere_area_finite

set_option maxHeartbeats 1200000 in
theorem grid_seam_area :
    letI := gridSheetMetric.{u} n hn
    letI : MeasurableSpace (gridSheet.{u} n hn) := borel _
    letI : BorelSpace (gridSheet.{u} n hn) := ⟨rfl⟩
    geometricMeasure 2 (gridSheet.{u} n hn) (gridSeam.{u} n hn) ≤
      gridAreaConst * ENNReal.ofReal (((n : ℝ) ^ 3)⁻¹) := by
  letI := gridSheetMetric.{u} n hn
  letI : MeasurableSpace (gridSheet.{u} n hn) := borel _
  letI : BorelSpace (gridSheet.{u} n hn) := ⟨rfl⟩
  let P := Conf.{u} n hn
  let a := NeckGrid.holeRadius n
  have ha : 0 < a := P.radius_pos
  let F (j : Fin 3 → Fin n) :=
    (gridDoubleChart.{u} n hn (.inr j)).symm '' sphere 0 a
  have hsource (j : Fin 3 → Fin n) : sphere 0 a ⊆ (gridDoubleChart.{u} n hn (.inr j)).target := by
    intro z hz
    have h : ‖z‖ = a := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    change a / 2 < ‖z‖ ∧ ‖z‖ < 2 * a
    rw [h]
    constructor <;> linarith
  have hF (j : Fin 3 → Fin n) : geometricMeasure 2 (conformalDouble.{u} n hn) (F j) ≤
      gridAreaConst * (ENNReal.ofReal a) ^ 2 := by
    refine (gridDoubleChart_volume_le.{u} n hn (.inr j) 2 isClosed_sphere.measurableSet
      (hsource j)).trans ?_
    unfold gridAreaConst
    rw [mul_assoc, mul_comm (geometricMeasure 2 (Model 3) (sphere 0 1))]
    exact mul_le_mul_right (sphere_area_le ha) _
  have hcoe : Isometry (Subtype.val : gridSheet.{u} n hn → conformalDouble.{u} n hn) :=
    isometry_subtype_coe
  rw [← NeckDouble.geometricMeasure_isometry hcoe]
  refine (measure_mono (grid_seam_subset.{u} n hn)).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun j _ => hF j).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [mul_left_comm]
  apply mul_le_mul_right
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_pow hn'.le,
    ← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [a, NeckGrid.holeRadius]
  field_simp
  norm_num

private theorem chart_image_eq {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (e : OpenPartialHomeomorph X Z) (A : Set Z) :
    e.symm '' (A ∩ e.target) = e ⁻¹' A ∩ e.source := by
  ext x
  constructor
  · rintro ⟨z, ⟨hz, ht⟩, rfl⟩
    refine ⟨?_, e.map_target ht⟩
    change e (e.symm z) ∈ A
    rwa [e.right_inv ht]
  · rintro ⟨hx, hs⟩
    exact ⟨e x, ⟨hx, e.map_source hs⟩, e.left_inv hs⟩

private theorem chart_piecewise_measurable {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (e : OpenPartialHomeomorph X (Model 3))
    [DecidablePred (· ∈ e.source)] :
    Measurable (e.source.piecewise e (fun _ => 0)) :=
  e.continuousOn.measurable_piecewise continuousOn_const e.open_source.measurableSet

set_option maxHeartbeats 1300000 in
theorem gridDoubleChart_volume_ge (i : GridIndex n) (d : ℕ) {s : Set (Model 3)}
    (hs : MeasurableSet s) (hsub : s ⊆ (gridDoubleChart.{u} n hn i).target) :
    geometricMeasure d (Model 3) s ≤
      geometricMeasure d (conformalDouble.{u} n hn) ((gridDoubleChart.{u} n hn i).symm '' s) := by
  classical
  let e := gridDoubleChart.{u} n hn i
  have hm : MeasurableSet (e.symm '' s) := by
    have ht := e.open_source.measurableSet
    rw [← inter_eq_left.mpr hsub, chart_image_eq]
    have hp := (chart_piecewise_measurable e hs).inter ht
    convert hp using 1
    ext x
    by_cases hx : x ∈ e.source <;> simp [hx]
  have hi : e '' (e.symm '' s) = s := by
    rw [image_image]
    exact (image_congr (fun x hx => e.right_inv (hsub hx))).trans (image_id s)
  have hd : ContMDiffOn 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) 1 e e.source :=
    contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, Model 3)) (n := 1) (gridDoubleChart_atlas.{u} n hn i))
  have hLip := NeckMetric.locally_lipschitzOn_open_of_mfderiv_le e.open_source hd 1
    (fun x hx v => by simpa using gridDoubleChart_deriv.{u} n hn i hx v)
  have hl : ∀ x ∈ e.source, ∃ U, IsOpen U ∧ x ∈ U ∧ LipschitzOnWith 1 e (U ∩ e.source) := by
    intro x hx
    obtain ⟨U, hU, hxU, _, hL⟩ := hLip x hx
    exact ⟨U, hU, hxU, hL.mono inter_subset_left⟩
  have h := NeckMetric.geometricMeasure_image_le_of_locally_lipschitz hl d hm
    (image_subset_iff.mpr (fun z hz => e.map_target (hsub hz)))
  simpa [hi] using h

set_option maxHeartbeats 1200000 in
theorem gridDoubleChart_map_compare (i : GridIndex n) {a b : ℝ≥0∞}
    (hcmp : ∀ s : Set (Model 3), MeasurableSet s →
      a * volume s ≤ geometricMeasure 3 (Model 3) s ∧
      geometricMeasure 3 (Model 3) s ≤ b * volume s) :
    let e := gridDoubleChart.{u} n hn i
    let ν := Measure.map e ((geometricMeasure 3 (conformalDouble.{u} n hn)).restrict e.source)
    a • volume.restrict e.target ≤ ν ∧ ν ≤ ((6 : ℝ≥0∞) ^ 3 * b) • volume.restrict e.target := by
  classical
  intro e ν
  let μ := geometricMeasure 3 (conformalDouble.{u} n hn)
  have he : AEMeasurable e (μ.restrict e.source) := by
    apply (chart_piecewise_measurable e).aemeasurable.congr
    filter_upwards [ae_restrict_mem e.open_source.measurableSet (μ := μ)] with x hx
    exact piecewise_eq_of_mem e.source e (fun _ => 0) hx
  have hmap (s : Set (Model 3)) (hs : MeasurableSet s) :
      ν s = μ (e.symm '' (s ∩ e.target)) := by
    rw [Measure.map_apply_of_aemeasurable he hs,
      Measure.restrict_apply₀ (he.nullMeasurableSet_preimage hs), chart_image_eq]
  constructor
  · refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs, hmap s hs]
    exact ((hcmp _ (hs.inter e.open_target.measurableSet)).1).trans
      (gridDoubleChart_volume_ge.{u} n hn i 3 (hs.inter e.open_target.measurableSet) inter_subset_right)
  · refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs, hmap s hs, mul_assoc]
    exact (gridDoubleChart_volume_le.{u} n hn i 3 (hs.inter e.open_target.measurableSet)
      inter_subset_right).trans (mul_le_mul_right ((hcmp _ (hs.inter e.open_target.measurableSet)).2) _)

theorem gridDoubleChart_volume_ge_open (i : GridIndex n) (d : ℕ) {s : Set (Model 3)}
    (hs : IsOpen s) (hsub : s ⊆ (gridDoubleChart.{u} n hn i).target) :
    geometricMeasure d (Model 3) s ≤
      geometricMeasure d (conformalDouble.{u} n hn) ((gridDoubleChart.{u} n hn i).symm '' s) :=
  gridDoubleChart_volume_ge.{u} n hn i d hs.measurableSet hsub

set_option maxHeartbeats 1200000 in
theorem gridVolume_probe (s : Bool) :
    let z := EuclideanSpace.single (0 : Fin 3) (2 : ℝ)
    ball z (1 / 4) ⊆ (gridDoubleChart.{u} n hn (.inl (s, none))).target := by
  intro z w hw
  let P := Conf.{u} n hn
  have hz : ‖z‖ = 2 := by simp [z, EuclideanSpace.norm_single]
  have hw' : ‖w - z‖ < 1 / 4 := by simpa only [mem_ball, dist_eq_norm] using hw
  have hupper : ‖w‖ < 3 := by
    have h := norm_add_le (w-z) z
    rw [sub_add_cancel, hz] at h
    linarith only [h, hw']
  have hlower : 1 < ‖w‖ := by
    have h := norm_add_le (z-w) w
    rw [sub_add_cancel, norm_sub_rev z w, hz] at h
    linarith only [h, hw']
  change w ∈ P.chart.target ∧ P.chart.symm w ∉ P.closedHoles P.radius
  have ht : w ∈ P.chart.target := by
    change w ∈ (gridChart.{u} true).target
    rw [NeckStereo.pairChart_target pole.{u} gridIsometry.{u} true, mem_ball, dist_zero_right]
    exact hupper
  refine ⟨ht, ?_⟩
  intro hc
  obtain ⟨j, hj⟩ := (P.coord_in_closedHoles (P.chart.map_target ht)
    (show P.radius ≤ 2 * P.radius by linarith [P.radius_pos])).mp hc
  rw [P.chart.right_inv ht, dist_eq_norm] at hj
  have hx : ‖w - NeckGrid.position j‖ ≤ 3 * NeckGrid.holeRadius n :=
    hj.trans (by change P.radius ≤ 3 * P.radius; linarith [P.radius_pos])
  exact (not_lt_of_gt hlower) (support_norm hn j hx)

set_option maxHeartbeats 1200000 in
theorem grid_interior_volume_ge :
    letI := gridSheetMetric.{u} n hn
    letI : MeasurableSpace (gridSheet.{u} n hn) := borel _
    letI : BorelSpace (gridSheet.{u} n hn) := ⟨rfl⟩
    geometricMeasure 3 (Model 3) (ball (EuclideanSpace.single (0 : Fin 3) (2 : ℝ)) (1 / 4)) ≤
      geometricMeasure 3 (gridSheet.{u} n hn) (gridSeam.{u} n hn)ᶜ := by
  letI := gridSheetMetric.{u} n hn
  letI : MeasurableSpace (gridSheet.{u} n hn) := borel _
  letI : BorelSpace (gridSheet.{u} n hn) := ⟨rfl⟩
  let P := Conf.{u} n hn
  let e := gridDoubleChart.{u} n hn (.inl (true, none))
  refine (gridDoubleChart_volume_ge_open.{u} n hn (.inl (true, none)) 3 isOpen_ball
    (gridVolume_probe.{u} n hn true)).trans ?_
  have hcoe : Isometry (Subtype.val : gridSheet.{u} n hn → conformalDouble.{u} n hn) :=
    isometry_subtype_coe
  rw [← NeckDouble.geometricMeasure_isometry hcoe]
  apply measure_mono
  rintro x ⟨z, hz, rfl⟩
  let y := (gridInterior.{u} n hn none).symm z
  have hy : y ∈ (gridInterior.{u} n hn none).source :=
    (gridInterior.{u} n hn none).map_target (gridVolume_probe.{u} n hn true hz)
  change NeckDouble.left P.seam y ∈ _
  refine ⟨⟨NeckDouble.left P.seam y, ⟨y, rfl⟩⟩, ?_, rfl⟩
  intro h
  change NeckDouble.left P.seam y ∈ range (NeckDouble.right P.seam) at h
  obtain ⟨v, hv⟩ := h
  exact P.baseCharts_avoid_seam (fun _ : Unit => gridChart.{u} false) none hy
    ((NeckDouble.left_eq_right_iff P.seam P.seam_closed).mp hv.symm).2

end
end NeckExample

end


open scoped Bundle ContDiff ENNReal Manifold NNReal Topology
open Set MeasureTheory Bundle Manifold Metric
open OMA.S_mo_75812


section

open OMA.S_mo_75812 Set Metric
open scoped RealInnerProductSpace

namespace NeckBalls

abbrev E := Model 3

theorem segment_mem_annulus {a : ℝ} (ha : 0 < a) {x y : E}
    (hx : ‖x‖ = a) (hy : ‖y‖ = a) (hxy : 0 ≤ ⟪x, y⟫) :
    segment ℝ x y ⊆ {z : E | a / 2 < ‖z‖ ∧ ‖z‖ < 2 * a} := by
  intro z hz
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  change a / 2 < ‖s • x + t • y‖ ∧ ‖s • x + t • y‖ < 2 * a
  have hup := norm_add_le (s • x) (t • y)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht, hx, hy,
    ← add_mul, hst, one_mul] at hup
  refine ⟨?_, hup.trans_lt (by linarith)⟩
  have hsq : a ^ 2 / 2 ≤ ‖s • x + t • y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs,
      Real.norm_of_nonneg ht, hx, hy, real_inner_smul_left, real_inner_smul_right]
    have hst' : 1 ≤ 2 * (s ^ 2 + t ^ 2) := by nlinarith [sq_nonneg (s - t), congrArg (· ^ 2) hst]
    have h := mul_le_mul_of_nonneg_right hst' (sq_nonneg a)
    have h' : 0 ≤ s * (t * ⟪x, y⟫) := by positivity
    nlinarith only [h, h']
  by_contra! h
  have h' := pow_le_pow_left₀ (norm_nonneg (s • x + t • y)) h 2
  nlinarith [sq_pos_of_pos ha]

theorem exists_orthogonal_sphere {x y : E} {a : ℝ} (ha : 0 < a) :
    ∃ z : E, ‖z‖ = a ∧ ⟪x, z⟫ = 0 ∧ ⟪y, z⟫ = 0 := by
  classical
  let P : Submodule ℝ E := Submodule.span ℝ ({x, y} : Set E)
  have hp : Module.finrank ℝ P ≤ 2 := by
    have h := (finrank_span_finset_le_card (R := ℝ) ({x,y} : Finset E)).trans
      (show ({x,y} : Finset E).card ≤ 2 from (Finset.card_insert_le _ _).trans_eq (by simp))
    have he : (↑({x,y} : Finset E) : Set E) = ({x,y} : Set E) := Finset.coe_pair
    rw [Set.finrank, he] at h
    exact h
  have hdim : Module.finrank ℝ P + Module.finrank ℝ Pᗮ = 3 := by
    rw [Submodule.finrank_add_finrank_orthogonal]
    simp [E, Model]
  have hne : Pᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnorm := norm_pos_iff.mpr hw₀
  let z := (a / ‖w‖) • w
  have hz : z ∈ Pᗮ := (Pᗮ).smul_mem _ hw
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [show z = (a / ‖w‖) • w by rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact div_mul_cancel₀ _ hnorm.ne'
  · exact ((P.mem_orthogonal z).mp hz) x (Submodule.subset_span (by simp))
  · exact ((P.mem_orthogonal z).mp hz) y (Submodule.subset_span (by simp))

theorem annulus_shortcut {M : Type*} [PseudoMetricSpace M] (f : E → M) {a K : ℝ}
    (ha : 0 < a) (hK : 0 ≤ K)
    (hsegment : ∀ x y : E, segment ℝ x y ⊆ {z : E | a / 2 < ‖z‖ ∧ ‖z‖ < 2 * a} →
      dist (f x) (f y) ≤ K * dist x y) :
    ∀ x y : E, ‖x‖ = a → ‖y‖ = a →
      dist (f x) (f y) ≤ 4 * K * dist x y := by
  intro x y hx hy
  by_cases h : 0 ≤ ⟪x, y⟫
  · exact (hsegment x y (segment_mem_annulus ha hx hy h)).trans
      (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  · obtain ⟨z, hz, hzx, hzy⟩ := exists_orthogonal_sphere (x := x) (y := y) ha
    have hxz := hsegment x z (segment_mem_annulus ha hx hz (by rw [hzx]))
    have hzy' := hsegment z y (segment_mem_annulus ha hz hy (by rw [real_inner_comm, hzy]))
    have ha' : a ≤ dist x y := by
      rw [dist_eq_norm]
      by_contra! hh
      have hh' := pow_lt_pow_left₀ hh (norm_nonneg (x - y)) (by decide : 2 ≠ 0)
      rw [norm_sub_sq_real, hx, hy] at hh'
      push Not at h
      nlinarith [sq_pos_of_pos ha]
    have hbound (p q : E) (hp : ‖p‖ = a) (hq : ‖q‖ = a) : dist p q ≤ 2 * a := by
      have hd := dist_triangle p 0 q
      rw [dist_zero_right, dist_zero_left, hp, hq] at hd
      linarith
    calc
      dist (f x) (f y) ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle _ _ _
      _ ≤ K * dist x z + K * dist z y := add_le_add hxz hzy'
      _ ≤ K * (2 * a) + K * (2 * a) :=
        add_le_add (mul_le_mul_of_nonneg_left (hbound x z hx hz) hK)
          (mul_le_mul_of_nonneg_left (hbound z y hz hy) hK)
      _ = 4 * K * a := by ring
      _ ≤ 4 * K * dist x y := mul_le_mul_of_nonneg_left ha' (by positivity)

end NeckBalls

end


section
open Set Filter Metric
open scoped Topology

namespace NeckBalls

theorem detour_bound_interval {J M : Type*} [DecidableEq J] [PseudoMetricSpace M]
    (O : J → Set ℝ) (hO : ∀ j, IsOpen (O j))
    (hD : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (f : ℝ → M) (K l u : ℝ) (F : Finset J)
    (hlinear : ∀ a b, l ≤ a → b ≤ u → a ≤ b → Icc a b ⊆ (⋃ j, O j)ᶜ →
      dist (f a) (f b) ≤ K * (b - a))
    (hcross : ∀ j a b, l ≤ a → b ≤ u → a ≤ b → a ∈ frontier (O j) → b ∈ frontier (O j) →
      dist (f a) (f b) ≤ K * (b - a)) :
    ∀ a b, l ≤ a → b ≤ u → a ≤ b →
      a ∈ (⋃ j, O j)ᶜ → b ∈ (⋃ j, O j)ᶜ →
      (∀ j ∉ F, Disjoint (Icc a b) (O j)) →
      dist (f a) (f b) ≤ K * (b - a) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro a b hla hbu hab _ _ h
    exact hlinear a b hla hbu hab (fun t ht hbad => by
      obtain ⟨j, hj⟩ := mem_iUnion.mp hbad
      exact Set.disjoint_left.mp (h j (by simp)) ht hj)
  | @insert i F hi ih =>
    intro a b hla hbu hab ha hb havoid
    let C := closure (O i ∩ Icc a b)
    have hC₁ : C ⊆ Icc a b := closure_minimal inter_subset_right isClosed_Icc
    have hC₂ : C ⊆ closure (O i) := closure_mono inter_subset_left
    have hcompact : IsCompact C := isCompact_Icc.of_isClosed_subset isClosed_closure hC₁
    rcases C.eq_empty_or_nonempty with hC | hC
    · apply ih a b hla hbu hab ha hb
      intro j hj
      by_cases hji : j = i
      · subst j
        exact Set.disjoint_left.mpr fun t ht ht' =>
          (show t ∉ C by simp [hC]) (subset_closure ⟨ht', ht⟩)
      · exact havoid j (by simpa [hji] using hj)
    · obtain ⟨p, hp⟩ := hcompact.exists_isLeast hC
      obtain ⟨q, hq⟩ := hcompact.exists_isGreatest hC
      have hap : a ≤ p := (hC₁ hp.1).1
      have hqb : q ≤ b := (hC₁ hq.1).2
      have hpq : p ≤ q := hp.2 hq.1
      have hpi : p ∉ O i := by
        intro ht
        have hap' : a < p := lt_of_le_of_ne hap
          (fun e => ha (mem_iUnion.mpr ⟨i, e.symm ▸ ht⟩))
        letI : (𝓝[<] p).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hap'⟩
        have hnear : O i ∈ 𝓝[<] p := mem_nhdsWithin_of_mem_nhds ((hO i).mem_nhds ht)
        obtain ⟨u, hu₁, hu₂⟩ := Filter.nonempty_of_mem (inter_mem hnear (Ioo_mem_nhdsLT hap'))
        exact (not_lt_of_ge (hp.2 (subset_closure ⟨hu₁, hu₂.1.le, hu₂.2.le.trans (hpq.trans hqb)⟩))) hu₂.2
      have hqi : q ∉ O i := by
        intro ht
        have hqb' : q < b := lt_of_le_of_ne hqb
          (fun e => hb (mem_iUnion.mpr ⟨i, e ▸ ht⟩))
        letI : (𝓝[>] q).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, hqb'⟩
        have hnear : O i ∈ 𝓝[>] q := mem_nhdsWithin_of_mem_nhds ((hO i).mem_nhds ht)
        obtain ⟨u, hu₁, hu₂⟩ := Filter.nonempty_of_mem (inter_mem hnear (Ioo_mem_nhdsGT hqb'))
        exact (not_lt_of_ge (hq.2 (subset_closure ⟨hu₁, (hap.trans hpq).trans hu₂.1.le, hu₂.2.le⟩))) hu₂.1
      have houtside {t : ℝ} (ht : t ∈ C) (ht' : t ∉ O i) : t ∈ (⋃ j, O j)ᶜ := by
        intro H
        obtain ⟨j, hj⟩ := mem_iUnion.mp H
        by_cases e : j = i
        · exact ht' (e ▸ hj)
        · exact Set.disjoint_left.mp (hD (Ne.symm e)) (hC₂ ht) (subset_closure hj)
      have hpf : p ∈ frontier (O i) := by
        rw [(hO i).frontier_eq]
        exact ⟨hC₂ hp.1, hpi⟩
      have hqf : q ∈ frontier (O i) := by
        rw [(hO i).frontier_eq]
        exact ⟨hC₂ hq.1, hqi⟩
      have hleft := ih a p hla ((hpq.trans hqb).trans hbu) hap ha (houtside hp.1 hpi) (by
        intro j hj
        by_cases hji : j = i
        · subst j
          apply Set.disjoint_left.mpr
          intro t ht hti
          have hpt : p ≤ t :=
            hp.2 (subset_closure ⟨hti, ht.1, ht.2.trans (hpq.trans hqb)⟩)
          exact hpi ((le_antisymm hpt ht.2) ▸ hti)
        · exact (havoid j (by simpa [hji] using hj)).mono_left
            (Icc_subset_Icc_right (hpq.trans hqb)))
      have hright := ih q b (hla.trans (hap.trans hpq)) hbu hqb (houtside hq.1 hqi) hb (by
        intro j hj
        by_cases hji : j = i
        · subst j
          apply Set.disjoint_left.mpr
          intro t ht hti
          have htq : t ≤ q :=
            hq.2 (subset_closure ⟨hti, (hap.trans hpq).trans ht.1, ht.2⟩)
          exact hqi ((le_antisymm htq ht.1) ▸ hti)
        · exact (havoid j (by simpa [hji] using hj)).mono_left
            (Icc_subset_Icc_left (hap.trans hpq)))
      have hmid := hcross i p q (hla.trans hap) (hqb.trans hbu) hpq hpf hqf
      have h₁ := dist_triangle (f a) (f p) (f b)
      have h₂ := dist_triangle (f p) (f q) (f b)
      linarith only [hleft, hright, hmid, h₁, h₂]

end NeckBalls


namespace NeckBalls

theorem punctured_segment_bound {M J : Type*} [PseudoMetricSpace M] [Fintype J]
    (T : Set E) (hT : Convex ℝ T) (c : J → E) {a K : ℝ}
    (hD : Pairwise fun i j => Disjoint (closedBall (c i) a) (closedBall (c j) a))
    (f : E → M) (hK : 0 ≤ K)
    (hsafe : ∀ x y, segment ℝ x y ⊆ T \ ⋃ i, ball (c i) a → dist (f x) (f y) ≤ K * dist x y)
    (hshortcut : ∀ i x y, x ∈ T → y ∈ T → dist x (c i) = a → dist y (c i) = a →
      dist (f x) (f y) ≤ K * dist x y)
    {x y : E} (hx : x ∈ T \ ⋃ i, ball (c i) a) (hy : y ∈ T \ ⋃ i, ball (c i) a) :
    dist (f x) (f y) ≤ K * dist x y := by
  classical
  let z (t : ℝ) := x + t • (y - x)
  let O (i : J) := z ⁻¹' ball (c i) a
  have hz : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have hz₀ : z 0 = x := by simp [z]
  have hz₁ : z 1 = y := by simp [z]
  have hO (i : J) : IsOpen (O i) := isOpen_ball.preimage hz
  have hclosure (i : J) : closure (O i) ⊆ z ⁻¹' closedBall (c i) a :=
    closure_minimal (preimage_mono ball_subset_closedBall) (isClosed_closedBall.preimage hz)
  have hD' : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)) := by
    intro i j hij
    exact ((hD hij).preimage z).mono (hclosure i) (hclosure j)
  have hdist {s t : ℝ} (hst : s ≤ t) : dist (z s) (z t) = (t-s) * dist x y := by
    have he : z t - z s = (t-s) • (y-x) := by rw [sub_smul]; dsimp [z]; abel
    rw [dist_comm (z s), dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hst),
      ← dist_eq_norm, dist_comm y]
  have hzT {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : z t ∈ T := by
    apply hT.segment_subset hx.1 hy.1
    refine ⟨1-t, t, sub_nonneg.mpr ht.2, ht.1, by ring, ?_⟩
    dsimp [z]
    rw [sub_smul, smul_sub, one_smul]
    abel
  have hzoutside {t : ℝ} (ht : t ∈ (⋃ i, O i)ᶜ) : z t ∉ ⋃ i, ball (c i) a :=
    fun h => by obtain ⟨i, hi⟩ := mem_iUnion.mp h; exact ht (mem_iUnion.mpr ⟨i, hi⟩)
  have hfront {i : J} {t : ℝ} (ht : t ∈ frontier (O i)) : dist (z t) (c i) = a := by
    rw [(hO i).frontier_eq] at ht
    exact le_antisymm (mem_closedBall.mp (hclosure i ht.1)) (not_lt.mp ht.2)
  have hlocal (s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t)
      (havoid : Icc s t ⊆ (⋃ i, O i)ᶜ) : dist (f (z s)) (f (z t)) ≤
        (K * dist x y) * (t - s) := by
    rw [mul_assoc, mul_comm (dist x y)]
    rw [← hdist hst]
    apply hsafe
    rintro v ⟨q, r, hq, hr, hqr, rfl⟩
    have hmem : q * s + r * t ∈ Icc s t := by
      constructor
      · nlinarith only [mul_nonneg hr (sub_nonneg.mpr hst), congrArg (· * s) hqr]
      · nlinarith only [mul_nonneg hq (sub_nonneg.mpr hst), congrArg (· * t) hqr]
    have he : q • z s + r • z t = z (q*s + r*t) := by
      dsimp [z]
      simp only [smul_add, smul_smul, add_smul]
      rw [show q • x + (q * s) • (y - x) + (r • x + (r * t) • (y - x)) =
      (q • x + r • x) + ((q * s) • (y - x) + (r * t) • (y - x)) by ac_rfl,
      ← add_smul, hqr, one_smul]
    rw [he]
    exact ⟨hzT ⟨hs.trans hmem.1, hmem.2.trans ht⟩, hzoutside (havoid hmem)⟩
  have hcross (i : J) (s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t)
      (hs' : s ∈ frontier (O i)) (ht' : t ∈ frontier (O i)) :
      dist (f (z s)) (f (z t)) ≤ (K * dist x y) * (t - s) := by
    rw [mul_assoc, mul_comm (dist x y), ← hdist hst]
    exact hshortcut i _ _ (hzT ⟨hs, hst.trans ht⟩) (hzT ⟨hs.trans hst, ht⟩)
      (hfront hs') (hfront ht')
  have h := detour_bound_interval O hO hD' (f ∘ z) (K * dist x y) 0 1 Finset.univ hlocal hcross
    0 1 le_rfl le_rfl zero_le_one
    (fun H => by obtain ⟨i, hi⟩ := mem_iUnion.mp H; exact hx.2 (mem_iUnion.mpr ⟨i, hz₀ ▸ hi⟩))
    (fun H => by obtain ⟨i, hi⟩ := mem_iUnion.mp H; exact hy.2 (mem_iUnion.mpr ⟨i, hz₁ ▸ hi⟩))
    (fun j hj => (hj (Finset.mem_univ j)).elim)
  simpa only [Function.comp_apply, hz₀, hz₁, sub_zero, mul_one] using h

end NeckBalls


end

section

open Set Metric
open scoped unitInterval

namespace NeckBalls

theorem of_local_interval_bound {M : Type*} [PseudoMetricSpace M] {a b K : ℝ}
    (hab : a ≤ b) (f : Icc a b → M)
    (hlocal : ∀ t : Icc a b, ∃ U : Set (Icc a b), IsOpen U ∧ t ∈ U ∧
      ∀ p ∈ U, ∀ q ∈ U, p ≤ q → dist (f p) (f q) ≤ K * ((q : ℝ) - p)) :
    dist (f ⟨a, left_mem_Icc.mpr hab⟩) (f ⟨b, right_mem_Icc.mpr hab⟩) ≤ K * (b - a) := by
  choose U hU ht hD using hlocal
  obtain ⟨t, ht₀, hmono, ⟨m, hlast⟩, hparts⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hU (fun p _ => mem_iUnion.mpr ⟨p, ht p⟩)
  have hstep (n : ℕ) : dist (f (t n)) (f (t (n + 1))) ≤ K * ((t (n + 1) : ℝ) - t n) := by
    obtain ⟨i, hi⟩ := hparts n
    have hle := hmono (Nat.le_add_right n 1)
    exact hD i _ (hi (left_mem_Icc.mpr hle)) _ (hi (right_mem_Icc.mpr hle)) hle
  have hsum (n : ℕ) : dist (f (t 0)) (f (t n)) ≤ K * ((t n : ℝ) - t 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have htri := dist_triangle (f (t 0)) (f (t n)) (f (t (n + 1)))
      linarith only [htri, ih, hstep n]
  have hzero : t 0 = ⟨a, left_mem_Icc.mpr hab⟩ := Subtype.ext ht₀
  have hend : t m = ⟨b, right_mem_Icc.mpr hab⟩ := Subtype.ext (hlast m le_rfl)
  simpa only [hzero, hend] using hsum m

theorem of_local_segment_bound {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace M] {S : Set E} {x y : E} {K : ℝ} (f : E → M) (hseg : segment ℝ x y ⊆ S)
    (hlocal : ∀ z ∈ S, ∃ U : Set E, IsOpen U ∧ z ∈ U ∧
      ∀ p ∈ U ∩ S, ∀ q ∈ U ∩ S, dist (f p) (f q) ≤ K * dist p q) :
    dist (f x) (f y) ≤ K * dist x y := by
  let z (t : Icc (0 : ℝ) 1) := x + (t : ℝ) • (y - x)
  have hz : Continuous z := continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hzS (t : Icc (0 : ℝ) 1) : z t ∈ S := by
    apply hseg
    refine ⟨1 - (t : ℝ), t, sub_nonneg.mpr t.2.2, t.2.1, by ring, ?_⟩
    dsimp [z]
    rw [sub_smul, smul_sub, one_smul]
    abel
  have hdist (p q : Icc (0 : ℝ) 1) (hpq : p ≤ q) :
      dist (z p) (z q) = ((q : ℝ) - p) * dist x y := by
    have h : 0 ≤ (q : ℝ) - p := sub_nonneg.mpr hpq
    rw [dist_comm (z p), dist_eq_norm, dist_comm x y, dist_eq_norm]
    have he : z q - z p = ((q : ℝ) - p) • (y - x) := by
      rw [sub_smul]
      dsimp [z]
      abel
    rw [he, norm_smul, Real.norm_of_nonneg h]
  have h := of_local_interval_bound (K := K * dist x y) (by norm_num : (0 : ℝ) ≤ 1)
    (f ∘ z) (by
      intro t
      obtain ⟨U, hU, hzt, hD⟩ := hlocal (z t) (hzS t)
      refine ⟨z ⁻¹' U, hU.preimage hz, hzt, fun p hp q hq hpq => ?_⟩
      simpa only [Function.comp_apply, hdist p q hpq, mul_left_comm (dist x y),
        ← mul_assoc, mul_comm ((q : ℝ) - p)] using hD (z p) ⟨hp, hzS p⟩ (z q) ⟨hq, hzS q⟩)
  simpa [z] using h

end NeckBalls

end

section

open Set MeasureTheory Metric
open OMA.S_mo_75812
open scoped NNReal

namespace NeckExample
noncomputable section

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

local instance : Nonempty (Conf.{u} n hn).seam := (Conf.{u} n hn).seam_nonempty
local instance : MetricSpace (conformalDouble.{u} n hn) := gridLengthMetric.{u} n hn

def gridSafeCoords : Set (Model 3) :=
  (Conf.{u} n hn).chart.target ∩ {z | ∀ j, (Conf.{u} n hn).radius ≤ dist z ((Conf.{u} n hn).center j)}

def gridChartPoint (z : Model 3) : (Conf.{u} n hn).Sheet := by
  classical
  let P := Conf.{u} n hn
  exact if hz : z ∈ gridSafeCoords.{u} n hn then
    ⟨P.chart.symm z, fun hp => by
      obtain ⟨j, hj⟩ := (P.coord_in_holes (P.chart.map_target hz.1)).mp hp
      rw [P.chart.right_inv hz.1] at hj
      exact (not_lt_of_ge (hz.2 j)) hj⟩
    else (Classical.choice P.seam_nonempty).val

theorem gridChartPoint_val {z : Model 3} (hz : z ∈ gridSafeCoords.{u} n hn) :
    (gridChartPoint.{u} n hn z).val = (Conf.{u} n hn).chart.symm z := by
  simp [gridChartPoint, hz]

def gridLift (z : Model 3) : conformalDouble.{u} n hn :=
  NeckDouble.left (Conf.{u} n hn).seam (gridChartPoint.{u} n hn z)

theorem gridLift_of_collar (j : Fin 3 → Fin n) {z : Model 3}
    (hz : z ∈ gridSafeCoords.{u} n hn) (hz' : dist z ((Conf.{u} n hn).center j) < 2 * (Conf.{u} n hn).radius) :
    gridLift.{u} n hn z = ((Conf.{u} n hn).collar j).backward (z - (Conf.{u} n hn).center j) := by
  let P := Conf.{u} n hn
  have hge : P.radius ≤ ‖z - P.center j‖ := by rw [← dist_eq_norm]; exact hz.2 j
  have hlt : ‖z - P.center j‖ < 2 * P.radius := by rwa [← dist_eq_norm]
  unfold gridLift
  rw [(P.collar j).backward_outer hge, (P.collar j).fromCoords_of_ge hge]
  congr 1
  apply Subtype.ext
  rw [gridChartPoint_val.{u} n hn hz]
  change P.chart.symm z = (P.collarBackward j ⟨z - P.center j, hge⟩).val
  rw [P.collarBackward_eq (show (⟨z - P.center j, hge⟩ : NeckDouble.Exterior P.radius) ∈
    NeckDouble.outerCollar P.radius from hlt), sub_add_cancel]

theorem gridLift_of_interior {z : Model 3} (hz : z ∈ gridSafeCoords.{u} n hn)
    (hz' : ∀ j, (Conf.{u} n hn).radius < dist z ((Conf.{u} n hn).center j)) :
    z ∈ (gridInterior.{u} n hn none).target ∧
      gridLift.{u} n hn z = NeckDouble.left (Conf.{u} n hn).seam ((gridInterior.{u} n hn none).symm z) := by
  let P := Conf.{u} n hn
  have hs : P.chart.symm z ∉ P.closedHoles P.radius := by
    intro h
    obtain ⟨j, hj⟩ := (P.coord_in_closedHoles (P.chart.map_target hz.1)
      (by linarith [P.radius_pos])).mp h
    rw [P.chart.right_inv hz.1] at hj
    exact (not_le_of_gt (hz' j)) hj
  refine ⟨⟨hz.1, hs⟩, ?_⟩
  unfold gridLift
  congr 1
  apply Subtype.ext
  rw [gridChartPoint_val.{u} n hn hz]
  change P.chart.symm z = (P.interiorBackward P.chart z).val
  exact (P.interiorBackward_eq P.chart (gridChartPoint_val.{u} n hn hz ▸ (gridChartPoint.{u} n hn z).property)).symm

theorem gridSafe_seam_or_interior {z : Model 3} (hz : z ∈ gridSafeCoords.{u} n hn) :
    (∃ j, dist z ((Conf.{u} n hn).center j) = (Conf.{u} n hn).radius) ∨
      ∀ j, (Conf.{u} n hn).radius < dist z ((Conf.{u} n hn).center j) := by
  by_cases h : ∃ j, dist z ((Conf.{u} n hn).center j) = (Conf.{u} n hn).radius
  · exact Or.inl h
  · refine Or.inr fun j => (hz.2 j).lt_of_ne ?_
    exact fun he => h ⟨j, he.symm⟩

end
end NeckExample

end

namespace NeckExample
noncomputable section

open NeckBalls

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]
local instance : Nonempty (Conf.{u} n hn).seam := (Conf.{u} n hn).seam_nonempty
local instance : MetricSpace (conformalDouble.{u} n hn) := gridLengthMetric.{u} n hn

set_option maxHeartbeats 1500000 in
theorem gridLift_local (z : Model 3) (hz : z ∈ gridSafeCoords.{u} n hn) :
    ∃ U : Set (Model 3), IsOpen U ∧ z ∈ U ∧
      ∀ p ∈ U ∩ gridSafeCoords.{u} n hn, ∀ q ∈ U ∩ gridSafeCoords.{u} n hn,
        dist (gridLift.{u} n hn p) (gridLift.{u} n hn q) ≤ 6 * dist p q := by
  let P := Conf.{u} n hn
  rcases gridSafe_seam_or_interior.{u} n hn hz with ⟨j, hj⟩ | hinterior
  · let e := gridDoubleChart.{u} n hn (.inr j)
    let w := z - P.center j
    have hw' : ‖w‖ = P.radius := by simpa only [w, ← dist_eq_norm] using hj
    have hw : w ∈ e.target := by
      change P.radius / 2 < ‖w‖ ∧ ‖w‖ < 2 * P.radius
      rw [hw']
      constructor <;> linarith [P.radius_pos]
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hw)
    refine ⟨ball z r, isOpen_ball, mem_ball_self hr, ?_⟩
    intro p hp q hq
    have hdist (u v : Model 3) : dist (u - P.center j) (v - P.center j) = dist u v := by
      rw [dist_eq_norm, dist_eq_norm, show u - P.center j - (v - P.center j) = u-v by abel]
    have hp' : p - P.center j ∈ ball w r := by simpa only [w, mem_ball, hdist] using hp.1
    have hq' : q - P.center j ∈ ball w r := by simpa only [w, mem_ball, hdist] using hq.1
    have hp'' : dist p (P.center j) < 2 * P.radius := by
      rw [dist_eq_norm]
      exact (hsub hp').2
    have hq'' : dist q (P.center j) < 2 * P.radius := by
      rw [dist_eq_norm]
      exact (hsub hq').2
    rw [gridLift_of_collar.{u} n hn j hp.2 hp'', gridLift_of_collar.{u} n hn j hq.2 hq'']
    have hL := gridDoubleChart_lipschitzOn_convex.{u} n hn (.inr j) hsub (convex_ball _ _)
    have h := hL.dist_le_mul _ hp' _ hq'
    rw [hdist] at h
    exact h
  · let e := gridDoubleChart.{u} n hn (.inl (true, none))
    have hzt : z ∈ e.target := (gridLift_of_interior.{u} n hn hz hinterior).1
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hzt)
    refine ⟨ball z r, isOpen_ball, mem_ball_self hr, ?_⟩
    have hstrict (p : Model 3) (hp : p ∈ ball z r) (j : Fin 3 → Fin n) :
        P.radius < dist p (P.center j) := by
      have hpt : p ∈ (gridInterior.{u} n hn none).target := hsub hp
      apply lt_of_not_ge
      exact fun h => hpt.2 ((P.coord_in_closedHoles (P.chart.map_target hpt.1)
        (by linarith [P.radius_pos])).mpr ⟨j, by rwa [P.chart.right_inv hpt.1]⟩)
    intro p hp q hq
    rw [(gridLift_of_interior.{u} n hn hp.2 (hstrict p hp.1)).2,
      (gridLift_of_interior.{u} n hn hq.2 (hstrict q hq.1)).2]
    exact (gridDoubleChart_lipschitzOn_convex.{u} n hn (.inl (true, none)) hsub
      (convex_ball _ _)).dist_le_mul _ hp.1 _ hq.1

theorem gridLift_segment {z w : Model 3} (hseg : segment ℝ z w ⊆ gridSafeCoords.{u} n hn) :
    dist (gridLift.{u} n hn z) (gridLift.{u} n hn w) ≤ 6 * dist z w :=
  of_local_segment_bound (gridLift.{u} n hn) hseg (gridLift_local.{u} n hn)

theorem gridCollar_shortcut (j : Fin 3 → Fin n) {z w : Model 3}
    (hz : ‖z‖ = (Conf.{u} n hn).radius) (hw : ‖w‖ = (Conf.{u} n hn).radius) :
    dist (((Conf.{u} n hn).collar j).backward z) (((Conf.{u} n hn).collar j).backward w) ≤
      24 * dist z w := by
  have h := annulus_shortcut (M := conformalDouble.{u} n hn) ((Conf.{u} n hn).collar j).backward
    (K := 6) (Conf.{u} n hn).radius_pos (by norm_num)
    (fun p q hpq =>
      (gridDoubleChart_lipschitzOn_convex.{u} n hn (.inr j) hpq (convex_segment _ _)).dist_le_mul
        _ (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)) z w hz hw
  norm_num at h ⊢
  exact h

end
end NeckExample


section

open OMA.S_mo_75812 MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NeckBalls


noncomputable def unitVolume : ℝ := Real.pi * 4 / 3

theorem unitVolume_pos : 0 < unitVolume := by unfold unitVolume; positivity

theorem volume_ball_real (x : E) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = unitVolume * r ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  change r ^ 3 * (ENNReal.ofReal unitVolume).toReal = _
  rw [ENNReal.toReal_ofReal unitVolume_pos.le, mul_comm]

theorem local_large {ι : Type*} [Fintype ι] (c : ι → E) (x : E) {a r : ℝ}
    (ha : 0 < a) (hr : 8 * a ≤ r)
    (hsep : Pairwise fun i j => 4 * a ≤ dist (c i) (c j)) :
    unitVolume * r ^ 3 / 2 ≤ volume.real (ball x r \ ⋃ i, ball (c i) a) := by
  classical
  let I := Finset.univ.filter fun i => (ball x r ∩ ball (c i) a).Nonempty
  let H := ⋃ i ∈ I, ball (c i) a
  let J := ⋃ i ∈ I, ball (c i) (2 * a)
  have hc (i : ι) (hi : i ∈ I) : dist (c i) x < r + a := by
    obtain ⟨q, hq, hq'⟩ := (Finset.mem_filter.mp hi).2
    have h₁ := mem_ball.mp hq
    have h₂ := mem_ball.mp hq'
    calc
      dist (c i) x ≤ dist (c i) q + dist q x := dist_triangle _ _ _
      _ < r + a := by rw [dist_comm (c i) q]; linarith
  have hsub : J ⊆ ball x (r + 3 * a) := by
    simp only [J, iUnion_subset_iff]
    intro i hi
    apply ball_subset_ball'
    linarith only [hc i hi]
  have hdisj : Set.PairwiseDisjoint (I : Set ι) (fun i => ball (c i) (2 * a)) := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro q hq hjq
    have h₁ := mem_ball.mp hq
    have h₂ := mem_ball.mp hjq
    have ht := dist_triangle (c i) q (c j)
    rw [dist_comm (c i) q] at ht
    linarith only [ht, hsep hij, h₁, h₂]
  have hJ : volume.real J = ∑ i ∈ I, volume.real (ball (c i) (2 * a)) :=
    measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball) (by intros; finiteness)
  have hH : volume.real H ≤ volume.real J / 8 := by
    have h := measureReal_biUnion_finset_le (μ := volume) I fun i => ball (c i) a
    rw [hJ, Finset.sum_div]
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [volume_ball_real _ ha.le, volume_ball_real _ (by positivity)]
    ring
  have hJ' : volume.real J ≤ volume.real (ball x (r + 3 * a)) := measureReal_mono hsub
  have hcut : ball x r \ ⋃ i, ball (c i) a = ball x r \ H := by
    ext y
    constructor
    · rintro ⟨hy, hout⟩
      exact ⟨hy, fun hh => by
        simp only [H, mem_iUnion, exists_prop] at hh
        obtain ⟨i, _, hi⟩ := hh
        exact hout (mem_iUnion.mpr ⟨i, hi⟩)⟩
    · rintro ⟨hy, hout⟩
      exact ⟨hy, fun hh => by
        obtain ⟨i, hi⟩ := mem_iUnion.mp hh
        have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hy, hi⟩⟩
        exact hout (by simp only [H, mem_iUnion, exists_prop]; exact ⟨i, hiI, hi⟩)⟩
  have hmeas : MeasurableSet H :=
    I.measurableSet_biUnion fun _ _ => measurableSet_ball
  have hHJ : H ⊆ J := by
    simp only [H, J]
    exact iUnion₂_mono fun _ _ => ball_subset_ball (by linarith)
  have hHfin : volume H ≠ ⊤ :=
    measure_ne_top_of_subset (hHJ.trans hsub) measure_ball_lt_top.ne
  have hbound : volume.real (ball x r) ≤ volume.real (ball x r \ H) + volume.real H := by
    rw [← measureReal_sdiff_add_inter (μ := volume) (s := ball x r) hmeas]
    exact add_le_add_right (measureReal_mono inter_subset_right hHfin) _
  have hrpos : 0 < r := by linarith
  rw [volume_ball_real _ hrpos.le] at hbound
  rw [volume_ball_real _ (by positivity)] at hJ'
  have hpow : (r + 3 * a) ^ 3 ≤ (11 * r / 8) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hpow' := mul_le_mul_of_nonneg_left hpow unitVolume_pos.le
  rw [hcut]
  nlinarith only [hbound, hH, hJ', hpow',
    mul_nonneg unitVolume_pos.le (pow_nonneg hrpos.le 3)]

theorem avoiding_one_ball (x c : E) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hx : a ≤ dist x c) :
    ∃ y : E, ball y (r / 4) ⊆ ball x r \ ball c a := by
  have hd : 0 < ‖x - c‖ := by rw [← dist_eq_norm]; exact ha.trans_le hx
  let t : ℝ := r / (2 * ‖x - c‖)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t * ‖x - c‖ = r / 2 := by dsimp [t]; field_simp
  let y := x + t • (x - c)
  have hyx : dist y x = r / 2 := by
    rw [dist_eq_norm]
    have he : y - x = t • (x - c) := by dsimp [y]; abel
    rw [he, norm_smul, Real.norm_of_nonneg ht, ht']
  have hyc : dist y c = dist x c + r / 2 := by
    rw [dist_eq_norm, dist_eq_norm x c]
    have he : y - c = (1 + t) • (x - c) := by
      dsimp [y]
      rw [add_smul, one_smul]
      abel
    rw [he, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, ht']
  refine ⟨y, fun z hz => ⟨ball_subset_ball' (by rw [hyx]; linarith) hz, fun hzc => ?_⟩⟩
  have ht := dist_triangle y z c
  rw [dist_comm y z, hyc] at ht
  linarith only [ht, hx, hr, mem_ball.mp hz, mem_ball.mp hzc]

theorem local_small {ι : Type*} (c : ι → E) (x : E) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hr' : r ≤ 8 * a) (hx : ∀ i, a ≤ dist x (c i))
    (hsep : Pairwise fun i j => 18 * a ≤ dist (c i) (c j)) :
    ∃ y : E, ball y (r / 4) ⊆ ball x r \ ⋃ i, ball (c i) a := by
  classical
  let A : Set ι := {i | (ball x r ∩ ball (c i) a).Nonempty}
  have hdist (i : ι) (hi : i ∈ A) : dist (c i) x < r + a := by
    obtain ⟨q, hq, hq'⟩ := hi
    have h₁ := mem_ball.mp hq
    have h₂ := mem_ball.mp hq'
    have h := dist_triangle (c i) q x
    rw [dist_comm (c i) q] at h
    linarith
  have hu (i j : ι) (hi : i ∈ A) (hj : j ∈ A) : i = j := by
    by_contra hij
    have ht := dist_triangle (c i) x (c j)
    rw [dist_comm x (c j)] at ht
    linarith only [ht, hdist i hi, hdist j hj, hsep hij, hr']
  by_cases h : A.Nonempty
  · obtain ⟨i, hi⟩ := h
    obtain ⟨y, hy⟩ := avoiding_one_ball x (c i) ha hr (hx i)
    refine ⟨y, fun z hz => ⟨(hy hz).1, fun hz' => ?_⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz'
    have hij := hu i j hi ⟨z, (hy hz).1, hj⟩
    exact (hy hz).2 (hij ▸ hj)
  · refine ⟨x, fun z hz => ⟨ball_subset_ball (by linarith) hz, fun hz' => ?_⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz'
    exact h ⟨j, z, ball_subset_ball (by linarith) hz, hj⟩

theorem local_volume {ι : Type*} [Fintype ι] (c : ι → E) (x : E) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hx : ∀ i, a ≤ dist x (c i))
    (hsep : Pairwise fun i j => 18 * a ≤ dist (c i) (c j)) :
    unitVolume * r ^ 3 / 64 ≤ volume.real (ball x r \ ⋃ i, ball (c i) a) := by
  by_cases h : 8 * a ≤ r
  · refine (show unitVolume * r ^ 3 / 64 ≤ unitVolume * r ^ 3 / 2 by
      nlinarith only [mul_nonneg unitVolume_pos.le (pow_nonneg hr.le 3)]).trans ?_
    exact local_large c x ha h (fun i j hij => by linarith only [hsep hij, ha])
  · obtain ⟨y, hy⟩ := local_small c x ha hr (le_of_not_ge h) hx hsep
    refine le_trans ?_ (measureReal_mono hy (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne))
    rw [volume_ball_real _ (by positivity)]
    ring_nf
    rfl

end NeckBalls


end

section
open Set MeasureTheory Metric Manifold
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology
open OMA.S_mo_75812

namespace NeckExample
noncomputable section

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

local instance : Nonempty (Conf.{u} n hn).seam := (Conf.{u} n hn).seam_nonempty
local instance : MetricSpace (conformalDouble.{u} n hn) := gridLengthMetric.{u} n hn
local instance : MeasurableSpace (conformalDouble.{u} n hn) := borel _
local instance : BorelSpace (conformalDouble.{u} n hn) := ⟨rfl⟩
local instance : MetricSpace (gridSheet.{u} n hn) := gridSheetMetric.{u} n hn
local instance : MeasurableSpace (gridSheet.{u} n hn) := borel _
local instance : BorelSpace (gridSheet.{u} n hn) := ⟨rfl⟩

set_option maxHeartbeats 1600000 in
theorem grid_safe_dist {z w : Model 3} (hz : z ∈ gridSafeCoords.{u} n hn)
    (hw : w ∈ gridSafeCoords.{u} n hn) :
    dist (gridLift.{u} n hn z) (gridLift.{u} n hn w) ≤ 24 * dist z w := by
  let P := Conf.{u} n hn
  have hT : P.chart.target = ball 0 3 := NeckStereo.pairChart_target pole.{u} gridIsometry.{u} true
  have hsafe : gridSafeCoords.{u} n hn = P.chart.target \ ⋃ j, ball (P.center j) P.radius := by
    ext v
    simp only [gridSafeCoords, mem_inter_iff, mem_setOf_eq, Set.mem_sdiff, mem_iUnion,
      not_exists, mem_ball, not_lt]
    rfl
  have hdisj : Pairwise fun i j : Fin 3 → Fin n =>
      Disjoint (closedBall (P.center i) P.radius) (closedBall (P.center j) P.radius) := by
    intro i j hij
    apply disjoint_left.mpr
    intro q hqi hqj
    have ht := dist_triangle (P.center i) q (P.center j)
    rw [dist_comm (P.center i) q] at ht
    linarith only [ht, mem_closedBall.mp hqi, mem_closedBall.mp hqj,
      P.separated hij, P.radius_pos]
  apply NeckBalls.punctured_segment_bound P.chart.target (hT ▸ convex_ball _ _)
    P.center hdisj (gridLift.{u} n hn) (by norm_num : (0 : ℝ) ≤ 24) ?_ ?_
    (hsafe ▸ hz) (hsafe ▸ hw)
  · intro u v huv
    rw [← hsafe] at huv
    exact (gridLift_segment.{u} n hn huv).trans (by gcongr; norm_num)
  · intro j u v hu hv huj hvj
    have hmem {q : Model 3} (hq : q ∈ P.chart.target) (hqj : dist q (P.center j) = P.radius) :
        q ∈ gridSafeCoords.{u} n hn := by
      refine ⟨hq, fun i => ?_⟩
      by_cases hij : j = i
      · subst i
        exact hqj.ge
      · have ht := dist_triangle (P.center j) q (P.center i)
        rw [dist_comm (P.center j) q, hqj] at ht
        linarith only [ht, P.separated hij, P.radius_pos]
    rw [gridLift_of_collar.{u} n hn j (hmem hu huj) (by linarith only [huj, P.radius_pos]),
      gridLift_of_collar.{u} n hn j (hmem hv hvj) (by linarith only [hvj, P.radius_pos])]
    have ht := gridCollar_shortcut.{u} n hn j (z := u - P.center j) (w := v - P.center j)
      (by rwa [← dist_eq_norm]) (by rwa [← dist_eq_norm])
    convert ht using 1
    rw [dist_eq_norm u v, dist_eq_norm (u - P.center j),
      show u - P.center j - (v - P.center j) = u-v by abel]

set_option maxHeartbeats 1600000 in
theorem grid_secondary_no_holes {y : Ambient.{u}} (hy : y ∈ (gridChart.{u} false).source) :
    y ∉ (Conf.{u} n hn).closedHoles (2 * (Conf.{u} n hn).radius) := by
  let P := Conf.{u} n hn
  intro h
  obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp h
  have hzt : z ∈ P.chart.target := P.in_target j hz
  have hn₀ : ‖z‖ < 1 := support_norm hn j (by
    have hz' := mem_closedBall.mp hz
    rw [dist_eq_norm] at hz'
    change ‖z - NeckGrid.position j‖ ≤ 2 * NeckGrid.holeRadius n at hz'
    exact hz'.trans (by linarith only [show 0 < NeckGrid.holeRadius n from P.radius_pos]))
  have htrans : z ∈ ((gridChart.{u} true).symm.trans (gridChart.{u} false)).source := ⟨hzt, hy⟩
  have hb := (NeckStereo.pairChart_trans_bounds pole.{u} gridIsometry.{u} true htrans).1
  linarith

theorem grid_secondary_target :
    (gridInterior.{u} n hn (some ())).target = ball 0 3 := by
  rw [← NeckStereo.pairChart_target pole.{u} gridIsometry.{u} false]
  exact inter_eq_left.mpr (fun z hz =>
    grid_secondary_no_holes.{u} n hn ((gridChart.{u} false).map_target hz))

theorem grid_core_chart (y : Ambient.{u}) :
    (y ∈ (gridChart.{u} true).source ∧ ‖gridChart.{u} true y‖ ≤ 2) ∨
      (y ∈ (gridChart.{u} false).source ∧ ‖gridChart.{u} false y‖ ≤ 2) := by
  rcases NeckStereo.restricted_cover pole.{u} gridIsometry.{u} y with h | h
  · change y ∈ (gridChart.{u} true).source at h
    by_cases hnorm : ‖gridChart.{u} true y‖ ≤ 2
    · exact Or.inl ⟨h, hnorm⟩
    let p := pole.{u}
    let e := NeckStereo.primary (norm_eq_of_mem_sphere p) gridIsometry.{u}
    let g := NeckStereo.secondary (norm_eq_of_mem_sphere p) gridIsometry.{u}
    have he : y ∈ e.source := h.1
    have hg : y ∈ g.source := by
      rw [NeckStereo.secondary_source]
      intro hy
      have : y = -p := hy
      apply hnorm
      change ‖e y‖ ≤ 2
      rw [this, NeckStereo.primary_antipode]
      norm_num
    have hid : g y = -EuclideanGeometry.inversion 0 2 (e y) := by
      have hf := NeckStereo.secondary_primary_symm (norm_eq_of_mem_sphere p) gridIsometry.{u}
        (NeckStereo.coord_ne_of_both p gridIsometry.{u} he hg)
      change g (e.symm (e y)) = _ at hf
      rwa [e.left_inv he] at hf
    have hn₂ : 2 < ‖e y‖ := lt_of_not_ge hnorm
    have hb : ‖g y‖ ≤ 2 := by
      rw [hid, norm_neg, NeckCollar.inversion_norm]
      apply (div_le_iff₀ (by linarith : 0 < ‖e y‖)).2
      nlinarith
    exact Or.inr ⟨NeckStereo.withinBall_mem_source hg (hb.trans_lt (by norm_num)), hb⟩
  · change y ∈ (gridChart.{u} false).source at h
    by_cases hnorm : ‖gridChart.{u} false y‖ ≤ 2
    · exact Or.inr ⟨h, hnorm⟩
    let p := pole.{u}
    let e := NeckStereo.primary (norm_eq_of_mem_sphere p) gridIsometry.{u}
    let g := NeckStereo.secondary (norm_eq_of_mem_sphere p) gridIsometry.{u}
    have hg : y ∈ g.source := h.1
    have he : y ∈ e.source := by
      rw [NeckStereo.primary_source]
      intro hy
      have : y = p := hy
      apply hnorm
      change ‖g y‖ ≤ 2
      rw [this, NeckStereo.secondary_apply, NeckStereo.primary_antipode]
      norm_num
    have hn₂ : 2 < ‖g y‖ := lt_of_not_ge hnorm
    have hid : e y = -EuclideanGeometry.inversion 0 2 (g y) := by
      have hf := NeckStereo.primary_secondary_symm (norm_eq_of_mem_sphere p) gridIsometry.{u}
        (show g y ≠ 0 from norm_pos_iff.mp (by linarith))
      change e (g.symm (g y)) = _ at hf
      rwa [g.left_inv hg] at hf
    have hb : ‖e y‖ ≤ 2 := by
      rw [hid, norm_neg, NeckCollar.inversion_norm]
      apply (div_le_iff₀ (by linarith : 0 < ‖g y‖)).2
      nlinarith
    exact Or.inl ⟨NeckStereo.withinBall_mem_source he (hb.trans_lt (by norm_num)), hb⟩

set_option maxHeartbeats 1600000 in
theorem grid_ball_lower {b : ℝ≥0∞} (hb : b < ⊤)
    (hcompare : ∀ s : Set (Model 3), MeasurableSet s → b * volume s ≤ geometricMeasure 3 (Model 3) s)
    (hfin : geometricMeasure 3 (conformalDouble.{u} n hn) univ < ⊤)
    (y : gridSheet.{u} n hn) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    b.toReal * (NeckBalls.unitVolume / (64 * 24 ^ 3)) * r ^ 3 ≤
      (geometricMeasure 3 (gridSheet.{u} n hn)).real (ball y r) := by
  let P := Conf.{u} n hn
  let s := r / 24
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : s < 1 := by dsimp [s]; linarith
  let μ := geometricMeasure 3 (conformalDouble.{u} n hn)
  let ν := geometricMeasure 3 (gridSheet.{u} n hn)
  have hcoe : Isometry (Subtype.val : gridSheet.{u} n hn → conformalDouble.{u} n hn) := isometry_subtype_coe
  have hm : ν (ball y r) < ⊤ := by
    rw [← NeckDouble.geometricMeasure_isometry hcoe]
    exact (measure_mono (subset_univ _)).trans_lt hfin
  have himage : (Subtype.val : gridSheet.{u} n hn → conformalDouble.{u} n hn) '' ball y r =
      ball y.val r ∩ gridLeft.{u} n hn := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq, q.property⟩
    · rintro ⟨hx, hleft⟩
      exact ⟨⟨x, hleft⟩, hx, rfl⟩
  have step (i : Option Unit) {U : Set (Model 3)} (hU : IsOpen U)
      (hUT : U ⊆ (gridDoubleChart.{u} n hn (.inl (true, i))).target)
      (hUball : (gridDoubleChart.{u} n hn (.inl (true, i))).symm '' U ⊆ ball y.val r)
      (hvol : NeckBalls.unitVolume * s ^ 3 / 64 ≤ volume.real U)
      (hUfin : volume U ≠ ⊤) :
      b.toReal * (NeckBalls.unitVolume / (64 * 24 ^ 3)) * r ^ 3 ≤ ν.real (ball y r) := by
    have hsub : (gridDoubleChart.{u} n hn (.inl (true, i))).symm '' U ⊆
        (Subtype.val : gridSheet.{u} n hn → conformalDouble.{u} n hn) '' ball y r := by
      rw [himage]
      exact subset_inter hUball (by rintro x ⟨v, hv, rfl⟩; exact ⟨_, rfl⟩)
    have h :=
      (hcompare U hU.measurableSet).trans ((gridDoubleChart_volume_ge_open.{u} n hn
        (.inl (true, i)) 3 hU hUT).trans (measure_mono (μ := μ) hsub))
    rw [NeckDouble.geometricMeasure_isometry hcoe] at h
    have hreal := ENNReal.toReal_mono hm.ne h
    rw [ENNReal.toReal_mul] at hreal
    change b.toReal * volume.real U ≤ ν.real (ball y r) at hreal
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hvol ENNReal.toReal_nonneg) hreal)
    dsimp [s]
    ring_nf
    rfl
  obtain ⟨x, hx⟩ := y.property
  rcases grid_core_chart.{u} x.val with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩
  · let z := P.chart x.val
    have hzt : z ∈ P.chart.target := P.chart.map_source hx₁
    have hsafe : z ∈ gridSafeCoords.{u} n hn := ⟨hzt, fun j => by
      rw [dist_eq_norm]; exact P.coord_ge hx₁ j⟩
    have hlift : gridLift.{u} n hn z = y.val := by
      rw [← hx]
      unfold gridLift
      congr 1
      apply Subtype.ext
      rw [gridChartPoint_val.{u} n hn hsafe, P.chart.left_inv hx₁]
    let U := ball z s \ ⋃ j, closedBall (P.center j) P.radius
    have hU : IsOpen U := isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
    have hball : ball z s ⊆ P.chart.target := by
      rw [show P.chart.target = ball 0 3 from NeckStereo.pairChart_target pole.{u} gridIsometry.{u} true]
      apply ball_subset_ball'
      change s + dist z 0 ≤ 3
      rw [dist_zero_right]
      change ‖z‖ ≤ 2 at hx₂
      linarith only [hx₂, hs₁]
    have hstrict (q : Model 3) (hq : q ∈ U) : ∀ j, P.radius < dist q (P.center j) :=
      fun j => lt_of_not_ge fun hj => hq.2 (mem_iUnion.mpr ⟨j, hj⟩)
    have hsafe' (q : Model 3) (hq : q ∈ U) : q ∈ gridSafeCoords.{u} n hn :=
      ⟨hball hq.1, fun j => (hstrict q hq j).le⟩
    have hUT : U ⊆ (gridDoubleChart.{u} n hn (.inl (true, none))).target :=
      fun q hq => (gridLift_of_interior.{u} n hn (hsafe' q hq) (hstrict q hq)).1
    have hUball : (gridDoubleChart.{u} n hn (.inl (true, none))).symm '' U ⊆ ball y.val r := by
      rintro v ⟨q, hq, rfl⟩
      change dist (NeckDouble.left P.seam ((gridInterior.{u} n hn none).symm q)) y.val < r
      rw [← (gridLift_of_interior.{u} n hn (hsafe' q hq) (hstrict q hq)).2, ← hlift]
      have hdist := grid_safe_dist.{u} n hn (hsafe' q hq) hsafe
      have hq' : dist q z < s := hq.1
      dsimp [s] at hq'
      linarith only [hdist, hq']
    apply step none hU hUT hUball ?_
      (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne)
    have hsep : Pairwise fun i j : Fin 3 → Fin n => 18 * P.radius ≤ dist (P.center i) (P.center j) := by
      intro i j hij
      have h := NeckGrid.separated_holes hn hij
      change 32 * P.radius ≤ dist (P.center i) (P.center j) at h
      linarith only [h, P.radius_pos]
    refine (NeckBalls.local_volume P.center z P.radius_pos hs hsafe.2 hsep).trans_eq ?_
    have hnull : volume (⋃ j, sphere (P.center j) P.radius) = 0 := by
      apply measure_iUnion_null
      intro j
      exact Measure.addHaar_sphere volume _ _
    have havoid : ∀ᵐ q ∂(volume : Measure (Model 3)), q ∉ ⋃ j, sphere (P.center j) P.radius :=
      ae_iff.mpr (by simpa only [not_not, setOf_mem_eq] using hnull)
    have he : (ball z s \ ⋃ j, ball (P.center j) P.radius) =ᵐ[volume] U := by
      filter_upwards [havoid] with q hq
      apply propext
      change (q ∈ ball z s ∧ q ∉ ⋃ j, ball (P.center j) P.radius) ↔
        (q ∈ ball z s ∧ q ∉ ⋃ j, closedBall (P.center j) P.radius)
      apply and_congr_right
      intro _
      simp only [mem_iUnion, not_exists, mem_ball, mem_closedBall, not_lt, not_le]
      exact ⟨fun H j => (H j).lt_of_ne (fun hh => hq (mem_iUnion.mpr ⟨j, hh.symm⟩)),
        fun H j => (H j).le⟩
    exact congrArg ENNReal.toReal (measure_congr he)
  · let z := gridChart.{u} false x.val
    let i : Option Unit := some ()
    let e := gridDoubleChart.{u} n hn (.inl (true, i))
    have hball : ball z s ⊆ e.target := by
      change ball z s ⊆ (gridInterior.{u} n hn (some ())).target
      rw [grid_secondary_target.{u}]
      apply ball_subset_ball'
      rw [dist_zero_right]
      change ‖z‖ ≤ 2 at hx₂
      linarith only [hx₂, hs₁]
    have hx' : x ∈ (gridInterior.{u} n hn i).source :=
      ⟨hx₁, grid_secondary_no_holes.{u} n hn hx₁⟩
    have hcenter : e.symm z = y.val := by
      rw [← hx]
      change NeckDouble.left P.seam ((gridInterior.{u} n hn i).symm z) = NeckDouble.left P.seam x
      congr 1
      exact (gridInterior.{u} n hn i).left_inv hx'
    have hLip := gridDoubleChart_lipschitzOn_convex.{u} n hn (.inl (true, i)) hball (convex_ball z s)
    have hUball : e.symm '' ball z s ⊆ ball y.val r := by
      rintro v ⟨q, hq, rfl⟩
      rw [← hcenter]
      have hdist := hLip.dist_le_mul q hq z (mem_ball_self hs)
      have hq' : dist q z < s := hq
      change dist (e.symm q) (e.symm z) ≤ 6 * dist q z at hdist
      change dist (e.symm q) (e.symm z) < r
      dsimp [s] at hq'
      linarith only [hdist, hq', hr]
    apply step i isOpen_ball hball hUball ?_ measure_ball_lt_top.ne
    rw [NeckBalls.volume_ball_real _ hs.le]
    have hV : 0 ≤ NeckBalls.unitVolume * s ^ 3 := by positivity [NeckBalls.unitVolume_pos]
    linarith

end
end NeckExample

end

section

open Set Filter MeasureTheory Metric Manifold Bundle
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology unitInterval RealInnerProductSpace
open OMA.S_mo_75812

namespace NeckMetric

theorem lipschitzWith_of_uniform_local
    {M F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] [EMetricSpace F] {f : M → F} {K : ℝ≥0}
    (hK : K ≠ 0) (hloc : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ LipschitzOnWith K f U) :
    LipschitzWith K f := by
  intro x y
  have hK' : (K : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hK
  have heq : edist x y = riemannianEDist 𝓘(ℝ, E) x y :=
    IsRiemannianManifold.out x y
  rw [heq, riemannianEDist, ENNReal.mul_iInf_of_ne hK' ENNReal.coe_ne_top, le_iInf_iff]
  intro γ
  rw [ENNReal.mul_iInf_of_ne hK' ENNReal.coe_ne_top, le_iInf_iff]
  intro hγ
  let g : ℝ → M := γ ∘ projIcc 0 1 zero_le_one
  have hg : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 g (Icc 0 1) :=
    hγ.comp_contMDiffOn contMDiffOn_projIcc
  rw [lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc (γ := γ)]
  choose U hU hmem hLip using hloc
  let V (z : M) : Set unitInterval := γ ⁻¹' U z
  obtain ⟨t, ht₀, hmono, ⟨m, hm⟩, hparts⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun z => (hU z).preimage γ.continuous)
      (fun q _ => mem_iUnion.mpr ⟨γ q, hmem (γ q)⟩ :
        (univ : Set unitInterval) ⊆ ⋃ z, V z)
  have hstep (j : ℕ) :
      edist (f (γ (t j))) (f (γ (t (j + 1)))) ≤
        K * pathELength 𝓘(ℝ, E) g (t j) (t (j + 1)) := by
    obtain ⟨z, hz⟩ := hparts j
    have hj : t j ≤ t (j + 1) := hmono (Nat.le_add_right j 1)
    refine (hLip z (hz (left_mem_Icc.mpr hj)) (hz (right_mem_Icc.mpr hj))).trans ?_
    gcongr
    have hd := edist_le_pathELength (hg.mono (Icc_subset_Icc (t j).property.1
      (t (j+1)).property.2)) (show (t j : ℝ) ≤ t (j + 1) from hj)
    simpa [g, projIcc_of_mem, (t j).property, (t (j+1)).property] using hd
  have hsum (j : ℕ) : edist (f (γ (t 0))) (f (γ (t j))) ≤
      K * pathELength 𝓘(ℝ, E) g (t 0) (t j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      refine (edist_triangle (f (γ (t 0))) (f (γ (t j))) _).trans
        ((add_le_add ih (hstep j)).trans_eq ?_)
      rw [← mul_add, pathELength_add (show (t 0 : ℝ) ≤ t j from hmono (Nat.zero_le j))
        (show (t j : ℝ) ≤ t (j + 1) from hmono (Nat.le_add_right j 1))]
  simpa [ht₀, hm m le_rfl] using hsum m

end NeckMetric

namespace NeckStereo
open EuclideanGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (p : sphere (0 : E) 1) (U : (ℝ ∙ (p : E))ᗮ ≃ₗᵢ[ℝ] Model 3)

theorem pairChart_lipschitz_inv :
    ∃ L : ℝ≥0, 1 ≤ L ∧ ∀ i : Bool,
      LipschitzOnWith L (pairChart p U i).symm (closedBall 0 3) := by
  let A := (ℝ ∙ (p : E))ᗮ
  let g : Model 3 → E := stereoInvFunAux (p : E) ∘ A.subtypeL ∘ U.symm
  have hd : ContDiff ℝ 1 g :=
    contDiff_stereoInvFunAux.comp (A.subtypeL.contDiff.comp U.symm.toContinuousLinearEquiv.contDiff)
  obtain ⟨K, hK⟩ := hd.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨max 1 K, le_max_left _ _, fun i => ?_⟩
  apply (lipschitzOnWith_iff_dist_le_mul).mpr
  intro x hx y hy
  have h := hK.dist_le_mul x hx y hy
  have hdist : dist ((pairChart p U i).symm x) ((pairChart p U i).symm y) = dist (g x) (g y) := by
    cases i
    · change dist (-g x) (-g y) = dist (g x) (g y)
      exact dist_neg_neg _ _
    · rfl
  rw [hdist]
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right (1 : ℝ≥0) K) dist_nonneg)

theorem pairChart_lipschitz :
    ∃ L : ℝ≥0, 1 ≤ L ∧ ∀ i : Bool,
      LipschitzOnWith L (pairChart p U i) (pairChart p U i).source := by
  let A := (ℝ ∙ (p : E))ᗮ
  let g : Model 3 → E := stereoInvFunAux (p : E) ∘ A.subtypeL ∘ U.symm
  let S := g '' closedBall 0 3
  let h : E → Model 3 := U ∘ stereoToFun (p : E)
  let T := {v : E | innerSL ℝ (p : E) v ≠ 1}
  have hT : IsOpen T := isOpen_ne_fun (innerSL ℝ (p : E)).continuous continuous_const
  have hc : ContDiffOn ℝ 1 h T :=
    U.toContinuousLinearEquiv.contDiff.comp_contDiffOn contDiffOn_stereoToFun
  have hS : IsCompact S := (isCompact_closedBall _ _).image
    (contDiff_stereoInvFunAux (m := 1) |>.continuous.comp (A.subtypeL.continuous.comp U.symm.continuous))
  have hsub : S ⊆ T := by
    rintro v ⟨z, hz, rfl⟩
    change inner ℝ (p : E) (g z) ≠ 1
    have H := stereoInvFun_ne_north_pole (norm_eq_of_mem_sphere p) (U.symm z)
    intro he
    apply H
    exact ((sphere_ext_iff p (stereoInvFun (norm_eq_of_mem_sphere p) (U.symm z))).2 he).symm
  have hlocal : LocallyLipschitzOn S h := by
    intro v hv
    obtain ⟨K, W, hW, hLip⟩ := ((hc v (hsub hv)).contDiffAt
      (hT.mem_nhds (hsub hv))).exists_lipschitzOnWith
    exact ⟨K, W, nhdsWithin_le_nhds hW, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hS
  refine ⟨max 1 K, le_max_left _ _, fun i => ?_⟩
  have hm {x : sphere (0 : E) 1} (hx : x ∈ (pairChart p U true).source) : (x : E) ∈ S := by
    refine ⟨pairChart p U true x, ?_, ?_⟩
    · have H := (pairChart p U true).map_source hx
      rw [pairChart_target] at H
      exact ball_subset_closedBall H
    · change ((pairChart p U true).symm (pairChart p U true x) : E) = (x : E)
      rw [(pairChart p U true).left_inv hx]
  apply (lipschitzOnWith_iff_dist_le_mul).mpr
  intro x hx y hy
  have hbase {u v : sphere (0 : E) 1} (hu : u ∈ (pairChart p U true).source)
      (hv : v ∈ (pairChart p U true).source) :
      dist (pairChart p U true u) (pairChart p U true v) ≤ (max 1 K : ℝ≥0) * dist u v := by
    have hd := hK.dist_le_mul (u : E) (hm hu) (v : E) (hm hv)
    exact hd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right (1 : ℝ≥0) K) dist_nonneg)
  cases i
  · have h₁ : -x ∈ (pairChart p U true).source := by
      exact ⟨hx.1.2, hx.2⟩
    have h₂ : -y ∈ (pairChart p U true).source := by
      exact ⟨hy.1.2, hy.2⟩
    have H := hbase h₁ h₂
    change dist (pairChart p U false x) (pairChart p U false y) ≤
      (max 1 K : ℝ≥0) * dist (-(x : E)) (-(y : E)) at H
    rw [dist_neg_neg] at H
    exact H
  · exact hbase hx hy

end NeckStereo

end
section

open Set Filter MeasureTheory Metric Manifold Bundle EuclideanGeometry
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology
open OMA.S_mo_75812

namespace NeckCollar

noncomputable def foldCoords (a : ℝ) (z : Model 3) : Model 3 :=
  if a ≤ ‖z‖ then z else inversion 0 a z

theorem foldCoords_lipschitz {a : ℝ} (ha : 0 < a) :
    LipschitzOnWith 4 (foldCoords a) {z | a / 2 < ‖z‖ ∧ ‖z‖ < 2 * a} := by
  apply (lipschitzOnWith_iff_dist_le_mul).mpr
  intro x hx y hy
  change a / 2 < ‖x‖ ∧ ‖x‖ < 2 * a at hx
  change a / 2 < ‖y‖ ∧ ‖y‖ < 2 * a at hy
  have nx : 0 < ‖x‖ := (by positivity : 0 < a / 2).trans hx.1
  have ny : 0 < ‖y‖ := (by positivity : 0 < a / 2).trans hy.1
  have hmix (u v : Model 3) (hu : a / 2 < ‖u‖) (hu' : ¬ a ≤ ‖u‖)
      (hv : a ≤ ‖v‖) : dist (inversion 0 a u) v ≤ 4 * dist u v := by
    have hn : 0 < ‖u‖ := (by positivity : 0 < a / 2).trans hu
    have hscalar : 0 ≤ (a / ‖u‖) ^ 2 - 1 := by
      have h : 1 ≤ a / ‖u‖ := (le_div_iff₀ hn).2 (by simpa using (not_le.mp hu').le)
      nlinarith
    have hd : dist (inversion 0 a u) u = (a - ‖u‖) * (a / ‖u‖ + 1) := by
      have he : inversion 0 a u - u = ((a / ‖u‖) ^ 2 - 1) • u := by
        simp [inversion, sub_smul]
      rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscalar]
      field_simp
      <;> ring
    have hcoef : a / ‖u‖ + 1 ≤ 3 := by
      have : a / ‖u‖ ≤ 2 := (div_le_iff₀ hn).2 (by linarith)
      linarith
    have huv : a - ‖u‖ ≤ dist u v := by
      calc
        a - ‖u‖ ≤ ‖v‖ - ‖u‖ := sub_le_sub_right hv _
        _ ≤ dist v u := norm_sub_norm_le _ _
        _ = dist u v := dist_comm _ _
    have h := mul_le_mul huv hcoef (by positivity)
      (show 0 ≤ dist u v from dist_nonneg)
    have ht := dist_triangle (inversion 0 a u) u v
    rw [hd] at ht
    linarith only [ht, h]
  change dist (foldCoords a x) (foldCoords a y) ≤ 4 * dist x y
  by_cases h₁ : a ≤ ‖x‖ <;> by_cases h₂ : a ≤ ‖y‖
  · simp only [foldCoords, if_pos h₁, if_pos h₂]
    linarith only [dist_nonneg (x := x) (y := y)]
  · simpa only [foldCoords, if_pos h₁, if_neg h₂, dist_comm] using hmix y x hy.1 h₂ h₁
  · simpa only [foldCoords, if_neg h₁, if_pos h₂] using hmix x y hx.1 h₁ h₂
  · rw [foldCoords, if_neg h₁, foldCoords, if_neg h₂, dist_inversion_inversion
      (norm_pos_iff.mp nx) (norm_pos_iff.mp ny), dist_zero_right, dist_zero_right]
    have hdiv : a ^ 2 / (‖x‖ * ‖y‖) ≤ 4 := by
      apply (div_le_iff₀ (mul_pos nx ny)).2
      nlinarith only [mul_le_mul hx.1.le hy.1.le (by positivity : 0 ≤ a / 2) nx.le]
    exact mul_le_mul_of_nonneg_right hdiv dist_nonneg

theorem foldCoords_mem {a : ℝ} (ha : 0 < a) {z : Model 3}
    (hz : a / 2 < ‖z‖ ∧ ‖z‖ < 2 * a) :
    a ≤ ‖foldCoords a z‖ ∧ ‖foldCoords a z‖ < 2 * a := by
  by_cases h : a ≤ ‖z‖
  · simpa only [foldCoords, if_pos h] using And.intro h hz.2
  · have hn : 0 < ‖z‖ := (by positivity : 0 < a / 2).trans hz.1
    rw [foldCoords, if_neg h, inversion_norm]
    exact ⟨(le_div_iff₀ hn).2 (by nlinarith only [mul_le_mul_of_nonneg_left (not_le.mp h).le ha.le]),
      (div_lt_iff₀ hn).2 (by nlinarith only [mul_lt_mul_of_pos_left hz.1 ha])⟩

end NeckCollar

end
section
open Set Filter MeasureTheory Metric Manifold Bundle EuclideanGeometry
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology
open OMA.S_mo_75812

namespace NeckExample

noncomputable section
open NeckMetric

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

local instance : Nonempty (Conf.{u} n hn).seam := (Conf.{u} n hn).seam_nonempty
local instance : MetricSpace (conformalDouble.{u} n hn) := gridLengthMetric.{u} n hn
local instance : ChartedSpace (Model 3) (conformalDouble.{u} n hn) := conformalAtlas.{u} n hn
local instance : IsManifold 𝓘(ℝ, Model 3) ∞ (conformalDouble.{u} n hn) := conformalSmooth.{u} n hn
local instance : RiemannianBundle (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
  ⟨(gridRiemannianMetric.{u} n hn).toRiemannianMetric⟩
local instance : IsRiemannianManifold 𝓘(ℝ, Model 3) (conformalDouble.{u} n hn) :=
  gridLengthRiemannian.{u} n hn
local instance : MeasurableSpace (conformalDouble.{u} n hn) := borel _
local instance : BorelSpace (conformalDouble.{u} n hn) := ⟨rfl⟩

def gridProject (x : conformalDouble.{u} n hn) : Ambient.{u} :=
  (NeckDouble.fold (Conf.{u} n hn).seam x).val

theorem gridProject_interior (s : Bool) (i : Option Unit) {z : Model 3}
    (hz : z ∈ (gridDoubleChart.{u} n hn (.inl (s, i))).target) :
    gridProject.{u} n hn ((gridDoubleChart.{u} n hn (.inl (s, i))).symm z) =
      (gridChart.{u} i.isNone).symm z := by
  let P := Conf.{u} n hn
  change (NeckDouble.fold P.seam (NeckDouble.sheet P.seam s
    ((gridInterior.{u} n hn i).symm z))).val = _
  rw [NeckDouble.fold_sheet]
  cases i with
  | none =>
    exact P.interiorBackward_eq P.chart
      ((compl_subset_compl.mpr (P.holes_subset_closedHoles le_rfl)) hz.2)
  | some j =>
    cases j
    exact P.interiorBackward_eq (gridChart.{u} false)
      ((compl_subset_compl.mpr (P.holes_subset_closedHoles (by linarith [P.radius_pos]))) hz.2)

theorem gridProject_collar (j : Fin 3 → Fin n) {z : Model 3}
    (hz : z ∈ (gridDoubleChart.{u} n hn (.inr j)).target) :
    gridProject.{u} n hn ((gridDoubleChart.{u} n hn (.inr j)).symm z) =
      (gridChart.{u} true).symm (NeckCollar.foldCoords (Conf.{u} n hn).radius z + (Conf.{u} n hn).center j) := by
  let P := Conf.{u} n hn
  let C := P.collar j
  let g := NeckCollar.foldCoords P.radius z
  have hg := NeckCollar.foldCoords_mem P.radius_pos hz
  have hf : (NeckDouble.fold P.seam (C.backward z)) = C.fromCoords g := by
    by_cases h : P.radius ≤ ‖z‖
    · simp only [g, NeckCollar.foldCoords, if_pos h, NeckDouble.Collar.backward_outer C h,
        NeckDouble.fold_left]
    · simp only [g, NeckCollar.foldCoords, if_neg h, NeckDouble.Collar.backward, NeckDouble.fold_right]
  change (NeckDouble.fold P.seam (C.backward z)).val = P.chart.symm (g + P.center j)
  rw [hf, C.fromCoords_of_ge hg.1]
  exact P.collarBackward_eq hg.2

set_option maxHeartbeats 1800000 in
theorem gridProject_lipschitz {L : ℝ≥0} (hL : 1 ≤ L)
    (hInv : ∀ i : Bool, LipschitzOnWith L (gridChart.{u} i).symm (closedBall 0 3)) :
    LipschitzWith (L * 4) (gridProject.{u} n hn) := by
  apply lipschitzWith_of_uniform_local (E := Model 3) (by positivity)
  intro x
  obtain ⟨i, hi⟩ := gridDoubleChart_cover.{u} n hn x
  let e := gridDoubleChart.{u} n hn i
  obtain ⟨U, hU, hUx, hUs, hLip⟩ := locally_lipschitzOn_open_of_mfderiv_le
    e.open_source (contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, Model 3)) (n := 1) (gridDoubleChart_atlas.{u} n hn i)))
    1 (fun q hq v => by simpa using gridDoubleChart_deriv.{u} n hn i hq v) x hi
  refine ⟨U, hU, hUx, ?_⟩
  have hcomp : LipschitzOnWith (L * 4) (gridProject.{u} n hn ∘ e.symm) e.target := by
    rcases i with ⟨s, j⟩ | j
    · have hsub : e.target ⊆ closedBall 0 3 :=
        fun _ hz => ball_subset_closedBall (gridDoubleChart_target_subset.{u} n hn (.inl (s, j)) hz)
      have H := ((hInv j.isNone).mono hsub).weaken
        (show L ≤ L * 4 from le_mul_of_one_le_right zero_le (by norm_num))
      intro z hz w hw
      have ez : gridProject.{u} n hn (e.symm z) = (gridChart.{u} j.isNone).symm z :=
        gridProject_interior.{u} n hn s j hz
      have ew : gridProject.{u} n hn (e.symm w) = (gridChart.{u} j.isNone).symm w :=
        gridProject_interior.{u} n hn s j hw
      simpa only [Function.comp_apply, ez, ew] using H hz hw
    · let P := Conf.{u} n hn
      let f : Model 3 → Model 3 := fun z => z + P.center j
      have hF : LipschitzWith 1 f := (lipschitzWith_iff_dist_le_mul).mpr
        (fun x y => by simp [f, dist_add_right])
      have hfc : LipschitzOnWith 4 (f ∘ NeckCollar.foldCoords P.radius) e.target := by
        simpa only [one_mul] using
          (hF.comp_lipschitzOnWith ((NeckCollar.foldCoords_lipschitz P.radius_pos).mono
            (show e.target ⊆ _ from fun _ hz => hz)))
      have hm : MapsTo (f ∘ NeckCollar.foldCoords P.radius) e.target (closedBall 0 3) := by
        intro z hz
        have h := (NeckCollar.foldCoords_mem P.radius_pos hz).2
        apply ball_subset_closedBall
        rw [← NeckStereo.pairChart_target pole.{u} gridIsometry.{u} true]
        exact P.translated_target h.le
      intro z hz w hw
      have H := (hInv true).comp hfc hm
      have ez : gridProject.{u} n hn (e.symm z) = (gridChart.{u} true).symm
          (f (NeckCollar.foldCoords P.radius z)) := gridProject_collar.{u} n hn j hz
      have ew : gridProject.{u} n hn (e.symm w) = (gridChart.{u} true).symm
          (f (NeckCollar.foldCoords P.radius w)) := gridProject_collar.{u} n hn j hw
      simpa only [Function.comp_apply, ez, ew] using H hz hw
  intro z hz w hw
  have H := hcomp.comp hLip (fun z hz => e.map_source (hUs hz))
  simpa only [Function.comp_apply, e.left_inv (hUs hz), e.left_inv (hUs hw), mul_one] using H hz hw

end
end NeckExample

end
section

open Set Filter MeasureTheory Metric Manifold Bundle EuclideanGeometry
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology
open OMA.S_mo_75812

namespace NeckExample

noncomputable section
open NeckMetric

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

local instance : Nonempty (Conf.{u} n hn).seam := (Conf.{u} n hn).seam_nonempty
local instance : MetricSpace (conformalDouble.{u} n hn) := gridLengthMetric.{u} n hn
local instance : ChartedSpace (Model 3) (conformalDouble.{u} n hn) := conformalAtlas.{u} n hn
local instance : MeasurableSpace (conformalDouble.{u} n hn) := borel _
local instance : BorelSpace (conformalDouble.{u} n hn) := ⟨rfl⟩
local instance : MetricSpace (gridSheet.{u} n hn) := gridSheetMetric.{u} n hn
local instance : MeasurableSpace (gridSheet.{u} n hn) := borel _
local instance : BorelSpace (gridSheet.{u} n hn) := ⟨rfl⟩

theorem grid_seam_volume_zero : geometricMeasure 3 (gridSheet.{u} n hn) (gridSeam.{u} n hn) = 0 := by
  have hs := (grid_seam_area.{u} n hn).trans_lt
    (ENNReal.mul_lt_top gridAreaConst_lt_top ENNReal.ofReal_lt_top)
  unfold geometricMeasure at hs ⊢
  rw [Measure.smul_apply, smul_eq_mul] at hs ⊢
  norm_num only [Nat.cast_ofNat] at hs ⊢
  have hpos : 0 < volume (ball (0 : Model 2) 1) / (2 : ℝ≥0∞) ^ 2 :=
    ENNReal.div_pos (measure_ball_pos (volume : Measure (Model 2)) 0 zero_lt_one).ne' (by norm_num)
  have hf : Measure.hausdorffMeasure 2 (gridSeam.{u} n hn) ≠ ⊤ := by
    intro h
    rw [h] at hs
    have ht : volume (ball (0 : Model 2) 1) / 4 * ⊤ = ⊤ :=
      ENNReal.mul_top (by simpa only [show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num] using hpos.ne')
    exact (not_lt_of_ge ht.ge) hs
  have hdim := dimH_le_of_hausdorffMeasure_ne_top (d := 2) hf
  have H := hausdorffMeasure_of_dimH_lt (d := 3)
    (hdim.trans_lt (by norm_num : ((2 : ℝ≥0) : ℝ≥0∞) < (3 : ℝ≥0)))
  rw [show Measure.hausdorffMeasure 3 (gridSeam.{u} n hn) = 0 by simpa only [NNReal.coe_ofNat] using H,
    mul_zero]

set_option maxHeartbeats 1800000 in
theorem grid_ball_upper {b : ℝ≥0∞} (hb : b < ⊤)
    (hcompare : ∀ s : Set (Model 3), MeasurableSet s → geometricMeasure 3 (Model 3) s ≤ b * volume s)
    {K L : ℝ≥0} (hK : 0 < K) (hL : 0 < L)
    (hProj : LipschitzWith K (gridProject.{u} n hn))
    (hCoord : ∀ i : Bool, LipschitzOnWith L (gridChart.{u} i) (gridChart.{u} i).source)
    (y : gridSheet.{u} n hn) {r : ℝ} (hr : 0 < r) :
    (geometricMeasure 3 (gridSheet.{u} n hn)).real (ball y r) ≤
      (2 * 6 ^ 3 * b.toReal * NeckBalls.unitVolume * (2 * (L : ℝ) * (K : ℝ)) ^ 3) * r ^ 3 := by
  let μ := geometricMeasure 3 (conformalDouble.{u} n hn)
  let ν := geometricMeasure 3 (gridSheet.{u} n hn)
  let P := Conf.{u} n hn
  let R := 2 * (L : ℝ) * (K : ℝ) * r
  have hR : 0 < R := by dsimp [R]; positivity
  let q : ℝ≥0∞ := 6 ^ 3 * b * ENNReal.ofReal (NeckBalls.unitVolume * R ^ 3)
  let B := ball y.val r
  let e (i : Option Unit) := gridDoubleChart.{u} n hn (.inl (true, i))
  let A (i : Option Unit) := B ∩ (e i).source
  let S := (Subtype.val : gridSheet.{u} n hn → conformalDouble.{u} n hn) '' gridSeam.{u} n hn
  have hcoe : Isometry (Subtype.val : gridSheet.{u} n hn → conformalDouble.{u} n hn) := isometry_subtype_coe
  have hS : μ S = 0 := by
    dsimp [S, μ]
    rw [NeckDouble.geometricMeasure_isometry hcoe, grid_seam_volume_zero.{u}]
  have hbound (i : Option Unit) : μ (A i) ≤ q := by
    by_cases h : (A i).Nonempty
    · obtain ⟨v, hv⟩ := h
      let U := ball (e i v) R ∩ (e i).target
      have hU : IsOpen U := isOpen_ball.inter (e i).open_target
      have hsub : A i ⊆ (e i).symm '' U := by
        intro w hw
        refine ⟨e i w, ⟨?_, (e i).map_source hw.2⟩, (e i).left_inv hw.2⟩
        have hc (z : conformalDouble.{u} n hn) (hz : z ∈ (e i).source) :
            (gridProject.{u} n hn z ∈ (gridChart.{u} i.isNone).source) ∧
              gridChart.{u} i.isNone (gridProject.{u} n hn z) = e i z := by
          have he := gridProject_interior.{u} n hn true i ((e i).map_source hz)
          rw [(e i).left_inv hz] at he
          have ht : e i z ∈ (gridChart.{u} i.isNone).target := by
            rw [NeckStereo.pairChart_target]
            exact gridDoubleChart_target_subset.{u} n hn (.inl (true, i)) ((e i).map_source hz)
          rw [he]
          exact ⟨(gridChart.{u} i.isNone).map_target ht, (gridChart.{u} i.isNone).right_inv ht⟩
        obtain ⟨hw', hew⟩ := hc w hw.2
        obtain ⟨hv', hev⟩ := hc v hv.2
        have hd : dist w v < 2 * r :=
          (dist_triangle w y.val v).trans_lt (by
            rw [dist_comm y.val v]
            linarith only [show dist w y.val < r from hw.1, show dist v y.val < r from hv.1])
        change dist (e i w) (e i v) < R
        rw [← hew, ← hev]
        calc
          _ ≤ (L : ℝ) * dist (gridProject.{u} n hn w) (gridProject.{u} n hn v) :=
            (hCoord i.isNone).dist_le_mul _ hw' _ hv'
          _ ≤ (L : ℝ) * ((K : ℝ) * dist w v) :=
            mul_le_mul_of_nonneg_left (hProj.dist_le_mul _ _) L.coe_nonneg
          _ < R := by
            dsimp [R]
            nlinarith only [mul_lt_mul_of_pos_left hd (show 0 < (L : ℝ) * (K : ℝ) by positivity)]
      have hvol : volume (ball (e i v) R) = ENNReal.ofReal (NeckBalls.unitVolume * R ^ 3) := by
        rw [← NeckBalls.volume_ball_real _ hR.le, Measure.real,
          ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      calc
        μ (A i) ≤ μ ((e i).symm '' U) := measure_mono hsub
        _ ≤ (6 : ℝ≥0∞) ^ 3 * geometricMeasure 3 (Model 3) U :=
          gridDoubleChart_volume_le.{u} n hn (.inl (true, i)) 3 hU.measurableSet inter_subset_right
        _ ≤ q := by
          unfold q
          rw [← hvol, mul_assoc]
          exact mul_le_mul_right ((hcompare U hU.measurableSet).trans
            (mul_le_mul_right (measure_mono inter_subset_left) _)) _
    · rw [not_nonempty_iff_eq_empty] at h
      rw [h, measure_empty]
      exact zero_le
  have hcover : (Subtype.val : gridSheet.{u} n hn → conformalDouble.{u} n hn) '' ball y r ⊆
      S ∪ ⋃ i, A i := by
    rintro x ⟨z, hz, rfl⟩
    obtain ⟨v, hv⟩ := z.property
    by_cases hs : v ∈ P.seam
    · apply Or.inl
      refine ⟨z, ?_, rfl⟩
      exact ⟨v, (NeckDouble.same_on_seam P.seam hs).symm.trans hv⟩
    · obtain ⟨i, hi⟩ := gridInterior_cover.{u} n hn v hs
      apply Or.inr
      refine mem_iUnion.mpr ⟨i, hz, ?_⟩
      exact ⟨v, hi, hv⟩
  have hv : ν (ball y r) ≤ 2 * q := by
    rw [← NeckDouble.geometricMeasure_isometry hcoe]
    apply (measure_mono hcover).trans
    apply (measure_union_le _ _).trans
    rw [hS, zero_add]
    apply (measure_iUnion_le _).trans
    rw [tsum_fintype]
    calc
      ∑ i, μ (A i) ≤ ∑ _i : Option Unit, q := Finset.sum_le_sum (fun i _ => hbound i)
      _ = 2 * q := by simp
  have hq : q < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (by norm_num) hb) ENNReal.ofReal_lt_top
  apply (ENNReal.toReal_mono (ENNReal.mul_lt_top (by norm_num) hq).ne hv).trans_eq
  unfold q
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity [NeckBalls.unitVolume_pos])]
  norm_num
  dsimp [R]
  ring

end
end NeckExample

end

section

open OMA.S_mo_75812 MeasureTheory Set Metric Filter
open scoped ENNReal Topology Interval ContDiff

namespace NeckSphere

noncomputable section

abbrev Sphere := Metric.sphere (0 : Model 3) 1

abbrev surface : Measure Sphere := (volume : Measure (Model 3)).toSphere

def prob : Measure Sphere := (surface univ)⁻¹ • surface

theorem surface_nonzero : surface univ ≠ 0 := by
  rw [Measure.toSphere_apply_univ]
  norm_num [finrank_euclideanSpace_fin, measure_ball_pos, Real.pi_pos]

instance : IsProbabilityMeasure prob :=
  ⟨by simp only [prob, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel surface_nonzero (measure_ne_top surface _)]⟩

def mean (F : Model 3 → ℝ) (r : ℝ) : ℝ := ∫ z : Sphere, F (r • (z : Model 3)) ∂prob

def slope (F : Model 3 → ℝ) (r : ℝ) : ℝ :=
  ∫ z : Sphere, fderiv ℝ F (r • (z : Model 3)) (z : Model 3) ∂prob

theorem norm_sphere (z : Sphere) : ‖(z : Model 3)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using z.property

private theorem continuous_radius (A : Type*) [TopologicalSpace A]
    (r : A → ℝ) (z : A → Sphere) (hr : Continuous r) (hz : Continuous z) :
    Continuous (fun p => r p • (z p : Model 3)) :=
  hr.smul (continuous_subtype_val.comp hz)

theorem mean_continuous (F : Model 3 → ℝ) (hF : Continuous F) :
    Continuous (mean F) := by
  change Continuous (fun t => ∫ z : Sphere, F (t • (z : Model 3)) ∂prob)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := prob)
      (f := fun r (z : Sphere) => F (r • (z : Model 3)))
      (hF.comp (continuous_radius _ _ _ continuous_fst continuous_snd))
      (isCompact_univ : IsCompact (univ : Set Sphere)))

theorem slope_continuous (F : Model 3 → ℝ) (hF : ContDiff ℝ 1 F) :
    Continuous (slope F) := by
  have hderiv := hF.continuous_fderiv one_ne_zero
  change Continuous (fun t => ∫ z : Sphere, fderiv ℝ F (t • (z : Model 3)) (z : Model 3) ∂prob)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := prob)
      (f := fun r (z : Sphere) => fderiv ℝ F (r • (z : Model 3)) (z : Model 3))
      ((hderiv.comp (continuous_radius _ _ _ continuous_fst continuous_snd)).clm_apply
        (continuous_subtype_val.comp continuous_snd))
      (isCompact_univ : IsCompact (univ : Set Sphere)))

theorem mean_hasDerivAt (F : Model 3 → ℝ) (hF : ContDiff ℝ 1 F) (r : ℝ) :
    HasDerivAt (mean F) (slope F r) r := by
  have hd := hF.continuous_fderiv one_ne_zero
  have hcont : Continuous (fun p : ℝ × Sphere =>
    ‖fderiv ℝ F (p.1 • (p.2 : Model 3)) (p.2 : Model 3)‖) :=
    ((hd.comp (continuous_radius _ _ _ continuous_fst continuous_snd)).clm_apply
      (continuous_subtype_val.comp continuous_snd)).norm
  obtain ⟨M, hM⟩ := ((isCompact_closedBall r 1).prod
    (isCompact_univ : IsCompact (univ : Set Sphere))).image hcont |>.bddAbove
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := prob)
    (F := fun t (z : Sphere) => F (t • (z : Model 3))) (x₀ := r) (s := closedBall r 1)
    (bound := fun _ => M) (closedBall_mem_nhds _ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun t =>
      (hF.continuous.comp (continuous_radius _ _ _ continuous_const continuous_id)).aestronglyMeasurable
  · exact (hF.continuous.comp (continuous_radius _ _ _ continuous_const continuous_id)).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  · exact ((hd.comp (continuous_radius _ _ _ continuous_const continuous_id)).clm_apply
      continuous_subtype_val).aestronglyMeasurable
  · exact Eventually.of_forall fun z t ht => hM (mem_image_of_mem (fun p : ℝ × Sphere => ‖fderiv ℝ F (p.1 • (p.2 : Model 3)) (p.2 : Model 3)‖) (show (t, z) ∈ closedBall r 1 ×ˢ univ from ⟨ht, mem_univ z⟩))
  · exact integrable_const M
  · refine Eventually.of_forall fun z t _ => ?_
    simpa only [Function.comp_def, id_eq, one_smul] using
      (hF.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const (z : Model 3))

private theorem square_mean_le {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → ℝ} (hf : Integrable f μ)
    (h2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let c := ∫ x, f x ∂μ
  have hlin : Integrable (fun x => (2 * c) * f x) μ := hf.const_mul _
  have hc : Integrable (fun _ : A => c ^ 2) μ := integrable_const _
  have hsum := integral_add (h2.sub hlin) hc
  simp only [Pi.sub_apply] at hsum
  rw [integral_sub h2 hlin, integral_const_mul, integral_const] at hsum
  simp only [IsProbabilityMeasure.measure_univ, Measure.real, ENNReal.toReal_one, one_smul] at hsum
  have hn : 0 ≤ ∫ x, (f x ^ 2 - (2 * c) * f x) + c ^ 2 ∂μ :=
    integral_nonneg fun x => by
      change 0 ≤ f x ^ 2 - 2 * c * f x + c ^ 2
      nlinarith only [sq_nonneg (f x - c)]
  rw [hsum] at hn
  change 0 ≤ (∫ x, f x ^ 2 ∂μ) - 2 * c * c + c ^ 2 at hn
  change c ^ 2 ≤ _
  linarith only [hn]

theorem slope_sq_le (F : Model 3 → ℝ) (hF : ContDiff ℝ 1 F) (r : ℝ) :
    slope F r ^ 2 ≤ ∫ z : Sphere, ‖fderiv ℝ F (r • (z : Model 3))‖ ^ 2 ∂prob := by
  have hd := hF.continuous_fderiv one_ne_zero
  let A (z : Sphere) := fderiv ℝ F (r • (z : Model 3)) (z : Model 3)
  let B (z : Sphere) := ‖fderiv ℝ F (r • (z : Model 3))‖
  have hA : Continuous A :=
    (hd.comp (continuous_radius _ _ _ continuous_const continuous_id)).clm_apply continuous_subtype_val
  have hB : Continuous B := (hd.comp (continuous_radius _ _ _ continuous_const continuous_id)).norm
  have hc {f : Sphere → ℝ} (hf : Continuous f) : Integrable f prob :=
    hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  refine (square_mean_le (hc hA) (hc (hA.pow 2))).trans ?_
  apply integral_mono (hc (hA.pow 2)) (hc (hB.pow 2))
  intro z
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (norm_nonneg _), ← Real.norm_eq_abs]
  simpa only [norm_sphere z, mul_one] using (fderiv ℝ F (r • (z : Model 3))).le_opNorm (z : Model 3)

theorem integral_annulus (F : Model 3 → ℝ) (hF : Continuous F) {a b : ℝ}
    (ha : 0 < a) :
    (∫ x in {x : Model 3 | ‖x‖ ∈ Icc a b}, F x) =
      surface.real univ * (∫ r in Icc a b, r ^ 2 * mean F r) := by
  let A : Set (Model 3) := {x | ‖x‖ ∈ Icc a b}
  let G := A.indicator F
  let e := homeomorphUnitSphereProd (Model 3)
  let D := Measure.volumeIoiPow 2
  let H (p : Sphere × Ioi (0 : ℝ)) := G ((p.2 : ℝ) • (p.1 : Model 3))
  have hA : IsCompact A := (isCompact_closedBall (0 : Model 3) b).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) (fun x hx => by
      rw [mem_closedBall, dist_zero_right]; exact hx.2)
  have hG : Integrable G := (integrable_indicator_iff hA.measurableSet).2
    (hF.continuousOn.integrableOn_compact hA)
  have hp : MeasurePreserving e (volume.comap Subtype.val) (surface.prod D) := by
    simpa [e, D, finrank_euclideanSpace_fin] using
      (volume : Measure (Model 3)).measurePreserving_homeomorphUnitSphereProd
  have hcomp : (H ∘ e) = fun x : ({0}ᶜ : Set (Model 3)) => G x := by
    funext x
    change G _ = G x
    rw [← homeomorphUnitSphereProd_symm_apply_coe, e.symm_apply_apply]
  have hH : Integrable H (surface.prod D) := by
    apply (hp.integrable_comp_emb e.measurableEmbedding).mp
    rw [hcomp]
    change Integrable (G ∘ Subtype.val) _
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hG.integrableOn
  have hscale (r : ℝ) : (∫ z : Sphere, F (r • (z : Model 3)) ∂surface) =
      surface.real univ * mean F r := by
    have he : (surface univ) • prob = surface := by
      rw [prob, smul_smul, ENNReal.mul_inv_cancel surface_nonzero (measure_ne_top surface _), one_smul]
    conv_lhs => rw [← he, integral_smul_measure]
    rfl
  calc
    _ = ∫ x, G x := (integral_indicator hA.measurableSet).symm
    _ = ∫ x : ({0}ᶜ : Set (Model 3)), (H ∘ e) x ∂volume.comap Subtype.val := by
      rw [hcomp, integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫ p, H p ∂surface.prod D := hp.integral_comp e.measurableEmbedding H
    _ = ∫ r, ∫ z, H (z, r) ∂surface ∂D := integral_prod_symm H hH
    _ = ∫ r : Ioi (0 : ℝ), (Icc a b).indicator (fun t => surface.real univ * mean F t) r ∂D := by
      congr 1
      funext r
      by_cases hr : (r : ℝ) ∈ Icc a b
      · rw [indicator_of_mem hr, ← hscale]
        congr 1
        funext z
        have hm : (r : ℝ) • (z : Model 3) ∈ A := by
          change ‖(r : ℝ) • (z : Model 3)‖ ∈ Icc a b
          simpa [norm_smul, norm_sphere, Real.norm_of_nonneg r.2.le] using hr
        exact indicator_of_mem hm _
      · rw [indicator_of_notMem hr]
        have hz (z : Sphere) : (r : ℝ) • (z : Model 3) ∉ A := by
          change ‖(r : ℝ) • (z : Model 3)‖ ∉ Icc a b
          simpa [norm_smul, norm_sphere, Real.norm_of_nonneg r.2.le] using hr
        simp [H, G, indicator_of_notMem (hz _)]
    _ = _ := by
      simp only [D, Measure.volumeIoiPow]
      simp only [ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul (by fun_prop)]
      simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _)]
      rw [integral_subtype_comap (s := Ioi (0 : ℝ)) measurableSet_Ioi
        (fun t : ℝ => t ^ 2 • (Icc a b).indicator (fun t => surface.real univ * mean F t) t)]
      have hEq : (fun t : ℝ => t ^ 2 • (Icc a b).indicator (fun t => surface.real univ * mean F t) t)
          = (Icc a b).indicator (fun t => surface.real univ * (t ^ 2 * mean F t)) := by
        funext t
        by_cases ht : t ∈ Icc a b <;> simp [ht, smul_eq_mul, mul_left_comm]
      rw [hEq, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
      have hsub : Icc a b ⊆ Ioi 0 := fun _ ht => ha.trans_le ht.1
      rw [inter_eq_left.mpr hsub, integral_const_mul]

theorem weighted_slope_le_annulus (F : Model 3 → ℝ) (hF : ContDiff ℝ 1 F)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    surface.real univ * (∫ r in a..b, r ^ 2 * slope F r ^ 2) ≤
      ∫ x in {x : Model 3 | ‖x‖ ∈ Icc a b}, ‖fderiv ℝ F x‖ ^ 2 := by
  let G (x : Model 3) := ‖fderiv ℝ F x‖ ^ 2
  have hG : Continuous G := (hF.continuous_fderiv one_ne_zero).norm.pow 2
  rw [integral_annulus G hG ha, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply intervalIntegral.integral_mono_on hab
    (((continuous_id.pow 2).mul ((slope_continuous F hF).pow 2)).intervalIntegrable a b)
    (((continuous_id.pow 2).mul (mean_continuous G hG)).intervalIntegrable a b)
  intro r _
  exact mul_le_mul_of_nonneg_left (slope_sq_le F hF r) (sq_nonneg r)

theorem exists_mean_on_annulus (F : Model 3 → ℝ) (hF : Continuous F)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ r ∈ Icc a b,
      (∫ x in {x : Model 3 | ‖x‖ ∈ Icc a b}, F x) =
        volume.real {x : Model 3 | ‖x‖ ∈ Icc a b} * mean F r := by
  let W := ∫ r in a..b, r ^ 2
  let M := ∫ r in a..b, r ^ 2 * mean F r
  have hw : 0 < W := intervalIntegral.integral_pos hab ((continuous_id.pow 2).continuousOn)
    (fun _ _ => sq_nonneg _) ⟨a, left_mem_Icc.mpr hab.le, sq_pos_of_pos ha⟩
  have hc := mean_continuous F hF
  obtain ⟨i, hi, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc.continuousOn
  obtain ⟨j, hj, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc.continuousOn
  have hM := ((continuous_id.pow 2).mul hc).intervalIntegrable (μ := volume) a b
  have hlow : mean F i * W ≤ M := by
    unfold W M
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab.le
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable a b) hM
      (fun t ht => by rw [mul_comm (mean F i)]; exact mul_le_mul_of_nonneg_left (hmin ht) (sq_nonneg t))
  have hhigh : M ≤ mean F j * W := by
    unfold W M
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab.le hM
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable a b)
      (fun t ht => by rw [mul_comm (mean F j)]; exact mul_le_mul_of_nonneg_left (hmax ht) (sq_nonneg t))
  obtain ⟨r, hr, he⟩ := isPreconnected_Icc.intermediate_value hi hj hc.continuousOn
    (show M / W ∈ Icc (mean F i) (mean F j) from
      ⟨(le_div_iff₀ hw).mpr hlow, (div_le_iff₀ hw).mpr hhigh⟩)
  have hvol : volume.real {x : Model 3 | ‖x‖ ∈ Icc a b} = surface.real univ * W := by
    have H := integral_annulus (fun _ => 1) continuous_const ha (b := b)
    simpa [W, mean, setIntegral_const, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hab.le] using H
  refine ⟨r, hr, ?_⟩
  have hWM : W * (M / W) = M := by field_simp
  rw [integral_annulus F hF ha, hvol, he, mul_assoc, hWM]
  simp only [M, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab.le]

theorem volume_annulus {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    volume.real {x : Model 3 | ‖x‖ ∈ Icc a b} =
      surface.real univ * ((b ^ 3 - a ^ 3) / 3) := by
  have H := integral_annulus (fun _ => 1) continuous_const ha (b := b)
  have hW : (∫ r in a..b, r ^ 2) = (b ^ 3 - a ^ 3) / 3 := by
    rw [integral_pow]
    norm_num
  simpa [mean, setIntegral_const, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, hW] using H

def annulusAt (p : Model 3) (a b : ℝ) : Set (Model 3) :=
  {x | ‖x - p‖ ∈ Icc a b}

theorem annulusAt_eq_image (p : Model 3) (a b : ℝ) :
    annulusAt p a b = (p + ·) '' {x : Model 3 | ‖x‖ ∈ Icc a b} := by
  ext x
  constructor
  · intro hx
    exact ⟨x - p, hx, add_sub_cancel p x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa only [annulusAt, mem_setOf_eq, add_sub_cancel_left] using hy

theorem annulusAt_integral (p : Model 3) (a b : ℝ) (F : Model 3 → ℝ) :
    (∫ x in annulusAt p a b, F x) = ∫ x in {x : Model 3 | ‖x‖ ∈ Icc a b}, F (p + x) := by
  rw [annulusAt_eq_image]
  exact (measurePreserving_add_left volume p).setIntegral_image_emb
    (Homeomorph.addLeft p).measurableEmbedding F _

theorem annulusAt_volume (p : Model 3) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    volume.real (annulusAt p a b) = surface.real univ * ((b ^ 3 - a ^ 3) / 3) := by
  have H := annulusAt_integral p a b (fun _ => 1)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at H
  rw [H, volume_annulus ha hab]

theorem translated_fderiv {F : Model 3 → ℝ} (hF : ContDiff ℝ 1 F) (p z : Model 3) :
    fderiv ℝ (fun x => F (p + x)) z = fderiv ℝ F (p + z) := by
  have hd : HasFDerivAt (fun x => p + x) (ContinuousLinearMap.id ℝ _) z :=
    (hasFDerivAt_id z).const_add p
  have H := ((hF.differentiable one_ne_zero (p + z)).hasFDerivAt.comp z hd).fderiv
  rw [ContinuousLinearMap.comp_id] at H
  change fderiv ℝ (F ∘ fun x => p + x) z = _
  exact H

theorem sampled_profile (p : Model 3) {F : Model 3 → ℝ} (hF : ContDiff ℝ 1 F)
    {a l b : ℝ} (ha : 0 < a) (hal : a ≤ l) (hlb : l < b) :
    ∃ r ∈ Icc l b,
      (∫ x in annulusAt p l b, F x) =
        volume.real (annulusAt p l b) * mean (fun x => F (p + x)) r ∧
      surface.real univ * (∫ t in a..r, t ^ 2 * slope (fun x => F (p + x)) t ^ 2) ≤
        ∫ x in annulusAt p a b, ‖fderiv ℝ F x‖ ^ 2 := by
  let G (x : Model 3) := F (p + x)
  have hG : ContDiff ℝ 1 G := hF.comp (contDiff_const.add contDiff_id)
  obtain ⟨r, hr, hmean⟩ := exists_mean_on_annulus G hG.continuous (ha.trans_le hal) hlb
  refine ⟨r, hr, ?_, ?_⟩
  · rwa [annulusAt_integral, annulusAt_volume p (ha.trans_le hal) hlb.le,
      ← volume_annulus (ha.trans_le hal) hlb.le]
  · have hle : a ≤ r := hal.trans hr.1
    have he := weighted_slope_le_annulus G hG ha hle
    rw [annulusAt_integral]
    simp only [← translated_fderiv hF p]
    refine he.trans ?_
    apply setIntegral_mono_set
    · exact ((hG.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 b |>.of_isClosed_subset
          (isClosed_Icc.preimage continuous_norm) (by
            intro x hx
            simpa only [mem_closedBall, dist_zero_right] using hx.2))
    · exact ae_of_all _ fun x => sq_nonneg _
    · exact Eventually.of_forall fun x hx => ⟨hx.1, hx.2.trans hr.2⟩

end

end NeckSphere

section

open Set MeasureTheory Function
open scoped ENNReal BigOperators

namespace NeckSampling

theorem integral_sq_average {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Integrable f μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ) (hμ : 0 < μ.real univ) :
    ((∫ x, f x ∂μ) / μ.real univ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) / μ.real univ := by
  let c := (∫ x, f x ∂μ) / μ.real univ
  have hlin : Integrable (fun x => (2 * c) * f x) μ := hf.const_mul _
  have hc : Integrable (fun _ : X => c ^ 2) μ := integrable_const _
  have hsum := integral_add (hf₂.sub hlin) hc
  simp only [Pi.sub_apply] at hsum
  rw [integral_sub hf₂ hlin, integral_const_mul, integral_const, smul_eq_mul] at hsum
  have hn : 0 ≤ ∫ x, (f x ^ 2 - (2 * c) * f x) + c ^ 2 ∂μ :=
    integral_nonneg fun x => by
      change 0 ≤ f x ^ 2 - 2 * c * f x + c ^ 2
      nlinarith only [sq_nonneg (f x - c)]
  rw [hsum] at hn
  have he : c * μ.real univ = ∫ x, f x ∂μ := div_mul_cancel₀ _ hμ.ne'
  change c ^ 2 ≤ _
  apply (le_div_iff₀ hμ).mpr
  rw [← he] at hn
  linarith only [hn, show (2 * c) * (c * μ.real univ) = 2 * (c ^ 2 * μ.real univ) by ring,
    mul_comm (μ.real univ) (c ^ 2)]

theorem sampling_variance {X ι : Type*} [MeasurableSpace X] [Fintype ι] [Nonempty ι]
    {μ : Measure X} [IsFiniteMeasure μ] (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i))
    (hD : Pairwise (Disjoint on A)) {v : ℝ} (hv : 0 < v) (hvol : ∀ i, μ.real (A i) = v)
    {f : X → ℝ} (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (c : ℝ) :
    let w := (∑ i, (∫ x in A i, f x ∂μ) / v) / (Fintype.card ι : ℝ)
    (w - c) ^ 2 ≤ (∫ x, (f x - c) ^ 2 ∂μ) / ((Fintype.card ι : ℝ) * v) := by
  classical
  intro w
  let B := ⋃ i, A i
  have hB : MeasurableSet B := MeasurableSet.iUnion hA
  have hvolB : μ.real B = (Fintype.card ι : ℝ) * v := by
    unfold B Measure.real at *
    rw [measure_iUnion hD hA, tsum_fintype, ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)]
    simp [hvol, nsmul_eq_mul]
  have hhB : 0 < μ.real B := by rw [hvolB]; positivity
  have hw : w = (∫ x in B, f x ∂μ) / μ.real B := by
    rw [hvolB, integral_iUnion hA hD hf.integrableOn]
    simp only [w, tsum_fintype, ← Finset.sum_div]
    field_simp
  have hG : Integrable (fun x => f x - c) μ := hf.sub (integrable_const _)
  have hG₂ : Integrable (fun x => (f x - c) ^ 2) μ := by
    have hEq : (fun x => (f x - c) ^ 2) = fun x => f x ^ 2 - (2 * c) * f x + c ^ 2 := by
      funext x
      ring
    rw [hEq]
    exact (hf₂.sub (hf.const_mul (2 * c))).add (integrable_const (c ^ 2))
  have hrel : (μ.restrict B).real univ = μ.real B := by simp [Measure.real]
  have hcompare := integral_sq_average (μ := μ.restrict B) hG.integrableOn hG₂.integrableOn
    (hrel ▸ hhB)
  have hshift : (∫ x in B, f x - c ∂μ) / μ.real B = w - c := by
    rw [integral_sub hf.integrableOn (integrable_const c), integral_const, hrel, smul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ hhB.ne', ← hw]
  rw [hrel, hshift] at hcompare
  rw [← hvolB]
  refine hcompare.trans (div_le_div_of_nonneg_right ?_ hhB.le)
  exact setIntegral_le_integral hG₂ (ae_of_all _ fun _ => sq_nonneg _)

end NeckSampling

open OMA.S_mo_75812 MeasureTheory Set Metric Filter Function
open scoped ENNReal Topology Interval ContDiff

namespace NeckVariance

noncomputable section

abbrev E := Model 3

def chord (x y : E) (t : ℝ) : E := (1 - t) • x + t • y

theorem chord_mem {B : Set E} (hB : Convex ℝ B) {x y : E}
    (hx : x ∈ B) (hy : y ∈ B) {t : ℝ} (ht : t ∈ Icc 0 1) : chord x y t ∈ B :=
  hB hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem chord_mid (x y : E) : chord x y (1 / 2) = chord y x (1 / 2) := by
  unfold chord
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, add_comm]

theorem chord_hasDerivAt (x y : E) (t : ℝ) : HasDerivAt (chord x y) (y - x) t := by
  have h : HasDerivAt (fun t : ℝ => (1 - t) • x + t • y) ((-1 : ℝ) • x + (1 : ℝ) • y) t :=
    (((hasDerivAt_id t).const_sub 1).smul_const x).add ((hasDerivAt_id t).smul_const y)
  unfold chord
  simpa only [neg_smul, one_smul, sub_eq_add_neg, add_comm] using h

def halfInterval : Set ℝ := Icc (1 / 2) 1

theorem halfInterval_compact : IsCompact halfInterval := isCompact_Icc

theorem halfInterval_volume : volume.real halfInterval = 1 / 2 := by
  rw [halfInterval, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

theorem half_chord_energy {F : E → ℝ} (hF : ContDiff ℝ 1 F) (x y : E) :
    (F y - F (chord x y (1 / 2))) ^ 2 ≤
      (1 / 2) * ‖y - x‖ ^ 2 * ∫ t in halfInterval, ‖fderiv ℝ F (chord x y t)‖ ^ 2 := by
  let g (t : ℝ) := fderiv ℝ F (chord x y t) (y - x)
  have hc : Continuous (chord x y) := by unfold chord; fun_prop
  have hg : Continuous g := ((hF.continuous_fderiv one_ne_zero).comp hc).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (F ∘ chord x y) (g t) t :=
    (hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (chord_hasDerivAt x y t)
  have hgInt : ∫ t in halfInterval, g t = F y - F (chord x y (1 / 2)) := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hg.intervalIntegrable (1 / 2) 1)
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc] at H
    simpa only [halfInterval, comp_apply, chord, sub_self, zero_smul, one_smul, zero_add] using H
  letI : IsFiniteMeasure (volume.restrict halfInterval) := isFiniteMeasure_restrict.mpr halfInterval_compact.measure_lt_top.ne
  have hvol : (volume.restrict halfInterval).real univ = 1 / 2 := by simpa only [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter] using halfInterval_volume
  have hj := NeckSampling.integral_sq_average (μ := volume.restrict halfInterval)
    (hg.continuousOn.integrableOn_compact halfInterval_compact)
    ((hg.pow 2).continuousOn.integrableOn_compact halfInterval_compact)
    (show 0 < (volume.restrict halfInterval).real univ by rw [hvol]; norm_num)
  rw [hvol, hgInt] at hj
  have hm : (∫ t in halfInterval, g t ^ 2) ≤
      ‖y - x‖ ^ 2 * ∫ t in halfInterval, ‖fderiv ℝ F (chord x y t)‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hg.pow 2).continuousOn.integrableOn_compact halfInterval_compact)
      ((continuous_const.mul (((hF.continuous_fderiv one_ne_zero).comp hc).norm.pow 2)).continuousOn.integrableOn_compact halfInterval_compact)
      measurableSet_Icc (fun t _ => ?_)
    simpa only [g, Real.norm_eq_abs, sq_abs, mul_pow, mul_comm] using
      (pow_le_pow_left₀ (norm_nonneg (g t)) (ContinuousLinearMap.le_opNorm _ (y - x)) 2)
  linarith only [show (F y - F (chord x y (1 / 2))) ^ 2 ≤
      (1 / 2) * ∫ t in halfInterval, g t ^ 2 by nlinarith only [hj],
    mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 1 / 2)]

theorem chord_integral_bound {B : Set E} (hB : IsCompact B) (hc : Convex ℝ B)
    {G : E → ℝ} (hG : Continuous G) (hG0 : ∀ x, 0 ≤ G x)
    {x : E} (hx : x ∈ B) {t : ℝ} (ht : t ∈ halfInterval) :
    (∫ y in B, G (chord x y t)) ≤ 8 * (∫ y in B, G y) := by
  have ht0 : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht.1
  let Gb := B.indicator G
  have hGb : Integrable Gb := (integrable_indicator_iff hB.isClosed.measurableSet).mpr
    (hG.continuousOn.integrableOn_compact hB)
  let d := (1 - t) • x
  let φ (y : E) := d + t • y
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hm : Integrable (Gb ∘ φ) := by
    have he : MeasurableEmbedding φ :=
      ((Homeomorph.smul (Units.mk0 t ht0.ne')).trans (Homeomorph.addLeft d)).measurableEmbedding
    rw [← he.integrable_map_iff]
    change Integrable Gb (Measure.map ((fun z : E => d + z) ∘ (fun y : E => t • y)) volume)
    have hf₁ : Measurable (fun z : E => d + z) := continuous_const.add continuous_id |>.measurable
    have hf₂ : Measurable (fun z : E => t • z) := continuous_id.const_smul t |>.measurable
    rw [← Measure.map_map hf₁ hf₂, Measure.map_addHaar_smul volume ht0.ne', Measure.map_smul,
      map_add_left_eq_self]
    exact hGb.smul_measure (by simp)
  have hEq : ∫ y in B, G (chord x y t) = ∫ y in B, (Gb ∘ φ) y := by
    apply setIntegral_congr_fun hB.isClosed.measurableSet
    intro y hy
    exact (indicator_of_mem (chord_mem hc hx hy ⟨by linarith only [ht.1], ht.2⟩) G).symm
  have hJ : (∫ y, (Gb ∘ φ) y) = (t ^ 3)⁻¹ * ∫ y in B, G y := by
    change (∫ y : E, Gb (d + t • y)) = _
    rw [Measure.integral_comp_smul_of_nonneg volume (fun y => Gb (d + y)) t (hR := ht0.le),
      integral_add_left_eq_self, integral_indicator hB.isClosed.measurableSet, smul_eq_mul]
    congr 2
    simp [E, Model]
  have hjac : (t ^ 3)⁻¹ ≤ 8 := by
    have ht3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ht.1 3
    calc
      _ ≤ (((1 / 2 : ℝ) ^ 3))⁻¹ := inv_anti₀ (by positivity) ht3
      _ = 8 := by norm_num
  rw [hEq]
  exact (setIntegral_le_integral hm (ae_of_all _ fun y => indicator_nonneg (fun _ _ => hG0 _) _)).trans
    (hJ ▸ mul_le_mul_of_nonneg_right hjac (setIntegral_nonneg hB.isClosed.measurableSet (fun y _ => hG0 y)))

theorem half_average_bound {B : Set E} (hB : IsCompact B) (hc : Convex ℝ B)
    {G : E → ℝ} (hG : Continuous G) (hG0 : ∀ x, 0 ≤ G x)
    {x : E} (hx : x ∈ B) :
    (∫ y in B, ∫ t in halfInterval, G (chord x y t)) ≤ 4 * ∫ y in B, G y := by
  have hf : Continuous (fun p : E × ℝ => G (chord x p.1 p.2)) := by
    apply hG.comp
    unfold chord
    fun_prop
  have hfi : Integrable (fun p : E × ℝ => G (chord x p.1 p.2))
      ((volume.restrict B).prod (volume.restrict halfInterval)) := by
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (hB.prod halfInterval_compact)
  rw [integral_integral_swap hfi]
  calc
    _ ≤ ∫ t in halfInterval, 8 * ∫ y in B, G y := by
      exact setIntegral_mono_on hfi.integral_prod_right (integrableOn_const halfInterval_compact.measure_lt_top.ne)
        measurableSet_Icc (fun t ht => chord_integral_bound hB hc hG hG0 hx ht)
    _ = _ := by rw [setIntegral_const, halfInterval_volume, smul_eq_mul]; ring


def halfEnergy (F : E → ℝ) (x y : E) : ℝ :=
  ∫ t in halfInterval, ‖fderiv ℝ F (chord x y t)‖ ^ 2

def sqDifference (F : E → ℝ) (x y : E) : ℝ := (F x - F y) ^ 2

theorem halfEnergy_continuous {F : E → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (fun p : E × E => halfEnergy F p.1 p.2) := by
  have hG := (hF.continuous_fderiv one_ne_zero).norm.pow 2
  refine continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun p : E × E => (fun x => ‖fderiv ℝ F x‖ ^ 2) ∘ chord p.1 p.2)
    ?_ halfInterval_compact
  apply hG.comp
  simp only [chord]
  fun_prop

theorem sqDifference_continuous {F : E → ℝ} (hF : Continuous F) :
    Continuous (fun p : E × E => sqDifference F p.1 p.2) :=
  ((hF.comp continuous_fst).sub (hF.comp continuous_snd)).pow 2

theorem sqDifference_bound {F : E → ℝ} (hF : ContDiff ℝ 1 F) {R : ℝ} {z x y : E}
    (hx : x ∈ closedBall z R) (hy : y ∈ closedBall z R) :
    sqDifference F x y ≤ 4 * R ^ 2 * (halfEnergy F x y + halfEnergy F y x) := by
  have hH₀ (x y : E) : 0 ≤ halfEnergy F x y := integral_nonneg fun _ => sq_nonneg _
  have hdist : dist x y ≤ 2 * R := by
    calc
      dist x y ≤ dist x z + dist y z := dist_triangle_right _ _ _
      _ ≤ 2 * R := by linarith only [mem_closedBall.mp hx, mem_closedBall.mp hy]
  have hd : ‖x - y‖ ^ 2 ≤ 4 * R ^ 2 := by
    rw [← dist_eq_norm]
    exact (pow_le_pow_left₀ dist_nonneg hdist 2).trans (by ring_nf; rfl)
  have hxy := half_chord_energy hF x y
  have hyx := half_chord_energy hF y x
  rw [chord_mid y x] at hyx
  change (F y - F (chord x y (1 / 2))) ^ 2 ≤ (1 / 2) * ‖y - x‖ ^ 2 * halfEnergy F x y at hxy
  change (F x - F (chord x y (1 / 2))) ^ 2 ≤ (1 / 2) * ‖x - y‖ ^ 2 * halfEnergy F y x at hyx
  rw [norm_sub_rev] at hxy
  unfold sqDifference
  calc
    _ ≤ 2 * ((F y - F (chord x y (1 / 2))) ^ 2 +
        (F x - F (chord x y (1 / 2))) ^ 2) := by
      nlinarith only [sq_nonneg (F y + F x - 2 * F (chord x y (1 / 2)))]
    _ ≤ 2 * ((1 / 2) * ‖x - y‖ ^ 2 * halfEnergy F x y + (1 / 2) * ‖x - y‖ ^ 2 * halfEnergy F y x) :=
      mul_le_mul_of_nonneg_left (add_le_add hxy hyx) (by norm_num)
    _ = ‖x - y‖ ^ 2 * (halfEnergy F x y + halfEnergy F y x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (add_nonneg (hH₀ x y) (hH₀ y x))

theorem integrable_pair {B : Set E} (hB : IsCompact B) {g : E × E → ℝ}
    (hg : Continuous g) : Integrable g ((volume.restrict B).prod (volume.restrict B)) := by
  rw [Measure.prod_restrict]
  exact hg.continuousOn.integrableOn_compact (hB.prod hB)

theorem variance_pointwise {B : Set E} (hB : IsCompact B)
    (hpos : 0 < volume.real B) {F : E → ℝ} (hF : Continuous F) (x : E) :
    (F x - (∫ y in B, F y) / volume.real B) ^ 2 ≤
      (∫ y in B, sqDifference F x y) / volume.real B := by
  let ν := volume.restrict B
  have hν : ν.real univ = volume.real B := by simp [ν, Measure.real, hB.isClosed.measurableSet]
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  have hpos' : 0 < ν.real univ := hν ▸ hpos
  have hf : Integrable F ν := hF.continuousOn.integrableOn_compact hB
  have hf' : Integrable (fun y => F x - F y) ν := (integrable_const _).sub hf
  have hd' : Integrable (sqDifference F x) ν :=
    ((sqDifference_continuous hF).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hB
  have h := NeckSampling.integral_sq_average hf' hd' hpos'
  rw [integral_sub (integrable_const _) hf, integral_const, smul_eq_mul, mul_comm,
    sub_div, mul_div_cancel_right₀ _ hpos'.ne', hν] at h
  exact h

private theorem bounded_double_integral {B : Set E} (hB : IsCompact B)
    {D H : E → E → ℝ}
    (hD : Continuous (fun p : E × E => D p.1 p.2))
    (hH : Continuous (fun p : E × E => H p.1 p.2))
    {A J : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ x ∈ B, ∀ y ∈ B, D x y ≤ A * (H x y + H y x))
    (hmean : ∀ x ∈ B, (∫ y in B, H x y) ≤ J) :
    (∫ x in B, ∫ y in B, D x y) ≤ A * (2 * volume.real B * J) := by
  let ν := volume.restrict B
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  have hBm := hB.isClosed.measurableSet
  have hiD := integrable_pair hB hD
  have hiH := integrable_pair hB hH
  have hiHr : Integrable (fun p => H p.2 p.1) (ν.prod ν) :=
    integrable_pair hB (hH.comp continuous_swap)
  let M := ∫ x, ∫ y, H x y ∂ν ∂ν
  have hvol : ν.real univ = volume.real B := by simp [ν, Measure.real]
  have hM : M ≤ volume.real B * J := by
    rw [← hvol, ← smul_eq_mul, ← integral_const]
    exact setIntegral_mono_on hiH.integral_prod_left (integrable_const _) hBm hmean
  have hswap : (∫ x, ∫ y, H y x ∂ν ∂ν) = M := integral_integral_swap hiHr
  have hinner (x : E) (hx : x ∈ B) : (∫ y, D x y ∂ν) ≤
      A * ((∫ y, H x y ∂ν) + (∫ y, H y x ∂ν)) := by
    have hI {g : E → ℝ} (hg : Continuous g) : Integrable g ν :=
      hg.continuousOn.integrableOn_compact hB
    have h₁ : Integrable (H x) ν := hI (hH.comp (continuous_const.prodMk continuous_id) : Continuous (H x))
    have h₂ : Integrable (fun y => H y x) ν := hI (hH.comp (continuous_id.prodMk continuous_const) :
      Continuous (fun y => H y x))
    rw [← integral_add h₁ h₂, ← integral_const_mul]
    exact setIntegral_mono_on (hI (hD.comp (continuous_const.prodMk continuous_id)))
      ((h₁.add h₂).const_mul _) hBm (hbound x hx)
  calc
    _ ≤ A * ((∫ x, ∫ y, H x y ∂ν ∂ν) + (∫ x, ∫ y, H y x ∂ν ∂ν)) := by
      rw [← integral_add hiH.integral_prod_left hiHr.integral_prod_left, ← integral_const_mul]
      exact setIntegral_mono_on hiD.integral_prod_left
        ((hiH.integral_prod_left.add hiHr.integral_prod_left).const_mul _) hBm hinner
    _ = A * (M + M) := by rw [hswap]
    _ ≤ A * (2 * volume.real B * J) := by
      apply mul_le_mul_of_nonneg_left _ hA
      linarith only [hM, show 2 * volume.real B * J = 2 * (volume.real B * J) by ring]

theorem integrated_sqDifference {F : E → ℝ} (hF : ContDiff ℝ 1 F) (z : E)
    (R : ℝ) :
    let B := closedBall z R
    (∫ x in B, ∫ y in B, sqDifference F x y) ≤
      32 * R ^ 2 * (volume.real B * (∫ x in B, ‖fderiv ℝ F x‖ ^ 2)) := by
  intro B
  let J := ∫ x in B, ‖fderiv ℝ F x‖ ^ 2
  have hb := bounded_double_integral (B := B) (isCompact_closedBall z R)
    (sqDifference_continuous hF.continuous) (halfEnergy_continuous hF)
    (A := 4 * R ^ 2) (J := 4 * J) (by positivity)
    (fun _ hx _ hy => sqDifference_bound hF hx hy)
    (fun _ hx => half_average_bound (isCompact_closedBall z R) (convex_closedBall z R)
      ((hF.continuous_fderiv one_ne_zero).norm.pow 2) (fun _ => sq_nonneg _) hx)
  refine hb.trans_eq ?_
  change 4 * R ^ 2 * (2 * volume.real B * (4 * J)) = 32 * R ^ 2 * (volume.real B * J)
  ring

theorem closedBall_variance {F : E → ℝ} (hF : ContDiff ℝ 1 F) (z : E)
    {R : ℝ} (hR : 0 < R) :
    let B := closedBall z R
    let c := (∫ x in B, F x) / volume.real B
    (∫ x in B, (F x - c) ^ 2) ≤ 32 * R ^ 2 * (∫ x in B, ‖fderiv ℝ F x‖ ^ 2) := by
  intro B c
  let ν := volume.restrict B
  have hB : IsCompact B := isCompact_closedBall _ _
  have hpos : 0 < volume.real B := by
    apply ENNReal.toReal_pos (ne_of_gt ?_) hB.measure_lt_top.ne
    exact (Metric.measure_ball_pos volume z hR).trans_le (measure_mono ball_subset_closedBall)
  have hiD := integrable_pair hB (sqDifference_continuous hF.continuous)
  have hiFc : Integrable (fun x => (F x - c) ^ 2) ν :=
    ((hF.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact hB
  calc
    _ ≤ ∫ x, (∫ y, sqDifference F x y ∂ν) / volume.real B ∂ν :=
      setIntegral_mono_on hiFc (hiD.integral_prod_left.div_const _)
        hB.isClosed.measurableSet (fun x _ => variance_pointwise hB hpos hF.continuous x)
    _ = (∫ x, ∫ y, sqDifference F x y ∂ν ∂ν) / volume.real B := integral_div _ _
    _ ≤ (32 * R ^ 2 * (volume.real B * (∫ x, ‖fderiv ℝ F x‖ ^ 2 ∂ν))) / volume.real B :=
      div_le_div_of_nonneg_right (integrated_sqDifference hF z R) hpos.le
    _ = _ := by rw [← mul_assoc, mul_comm (32 * R ^ 2) (volume.real B), mul_assoc,
      mul_div_cancel_left₀ _ hpos.ne']

end
end NeckVariance

end

section

open OMA.S_mo_75812 MeasureTheory Set Metric Filter
open scoped ENNReal Topology Interval ContDiff

namespace NeckExtension

noncomputable section

abbrev E₃ := Model 3

def radial (ρ : ℝ → ℝ) (z : E₃) : E₃ := (ρ ‖z‖ / ‖z‖) • z

theorem radial_energy_integral_to (ρ ρ' : ℝ → ℝ) {ε a b : ℝ}
    (hε : 0 < ε) (hea : ε ≤ a)
    (hρ : Continuous ρ) (hρ' : Continuous ρ')
    (hd : ∀ r ∈ Icc ε a, HasDerivAt ρ (ρ' r) r)
    (hder : ∀ r ∈ Icc ε a, 1 / 4 ≤ ρ' r)
    (hρa : ρ a = a) (hab : a / 2 ≤ b) (hρlo : b ≤ ρ ε) (hρle : ρ ε ≤ a)
    (F : E₃ → ℝ) (hF : Continuous F) (hFnonneg : ∀ x, 0 ≤ F x) :
    (∫ z in {z : E₃ | ‖z‖ ∈ Icc ε a}, (a / ‖z‖) ^ 2 * F (radial ρ z)) ≤
      16 * (∫ z in {z : E₃ | ‖z‖ ∈ Icc b a}, F z) := by
  have ha : 0 < a := hε.trans_le hea
  let G (z : E₃) := (a / max ε ‖z‖) ^ 2 * F ((ρ (max ε ‖z‖) / max ε ‖z‖) • z)
  have hGc : Continuous G := by
    have hnorm : Continuous fun z : E₃ => max ε ‖z‖ := continuous_const.max continuous_norm
    have hne (z : E₃) : max ε ‖z‖ ≠ 0 := (hε.trans_le (le_max_left _ _)).ne'
    exact ((continuous_const.div hnorm hne).pow 2).mul
      (hF.comp (((hρ.comp hnorm).div hnorm hne).smul continuous_id))
  have hGeq {z : E₃} (hz : ε ≤ ‖z‖) : G z = (a / ‖z‖) ^ 2 * F (radial ρ z) := by
    simp only [G, max_eq_right hz, radial]
  have hmean (r : ℝ) (hr : r ∈ Icc ε a) :
      r ^ 2 * NeckSphere.mean G r = a ^ 2 * NeckSphere.mean F (ρ r) := by
    have hp : 0 < r := hε.trans_le hr.1
    unfold NeckSphere.mean
    have heq (z : NeckSphere.Sphere) : ‖r • (z : E₃)‖ = r := by
      rw [norm_smul, NeckSphere.norm_sphere, Real.norm_of_nonneg hp.le, mul_one]
    have hrho (z : NeckSphere.Sphere) : radial ρ (r • (z : E₃)) = ρ r • (z : E₃) := by
      rw [radial, heq z, smul_smul, div_mul_cancel₀ _ hp.ne']
    have H : (fun z : NeckSphere.Sphere => G (r • (z : E₃))) =
        fun z : NeckSphere.Sphere => (a / r) ^ 2 * F (ρ r • (z : E₃)) := by
      funext z
      rw [hGeq (by rw [heq z]; exact hr.1), heq z, hrho z]
    rw [H, integral_const_mul, ← mul_assoc]
    congr 1
    field_simp
  have hFn (r : ℝ) : 0 ≤ NeckSphere.mean F r := integral_nonneg (fun z => hFnonneg _)
  have hm : Continuous (NeckSphere.mean F) := NeckSphere.mean_continuous _ hF
  let H (r : ℝ) := r ^ 2 * NeckSphere.mean F r
  have hH : Continuous H := (continuous_id.pow 2).mul hm
  have hHn (r : ℝ) : 0 ≤ H r := mul_nonneg (sq_nonneg r) (hFn r)
  have hsub {r : ℝ} (hr : r ∈ Icc ε a) : a / 2 ≤ ρ r := by
    have hmono : MonotoneOn ρ (Icc ε a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hρ.continuousOn ?_ ?_
      · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hd x hx').deriv]
        linarith only [hder x hx']
    exact hab.trans (hρlo.trans (hmono (left_mem_Icc.mpr hea) hr hr.1))
  have hb {r : ℝ} (hr : r ∈ Icc ε a) :
      a ^ 2 * NeckSphere.mean F (ρ r) ≤ 16 * (H (ρ r) * ρ' r) := by
    have hsq : (a / 2) ^ 2 ≤ (ρ r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hsub hr) 2
    have hcoef : a ^ 2 ≤ 16 * ((ρ r) ^ 2 * ρ' r) := by
      nlinarith only [hsq, mul_le_mul_of_nonneg_left (hder r hr) (sq_nonneg (ρ r))]
    have HH := mul_le_mul_of_nonneg_right hcoef (hFn (ρ r))
    dsimp [H]
    calc
      _ ≤ (16 * ((ρ r) ^ 2 * ρ' r)) * NeckSphere.mean F (ρ r) := HH
      _ = _ := by ring
  have hchange :
      (∫ r in Icc ε a, H (ρ r) * ρ' r) = ∫ r in Icc (ρ ε) a, H r := by
    have hc := intervalIntegral.integral_comp_mul_deriv (a := ε) (b := a) (g := H)
      (by simpa only [uIcc_of_le hea] using hd)
      hρ'.continuousOn hH
    rw [hρa, intervalIntegral.integral_of_le hea, intervalIntegral.integral_of_le hρle,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at hc
    exact hc
  have hle :
      (∫ r in Icc ε a, a ^ 2 * NeckSphere.mean F (ρ r)) ≤
        16 * (∫ r in Icc b a, H r) := by
    calc
      _ ≤ ∫ r in Icc ε a, 16 * (H (ρ r) * ρ' r) := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Icc (fun r hr => hb hr)
        · exact (continuous_const.mul (hm.comp hρ)).continuousOn.integrableOn_compact isCompact_Icc
        · exact (continuous_const.mul ((hH.comp hρ).mul hρ')).continuousOn.integrableOn_compact
            isCompact_Icc
      _ = 16 * (∫ r in Icc (ρ ε) a, H r) := by rw [integral_const_mul, hchange]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact setIntegral_mono_set (hH.continuousOn.integrableOn_compact isCompact_Icc)
          (Eventually.of_forall hHn) (Eventually.of_forall (Icc_subset_Icc_left hρlo))
  calc
    _ = ∫ z in {z : E₃ | ‖z‖ ∈ Icc ε a}, G z := by
      apply setIntegral_congr_fun (measurableSet_Icc.preimage continuous_norm.measurable)
      intro z hz
      exact (hGeq hz.1).symm
    _ = NeckSphere.surface.real univ *
        (∫ r in Icc ε a, a ^ 2 * NeckSphere.mean F (ρ r)) := by
      rw [NeckSphere.integral_annulus G hGc hε]
      congr 1
      exact setIntegral_congr_fun measurableSet_Icc hmean
    _ ≤ NeckSphere.surface.real univ * (16 * (∫ r in Icc b a, H r)) :=
      mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
    _ = _ := by
      rw [NeckSphere.integral_annulus F hF ((by positivity : 0 < a / 2).trans_le hab)]
      dsimp [H]
      ring


def radialSlope (a r : ℝ) : ℝ :=
  1 / 4 + 3 / 4 * Real.smoothTransition (4 * (r / a - 3 / 4))

def radiusMap (a r : ℝ) : ℝ := a + ∫ t in a..r, radialSlope a t

theorem radialSlope_continuous (a : ℝ) : Continuous (radialSlope a) := by
  unfold radialSlope
  fun_prop

theorem radialSlope_bounds (a r : ℝ) : 1 / 4 ≤ radialSlope a r ∧ radialSlope a r ≤ 1 := by
  unfold radialSlope
  constructor
  · linarith only [Real.smoothTransition.nonneg (4 * (r / a - 3 / 4))]
  · linarith only [Real.smoothTransition.le_one (4 * (r / a - 3 / 4))]

theorem radialSlope_of_le {a r : ℝ} (ha : 0 < a) (hr : r ≤ 3 * a / 4) :
    radialSlope a r = 1 / 4 := by
  unfold radialSlope
  rw [Real.smoothTransition.zero_of_nonpos]
  · ring
  · have ht : r / a ≤ 3 / 4 := (div_le_iff₀ ha).mpr (by linarith)
    linarith

theorem radialSlope_of_ge {a r : ℝ} (ha : 0 < a) (hr : a ≤ r) :
    radialSlope a r = 1 := by
  unfold radialSlope
  rw [Real.smoothTransition.one_of_one_le]
  · ring
  · have ht : 1 ≤ r / a := (le_div_iff₀ ha).mpr (by linarith)
    linarith

theorem radiusMap_hasDerivAt (a r : ℝ) : HasDerivAt (radiusMap a) (radialSlope a r) r := by
  have h := radialSlope_continuous a
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable a r)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add a

theorem radiusMap_contDiff (a : ℝ) : ContDiff ℝ 1 (radiusMap a) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r => (radiusMap_hasDerivAt a r).differentiableAt, ?_⟩
  simpa only [funext fun r => (radiusMap_hasDerivAt a r).deriv]
    using radialSlope_continuous a

theorem radiusMap_eq_self {a r : ℝ} (ha : 0 < a) (hr : a ≤ r) : radiusMap a r = r := by
  unfold radiusMap
  have H : (∫ t in a..r, radialSlope a t) = ∫ _ : ℝ in a..r, (1 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => radialSlope_of_ge ha ((uIcc_of_le hr ▸ ht).1)
  rw [H, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

theorem radiusMap_mem {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hra : r ≤ a) :
    radiusMap a r ∈ Icc (9 * a / 16) a := by
  have h := radialSlope_continuous a
  have hcap : (∫ t in 0..a, radialSlope a t) ≤ 7 * a / 16 := by
    let b := 3 * a / 4
    have hb₀ : 0 ≤ b := by dsimp [b]; positivity
    have hb₁ : b ≤ a := by dsimp [b]; linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (h.intervalIntegrable 0 b) (h.intervalIntegrable b a)]
    have hleft : (∫ t in 0..b, radialSlope a t) = b / 4 := by
      have H : (∫ t in 0..b, radialSlope a t) = ∫ _ : ℝ in 0..b, (1 / 4 : ℝ) :=
        intervalIntegral.integral_congr fun t ht => radialSlope_of_le ha ((uIcc_of_le hb₀ ▸ ht).2)
      rw [H, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hright : (∫ t in b..a, radialSlope a t) ≤ a - b := by
      have H : (∫ t in b..a, radialSlope a t) ≤ ∫ _ : ℝ in b..a, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hb₁ (h.intervalIntegrable b a)
          (continuous_const.intervalIntegrable b a) (fun t _ => (radialSlope_bounds a t).2)
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using H
    rw [hleft]
    dsimp [b] at *
    linarith
  have hpos (s t : ℝ) (hst : s ≤ t) : 0 ≤ ∫ x in s..t, radialSlope a x :=
    intervalIntegral.integral_nonneg_of_forall hst fun x =>
      (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (radialSlope_bounds a x).1
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (f := radialSlope a) (a := 0) (b := r) (c := a) (h.intervalIntegrable 0 r) (h.intervalIntegrable r a)
  have h₀ := hpos 0 r hr
  have h₁ := hpos r a hra
  unfold radiusMap
  rw [intervalIntegral.integral_symm (a := r) (b := a)]
  exact ⟨by linarith only [hadd, hcap, h₀], by linarith only [h₁]⟩

def radialMap (a : ℝ) (z : Model 3) : Model 3 :=
  (radiusMap a ‖z‖ / ‖z‖) • z

theorem radialMap_contDiffOn (a : ℝ) :
    ContDiffOn ℝ 1 (radialMap a) ({0}ᶜ : Set (Model 3)) := by
  have hn : ContDiffOn ℝ 1 (fun z : Model 3 => ‖z‖) ({0}ᶜ : Set (Model 3)) := by
    intro z hz
    exact (contDiffAt_id.norm ℝ (by simpa using hz)).contDiffWithinAt
  exact (((radiusMap_contDiff a).comp_contDiffOn hn).div hn
    (fun z hz => norm_ne_zero_iff.mpr hz)).smul contDiffOn_id

theorem radialMap_eq_self {a : ℝ} (ha : 0 < a) {z : Model 3} (hz : a ≤ ‖z‖) :
    radialMap a z = z := by
  rw [radialMap, radiusMap_eq_self ha hz, div_self (ha.trans_le hz).ne', one_smul]

theorem norm_radialMap {a : ℝ} (ha : 0 < a) {z : Model 3} (hz : z ≠ 0) :
    ‖radialMap a z‖ = radiusMap a ‖z‖ := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hp : 0 ≤ radiusMap a ‖z‖ := by
    by_cases h : a ≤ ‖z‖
    · rw [radiusMap_eq_self ha h]
      exact hr.le
    exact (by positivity : 0 ≤ 9 * a / 16).trans (radiusMap_mem ha hr.le (le_of_not_ge h)).1
  rw [radialMap, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hp hr.le),
    div_mul_cancel₀ _ hr.ne']

theorem norm_fderiv_radialMap_le {a : ℝ} (ha : 0 < a) {z : Model 3}
    (hz : z ≠ 0) (hra : ‖z‖ ≤ a) :
    ‖fderiv ℝ (radialMap a) z‖ ≤ 3 * a / ‖z‖ := by
  let r := ‖z‖
  let p := radiusMap a r
  let d := radialSlope a r
  let q (t : ℝ) := radiusMap a t / t
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hp := radiusMap_mem ha hr.le hra
  have hp₀ : 0 ≤ p := (by positivity : 0 ≤ 9 * a / 16).trans hp.1
  have hdp := radialSlope_bounds a r
  have hd₀ : 0 ≤ d := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans hdp.1
  have hQ : HasDerivAt q ((d * r - p) / r ^ 2) r :=
    (radiusMap_hasDerivAt a r).div (hasDerivAt_id r) hr.ne' |>.congr_deriv (by simp [d, p])
  have hN : DifferentiableAt ℝ (fun w : Model 3 => ‖w‖) z :=
    (contDiffAt_id.norm ℝ hz (n := 1)).differentiableAt one_ne_zero
  have hF := hQ.hasFDerivAt.comp z hN.hasFDerivAt
  have hcomp : DifferentiableAt ℝ (fun w : Model 3 => q ‖w‖) z := hF.differentiableAt
  have hnorm := norm_fderiv_norm hN
  change ‖fderiv ℝ ((fun w : Model 3 => q ‖w‖) • (id : Model 3 → Model 3)) z‖ ≤ 3 * a / r
  have hF' := hF.fderiv
  simp only [Function.comp_def] at hF'
  rw [fderiv_smul hcomp differentiableAt_id, fderiv_id, hF']
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one,
    ContinuousLinearMap.norm_smulRight_apply]
  have hmain : |q ‖z‖| ≤ a / r := by
    change |p / r| ≤ _
    rw [abs_of_nonneg (div_nonneg hp₀ hr.le)]
    exact div_le_div_of_nonneg_right hp.2 hr.le
  have hscalar : |(d * r - p) / r ^ 2| ≤ 2 * a / r ^ 2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg r)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg r)
    rw [abs_le]
    have hdR : d * r ≤ a := (mul_le_of_le_one_left hr.le hdp.2).trans hra
    have hdR₀ : 0 ≤ d * r := mul_nonneg hd₀ hr.le
    constructor <;> linarith only [hdR, hdR₀, hp.2, hp₀, ha]
  have hderivBound :
      ‖(ContinuousLinearMap.toSpanSingleton ℝ ((d * r - p) / r ^ 2)).comp
          (fderiv ℝ (fun w : Model 3 => ‖w‖) z)‖ ≤ 2 * a / r ^ 2 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton,
      Real.norm_eq_abs, hnorm, mul_one]
    exact hscalar
  have hrest := mul_le_mul_of_nonneg_right hderivBound hr.le
  have heq : 2 * a / r ^ 2 * r = 2 * a / r := by
    field_simp
  rw [heq] at hrest
  change _ + _ * r ≤ _
  linarith only [hmain, hrest, show 3 * a / r = a / r + 2 * a / r by ring]


theorem radialMap_energy {ε a : ℝ} (hε : 0 < ε) (hea : ε ≤ a)
    {F : Model 3 → ℝ} (hF : ContDiff ℝ 1 F) :
    (∫ z in {z : Model 3 | ‖z‖ ∈ Icc ε a},
      ‖fderiv ℝ (F ∘ radialMap a) z‖ ^ 2) ≤
      144 * (∫ z in {z : Model 3 | ‖z‖ ∈ Icc (9 * a / 16) a}, ‖fderiv ℝ F z‖ ^ 2) := by
  let s : Set (Model 3) := {z | ‖z‖ ∈ Icc ε a}
  let U : Set (Model 3) := {0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have ha : 0 < a := hε.trans_le hea
  have hs : IsClosed s := isClosed_Icc.preimage continuous_norm
  have hcompact : IsCompact s :=
    (isCompact_closedBall (0 : Model 3) a).of_isClosed_subset hs
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  have hsU : s ⊆ U := fun z hz => norm_pos_iff.mp (hε.trans_le hz.1)
  have hfa : ContDiffOn ℝ 1 (F ∘ radialMap a) U :=
    hF.comp_contDiffOn (radialMap_contDiffOn a)
  let G (z : Model 3) := ‖fderiv ℝ F z‖ ^ 2
  have hG : Continuous G := (hF.continuous_fderiv one_ne_zero).norm.pow 2
  have hmain := radial_energy_integral_to (radiusMap a) (radialSlope a) hε hea
    (radiusMap_contDiff a).continuous (radialSlope_continuous a)
    (fun t _ => radiusMap_hasDerivAt a t) (fun t _ => (radialSlope_bounds a t).1)
    (radiusMap_eq_self ha le_rfl)
    (by linarith : a / 2 ≤ 9 * a / 16) (radiusMap_mem ha hε.le hea).1
    (radiusMap_mem ha hε.le hea).2 G hG (fun z => sq_nonneg _)
  have hpoint (z : Model 3) (hz : z ∈ s) :
      ‖fderiv ℝ (F ∘ radialMap a) z‖ ^ 2 ≤ 9 * ((a / ‖z‖) ^ 2 * G (radialMap a z)) := by
    have h₀ : z ≠ 0 := hsU hz
    have h₁ : 0 < ‖z‖ := norm_pos_iff.mpr h₀
    have hd := ((radialMap_contDiffOn a).contDiffAt (hU.mem_nhds (hsU hz))).differentiableAt one_ne_zero
    rw [fderiv_comp z (hF.differentiable one_ne_zero _) hd]
    let A : Model 3 →L[ℝ] ℝ := fderiv ℝ F (radialMap a z)
    let B : Model 3 →L[ℝ] Model 3 := fderiv ℝ (radialMap a) z
    have hb : ‖A.comp B‖ ≤ ‖A‖ * (3 * a / ‖z‖) :=
      (ContinuousLinearMap.opNorm_comp_le A B).trans
        (mul_le_mul_of_nonneg_left (norm_fderiv_radialMap_le ha h₀ hz.2) (norm_nonneg A))
    apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq
    dsimp [G, A]
    ring
  have hGcont : ContinuousOn (fun z : Model 3 => 9 * ((a / ‖z‖) ^ 2 * G (radialMap a z))) U :=
    continuousOn_const.mul (((continuousOn_const.div continuous_norm.continuousOn
      (fun z hz => norm_ne_zero_iff.mpr hz)).pow 2).mul
      (hG.comp_continuousOn (radialMap_contDiffOn a).continuousOn))
  calc
    _ ≤ ∫ z in s, 9 * ((a / ‖z‖) ^ 2 * G (radialMap a z)) := by
      exact setIntegral_mono_on
        (((hfa.continuousOn_fderiv_of_isOpen hU le_rfl).norm.pow 2).mono hsU |>.integrableOn_compact hcompact)
        ((hGcont.mono hsU).integrableOn_compact hcompact) hs.measurableSet hpoint
    _ = 9 * (∫ z in s, (a / ‖z‖) ^ 2 * G (radial (radiusMap a) z)) := by
      rw [integral_const_mul]
      rfl
    _ ≤ 9 * (16 * ∫ z in {z : Model 3 | ‖z‖ ∈ Icc (9 * a / 16) a}, G z) :=
      mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ = _ := by rw [← mul_assoc]; norm_num [G]

def centerBump : ContDiffBump (0 : E₃) :=
  ⟨1, 2, by norm_num, by norm_num⟩

def centerCutoff (z : E₃) : ℝ := centerBump z

theorem centerCutoff_contDiff : ContDiff ℝ 1 centerCutoff := centerBump.contDiff

theorem centerCutoff_bounds (z : E₃) : 0 ≤ centerCutoff z ∧ centerCutoff z ≤ 1 :=
  ⟨centerBump.nonneg, centerBump.le_one⟩

theorem centerCutoff_one {z : E₃} (hz : ‖z‖ ≤ 1) : centerCutoff z = 1 :=
  centerBump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz)

theorem centerCutoff_zero {z : E₃} (hz : 2 ≤ ‖z‖) : centerCutoff z = 0 :=
  centerBump.zero_of_le_dist (by change 2 ≤ dist z 0; simpa only [dist_zero_right] using hz)

theorem centerCutoff_compact : HasCompactSupport centerCutoff := centerBump.hasCompactSupport

def scaledCutoff (ε : ℝ) (z : E₃) : ℝ := centerCutoff (ε⁻¹ • z)

theorem scaledCutoff_contDiff (ε : ℝ) : ContDiff ℝ 1 (scaledCutoff ε) :=
  centerCutoff_contDiff.comp (ε⁻¹ • ContinuousLinearMap.id ℝ E₃).contDiff

theorem scaledCutoff_one {ε : ℝ} (hε : 0 < ε) {z : E₃} (hz : ‖z‖ ≤ ε) :
    scaledCutoff ε z = 1 := by
  apply centerCutoff_one
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), inv_mul_eq_div]
  exact (div_le_iff₀ hε).mpr (by simpa using hz)

theorem scaledCutoff_zero {ε : ℝ} (hε : 0 < ε) {z : E₃} (hz : 2 * ε ≤ ‖z‖) :
    scaledCutoff ε z = 0 := by
  apply centerCutoff_zero
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), inv_mul_eq_div]
  exact (le_div_iff₀ hε).mpr hz

def centerFill (F : E₃ → ℝ) (a ε c : ℝ) (z : E₃) : ℝ :=
  c + (1 - scaledCutoff ε z) * (F (radialMap a z) - c)

theorem centerFill_eq_const {F : E₃ → ℝ} {a ε c : ℝ} (hε : 0 < ε) {z : E₃}
    (hz : ‖z‖ ≤ ε) : centerFill F a ε c z = c := by
  simp [centerFill, scaledCutoff_one hε hz]

theorem centerFill_eq {F : E₃ → ℝ} {a ε c : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hεa : 2 * ε ≤ a) {z : E₃} (hz : a ≤ ‖z‖) : centerFill F a ε c z = F z := by
  simp [centerFill, scaledCutoff_zero hε (hεa.trans hz), radialMap_eq_self ha hz]

theorem centerFill_contDiff {F : E₃ → ℝ} {a ε c : ℝ} (hF : ContDiff ℝ 1 F) (hε : 0 < ε) :
    ContDiff ℝ 1 (centerFill F a ε c) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiff_const.contDiffAt (f := fun _ : E₃ => c)).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0 : E₃)‖ < ε by simpa using hε)] with w hw
    exact centerFill_eq_const hε (le_of_lt hw)
  · have hR := (radialMap_contDiffOn a).contDiffAt
      (isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hz))
    exact contDiffAt_const.add ((contDiffAt_const.sub (scaledCutoff_contDiff ε).contDiffAt).mul
      ((hF.contDiffAt.comp z hR).sub contDiffAt_const))

open Function

def cutoffEnergy : ℝ := ∫ z : E₃, ‖fderiv ℝ centerCutoff z‖ ^ 2

theorem cutoffEnergy_nonneg : 0 ≤ cutoffEnergy :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem scaledCutoff_energy {ε : ℝ} (hε : 0 < ε) :
    (∫ z : E₃, ‖fderiv ℝ (scaledCutoff ε) z‖ ^ 2) = ε * cutoffEnergy := by
  have h (z : E₃) : fderiv ℝ (scaledCutoff ε) z =
      ε⁻¹ • fderiv ℝ centerCutoff (ε⁻¹ • z) := by
    let D : E₃ →L[ℝ] E₃ := ε⁻¹ • ContinuousLinearMap.id ℝ E₃
    change fderiv ℝ (centerCutoff ∘ D) z = _
    rw [fderiv_comp z (centerCutoff_contDiff.differentiable one_ne_zero _) D.differentiableAt,
      ContinuousLinearMap.fderiv]
    ext y
    simp [D]
  simp only [h, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), mul_pow, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun z : E₃ => ‖fderiv ℝ centerCutoff z‖ ^ 2) hε.le]
  have hd : Module.finrank ℝ E₃ = 3 := by simp [E₃, Model]
  rw [hd, smul_eq_mul]
  unfold cutoffEnergy
  field_simp

theorem centerFill_deriv_zero {F : E₃ → ℝ} {a ε c : ℝ} (hε : 0 < ε) {z : E₃}
    (hz : ‖z‖ < ε) : fderiv ℝ (centerFill F a ε c) z = 0 := by
  have h : centerFill F a ε c =ᶠ[𝓝 z] (fun _ => c) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    exact centerFill_eq_const hε (le_of_lt hw)
  rw [h.fderiv_eq]
  simp

set_option maxHeartbeats 750000 in
theorem centerFill_energy {F : E₃ → ℝ} (hF : ContDiff ℝ 1 F)
    {a ε c M : ℝ} (hε : 0 < ε) (hεa : ε ≤ a)
    (hM : ∀ w : E₃, ‖w‖ ∈ Icc (9 * a / 16) a → |F w - c| ≤ M) :
    (∫ z in closedBall (0 : E₃) a, ‖fderiv ℝ (centerFill F a ε c) z‖ ^ 2) ≤
      288 * (∫ z in {z : E₃ | ‖z‖ ∈ Icc (9 * a / 16) a}, ‖fderiv ℝ F z‖ ^ 2) +
        2 * M ^ 2 * (ε * cutoffEnergy) := by
  let S : Set E₃ := {z | ‖z‖ ∈ Icc ε a}
  let A : E₃ → ℝ := F ∘ radialMap a
  let C := scaledCutoff ε
  let B := centerFill F a ε c
  let U : Set E₃ := {0}ᶜ
  have ha : 0 < a := hε.trans_le hεa
  have hScl : IsClosed S := isClosed_Icc.preimage continuous_norm
  have hSB : S ⊆ closedBall (0 : E₃) a := fun z hz => mem_closedBall_zero_iff.mpr hz.2
  have hS : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset hScl hSB
  have hSU : S ⊆ U := fun z hz => norm_pos_iff.mp (hε.trans_le hz.1)
  have hU : IsOpen U := isOpen_compl_singleton
  have hA : ContDiffOn ℝ 1 A U := hF.comp_contDiffOn (radialMap_contDiffOn a)
  have hC : ContDiff ℝ 1 C := scaledCutoff_contDiff ε
  have hB : ContDiff ℝ 1 B := centerFill_contDiff hF hε
  have hAi : IntegrableOn (fun z => ‖fderiv ℝ A z‖ ^ 2) S :=
    ((hA.continuousOn_fderiv_of_isOpen hU le_rfl).norm.pow 2).mono hSU
      |>.integrableOn_compact hS
  have hCi : Integrable (fun z => ‖fderiv ℝ C z‖ ^ 2) := by
    have hcomp : HasCompactSupport C := by
      apply (isCompact_closedBall (0 : E₃) (2 * ε)).of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ isClosed_closedBall
      intro z hz
      apply mem_closedBall_zero_iff.mpr
      by_contra! H
      exact hz (scaledCutoff_zero hε H.le)
    apply (hC.continuous_fderiv one_ne_zero).norm.pow 2 |>.integrable_of_hasCompactSupport
    have hc : HasCompactSupport (fderiv ℝ C) := hcomp.fderiv ℝ
    change HasCompactSupport (fun z => ‖fderiv ℝ C z‖ ^ 2)
    exact hc.comp_left (g := fun A : E₃ →L[ℝ] ℝ => ‖A‖ ^ 2) (by simp)
  have hpoint (z : E₃) (hz : z ∈ S) :
      ‖fderiv ℝ B z‖ ^ 2 ≤ 2 * ‖fderiv ℝ A z‖ ^ 2 + (2 * M ^ 2) * ‖fderiv ℝ C z‖ ^ 2 := by
    have hz0 : z ≠ 0 := hSU hz
    have hm := radiusMap_mem ha (norm_nonneg z) hz.2
    have hMf : |A z - c| ≤ M := hM _ (by rw [norm_radialMap ha hz0]; exact hm)
    have hM0 := (abs_nonneg (A z - c)).trans hMf
    have hAz := (hA.contDiffAt (hU.mem_nhds (hSU hz))).differentiableAt one_ne_zero
    have hCz := hC.differentiable one_ne_zero z
    have h := (((hCz.hasFDerivAt.const_sub 1).mul (hAz.hasFDerivAt.sub_const c)).const_add c).fderiv
    change fderiv ℝ B z = _ at h
    rw [h]
    have hbound : ‖(1 - C z) • fderiv ℝ A z + (A z - c) • (-fderiv ℝ C z)‖ ≤
        ‖fderiv ℝ A z‖ + M * ‖fderiv ℝ C z‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
      have hcb := centerCutoff_bounds (ε⁻¹ • z)
      change 0 ≤ C z ∧ C z ≤ 1 at hcb
      rw [abs_of_nonneg (sub_nonneg.mpr hcb.2)]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hcb.1]))
        (mul_le_mul_of_nonneg_right hMf (norm_nonneg _))
    refine (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans ?_
    nlinarith only [sq_nonneg (‖fderiv ℝ A z‖ - M * ‖fderiv ℝ C z‖)]
  have hrestrict : (∫ z in closedBall (0 : E₃) a, ‖fderiv ℝ B z‖ ^ 2) =
      ∫ z in S, ‖fderiv ℝ B z‖ ^ 2 := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_closedBall hSB
    intro z hz
    have hz' : ‖z‖ < ε := by
      by_contra! H
      exact hz.2 ⟨H, mem_closedBall_zero_iff.mp hz.1⟩
    simp [B, centerFill_deriv_zero hε hz']
  rw [hrestrict]
  calc
    _ ≤ ∫ z in S, 2 * ‖fderiv ℝ A z‖ ^ 2 + (2 * M ^ 2) * ‖fderiv ℝ C z‖ ^ 2 :=
      setIntegral_mono_on ((hB.continuous_fderiv one_ne_zero).norm.pow 2 |>.continuousOn.integrableOn_compact hS)
        (by exact (hAi.const_mul (2 : ℝ)).add ((hCi.integrableOn (s := S)).const_mul (2 * M ^ 2)))
        hScl.measurableSet hpoint
    _ = 2 * (∫ z in S, ‖fderiv ℝ A z‖ ^ 2) + (2 * M ^ 2) * (∫ z in S, ‖fderiv ℝ C z‖ ^ 2) := by
      have hCis : IntegrableOn (fun z => ‖fderiv ℝ C z‖ ^ 2) S := hCi.integrableOn
      rw [integral_add (hAi.const_mul (2 : ℝ)) (hCis.const_mul (2 * M ^ 2)),
        integral_const_mul, integral_const_mul]
    _ ≤ 2 * (144 * (∫ z in {z : E₃ | ‖z‖ ∈ Icc (9 * a / 16) a}, ‖fderiv ℝ F z‖ ^ 2)) +
        (2 * M ^ 2) * (∫ z : E₃, ‖fderiv ℝ C z‖ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (radialMap_energy hε hεa hF) (by norm_num))
        (mul_le_mul_of_nonneg_left (setIntegral_le_integral hCi (ae_of_all _ (fun _ => sq_nonneg _))) (by positivity))
    _ = _ := by rw [scaledCutoff_energy hε, ← mul_assoc]; norm_num

theorem exists_centerFill {F : E₃ → ℝ} (hF : ContDiff ℝ 1 F)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (c : ℝ) :
    ∃ H : E₃ → ℝ, ContDiff ℝ 1 H ∧
      (∀ z, a ≤ ‖z‖ → H z = F z) ∧
      (∫ z in closedBall (0 : E₃) a, ‖fderiv ℝ H z‖ ^ 2) ≤
        288 * (∫ z in {z : E₃ | ‖z‖ ∈ Icc (9 * a / 16) a}, ‖fderiv ℝ F z‖ ^ 2) + δ := by
  let S : Set E₃ := {z | ‖z‖ ∈ Icc (9 * a / 16) a}
  have hS : IsCompact S := (isCompact_closedBall (0 : E₃) a).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  let D (z : E₃) := F z - c
  have hD : Continuous D := hF.continuous.sub continuous_const
  obtain ⟨M, hbound⟩ := (hS.image hD.norm).bddAbove
  let q := 1 + 2 * M ^ 2 * cutoffEnergy
  have hq : 0 < q := by dsimp [q]; positivity [cutoffEnergy_nonneg]
  let ε := min (a / 2) (δ / q)
  have hε : 0 < ε := lt_min (by positivity) (div_pos hδ hq)
  have hεa : 2 * ε ≤ a := by linarith only [min_le_left (a / 2) (δ / q)]
  have hεq : ε * q ≤ δ := (le_div_iff₀ hq).mp (min_le_right _ _)
  have herr : 2 * M ^ 2 * (ε * cutoffEnergy) ≤ δ := by
    dsimp only [q] at hεq
    linarith only [hεq, hε.le, show ε * (1 + 2 * M ^ 2 * cutoffEnergy) =
      ε + 2 * M ^ 2 * (ε * cutoffEnergy) by ring]
  refine ⟨centerFill F a ε c, centerFill_contDiff hF hε,
    fun z hz => centerFill_eq hε ha hεa hz, ?_⟩
  refine (centerFill_energy hF hε (by linarith only [hεa, hε.le]) ?_).trans
    (add_le_add_right herr _)
  intro z hz
  exact hbound (mem_image_of_mem (fun x => ‖D x‖) hz)

theorem contDiff_cutoff_mul {F χ : E₃ → ℝ} {U : Set E₃}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hχ : ContDiff ℝ 1 χ) (hs : tsupport χ ⊆ U) :
    ContDiff ℝ 1 (χ * F) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ U
  · exact hχ.contDiffAt.mul (hF.contDiffAt (hU.mem_nhds hz))
  · have hz' : z ∈ (tsupport χ)ᶜ := fun h => hz (hs h)
    apply (contDiff_const.contDiffAt (f := fun _ : E₃ => (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_tsupport χ |>.isOpen_compl.mem_nhds hz'] with w hw
    have hw' : χ w = 0 := notMem_support.mp (fun h => hw (subset_closure h))
    simp [hw']

theorem extend_annulus {F : E₃ → ℝ} {r₀ r₁ r₂ r₃ : ℝ}
    (h₀ : 0 ≤ r₀) (h₁ : r₀ < r₁) (h₂ : r₁ ≤ r₂) (h₃ : r₂ < r₃)
    (hF : ContDiffOn ℝ 1 F {z | r₀ < ‖z‖ ∧ ‖z‖ < r₃}) :
    ∃ G : E₃ → ℝ, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧
      ∀ z, ‖z‖ ∈ Icc r₁ r₂ → G =ᶠ[𝓝 z] F := by
  let l := (r₀ + r₁) / 2
  let L := (l + r₁) / 2
  let u := (r₂ + r₃) / 2
  let U := (u + r₃) / 2
  let Bi : ContDiffBump (0 : E₃) :=
    ⟨l, L, by dsimp [l]; linarith only [h₀, h₁], by dsimp [L, l]; linarith only [h₁]⟩
  let Bo : ContDiffBump (0 : E₃) :=
    ⟨u, U, by dsimp [u]; linarith only [h₀, h₁, h₂, h₃], by dsimp [U, u]; linarith only [h₃]⟩
  let χ : E₃ → ℝ := fun z => Bo z * (1 - Bi z)
  let V := {z : E₃ | r₀ < ‖z‖ ∧ ‖z‖ < r₃}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hχ : ContDiff ℝ 1 χ := Bo.contDiff.mul (contDiff_const.sub Bi.contDiff)
  have hχc : HasCompactSupport χ := Bo.hasCompactSupport.mul_right
  have hs : tsupport χ ⊆ V := by
    refine (closure_minimal (s := support χ)
      (t := {z | l ≤ ‖z‖ ∧ ‖z‖ ≤ U}) ?_ ?_).trans ?_
    · intro z hz
      have hzl : l ≤ ‖z‖ := by
        by_contra! H
        exact hz (by simp [χ, Bi.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr H.le)])
      have hzu : ‖z‖ ≤ U := by
        by_contra! H
        exact hz (by simp [χ, Bo.zero_of_le_dist (by
          change U ≤ dist z 0
          simpa only [dist_zero_right] using H.le)])
      exact ⟨hzl, hzu⟩
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro z hz
      exact ⟨(show r₀ < l by dsimp [l]; linarith only [h₁]).trans_le hz.1,
        hz.2.trans_lt (show U < r₃ by dsimp [U, u]; linarith only [h₃])⟩
  refine ⟨χ * F, contDiff_cutoff_mul hV hF hχ hs, hχc.mul_right, ?_⟩
  intro z hz
  let A := {w : E₃ | L < ‖w‖ ∧ ‖w‖ < u}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hzA : z ∈ A :=
    ⟨(show L < r₁ by dsimp [L, l]; linarith only [h₁]).trans_le hz.1,
      hz.2.trans_lt (show r₂ < u by dsimp [u]; linarith only [h₃])⟩
  filter_upwards [hA.mem_nhds hzA] with w hw
  have hBi : Bi w = 0 := Bi.zero_of_le_dist (by
    change L ≤ dist w 0
    rw [dist_zero_right]
    exact hw.1.le)
  have hBo : Bo w = 1 := Bo.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hw.2.le)
  simp [χ, hBi, hBo]

theorem exists_local_fill {F : E₃ → ℝ} {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 1 F {z | a / 2 < ‖z‖ ∧ ‖z‖ < 2 * a}) :
    ∃ H : E₃ → ℝ, ContDiff ℝ 1 H ∧
      (∀ z, ‖z‖ ∈ Icc a (3 * a / 2) → H z = F z) ∧
      (∫ z in closedBall (0 : E₃) a, ‖fderiv ℝ H z‖ ^ 2) ≤
        288 * (∫ z in {z : E₃ | ‖z‖ ∈ Icc (9 * a / 16) a}, ‖fderiv ℝ F z‖ ^ 2) + δ := by
  obtain ⟨G, hG, _, hGe⟩ := extend_annulus
    (r₀ := a / 2) (r₁ := 9 * a / 16) (r₂ := 3 * a / 2) (r₃ := 2 * a)
    (by positivity) (by linarith only [ha]) (by linarith only [ha])
    (by linarith only [ha]) hF
  obtain ⟨H, hH, hHe, hb⟩ := exists_centerFill hG ha hδ 0
  refine ⟨H, hH, fun z hz => (hHe z hz.1).trans ((hGe z
    ⟨by linarith only [hz.1, ha], hz.2⟩).eq_of_nhds), ?_⟩
  have heq : (∫ z in {z : E₃ | ‖z‖ ∈ Icc (9 * a / 16) a}, ‖fderiv ℝ G z‖ ^ 2) =
      ∫ z in {z : E₃ | ‖z‖ ∈ Icc (9 * a / 16) a}, ‖fderiv ℝ F z‖ ^ 2 := by
    apply setIntegral_congr_fun (measurableSet_Icc.preimage continuous_norm.measurable)
    intro z hz
    change ‖fderiv ℝ G z‖ ^ 2 = ‖fderiv ℝ F z‖ ^ 2
    rw [(hGe z ⟨hz.1, by linarith only [hz.2, ha]⟩).fderiv_eq]
  rw [← heq]
  exact hb

theorem glue_fills {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a)
    (p : ι → E₃) {U : Set E₃} (hU : IsOpen U)
    (hD : Pairwise (Disjoint on fun i => ball (p i) (3 * a / 2)))
    {F : E₃ → ℝ} {H : ι → E₃ → ℝ}
    (hF : ContDiffOn ℝ 1 F (U \ ⋃ i, closedBall (p i) a))
    (hH : ∀ i, ContDiff ℝ 1 (H i))
    (hag : ∀ i z, dist z (p i) ∈ Icc a (3 * a / 2) → H i z = F z) :
    ∃ G : E₃ → ℝ, ContDiffOn ℝ 1 G U ∧
      (∀ z ∈ U \ ⋃ i, closedBall (p i) a, G =ᶠ[𝓝 z] F) ∧
      (∀ i z, z ∈ ball (p i) (3 * a / 2) → G =ᶠ[𝓝 z] H i) := by
  classical
  let B := ⋃ i, closedBall (p i) a
  have hB : IsClosed B := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
  have hin (i : ι) : closedBall (p i) a ⊆ ball (p i) (3 * a / 2) :=
    closedBall_subset_ball (by linarith only [ha])
  let G (z : E₃) : ℝ := if hz : ∃ i, z ∈ closedBall (p i) a then H (Classical.choose hz) z else F z
  have hGe (z : E₃) (hz : z ∈ U \ B) : G =ᶠ[𝓝 z] F := by
    filter_upwards [(hU.sdiff hB).mem_nhds hz] with w hw
    have hn : ¬ ∃ i, w ∈ closedBall (p i) a := fun ⟨i, hi⟩ => hw.2 (mem_iUnion.mpr ⟨i, hi⟩)
    exact dif_neg hn
  have hGh (i : ι) {z : E₃} (hz : z ∈ ball (p i) (3 * a / 2)) : G =ᶠ[𝓝 z] H i := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    dsimp only [G]
    split_ifs with hi
    · have hchoose := hin _ (Classical.choose_spec hi)
      have heq : Classical.choose hi = i := by
        by_contra hn
        exact Set.disjoint_left.mp (hD hn) hchoose hw
      rw [heq]
    · exact (hag i w ⟨le_of_not_ge fun h => hi ⟨i, mem_closedBall.mpr h⟩,
        (mem_ball.mp hw).le⟩).symm
  refine ⟨G, ?_, hGe, fun i _ => hGh i⟩
  intro z hz
  by_cases h : z ∈ B
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact ((hH i).contDiffAt.congr_of_eventuallyEq (hGh i (hin i hi))).contDiffWithinAt
  · have hze : z ∈ U \ B := ⟨hz, h⟩
    exact ((hF.contDiffAt ((hU.sdiff hB).mem_nhds hze)).congr_of_eventuallyEq
      (hGe z hze)).contDiffWithinAt

theorem glue_energy {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a < b)
    (p : ι → E₃) {U : Set E₃} (hU : MeasurableSet U)
    (hsub : ∀ i, closedBall (p i) a ⊆ U)
    (hD : Pairwise (Disjoint on fun i => ball (p i) b))
    {F G : E₃ → ℝ} {H : ι → E₃ → ℝ}
    (hGe : ∀ z ∈ U \ ⋃ i, closedBall (p i) a, G =ᶠ[𝓝 z] F)
    (hGh : ∀ i z, z ∈ ball (p i) b → G =ᶠ[𝓝 z] H i)
    (hGi : IntegrableOn (fun z => ‖fderiv ℝ G z‖ ^ 2) U) :
    (∫ z in U, ‖fderiv ℝ G z‖ ^ 2) =
      (∫ z in U \ ⋃ i, closedBall (p i) a, ‖fderiv ℝ F z‖ ^ 2) +
      ∑ i, ∫ z in closedBall (p i) a, ‖fderiv ℝ (H i) z‖ ^ 2 := by
  classical
  let B := ⋃ i, closedBall (p i) a
  let E (z : E₃) : ℝ := ‖fderiv ℝ G z‖ ^ 2
  have hB : MeasurableSet B := MeasurableSet.iUnion fun _ => measurableSet_closedBall
  have hBU : B ⊆ U := iUnion_subset hsub
  have hDb : Pairwise (Disjoint on fun i => closedBall (p i) a) := fun i j hij =>
    (hD hij).mono (closedBall_subset_ball hab) (closedBall_subset_ball hab)
  change (∫ z in U, E z) = _
  have hsplit := setIntegral_sdiff hB hGi hBU
  rw [eq_sub_iff_add_eq] at hsplit
  rw [← hsplit, integral_iUnion (fun _ => measurableSet_closedBall)
    hDb (hGi.mono_set hBU), tsum_fintype]
  congr 1
  · exact setIntegral_congr_fun (hU.diff hB) fun z hz => by simp only [(hGe z hz).fderiv_eq]
  · exact Finset.sum_congr rfl fun i _ => setIntegral_congr_fun measurableSet_closedBall
      fun z hz => by simp only [(hGh i z (closedBall_subset_ball hab hz)).fderiv_eq]

end
end NeckExtension

end

end

section

open Set MeasureTheory Metric Filter Function
open scoped ENNReal

namespace NeckMetric

noncomputable section

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [MeasurableSpace X] [MeasurableSpace Z] [BorelSpace X] [BorelSpace Z]

theorem chart_aemeasurable [Nonempty Z] (e : OpenPartialHomeomorph X Z) (μ : Measure X) :
    AEMeasurable e (μ.restrict e.source) := by
  classical
  let c : Z := Classical.choice ‹Nonempty Z›
  refine (e.continuousOn.measurable_piecewise (g := fun _ => c)
    continuousOn_const e.open_source.measurableSet).aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem e.open_source.measurableSet (μ := μ)] with x hx
  exact piecewise_eq_of_mem e.source e _ hx

theorem chart_restrict_map [Nonempty Z] (e : OpenPartialHomeomorph X Z) (μ : Measure X)
    {s : Set Z} (hs : MeasurableSet s) (hsub : s ⊆ e.target) :
    Measure.map e (μ.restrict (e.symm '' s)) =
      (Measure.map e (μ.restrict e.source)).restrict s := by
  have him : e.symm '' s = e ⁻¹' s ∩ e.source := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨show e (e.symm z) ∈ s from by rw [e.right_inv (hsub hz)]; exact hz,
        e.map_target (hsub hz)⟩
    · rintro ⟨hx, hxt⟩
      exact ⟨e x, hx, e.left_inv hxt⟩
  have he := chart_aemeasurable e μ
  have hn := he.nullMeasurableSet_preimage hs
  have hmeas : AEMeasurable e (μ.restrict (e.symm '' s)) :=
    he.mono_measure (Measure.restrict_mono (by rw [him]; exact inter_subset_right) le_rfl)
  ext t ht
  rw [Measure.restrict_apply ht, Measure.map_apply_of_aemeasurable he (ht.inter hs),
    Measure.map_apply_of_aemeasurable hmeas ht, him,
    ← Measure.restrict_restrict₀ hn, Measure.restrict_apply₀' hn]
  congr 1

theorem chart_integration [Nonempty X] [Nonempty Z] (e : OpenPartialHomeomorph X Z) (μ : Measure X)
    {s : Set Z} (hs : MeasurableSet s) (hsub : s ⊆ e.target) {g : X → ℝ}
    (hg : Integrable g μ) :
    let ν := (Measure.map e (μ.restrict e.source)).restrict s
    Integrable (g ∘ e.symm) ν ∧ (∫ z, g (e.symm z) ∂ν) = ∫ x in e.symm '' s, g x ∂μ := by
  intro ν
  let t := e.symm '' s
  have ht : t ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hsub hz)
  have he : AEMeasurable e (μ.restrict t) :=
    (chart_aemeasurable e μ).mono_measure (Measure.restrict_mono ht le_rfl)
  have hν : Measure.map e (μ.restrict t) = ν := chart_restrict_map e μ hs hsub
  have hts : MeasurableSet t := by
    classical
    have ho := e.continuousOn.measurable_piecewise (g := fun _ => Classical.choice ‹Nonempty Z›)
      continuousOn_const e.open_source.measurableSet
    have h := (ho hs).inter e.open_source.measurableSet
    convert h using 1
    ext x
    simp only [t, mem_image, mem_inter_iff, mem_preimage]
    by_cases hx : x ∈ e.source
    · simp only [piecewise_eq_of_mem e.source e _ hx, hx, and_true]
      exact ⟨fun ⟨z, hz, hez⟩ => by rw [← hez, e.right_inv (hsub hz)]; exact hz,
        fun hxs => ⟨e x, hxs, e.left_inv hx⟩⟩
    · exact iff_of_false (fun ⟨z, hz, hez⟩ => hx (hez ▸ e.map_target (hsub hz))) (by simp [hx])
  have hAE : g ∘ e.symm ∘ e =ᵐ[μ.restrict t] g := by
    filter_upwards [ae_restrict_mem hts] with x hx
    exact congrArg g (e.left_inv (ht hx))
  have hi : Integrable (g ∘ e.symm ∘ e) (μ.restrict t) := hg.integrableOn.congr hAE.symm
  have hmeas : AEMeasurable e.symm ν := by
    rw [← hν]
    apply (chart_aemeasurable e.symm (Measure.map e (μ.restrict t))).mono_measure
    apply le_of_eq
    apply (Measure.restrict_eq_self_of_ae_mem ?_).symm
    change ∀ᵐ y ∂Measure.map e (μ.restrict t), y ∈ e.target
    apply (ae_map_iff he e.open_target.measurableSet).2
    filter_upwards [ae_restrict_mem hts] with x hx
    exact e.map_source (ht hx)
  have hgm : AEStronglyMeasurable (g ∘ e.symm) ν := by
    have hsupp : Measure.map e.symm ν = μ.restrict t := by
      rw [← hν, AEMeasurable.map_map_of_aemeasurable (hν ▸ hmeas) he]
      rw [Measure.map_congr (h := ?_)]
      · exact Measure.map_id
      · filter_upwards [ae_restrict_mem hts] with x hx
        exact e.left_inv (ht hx)
    apply AEStronglyMeasurable.comp_aemeasurable _ hmeas
    rw [hsupp]
    exact hg.integrableOn.aestronglyMeasurable
  rw [← hν] at hgm ⊢
  exact ⟨(integrable_map_measure hgm he).mpr hi,
    (integral_map he hgm).trans (integral_congr_ae hAE)⟩

end
end NeckMetric

end

section

open Set MeasureTheory Metric Bundle Manifold Filter
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology
open OMA.S_mo_75812

namespace NeckExample

noncomputable section

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

local instance : Nonempty (Conf.{u} n hn).seam := (Conf.{u} n hn).seam_nonempty
local instance : MetricSpace (conformalDouble.{u} n hn) := gridLengthMetric.{u} n hn
local instance : ChartedSpace (Model 3) (conformalDouble.{u} n hn) := conformalAtlas.{u} n hn
local instance : IsManifold 𝓘(ℝ, Model 3) ∞ (conformalDouble.{u} n hn) := conformalSmooth.{u} n hn
local instance : RiemannianBundle (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
  ⟨(gridRiemannianMetric.{u} n hn).toRiemannianMetric⟩
local instance : MeasurableSpace (conformalDouble.{u} n hn) := borel _
local instance : BorelSpace (conformalDouble.{u} n hn) := ⟨rfl⟩

theorem grid_coord_contDiffOn (i : GridIndex n) {f : conformalDouble.{u} n hn → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) 1 f) :
    ContDiffOn ℝ 1 (f ∘ (gridDoubleChart.{u} n hn i).symm) (gridDoubleChart.{u} n hn i).target :=
  (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, Model 3)) (n := 1)
      (gridDoubleChart_atlas.{u} n hn i)))).contDiffOn

set_option maxHeartbeats 800000 in
theorem grid_coord_deriv_norm_le (i : GridIndex n) {f : conformalDouble.{u} n hn → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) 1 f) {z : Model 3}
    (hz : z ∈ (gridDoubleChart.{u} n hn i).target) :
    ‖fderiv ℝ (f ∘ (gridDoubleChart.{u} n hn i).symm) z‖ ≤
      6 * ‖mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) f ((gridDoubleChart.{u} n hn i).symm z)‖ := by
  let e := gridDoubleChart.{u} n hn i
  let x := e.symm z
  have hx : x ∈ e.source := e.map_target hz
  have hzx : e x = z := e.right_inv hz
  let w := gridDoubleWeight.{u} n hn i z
  have hw := gridDoubleWeight_bounds.{u} n hn i hz
  have he := NeckMetric.gradNorm_eq_coord hf (gridDoubleChart_atlas.{u} n hn i) hx
    (show 0 < gridDoubleWeight.{u} n hn i (e x) from by rw [hzx]; exact zero_lt_one.trans_le hw.1)
    (gridDouble_norm.{u} n hn i hx)
  rw [hzx] at he
  change ‖mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) f x‖ =
    w⁻¹ * ‖fderiv ℝ (f ∘ e.symm) z‖ at he
  have hw₀ : 0 < w := zero_lt_one.trans_le hw.1
  have h := congrArg (fun t : ℝ => w * t) he
  simp only [← mul_assoc, mul_inv_cancel₀ hw₀.ne', one_mul] at h
  rw [← h]
  exact mul_le_mul_of_nonneg_right hw.2 (by positivity)

end
end NeckExample

open Set MeasureTheory Metric Bundle Manifold EuclideanGeometry
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology
open OMA.S_mo_75812

namespace NeckExample

noncomputable section

def probeBall : Set (Model 3) :=
  ball (EuclideanSpace.single (0 : Fin 3) (2 : ℝ)) (1 / 4)

section

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

local instance : Nonempty (Conf.{u} n hn).seam := (Conf.{u} n hn).seam_nonempty
local instance : MetricSpace (conformalDouble.{u} n hn) := gridLengthMetric.{u} n hn
local instance : MeasurableSpace (conformalDouble.{u} n hn) := borel _
local instance : BorelSpace (conformalDouble.{u} n hn) := ⟨rfl⟩
local instance : MetricSpace (gridSheet.{u} n hn) := gridSheetMetric.{u} n hn
local instance : MeasurableSpace (gridSheet.{u} n hn) := borel _
local instance : BorelSpace (gridSheet.{u} n hn) := ⟨rfl⟩

set_option maxHeartbeats 1300000 in
private theorem grid_raw_bounds {a b : ℝ≥0∞} (ha' : a < ⊤) (hb : b < ⊤)
    (hlow : ∀ s : Set (Model 3), MeasurableSet s → a * volume s ≤ geometricMeasure 3 (Model 3) s)
    (hupp : ∀ s : Set (Model 3), MeasurableSet s → geometricMeasure 3 (Model 3) s ≤ b * volume s)
    {L J : ℝ≥0} (hL : 1 ≤ L) (hJ : 1 ≤ J)
    (hInv : ∀ i : Bool, LipschitzOnWith L (gridChart.{u} i).symm (closedBall 0 3))
    (hChart : ∀ i : Bool, LipschitzOnWith J (gridChart.{u} i) (gridChart.{u} i).source) :
    let ν := geometricMeasure 3 (gridSheet.{u} n hn)
    ν univ < ⊤ ∧ ν.real univ ≤ (gridVolumeConst b).toReal ∧
      (a * volume probeBall).toReal ≤ ν.real (gridSeam.{u} n hn)ᶜ ∧
      geometricMeasure 2 (gridSheet.{u} n hn) (gridSeam.{u} n hn) ≤
        gridAreaConst * ENNReal.ofReal (((n : ℝ) ^ 3)⁻¹) ∧
      ∀ (y : gridSheet.{u} n hn) (r : ℝ), 0 < r → r < 1 →
        (a.toReal * (NeckBalls.unitVolume / (64 * 24 ^ 3))) * r ^ 3 ≤ ν.real (ball y r) ∧
        ν.real (ball y r) ≤
          (2 * 6 ^ 3 * b.toReal * NeckBalls.unitVolume * (2 * (J : ℝ) * ((L * 4 : ℝ≥0) : ℝ)) ^ 3) * r ^ 3 := by
  let μ := geometricMeasure 3 (conformalDouble.{u} n hn)
  let ν := geometricMeasure 3 (gridSheet.{u} n hn)
  have hμ : μ univ ≤ gridVolumeConst b := grid_volume_le.{u} n hn hupp
  have hμfin : μ univ < ⊤ := hμ.trans_lt (gridVolumeConst_lt_top hb)
  have hν : ν univ ≤ gridVolumeConst b := by
    rw [← NeckDouble.geometricMeasure_isometry (isometry_subtype_coe (s := gridLeft.{u} n hn))]
    exact (measure_mono (subset_univ _)).trans hμ
  have hνfin : ν univ < ⊤ := hν.trans_lt (gridVolumeConst_lt_top hb)
  have hνintfin : ν (gridSeam.{u} n hn)ᶜ < ⊤ := (measure_mono (subset_univ _)).trans_lt hνfin
  have hDν : (a * volume probeBall).toReal ≤ ν.real (gridSeam.{u} n hn)ᶜ := ENNReal.toReal_mono hνintfin.ne
    ((hlow probeBall isOpen_ball.measurableSet).trans (grid_interior_volume_ge.{u} n hn))

  refine ⟨hνfin, ENNReal.toReal_mono (gridVolumeConst_lt_top hb).ne hν, hDν, grid_seam_area.{u} n hn, ?_⟩
  intro y r hr hr₁
  exact ⟨grid_ball_lower.{u} n hn ha' hlow hμfin y hr hr₁,
    grid_ball_upper.{u} n hn hb hupp (K := L * 4) (hK := by positivity)
      (hL := zero_lt_one.trans_le hJ) (gridProject_lipschitz.{u} n hn hL hInv) hChart y hr⟩

private theorem scalar_bounds {P D Q V A : ℝ} (hP : 0 < P) (hD : 0 < D)
    (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hA : 0 ≤ A) :
    ∃ K : ℝ, 1 ≤ K ∧ K⁻¹ ≤ P ∧ K⁻¹ ≤ D ∧ Q ≤ K / 2 ∧ V ≤ K / 2 ∧ A ≤ K := by
  let K := 1 + P⁻¹ + D⁻¹ + 2 * Q + 2 * V + A
  have hK : 1 ≤ K := by
    dsimp only [K]
    linarith only [inv_nonneg.mpr hP.le, inv_nonneg.mpr hD.le, hQ, hV, hA]
  have hKP : P⁻¹ ≤ K := by
    dsimp only [K]
    linarith only [inv_nonneg.mpr hD.le, hQ, hV, hA]
  have hKD : D⁻¹ ≤ K := by
    dsimp only [K]
    linarith only [inv_nonneg.mpr hP.le, hQ, hV, hA]
  have hKQ : Q ≤ K / 2 := by
    dsimp only [K]
    linarith only [inv_nonneg.mpr hP.le, inv_nonneg.mpr hD.le, hV, hA]
  have hKV : V ≤ K / 2 := by
    dsimp only [K]
    linarith only [inv_nonneg.mpr hP.le, inv_nonneg.mpr hD.le, hQ, hA]
  have hKA : A ≤ K := by
    dsimp only [K]
    linarith only [inv_nonneg.mpr hP.le, inv_nonneg.mpr hD.le, hQ, hV]
  have hp' : K⁻¹ ≤ P := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hP) hKP
  have hd' : K⁻¹ ≤ D := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hD) hKD
  exact ⟨K, hK, hp', hd', hKQ, hKV, hKA⟩

structure GridGeometry (K : ℝ) : Prop where
  finite_volume : geometricMeasure 3 (gridSheet.{u} n hn) univ < ⊤
  volume_le : (geometricMeasure 3 (gridSheet.{u} n hn)).real univ ≤ K / 2
  interior_volume_ge : K⁻¹ ≤ (geometricMeasure 3 (gridSheet.{u} n hn)).real (gridSeam.{u} n hn)ᶜ
  seam_area : geometricMeasure 2 (gridSheet.{u} n hn) (gridSeam.{u} n hn) ≤ ENNReal.ofReal (K / (n : ℝ) ^ 3)
  balls : ∀ (y : gridSheet.{u} n hn) (r : ℝ), 0 < r → r < 1 →
    K⁻¹ * r ^ 3 ≤ (geometricMeasure 3 (gridSheet.{u} n hn)).real (ball y r) ∧
    (geometricMeasure 3 (gridSheet.{u} n hn)).real (ball y r) ≤ K / 2 * r ^ 3

set_option maxHeartbeats 550000 in
private theorem grid_bounds_enlarge {a b : ℝ≥0∞} (ha' : a < ⊤) (hb : b < ⊤)
    (hlow : ∀ s : Set (Model 3), MeasurableSet s → a * volume s ≤ geometricMeasure 3 (Model 3) s)
    (hupp : ∀ s : Set (Model 3), MeasurableSet s → geometricMeasure 3 (Model 3) s ≤ b * volume s)
    {L J : ℝ≥0} (hL : 1 ≤ L) (hJ : 1 ≤ J)
    (hInv : ∀ i : Bool, LipschitzOnWith L (gridChart.{u} i).symm (closedBall 0 3))
    (hChart : ∀ i : Bool, LipschitzOnWith J (gridChart.{u} i) (gridChart.{u} i).source)
    {K : ℝ} (hKpos : 0 < K)
    (hp' : K⁻¹ ≤ a.toReal * (NeckBalls.unitVolume / (64 * 24 ^ 3)))
    (hd' : K⁻¹ ≤ (a * volume probeBall).toReal)
    (hKQ : 2 * 6 ^ 3 * b.toReal * NeckBalls.unitVolume * (2 * (J : ℝ) * ((L * 4 : ℝ≥0) : ℝ)) ^ 3 ≤ K / 2)
    (hKV : (gridVolumeConst b).toReal ≤ K / 2) (hKA : gridAreaConst.toReal ≤ K) :
    GridGeometry.{u} n hn K := by
  obtain ⟨hνfin, hv, hd, ha₀, hballs⟩ :=
    grid_raw_bounds.{u} n hn ha' hb hlow hupp hL hJ hInv hChart
  refine ⟨hνfin, hv.trans hKV, hd'.trans hd, ?_, ?_⟩
  · have hA' : gridAreaConst ≤ ENNReal.ofReal K := by
      rw [← ENNReal.ofReal_toReal gridAreaConst_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal hKA
    refine ha₀.trans ?_
    rw [div_eq_mul_inv, ENNReal.ofReal_mul hKpos.le]
    exact mul_le_mul_left hA' _
  · intro y r hr hr₁
    obtain ⟨hlo, hhi⟩ := hballs y r hr hr₁
    exact ⟨(mul_le_mul_of_nonneg_right hp' (by positivity)).trans
        hlo,
      hhi.trans (mul_le_mul_of_nonneg_right hKQ (by positivity))⟩

end

set_option maxHeartbeats 1500000 in
theorem grid_quantitative_geometry :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)],
      GridGeometry.{u} n hn K := by
  obtain ⟨c, b, hc, hb, hcmp⟩ := NeckMetric.geometricMeasure_euclidean_compare 3
  let a := min c 1
  have ha : 0 < a := lt_min hc zero_lt_one
  have ha' : a < ⊤ := (min_le_right _ _).trans_lt ENNReal.one_lt_top
  have hlow (s : Set (Model 3)) (hs : MeasurableSet s) :
      a * volume s ≤ geometricMeasure 3 (Model 3) s :=
    (mul_le_mul_left (min_le_left c 1) _).trans (hcmp s hs).1
  have hupp (s : Set (Model 3)) (hs : MeasurableSet s) :
      geometricMeasure 3 (Model 3) s ≤ b * volume s := (hcmp s hs).2
  obtain ⟨L, hL, hInv⟩ := NeckStereo.pairChart_lipschitz_inv pole.{u} gridIsometry.{u}
  obtain ⟨J, hJ, hChart⟩ := NeckStereo.pairChart_lipschitz pole.{u} gridIsometry.{u}
  let P := a.toReal * (NeckBalls.unitVolume / (64 * 24 ^ 3))
  let Q := 2 * 6 ^ 3 * b.toReal * NeckBalls.unitVolume * (2 * (J : ℝ) * ((L * 4 : ℝ≥0) : ℝ)) ^ 3
  let V := (gridVolumeConst b).toReal
  let D := (a * volume probeBall).toReal
  let A := gridAreaConst.toReal
  have hP : 0 < P := by
    dsimp [P]
    positivity [ENNReal.toReal_pos ha.ne' ha'.ne, NeckBalls.unitVolume_pos]
  have hD : 0 < D := by
    have hp : volume probeBall ≠ 0 := (Metric.measure_ball_pos volume _ (by norm_num : (0 : ℝ) < 1 / 4)).ne'
    have ht : volume probeBall ≠ ⊤ := measure_ball_lt_top.ne
    exact ENNReal.toReal_pos (mul_ne_zero ha.ne' hp) (ENNReal.mul_ne_top ha'.ne ht)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity [NeckBalls.unitVolume_pos]
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  obtain ⟨K, hK, hp', hd', hKQ, hKV, hKA⟩ := scalar_bounds hP hD hQ hV hA
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K, hK, ?_⟩

  intro n hn inst
  exact grid_bounds_enlarge.{u} n hn ha' hb hlow hupp hL hJ hInv hChart hKpos hp' hd' hKQ hKV hKA

end
end NeckExample

end


open OMA.S_mo_75812 Set Metric MeasureTheory Filter Function Bundle Manifold
open scoped Interval Bundle ContDiff ENNReal Manifold NNReal Topology

namespace NeckMetric
noncomputable section

variable {X : Type*} [TopologicalSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]

theorem chart_integral_compare (e : OpenPartialHomeomorph X (Model 3))
    (μ : Measure X) {a b : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ⊤) (hb : b ≠ ⊤)
    (hlo : a • volume.restrict e.target ≤ Measure.map e (μ.restrict e.source))
    (hhi : Measure.map e (μ.restrict e.source) ≤ b • volume.restrict e.target)
    {A : Set (Model 3)} (hm : MeasurableSet A) (hA : A ⊆ e.target)
    {g : X → ℝ} (hg : Integrable g μ) (hn : ∀ x, 0 ≤ g x) :
    IntegrableOn (g ∘ e.symm) A ∧
      a.toReal * (∫ z in A, g (e.symm z)) ≤ ∫ x in e.symm '' A, g x ∂μ ∧
      (∫ x in e.symm '' A, g x ∂μ) ≤ b.toReal * (∫ z in A, g (e.symm z)) := by
  let ν := Measure.map e (μ.restrict e.source)
  have hlow : a • volume.restrict A ≤ ν.restrict A := by
    have h := Measure.restrict_mono (le_refl A) hlo
    rwa [Measure.restrict_smul, Measure.restrict_restrict hm, inter_eq_left.mpr hA] at h
  have hupp : ν.restrict A ≤ b • volume.restrict A := by
    have h := Measure.restrict_mono (le_refl A) hhi
    rwa [Measure.restrict_smul, Measure.restrict_restrict hm, inter_eq_left.mpr hA] at h
  obtain ⟨hi, he⟩ := chart_integration e μ hm hA hg
  change (∫ z in A, (g ∘ e.symm) z ∂ν) = _ at he
  have hv : Integrable (g ∘ e.symm) (volume.restrict A) :=
    (integrable_smul_measure ha ha').mp (hi.mono_measure hlow)
  have hn' (z) : 0 ≤ (g ∘ e.symm) z := hn _
  refine ⟨hv, ?_, ?_⟩
  · have H := integral_mono_measure hlow (ae_of_all _ hn') hi
    rw [integral_smul_measure, smul_eq_mul, he] at H
    exact H
  · have H := integral_mono_measure hupp (ae_of_all _ hn') (hv.smul_measure hb)
    rw [integral_smul_measure, smul_eq_mul, he] at H
    exact H

theorem setIntegral_eq_of_null_sdiff {μ : Measure X} {s t : Set X} (ht : MeasurableSet t)
    (hst : s ⊆ t) (hzero : μ (t \ s) = 0) (g : X → ℝ) :
    (∫ x in s, g x ∂μ) = ∫ x in t, g x ∂μ := by
  rw [Measure.restrict_congr_set (ae_eq_set.mpr ⟨by simp [sdiff_eq_empty.mpr hst], hzero⟩)]

end
end NeckMetric

namespace NeckExample
noncomputable section

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

local instance : Nonempty (Conf.{u} n hn).seam := (Conf.{u} n hn).seam_nonempty
local instance : MetricSpace (conformalDouble.{u} n hn) := gridLengthMetric.{u} n hn
local instance : ChartedSpace (Model 3) (conformalDouble.{u} n hn) := conformalAtlas.{u} n hn
local instance : IsManifold 𝓘(ℝ, Model 3) ∞ (conformalDouble.{u} n hn) := conformalSmooth.{u} n hn
local instance : RiemannianBundle (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
  ⟨(gridRiemannianMetric.{u} n hn).toRiemannianMetric⟩
local instance : MeasurableSpace (conformalDouble.{u} n hn) := borel _
local instance : BorelSpace (conformalDouble.{u} n hn) := ⟨rfl⟩

local instance : Nonempty (conformalDouble.{u} n hn) :=
  ⟨NeckDouble.left (Conf.{u} n hn).seam (Classical.choice (Conf.{u} n hn).seam_nonempty).val⟩


variable {c b : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) (hb : b ≠ ⊤)
variable (hcmp : ∀ s : Set (Model 3), MeasurableSet s →
      c * volume s ≤ geometricMeasure 3 (Model 3) s ∧ geometricMeasure 3 (Model 3) s ≤ b * volume s)

include hc hc' hb hcmp

set_option maxHeartbeats 950000 in
theorem grid_integral_compare (i : GridIndex n) {A : Set (Model 3)} (hm : MeasurableSet A)
    (hA : A ⊆ ((gridDoubleChart.{u} n hn) i).target) {g : (conformalDouble.{u} n hn) → ℝ} (hg : Integrable g (geometricMeasure 3 (conformalDouble.{u} n hn))) (hg0 : ∀ x, 0 ≤ g x) :
    IntegrableOn (g ∘ ((gridDoubleChart.{u} n hn) i).symm) A ∧
    c.toReal * (∫ z in A, g (((gridDoubleChart.{u} n hn) i).symm z)) ≤ ∫ x in ((gridDoubleChart.{u} n hn) i).symm '' A, g x ∂(geometricMeasure 3 (conformalDouble.{u} n hn)) ∧
    (∫ x in ((gridDoubleChart.{u} n hn) i).symm '' A, g x ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) ≤ (6 ^ 3 * b.toReal) * (∫ z in A, g (((gridDoubleChart.{u} n hn) i).symm z)) := by
  obtain ⟨hlo, hhi⟩ := gridDoubleChart_map_compare.{u} n hn i hcmp
  have hfin : (6 ^ 3 * b : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hb
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] using
    NeckMetric.chart_integral_compare ((gridDoubleChart.{u} n hn) i) (geometricMeasure 3 (conformalDouble.{u} n hn)) hc hc' hfin hlo hhi hm hA hg hg0

set_option maxHeartbeats 950000 in
theorem grid_coord_energy (i : GridIndex n) {A : Set (Model 3)} (hm : MeasurableSet A)
    (hA : A ⊆ ((gridDoubleChart.{u} n hn) i).target) {f : (conformalDouble.{u} n hn) → ℝ}
    (hf : ContMDiff 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) 1 f) :
    IntegrableOn (fun z => ‖fderiv ℝ (f ∘ ((gridDoubleChart.{u} n hn) i).symm) z‖ ^ 2) A ∧
      (∫ z in A, ‖fderiv ℝ (f ∘ ((gridDoubleChart.{u} n hn) i).symm) z‖ ^ 2) ≤
        (36 / c.toReal) * (∫ x in ((gridDoubleChart.{u} n hn) i).symm '' A, gradSq3 f x ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) := by
  obtain ⟨hi, hlo, _⟩ := grid_integral_compare.{u} n hn hc hc' hb hcmp i hm hA
    (grid_gradSq_integrable.{u} n hn hf) (fun x => sq_nonneg _)
  let g := fun z => ‖fderiv ℝ (f ∘ ((gridDoubleChart.{u} n hn) i).symm) z‖ ^ 2
  let h := fun z => gradSq3 f (((gridDoubleChart.{u} n hn) i).symm z)
  have hg0 (z) : 0 ≤ g z := sq_nonneg _
  have hh : IntegrableOn (fun z => 36 * h z) A := hi.const_mul 36
  have hbound (z) (hz : z ∈ A) : g z ≤ 36 * h z := by
    have H := pow_le_pow_left₀ (norm_nonneg _) (grid_coord_deriv_norm_le.{u} n hn i hf (hA hz)) 2
    simpa only [g, h, gradSq3, mul_pow, show (6 : ℝ) ^ 2 = 36 by norm_num] using H
  have hcont : ContinuousOn g A := by
    apply ContinuousOn.mono _ hA
    apply ContinuousOn.pow (ContinuousOn.norm _)
    exact (grid_coord_contDiffOn.{u} n hn i hf).continuousOn_fderiv_of_isOpen
      ((gridDoubleChart.{u} n hn) i).open_target le_rfl
  have hgi : IntegrableOn g A := hh.mono' (hcont.aestronglyMeasurable hm) (by
    filter_upwards [ae_restrict_mem hm] with z hz
    simpa only [Real.norm_of_nonneg (hg0 z)] using hbound z hz)
  refine ⟨hgi, (setIntegral_mono_on hgi hh hm hbound).trans ?_⟩
  rw [integral_const_mul, div_mul_eq_mul_div]
  apply (le_div_iff₀ (ENNReal.toReal_pos hc hc')).mpr
  rw [mul_assoc, mul_comm (∫ z in A, h z)]
  exact mul_le_mul_of_nonneg_left hlo (by norm_num)

end
end NeckExample

open OMA.S_mo_75812 Set Metric MeasureTheory Filter Function Bundle Manifold
open scoped Interval Bundle ContDiff ENNReal Manifold NNReal Topology

namespace NeckExample
noncomputable section

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

local instance : Nonempty (Conf.{u} n hn).seam := (Conf.{u} n hn).seam_nonempty
local instance : MetricSpace (conformalDouble.{u} n hn) := gridLengthMetric.{u} n hn
local instance : ChartedSpace (Model 3) (conformalDouble.{u} n hn) := conformalAtlas.{u} n hn
local instance : IsManifold 𝓘(ℝ, Model 3) ∞ (conformalDouble.{u} n hn) := conformalSmooth.{u} n hn
local instance : RiemannianBundle (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
  ⟨(gridRiemannianMetric.{u} n hn).toRiemannianMetric⟩
local instance : MeasurableSpace (conformalDouble.{u} n hn) := borel _
local instance : BorelSpace (conformalDouble.{u} n hn) := ⟨rfl⟩


def gridHolesCoords : Set (Model 3) := ⋃ j : ((Fin 3 → Fin n)), closedBall ((NeckGrid.position (n := n)) j) (NeckGrid.holeRadius n)

theorem gridPrimary_target :
    ((gridDoubleChart.{u} n hn) (.inl (true, none))).target = ball 0 3 \ gridHolesCoords n := by
  ext z
  have ht : (Conf.{u} n hn).chart.target = ball 0 3 := NeckStereo.pairChart_target pole.{u} gridIsometry.{u} true
  change (z ∈ (Conf.{u} n hn).chart.target ∧ (Conf.{u} n hn).chart.symm z ∉ (Conf.{u} n hn).closedHoles (Conf.{u} n hn).radius) ↔
    z ∈ ball 0 3 ∧ z ∉ gridHolesCoords n
  rw [← ht]
  apply and_congr_right
  intro hz
  rw [(Conf.{u} n hn).coord_in_closedHoles ((Conf.{u} n hn).chart.map_target hz) (by linarith [(Conf.{u} n hn).radius_pos]),
    (Conf.{u} n hn).chart.right_inv hz]
  simp only [gridHolesCoords, mem_iUnion, mem_closedBall]
  rfl

theorem grid_primary_safe {z : (Model 3)} (hz : z ∈ ((gridDoubleChart.{u} n hn) (.inl (true, none))).target) :
    z ∈ gridSafeCoords.{u} n hn ∧ ∀ i : ((Fin 3 → Fin n)), (NeckGrid.holeRadius n) < dist z ((NeckGrid.position (n := n)) i) := by
  have h := hz
  rw [gridPrimary_target.{u} n hn] at h
  have hh : ∀ i : ((Fin 3 → Fin n)), (NeckGrid.holeRadius n) < dist z ((NeckGrid.position (n := n)) i) := by
    simpa only [gridHolesCoords, mem_iUnion, mem_closedBall, not_exists, not_le] using h.2
  exact ⟨⟨hz.1, fun i => (hh i).le⟩, hh⟩

theorem grid_primary_inv {z : (Model 3)} (hz : z ∈ ((gridDoubleChart.{u} n hn) (.inl (true, none))).target) :
    ((gridDoubleChart.{u} n hn) (.inl (true, none))).symm z = gridLift.{u} n hn z := by
  obtain ⟨h₁, h₂⟩ := grid_primary_safe.{u} n hn hz
  exact (gridLift_of_interior.{u} n hn h₁ h₂).2.symm

include hn in
theorem grid_holes_in_core (i : ((Fin 3 → Fin n))) : closedBall ((NeckGrid.position (n := n)) i) (NeckGrid.holeRadius n) ⊆ closedBall (0 : (Model 3)) (11 / 4) := by
  intro z hz
  apply mem_closedBall_zero_iff.mpr
  have hf : dist z ((NeckGrid.position (n := n)) i) ≤ (NeckGrid.holeRadius n) := mem_closedBall.mp hz
  have h := support_norm hn i (by
    rw [← dist_eq_norm]
    exact hf.trans (by linarith [show 0 < (NeckGrid.holeRadius n) from (by exact inv_pos.mpr (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr (by omega)) _)))]))
  linarith

include hn in
theorem grid_holes_disjoint : Pairwise (Disjoint on fun i : ((Fin 3 → Fin n)) => ball ((NeckGrid.position (n := n)) i) (3 * (NeckGrid.holeRadius n) / 2)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  have h := dist_triangle ((NeckGrid.position (n := n)) i) z ((NeckGrid.position (n := n)) j)
  rw [dist_comm ((NeckGrid.position (n := n)) i) z] at h
  linarith only [h, mem_ball.mp hi, mem_ball.mp hj, NeckGrid.separated_holes hn hij,
    show 0 < (NeckGrid.holeRadius n) from (by exact inv_pos.mpr (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr (by omega)) _)))]

theorem grid_collar_agrees (i : ((Fin 3 → Fin n))) {z : (Model 3)} (hz : dist z ((NeckGrid.position (n := n)) i) ∈ Icc (NeckGrid.holeRadius n) (3 * (NeckGrid.holeRadius n) / 2)) :
    ((gridDoubleChart.{u} n hn) (.inr i)).symm (z - (NeckGrid.position (n := n)) i) = gridLift.{u} n hn z := by
  have ha : 0 < (NeckGrid.holeRadius n) := (Conf.{u} n hn).radius_pos
  have hd : dist z ((NeckGrid.position (n := n)) i) < 2 * (NeckGrid.holeRadius n) := by linarith only [ha, hz.2]
  have hs : z ∈ gridSafeCoords.{u} n hn := by
    have ht : ‖z - (NeckGrid.position (n := n)) i‖ ≤ 2 * (NeckGrid.holeRadius n) := by rw [← dist_eq_norm]; exact hd.le
    refine ⟨?_, ?_⟩
    · have H := (Conf.{u} n hn).translated_target (i := i) ht
      change z - (NeckGrid.position (n := n)) i + (NeckGrid.position (n := n)) i ∈ (Conf.{u} n hn).chart.target at H
      rwa [sub_add_cancel] at H
    · intro j
      by_cases h : i = j
      · subst j
        exact hz.1
      · exact (by linarith only [ha] : (NeckGrid.holeRadius n) ≤ 2 * (NeckGrid.holeRadius n)).trans ((Conf.{u} n hn).separated_from_collar h hd.le)
  exact (gridLift_of_collar.{u} n hn i hs hd).symm

theorem grid_collar_pieces_disjoint (T : ((Fin 3 → Fin n)) → Set (Model 3))
    (hT : ∀ j, T j ⊆ ((gridDoubleChart.{u} n hn) (.inr j)).target) :
    Pairwise (Disjoint on fun j : ((Fin 3 → Fin n)) => ((gridDoubleChart.{u} n hn) (.inr j)).symm '' T j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
  have hi := ((gridDoubleChart.{u} n hn) (.inr i)).map_target (hT i hz)
  have hj := he ▸ ((gridDoubleChart.{u} n hn) (.inr j)).map_target (hT j hw)
  exact Set.disjoint_left.mp ((Conf.{u} n hn).collarSource_disjoint hij) hi hj

theorem chart_image_target_measurable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (d : OpenPartialHomeomorph Z (Model 3)) {A : Set (Model 3)}
    (hm : MeasurableSet A) (hA : A ⊆ d.target) : MeasurableSet (d.symm '' A) := by
  rw [show d.symm '' A = (d.source ∩ d ⁻¹' A) from by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨d.map_target (hA hz), by rwa [mem_preimage, d.right_inv (hA hz)]⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨d x, hx', d.left_inv hx⟩]
  classical
  have h := d.continuousOn.measurable_piecewise (g := fun _ => (0 : (Model 3)))
    continuousOn_const d.open_source.measurableSet
  convert d.open_source.measurableSet.inter (h hm) using 1
  ext x
  by_cases hx : x ∈ d.source <;>
    simp [hx, Set.piecewise_eq_of_mem]

theorem grid_globalize {G : (Model 3) → ℝ} (hG : ContDiffOn ℝ 1 G (ball 0 3)) :
    ∃ F : (Model 3) → ℝ, ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      ∀ z ∈ closedBall (0 : (Model 3)) (11 / 4), F =ᶠ[𝓝 z] G := by
  let χ : ContDiffBump (0 : (Model 3)) := ⟨23 / 8, 47 / 16, by norm_num, by norm_num⟩
  refine ⟨(χ : (Model 3) → ℝ) * G, NeckExtension.contDiff_cutoff_mul isOpen_ball hG
    χ.contDiff ?_, χ.hasCompactSupport.mul_right, ?_⟩
  · rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by norm_num)
  · intro z hz
    have hzn : z ∈ ball (0 : (Model 3)) (23 / 8) :=
      closedBall_subset_ball (by norm_num) hz
    filter_upwards [isOpen_ball.mem_nhds hzn] with w hw
    simp only [Pi.mul_apply, χ.one_of_mem_closedBall (ball_subset_closedBall hw), one_mul]

variable {c b : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) (hb : b ≠ ⊤)
variable (hcmp : ∀ s : Set (Model 3), MeasurableSet s →
      c * volume s ≤ geometricMeasure 3 (Model 3) s ∧ geometricMeasure 3 (Model 3) s ≤ b * volume s)

include hc hc' hb hcmp

set_option maxHeartbeats 1600000 in
theorem grid_sum_collar_energy {f : (conformalDouble.{u} n hn) → ℝ} (hf : ContMDiff 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) 1 f) :
    (∑ j : ((Fin 3 → Fin n)), ∫ z in {z : (Model 3) | ‖z‖ ∈ Icc (9 * (NeckGrid.holeRadius n) / 16) (NeckGrid.holeRadius n)},
        ‖fderiv ℝ (f ∘ ((gridDoubleChart.{u} n hn) (.inr j)).symm) z‖ ^ 2) ≤ (36 / c.toReal) * energy f := by
  let A := {z : (Model 3) | ‖z‖ ∈ Icc (9 * (NeckGrid.holeRadius n) / 16) (NeckGrid.holeRadius n)}
  let T (j : ((Fin 3 → Fin n))) := ((gridDoubleChart.{u} n hn) (.inr j)).symm '' A
  have ha : 0 < (NeckGrid.holeRadius n) := (Conf.{u} n hn).radius_pos
  have hm : MeasurableSet A := measurableSet_Icc.preimage continuous_norm.measurable
  have hA (j : ((Fin 3 → Fin n))) : A ⊆ ((gridDoubleChart.{u} n hn) (.inr j)).target := fun z hz =>
    show (NeckGrid.holeRadius n) / 2 < ‖z‖ ∧ ‖z‖ < 2 * (NeckGrid.holeRadius n) from
      ⟨by linarith only [ha, hz.1], by linarith only [ha, hz.2]⟩
  have hT (j : ((Fin 3 → Fin n))) : MeasurableSet (T j) := chart_image_target_measurable _ hm (hA j)
  have hD : Pairwise (Disjoint on T) := grid_collar_pieces_disjoint.{u} n hn (fun _ => A) hA
  have hgi : Integrable (gradSq3 f) (geometricMeasure 3 (conformalDouble.{u} n hn)) := grid_gradSq_integrable.{u} n hn hf
  calc
    _ ≤ ∑ j : ((Fin 3 → Fin n)), (36 / c.toReal) * ∫ x in T j, gradSq3 f x ∂(geometricMeasure 3 (conformalDouble.{u} n hn)) :=
      Finset.sum_le_sum fun j _ => (grid_coord_energy.{u} n hn hc hc' hb hcmp (.inr j) hm (hA j) hf).2
    _ = (36 / c.toReal) * ∫ x in ⋃ j, T j, gradSq3 f x ∂(geometricMeasure 3 (conformalDouble.{u} n hn)) := by
      rw [← Finset.mul_sum, integral_iUnion hT hD hgi.integrableOn, tsum_fintype]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hgi (ae_of_all _ fun _ => sq_nonneg _)) (by positivity)

set_option maxHeartbeats 1750000 in
theorem grid_fill_primary {f : (conformalDouble.{u} n hn) → ℝ} (hf : ContMDiff 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) 1 f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : (Model 3) → ℝ, ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      (∀ z ∈ closedBall (0 : (Model 3)) (11 / 4) ∩ gridSafeCoords.{u} n hn, F z = f (gridLift.{u} n hn z)) ∧
      (∫ z in closedBall (0 : (Model 3)) (11 / 4), ‖fderiv ℝ F z‖ ^ 2) ≤
        (289 * (36 / c.toReal)) * energy f + δ := by
  classical
  let U := ball (0 : (Model 3)) 3
  let B := closedBall (0 : (Model 3)) (11 / 4)
  let V := U \ gridHolesCoords n
  let F₀ := f ∘ gridLift.{u} n hn
  let C (j : ((Fin 3 → Fin n))) := f ∘ ((gridDoubleChart.{u} n hn) (.inr j)).symm
  have ha : 0 < (NeckGrid.holeRadius n) := (Conf.{u} n hn).radius_pos
  have hF₀ : ContDiffOn ℝ 1 F₀ V := by
    rw [show V = ((gridDoubleChart.{u} n hn) (.inl (true, none))).target from (gridPrimary_target.{u} n hn).symm]
    exact (grid_coord_contDiffOn.{u} n hn _ hf).congr
      (fun z hz => congrArg f (grid_primary_inv.{u} n hn hz).symm)
  let d := δ / Fintype.card ((Fin 3 → Fin n))
  have hd : 0 < d := div_pos hδ (Nat.cast_pos.mpr Fintype.card_pos)
  choose H hH hHe hHb using fun j : ((Fin 3 → Fin n)) => NeckExtension.exists_local_fill ha hd
    (F := C j) (grid_coord_contDiffOn.{u} n hn (.inr j) hf)
  let W (j : ((Fin 3 → Fin n))) (z : (Model 3)) := H j (z - (NeckGrid.position (n := n)) j)
  have hW (j : ((Fin 3 → Fin n))) : ContDiff ℝ 1 (W j) := (hH j).comp (contDiff_id.sub contDiff_const)
  have hWe (j : ((Fin 3 → Fin n))) (z : (Model 3)) (hz : dist z ((NeckGrid.position (n := n)) j) ∈ Icc (NeckGrid.holeRadius n) (3 * (NeckGrid.holeRadius n) / 2)) :
      W j z = F₀ z := by
    exact (hHe j (z - (NeckGrid.position (n := n)) j) (by rwa [← dist_eq_norm])).trans
      (congrArg f (grid_collar_agrees.{u} n hn j hz))
  obtain ⟨G, hG, hGe, hGh⟩ := NeckExtension.glue_fills ha (NeckGrid.position (n := n)) isOpen_ball
    (grid_holes_disjoint n hn) hF₀ hW hWe
  obtain ⟨F, hF, hFc, hFG⟩ := grid_globalize hG
  have hBU : B ⊆ U := closedBall_subset_ball (by norm_num)
  have hGi : IntegrableOn (fun z => ‖fderiv ℝ G z‖ ^ 2) B :=
    ((hG.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm.pow 2).mono hBU
      |>.integrableOn_compact (isCompact_closedBall _ _)
  refine ⟨F, hF, hFc, ?_, ?_⟩
  · rintro z ⟨hz, hs⟩
    rw [(hFG z hz).eq_of_nhds]
    by_cases h : ∃ j : ((Fin 3 → Fin n)), z ∈ closedBall ((NeckGrid.position (n := n)) j) (NeckGrid.holeRadius n)
    · obtain ⟨j, hj⟩ := h
      have hdist : dist z ((NeckGrid.position (n := n)) j) = (NeckGrid.holeRadius n) := le_antisymm (mem_closedBall.mp hj) (hs.2 j)
      rw [(hGh j z (closedBall_subset_ball (by linarith only [ha]) hj)).eq_of_nhds]
      exact hWe j z ⟨hdist.ge, by linarith only [hdist, ha]⟩
    · exact (hGe z ⟨hBU hz, fun hz' => h (mem_iUnion.mp hz')⟩).eq_of_nhds
  · have hder : (∫ z in B, ‖fderiv ℝ F z‖ ^ 2) = ∫ z in B, ‖fderiv ℝ G z‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_closedBall fun z hz => by rw [(hFG z hz).fderiv_eq]
    change (∫ z in B, ‖fderiv ℝ F z‖ ^ 2) ≤ _
    rw [hder, NeckExtension.glue_energy (by linarith only [ha]) (NeckGrid.position (n := n)) measurableSet_closedBall
      (grid_holes_in_core n hn) (grid_holes_disjoint n hn)
      (fun z hz => hGe z ⟨hBU hz.1, hz.2⟩) hGh hGi]
    have hB₀ : B \ gridHolesCoords n ⊆ ((gridDoubleChart.{u} n hn) (.inl (true, none))).target := by
      rw [gridPrimary_target.{u} n hn]
      exact sdiff_subset_sdiff_left hBU
    have hmain := (grid_coord_energy.{u} n hn hc hc' hb hcmp (.inl (true, none))
      (measurableSet_closedBall.diff (MeasurableSet.iUnion fun _ => measurableSet_closedBall)) hB₀ hf).2
    have heq : (∫ z in B \ gridHolesCoords n, ‖fderiv ℝ F₀ z‖ ^ 2) =
        ∫ z in B \ gridHolesCoords n, ‖fderiv ℝ (f ∘ ((gridDoubleChart.{u} n hn) (.inl (true, none))).symm) z‖ ^ 2 := by
      apply setIntegral_congr_fun (measurableSet_closedBall.diff
        (MeasurableSet.iUnion fun _ => measurableSet_closedBall))
      intro z hz
      have hEq : F₀ =ᶠ[𝓝 z] f ∘ ((gridDoubleChart.{u} n hn) (.inl (true, none))).symm := by
        filter_upwards [((gridDoubleChart.{u} n hn) (.inl (true, none))).open_target.mem_nhds (hB₀ hz)] with w hw
        exact congrArg f (grid_primary_inv.{u} n hn hw).symm
      simpa only [hEq.fderiv_eq]
    have hmain' := hmain.trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (grid_gradSq_integrable.{u} n hn hf)
        (ae_of_all _ fun _ => sq_nonneg _)) (by positivity : 0 ≤ 36 / c.toReal))
    have hlocal (j : ((Fin 3 → Fin n))) : (∫ z in closedBall ((NeckGrid.position (n := n)) j) (NeckGrid.holeRadius n), ‖fderiv ℝ (W j) z‖ ^ 2) ≤
        288 * (∫ z in {z : (Model 3) | ‖z‖ ∈ Icc (9 * (NeckGrid.holeRadius n) / 16) (NeckGrid.holeRadius n)}, ‖fderiv ℝ (C j) z‖ ^ 2) + d := by
      rw [show closedBall ((NeckGrid.position (n := n)) j) (NeckGrid.holeRadius n) = ((NeckGrid.position (n := n)) j + ·) '' closedBall 0 (NeckGrid.holeRadius n) by
        ext z
        constructor
        · intro hz
          exact ⟨z - (NeckGrid.position (n := n)) j, mem_closedBall_zero_iff.mpr (by rwa [← dist_eq_norm, ← mem_closedBall]),
            add_sub_cancel ((NeckGrid.position (n := n)) j) z⟩
        · rintro ⟨w, hw, rfl⟩
          simpa [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using mem_closedBall_zero_iff.mp hw]
      rw [(measurePreserving_add_left volume ((NeckGrid.position (n := n)) j)).setIntegral_image_emb
        (Homeomorph.addLeft ((NeckGrid.position (n := n)) j)).measurableEmbedding]
      have he (z : (Model 3)) : fderiv ℝ (W j) ((NeckGrid.position (n := n)) j + z) = fderiv ℝ (H j) z := by
        have H' := NeckSphere.translated_fderiv (hW j) ((NeckGrid.position (n := n)) j) z
        have HE : (fun x => W j ((NeckGrid.position (n := n)) j + x)) = H j := funext fun x => by simp [W, add_sub_cancel_left]
        rw [HE] at H'
        exact H'.symm
      simpa only [he] using hHb j
    have hloc := Finset.sum_le_sum (s := (Finset.univ : Finset ((Fin 3 → Fin n)))) fun j _ => hlocal j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show (Fintype.card ((Fin 3 → Fin n)) : ℝ) * d = δ from
        mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne'] at hloc
    have hsum := hloc.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (grid_sum_collar_energy.{u} n hn hc hc' hb hcmp hf) (by norm_num : (0 : ℝ) ≤ 288)) δ)
    change (∫ z in B \ gridHolesCoords n, ‖fderiv ℝ F₀ z‖ ^ 2) + _ ≤ _
    rw [heq]
    have hsum' : (∑ i : ((Fin 3 → Fin n)), ∫ z in closedBall ((NeckGrid.position (n := n)) i) (NeckGrid.holeRadius n), ‖fderiv ℝ (W i) z‖ ^ 2) ≤
        288 * ((36 / c.toReal) * energy f) + δ := hsum
    have hmain'' : (∫ z in B \ gridHolesCoords n, ‖fderiv ℝ (f ∘ ((gridDoubleChart.{u} n hn) (.inl (true, none))).symm) z‖ ^ 2) ≤
        (36 / c.toReal) * energy f := hmain'
    exact (add_le_add hmain'' hsum').trans_eq (by ring)

end
end NeckExample

open OMA.S_mo_75812 Set Metric MeasureTheory Filter Function Bundle Manifold
open scoped Interval Bundle ContDiff ENNReal Manifold NNReal Topology BigOperators

namespace NeckExample
noncomputable section


def sampleInner (n : ℕ) : ℝ := (n : ℝ)⁻¹ / 8
def sampleOuter (n : ℕ) : ℝ := (n : ℝ)⁻¹ / 4
def radialVolume : ℝ := NeckSphere.surface.real univ * (7 / 1536)

theorem radialVolume_pos : 0 < radialVolume := by
  unfold radialVolume Measure.real
  exact mul_pos (ENNReal.toReal_pos NeckSphere.surface_nonzero (measure_ne_top _ _)) (by norm_num)

theorem sample_radii {n : ℕ} (hn : 2 ≤ n) :
    0 < NeckGrid.holeRadius n ∧ NeckGrid.holeRadius n < sampleInner n ∧ sampleInner n < sampleOuter n ∧
      sampleOuter n ≤ 1 / 8 := by
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hx : (n : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hnr
  unfold sampleInner sampleOuter
  refine ⟨by unfold NeckGrid.holeRadius; positivity, ?_, by linarith only [inv_pos.mpr hn₀], by linarith only [hx]⟩
  unfold NeckGrid.holeRadius
  rw [div_eq_mul_inv, ← mul_inv]
  apply inv_strictAnti₀ (by positivity)
  nlinarith only [hnr, mul_le_mul_of_nonneg_left hnr hn₀.le,
    mul_le_mul_of_nonneg_left hnr (sq_nonneg (n : ℝ))]

theorem sample_annulus_volume {n : ℕ} (hn : 2 ≤ n) (i : ((Fin 3 → Fin n))) :
    (n : ℝ) ^ 3 * volume.real (NeckSphere.annulusAt ((NeckGrid.position i)) (sampleInner n) (sampleOuter n)) =
      radialVolume := by
  obtain ⟨ha, hal, hlb, _⟩ := sample_radii hn
  rw [NeckSphere.annulusAt_volume ((NeckGrid.position i)) (ha.trans hal) hlb.le]
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold sampleOuter sampleInner radialVolume
  field_simp
  ring

theorem sample_annulus_measurable (q : (Model 3)) (l b : ℝ) :
    MeasurableSet (NeckSphere.annulusAt q l b) :=
  measurableSet_Icc.preimage (continuous_id.sub continuous_const).norm.measurable

theorem sample_annulus_core {n : ℕ} (hn : 2 ≤ n) (i : ((Fin 3 → Fin n))) {l : ℝ} :
    NeckSphere.annulusAt ((NeckGrid.position i)) l (sampleOuter n) ⊆ closedBall (0 : (Model 3)) (11 / 4) := by
  intro z hz
  have H := norm_add_le (z - (NeckGrid.position i)) ((NeckGrid.position i))
  rw [sub_add_cancel] at H
  exact mem_closedBall_zero_iff.mpr (by
    linarith only [H, grid_norm i, hz.2, (sample_radii hn).2.2.2])

theorem sample_annuli_disjoint {n : ℕ} (hn : 2 ≤ n) (l : ℝ) :
    Pairwise (Disjoint on fun i : ((Fin 3 → Fin n)) => NeckSphere.annulusAt ((NeckGrid.position i)) l (sampleOuter n)) := by
  intro i j hij
  refine disjoint_left.mpr fun z hi hj => ?_
  have hi' : dist z ((NeckGrid.position i)) ≤ sampleOuter n := by rw [dist_eq_norm]; exact hi.2
  have hj' : dist z ((NeckGrid.position j)) ≤ sampleOuter n := by rw [dist_eq_norm]; exact hj.2
  have H := dist_triangle ((NeckGrid.position i)) z ((NeckGrid.position j))
  rw [dist_comm ((NeckGrid.position i)) z] at H
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold sampleOuter at hi' hj'
  linarith only [H, hi', hj', NeckGrid.distance_ge (by omega) hij, inv_pos.mpr hn₀]

theorem sample_annulus_safe {n : ℕ} (hn : 2 ≤ n) [Nonempty (((Fin 3 → Fin n)))] (i : ((Fin 3 → Fin n))) {z : (Model 3)}
    (hz : z ∈ NeckSphere.annulusAt ((NeckGrid.position i)) (NeckGrid.holeRadius n) (sampleOuter n)) :
    z ∈ gridSafeCoords.{u} n hn := by
  have hB : z ∈ ball (0 : (Model 3)) 3 := closedBall_subset_ball (by norm_num)
    (sample_annulus_core hn i hz)
  refine ⟨?_, ?_⟩
  · simpa only [show (Conf.{u} n hn).chart.target = ball 0 3 from
      NeckStereo.pairChart_target pole.{u} gridIsometry.{u} true] using hB
  intro j
  change NeckGrid.holeRadius n ≤ dist z ((NeckGrid.position j))
  by_cases h : i = j
  · subst j
    rw [dist_eq_norm]
    exact hz.1
  · have hd : dist z ((NeckGrid.position i)) ≤ sampleOuter n := by rw [dist_eq_norm]; exact hz.2
    have H := dist_triangle ((NeckGrid.position i)) z ((NeckGrid.position j))
    rw [dist_comm ((NeckGrid.position i)) z] at H
    have hal := (sample_radii hn).2.1
    unfold sampleOuter at hd
    unfold sampleInner at hal
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith only [H, hd, hal, NeckGrid.distance_ge (by omega) h, inv_pos.mpr hn₀]

private theorem sample_annulus_avoids_holes {n : ℕ} (hn : 2 ≤ n)
    (j : Fin 3 → Fin n) {z : Model 3}
    (hz : z ∈ NeckSphere.annulusAt (NeckGrid.position j) (NeckGrid.holeRadius n) (sampleOuter n))
    (hns : z ∉ Metric.sphere (NeckGrid.position j) (NeckGrid.holeRadius n)) :
    z ∉ ⋃ i : Fin 3 → Fin n, Metric.closedBall (NeckGrid.position i) (NeckGrid.holeRadius n) := by
  intro h
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
  have hle := Metric.mem_closedBall.mp hi
  by_cases hji : j = i
  · subst i
    have hge : NeckGrid.holeRadius n ≤ dist z (NeckGrid.position j) := by
      rw [dist_eq_norm]
      exact hz.1
    have heq : dist z (NeckGrid.position j) = NeckGrid.holeRadius n := hle.antisymm hge
    exact hns (Metric.mem_sphere.mpr heq)
  · have hdist := dist_triangle (NeckGrid.position j) z (NeckGrid.position i)
    rw [dist_comm (NeckGrid.position j) z] at hdist
    have hsep := NeckGrid.distance_ge (by omega) hji
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hz₁ : dist z (NeckGrid.position j) ≤ sampleOuter n := by
      rw [dist_eq_norm]
      exact hz.2
    have hal := (sample_radii hn).2.1
    unfold sampleOuter at hz₁
    unfold sampleInner at hal
    linarith only [hdist, hsep, hz₁, hal, hle, inv_pos.mpr hn₀]

theorem sample_variance {n : ℕ} (hn : 2 ≤ n) [Nonempty (((Fin 3 → Fin n)))] {F : (Model 3) → ℝ} (hF : Continuous F) :
    let B := closedBall (0 : (Model 3)) (11 / 4)
    let c := (∫ z in B, F z) / volume.real B
    let A i := NeckSphere.annulusAt ((NeckGrid.position i)) (sampleInner n) (sampleOuter n)
    let w := (∑ i : ((Fin 3 → Fin n)), (∫ z in A i, F z) / volume.real (A i)) / (n : ℝ) ^ 3
    (w - c) ^ 2 ≤ (∫ z in B, (F z - c) ^ 2) / radialVolume := by
  intro B c A w
  let ν := (volume : Measure (Model 3)).restrict B
  let v := radialVolume / (n : ℝ) ^ 3
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv : 0 < v := div_pos radialVolume_pos (by positivity)
  letI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hav (i : ((Fin 3 → Fin n))) : volume.real (A i) = v := by
    apply (eq_div_iff (pow_ne_zero _ hn₀.ne')).mpr
    rw [mul_comm]
    exact sample_annulus_volume hn i
  have hμ (i : ((Fin 3 → Fin n))) : ν.real (A i) = v := by
    rw [Measure.real, Measure.restrict_apply (sample_annulus_measurable _ _ _),
      inter_eq_left.mpr (sample_annulus_core hn i)]
    exact hav i
  have hres (i : ((Fin 3 → Fin n))) : ν.restrict (A i) = volume.restrict (A i) := by
    rw [Measure.restrict_restrict (sample_annulus_measurable _ _ _),
      inter_eq_left.mpr (sample_annulus_core hn i)]
  have hcard : (Fintype.card (((Fin 3 → Fin n))) : ℝ) = (n : ℝ) ^ 3 := by simp
  have he : (n : ℝ) ^ 3 * v = radialVolume := by
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hn₀.ne')]
  have h := NeckSampling.sampling_variance (μ := ν) A
    (fun _ => sample_annulus_measurable _ _ _) (sample_annuli_disjoint hn _) hv hμ
    (hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    ((hF.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)) c
  dsimp only at h
  simp only [hres, hcard, he] at h
  simpa only [w, hav] using h

end
end NeckExample

open Set Metric MeasureTheory Filter Function

namespace NeckMetric

theorem variance_shift {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) {f : X → ℝ} {c d : ℝ}
    (hi : ∀ c : ℝ, Integrable (fun x => (f x - c) ^ 2) μ) :
    (∫ x in A, (f x - d) ^ 2 ∂μ) ≤
      2 * (∫ x in A, (f x - c) ^ 2 ∂μ) + 2 * μ.real A * (c - d) ^ 2 := by
  have H := setIntegral_mono_on (hi d).integrableOn
    ((((hi c).integrableOn).const_mul 2).add (integrable_const (2 * (c - d) ^ 2))) hA
    (fun x _ => show (f x - d) ^ 2 ≤ 2 * (f x - c) ^ 2 + 2 * (c - d) ^ 2 by
      nlinarith only [sq_nonneg (f x - 2 * c + d)])
  simp only [Pi.add_apply] at H
  rw [integral_add ((hi c).integrableOn.const_mul 2) (integrable_const _),
    integral_const_mul, setIntegral_const, smul_eq_mul] at H
  linarith only [H, show μ.real A * (2 * (c - d) ^ 2) = 2 * μ.real A * (c - d) ^ 2 by ring]

theorem variance_bridge {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) {f : X → ℝ} {c d : ℝ}
    (hi : ∀ c : ℝ, Integrable (fun x => (f x - c) ^ 2) μ) :
    μ.real A * (c - d) ^ 2 ≤
      2 * ((∫ x in A, (f x - c) ^ 2 ∂μ) + ∫ x in A, (f x - d) ^ 2 ∂μ) := by
  have H := setIntegral_mono_on (integrable_const ((c - d) ^ 2))
    (((hi c).integrableOn.add (hi d).integrableOn).const_mul 2) hA
    (fun x _ => show (c - d) ^ 2 ≤ 2 * ((f x - c) ^ 2 + (f x - d) ^ 2) by
      nlinarith only [sq_nonneg (2 * f x - c - d)])
  simp only [Pi.add_apply] at H
  rwa [setIntegral_const, smul_eq_mul, integral_const_mul,
    integral_add (hi c).integrableOn (hi d).integrableOn] at H

theorem setIntegral_le_union_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {g : X → ℝ} (hg : Integrable g μ) (hg₀ : ∀ x, 0 ≤ g x) :
    (∫ x in A ∪ B, g x ∂μ) ≤ (∫ x in A, g x ∂μ) + ∫ x in B, g x ∂μ := by
  rw [← sdiff_union_self, setIntegral_union disjoint_sdiff_left hB hg.integrableOn hg.integrableOn]
  exact add_le_add_left (setIntegral_mono_set hg.integrableOn (ae_of_all _ hg₀)
    (Eventually.of_forall sdiff_subset)) _

theorem variance_two_patches {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S A B T : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hT : MeasurableSet T)
    (hS : S ⊆ A ∪ B) {f : X → ℝ} {c d w V L H : ℝ}
    (hi : ∀ c : ℝ, Integrable (fun x => (f x - c) ^ 2) μ)
    (hV : μ.real univ ≤ V) (hL : 0 < L) (hL' : L ≤ μ.real T)
    (hAc : (∫ x in A, (f x - c) ^ 2 ∂μ) ≤ H)
    (hBd : (∫ x in B, (f x - d) ^ 2 ∂μ) ≤ H)
    (hTc : (∫ x in T, (f x - c) ^ 2 ∂μ) ≤ H)
    (hTd : (∫ x in T, (f x - d) ^ 2 ∂μ) ≤ H) :
    (∫ x in S, (f x - w) ^ 2 ∂μ) ≤ (6 + 16 * V / L) * H + 2 * V * (c - w) ^ 2 := by
  have hnon (v : ℝ) : ∀ x, 0 ≤ (f x - v) ^ 2 := fun _ => sq_nonneg _
  have hm {R : Set X} : μ.real R ≤ V := (measureReal_mono (subset_univ R)).trans hV
  have hV₀ : 0 ≤ V := measureReal_nonneg.trans hV
  have hcd : (d - c) ^ 2 ≤ 4 * H / L := by
    apply (le_div_iff₀ hL).mpr
    rw [show (d - c) ^ 2 * L = L * (c - d) ^ 2 by ring]
    have h := (mul_le_mul_of_nonneg_right hL' (sq_nonneg (c - d))).trans
      (variance_bridge hT hi (c := c) (d := d))
    linarith only [h, hTc, hTd]
  have hBc := variance_shift hB hi (c := d) (d := c)
  have hdiff : 2 * μ.real B * (d - c) ^ 2 ≤ 2 * V * (4 * H / L) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hcd (sq_nonneg _) (by positivity)
  have hCov : (∫ x in A ∪ B, (f x - c) ^ 2 ∂μ) ≤ 3 * H + 2 * V * (4 * H / L) := by
    have h := setIntegral_le_union_sum hA hB (hi c) (hnon c)
    linarith only [h, hAc, hBd, hBc, hdiff]
  have hshift := variance_shift (hA.union hB) hi (c := c) (d := w)
  have hcw : 2 * μ.real (A ∪ B) * (c - w) ^ 2 ≤ 2 * V * (c - w) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (sq_nonneg _)
  have hmono : (∫ x in S, (f x - w) ^ 2 ∂μ) ≤ ∫ x in A ∪ B, (f x - w) ^ 2 ∂μ :=
    setIntegral_mono_set (hi w).integrableOn (ae_of_all _ (hnon w)) (Eventually.of_forall hS)
  have halg : 2 * (3 * H + 2 * V * (4 * H / L)) = (6 + 16 * V / L) * H := by ring
  linarith only [hmono, hshift, hCov, hcw, halg]

end NeckMetric

open OMA.S_mo_75812 Set Metric MeasureTheory Filter Function Bundle Manifold
open scoped Interval Bundle ContDiff ENNReal Manifold NNReal Topology

namespace NeckExample
noncomputable section

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

set_option maxHeartbeats 1100000 in
local instance : Nonempty (Conf.{u} n hn).seam := (Conf.{u} n hn).seam_nonempty
set_option maxHeartbeats 1100000 in
local instance : MetricSpace (conformalDouble.{u} n hn) := gridLengthMetric.{u} n hn
set_option maxHeartbeats 1100000 in
local instance : MetricSpace (gridSheet.{u} n hn) := gridSheetMetric.{u} n hn
set_option maxHeartbeats 1100000 in
local instance : ChartedSpace (Model 3) (conformalDouble.{u} n hn) := conformalAtlas.{u} n hn
set_option maxHeartbeats 1100000 in
local instance : IsManifold 𝓘(ℝ, Model 3) ∞ (conformalDouble.{u} n hn) := conformalSmooth.{u} n hn
set_option maxHeartbeats 1100000 in
local instance : RiemannianBundle (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
  ⟨(gridRiemannianMetric.{u} n hn).toRiemannianMetric⟩
set_option maxHeartbeats 1100000 in
local instance : MeasurableSpace (conformalDouble.{u} n hn) := borel _
set_option maxHeartbeats 1100000 in
local instance : BorelSpace (conformalDouble.{u} n hn) := ⟨rfl⟩
set_option maxHeartbeats 1100000 in
local instance : MeasurableSpace (gridSheet.{u} n hn) := borel _
set_option maxHeartbeats 1100000 in
local instance : BorelSpace (gridSheet.{u} n hn) := ⟨rfl⟩


set_option maxHeartbeats 1100000 in
def gridRegion : Set (conformalDouble.{u} n hn) := (gridIdentify.{u} n hn) '' NeckDouble.region (gridSeam.{u} n hn)

set_option maxHeartbeats 1100000 in
theorem gridRegion_eq : gridRegion.{u} n hn = gridLeft.{u} n hn \ gridRight.{u} n hn := by
  let S := gridSeam.{u} n hn
  have hi : (gridIdentify.{u} n hn) '' range (NeckDouble.right S) = gridRight.{u} n hn := by
    rw [← range_comp]
    suffices (gridIdentify.{u} n hn) ∘ NeckDouble.right S =
        fun y : gridSheet.{u} n hn => NeckDouble.swap (Conf.{u} n hn).seam (Conf.{u} n hn).seam_closed y.val by
      rw [this]
      ext x
      constructor
      · rintro ⟨⟨y, ⟨z, rfl⟩⟩, rfl⟩
        exact ⟨z, rfl⟩
      · rintro ⟨z, rfl⟩
        exact ⟨⟨NeckDouble.left (Conf.{u} n hn).seam z, ⟨z, rfl⟩⟩, rfl⟩
    rfl
  rw [gridRegion, NeckDouble.region, Set.image_compl_eq (gridIdentify.{u} n hn).bijective, hi]
  ext x
  simp only [mem_compl_iff, Set.mem_sdiff]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  rcases (show x ∈ gridLeft.{u} n hn ∪ gridRight.{u} n hn by
    rw [NeckDouble.union_ranges (Conf.{u} n hn).seam]; trivial) with hl | hr
  · exact hl
  · exact (h hr).elim

set_option maxHeartbeats 1100000 in
def gridPatch (i : Option Unit) : Set (Model 3) := closedBall 0 2 ∩ ((gridDoubleChart.{u} n hn) (.inl (true, i))).target

set_option maxHeartbeats 1100000 in
theorem grid_region_cover : gridRegion.{u} n hn ⊆
    ((gridDoubleChart.{u} n hn) (.inl (true, none))).symm '' gridPatch.{u} n hn none ∪
      ((gridDoubleChart.{u} n hn) (.inl (true, some ()))).symm '' gridPatch.{u} n hn (some ()) := by
  rw [gridRegion_eq.{u} n hn]
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  have hseam : y ∉ (Conf.{u} n hn).seam := fun H => hy ⟨y, (NeckDouble.same_on_seam (Conf.{u} n hn).seam H).symm⟩
  have hholes : y.val ∉ (Conf.{u} n hn).closedHoles (Conf.{u} n hn).radius := hseam
  have onePatch (i : Option Unit) (h : y ∈ (gridInterior.{u} n hn i).source)
      (h₂ : ‖gridInterior.{u} n hn i y‖ ≤ 2) :
      NeckDouble.left (Conf.{u} n hn).seam y ∈ ((gridDoubleChart.{u} n hn) (.inl (true, i))).symm '' gridPatch.{u} n hn i := by
    let d := gridInterior.{u} n hn i
    refine ⟨d y, ⟨mem_closedBall_zero_iff.mpr h₂, d.map_source h⟩, ?_⟩
    change NeckDouble.left (Conf.{u} n hn).seam (d.symm (d y)) = _
    rw [d.left_inv h]
  rcases grid_core_chart.{u} y.val with ⟨hy₁, hy₂⟩ | ⟨hy₁, hy₂⟩
  · exact Or.inl (onePatch none ⟨hy₁, hholes⟩ hy₂)
  · exact Or.inr (onePatch (some ()) ⟨hy₁, grid_secondary_no_holes.{u} n hn hy₁⟩ hy₂)

set_option maxHeartbeats 1100000 in
theorem probe_norm {z : (Model 3)} (hz : z ∈ probeBall) : 7 / 4 < ‖z‖ ∧ ‖z‖ < 9 / 4 := by
  let q := EuclideanSpace.single (0 : Fin 3) (2 : ℝ)
  have hq : ‖q‖ = 2 := by simp [q, EuclideanSpace.norm_single]
  have hd : ‖z - q‖ < 1 / 4 := by
    change dist z q < 1 / 4 at hz
    rwa [← dist_eq_norm]
  have h₁ := norm_add_le (z - q) q
  have h₂ := norm_add_le (q - z) z
  rw [sub_add_cancel, hq] at h₁
  rw [sub_add_cancel, hq, norm_sub_rev] at h₂
  exact ⟨by linarith only [h₂, hd], by linarith only [h₁, hd]⟩

set_option maxHeartbeats 1100000 in
theorem grid_probe_transition {z : (Model 3)} (hz : z ∈ probeBall) :
    let x := ((gridDoubleChart.{u} n hn) (.inl (true, none))).symm z
    x ∈ ((gridDoubleChart.{u} n hn) (.inl (true, some ()))).source ∧
      ((gridDoubleChart.{u} n hn) (.inl (true, some ()))) x ∈ closedBall 0 (11 / 4) := by
  intro x
  have hz' := gridVolume_probe.{u} n hn true hz
  let d := gridInterior.{u} n hn none
  let d' := gridInterior.{u} n hn (some ())
  let y := d.symm z
  have hy : y ∈ d.source := d.map_target hz'
  have hzy : gridChart.{u} true y.val = z := d.right_inv hz'
  have h₁ : y.val ∈ (gridChart.{u} true).source := hy.1
  let ep := NeckStereo.primary (norm_eq_of_mem_sphere pole.{u}) gridIsometry.{u}
  let es := NeckStereo.secondary (norm_eq_of_mem_sphere pole.{u}) gridIsometry.{u}
  have hsrc : y.val ∈ ep.source := h₁.1
  have hsrc' : y.val ∈ es.source := by
    rw [NeckStereo.secondary_source]
    intro hi
    have hz₀ : z = 0 := by
      rw [← hzy]
      change ep y.val = 0
      rw [show y.val = -pole.{u} from hi, NeckStereo.primary_antipode]
    have H := (probe_norm hz).1
    rw [hz₀, norm_zero] at H
    linarith
  have he := NeckStereo.secondary_primary_symm (norm_eq_of_mem_sphere pole.{u}) gridIsometry.{u}
    (NeckStereo.coord_ne_of_both pole.{u} gridIsometry.{u} hsrc hsrc')
  change es (ep.symm (ep y.val)) = _ at he
  rw [ep.left_inv hsrc] at he
  have hnrm : ‖es y.val‖ ≤ 11 / 4 := by
    rw [he, norm_neg, show ep y.val = z from hzy, NeckCollar.inversion_norm]
    apply (div_le_iff₀ (by linarith only [(probe_norm hz).1] : 0 < ‖z‖)).mpr
    nlinarith only [(probe_norm hz).1]
  have h₂ : y.val ∈ (gridChart.{u} false).source :=
    NeckStereo.withinBall_mem_source hsrc' (hnrm.trans_lt (by norm_num))
  have hy' : y ∈ d'.source := ⟨h₂, grid_secondary_no_holes.{u} n hn h₂⟩
  refine ⟨?_, ?_⟩
  · exact ⟨y, hy', rfl⟩
  · change d' (NeckDouble.fold (Conf.{u} n hn).seam (NeckDouble.left (Conf.{u} n hn).seam y)) ∈
      closedBall 0 (11 / 4)
    rw [NeckDouble.fold_left]
    exact mem_closedBall_zero_iff.mpr hnrm

end
end NeckExample

open OMA.S_mo_75812 Set Metric MeasureTheory Filter Function Bundle Manifold
open scoped Interval Bundle ContDiff ENNReal Manifold NNReal Topology BigOperators

namespace NeckExample
noncomputable section

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

local instance : Nonempty (Conf.{u} n hn).seam := (Conf.{u} n hn).seam_nonempty
local instance : MetricSpace (conformalDouble.{u} n hn) := gridLengthMetric.{u} n hn
local instance : MetricSpace (gridSheet.{u} n hn) := gridSheetMetric.{u} n hn
local instance : ChartedSpace (Model 3) (conformalDouble.{u} n hn) := conformalAtlas.{u} n hn
local instance : IsManifold 𝓘(ℝ, Model 3) ∞ (conformalDouble.{u} n hn) := conformalSmooth.{u} n hn
local instance : RiemannianBundle (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
  ⟨(gridRiemannianMetric.{u} n hn).toRiemannianMetric⟩
local instance : MeasurableSpace (conformalDouble.{u} n hn) := borel _
local instance : BorelSpace (conformalDouble.{u} n hn) := ⟨rfl⟩
local instance : MeasurableSpace (gridSheet.{u} n hn) := borel _
local instance : BorelSpace (gridSheet.{u} n hn) := ⟨rfl⟩
local instance : CompactSpace (conformalDouble.{u} n hn) :=
  inferInstanceAs (CompactSpace (NeckDouble.Double (Conf.{u} n hn).seam))


def gridSampleAverage (f : (conformalDouble.{u} n hn) → ℝ) : ℝ :=
  (∑ i : ((Fin 3 → Fin n)), (∫ z in NeckSphere.annulusAt (NeckGrid.position i) (sampleInner n) (sampleOuter n),
      f (gridLift.{u} n hn z)) /
      volume.real (NeckSphere.annulusAt (NeckGrid.position i) (sampleInner n) (sampleOuter n))) / (n : ℝ) ^ 3

variable {c b : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) (hb : b ≠ ⊤)
variable (hcmp : ∀ s : Set (Model 3), MeasurableSet s →
      c * volume s ≤ geometricMeasure 3 (Model 3) s ∧ geometricMeasure 3 (Model 3) s ≤ b * volume s)

include hc hc' hb hcmp

set_option maxHeartbeats 1400000 in
theorem grid_secondary_extension {f : (conformalDouble.{u} n hn) → ℝ} (hf : ContMDiff 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) 1 f) :
    ∃ F : (Model 3) → ℝ, ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      (∀ z ∈ closedBall (0 : (Model 3)) (11 / 4), F z = f (((gridDoubleChart.{u} n hn) (.inl (true, some ()))).symm z)) ∧
      (∫ z in closedBall (0 : (Model 3)) (11 / 4), ‖fderiv ℝ F z‖ ^ 2) ≤ (36 / c.toReal) * energy f := by
  let i : GridIndex n := .inl (true, some ())
  let B := closedBall (0 : (Model 3)) (11 / 4)
  have ht : ((gridDoubleChart.{u} n hn) i).target = ball 0 3 := grid_secondary_target.{u} n hn
  have hB : B ⊆ ((gridDoubleChart.{u} n hn) i).target := by rw [ht]; exact closedBall_subset_ball (by norm_num)
  obtain ⟨F, hF, hFc, hEq⟩ := grid_globalize (show ContDiffOn ℝ 1 (f ∘ ((gridDoubleChart.{u} n hn) i).symm) (ball 0 3) by
    rw [← ht]
    exact grid_coord_contDiffOn.{u} n hn i hf)
  refine ⟨F, hF, hFc, fun z hz => (hEq z hz).eq_of_nhds, ?_⟩
  have heq : (∫ z in B, ‖fderiv ℝ F z‖ ^ 2) =
      ∫ z in B, ‖fderiv ℝ (f ∘ ((gridDoubleChart.{u} n hn) i).symm) z‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_closedBall fun z hz => by simp only [(hEq z hz).fderiv_eq]
  rw [heq]
  exact (grid_coord_energy.{u} n hn hc hc' hb hcmp i measurableSet_closedBall hB hf).2.trans
    (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (grid_gradSq_integrable.{u} n hn hf) (ae_of_all _ fun x => sq_nonneg _))
      (by positivity))

set_option maxHeartbeats 1600000 in
theorem grid_variance_patch {f : (conformalDouble.{u} n hn) → ℝ} {F : (Model 3) → ℝ}
    (hF : ContDiff ℝ 1 F) {i : GridIndex n} {A : Set (Model 3)}
    (hm : MeasurableSet A) (hA : A ⊆ ((gridDoubleChart.{u} n hn) i).target)
    (hAB : A ⊆ closedBall (0 : (Model 3)) (11 / 4))
    (hEq : ∀ z ∈ A, F z = f (((gridDoubleChart.{u} n hn) i).symm z)) {w : ℝ}
    (hi : Integrable (fun x => (f x - w) ^ 2) (geometricMeasure 3 (conformalDouble.{u} n hn))) :
    (∫ x in ((gridDoubleChart.{u} n hn) i).symm '' A, (f x - w) ^ 2 ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) ≤ (6 ^ 3 * b.toReal) *
      ∫ z in closedBall (0 : (Model 3)) (11 / 4), (F z - w) ^ 2 := by
  have h := (grid_integral_compare.{u} n hn hc hc' hb hcmp i hm hA hi (fun x => sq_nonneg _)).2.2
  have heq : (∫ z in A, (f (((gridDoubleChart.{u} n hn) i).symm z) - w) ^ 2) = ∫ z in A, (F z - w) ^ 2 :=
    setIntegral_congr_fun hm fun z hz => by simp only [hEq z hz]
  rw [heq] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact setIntegral_mono_set
    (((hF.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)) (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hAB)

set_option maxHeartbeats 2400000 in
theorem grid_side_variance {f : (conformalDouble.{u} n hn) → ℝ} (hf : ContMDiff 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) 1 f) :
    let L := (c * volume probeBall).toReal
    let V := (gridVolumeConst b).toReal
    let Q := 6 ^ 3 * b.toReal
    let R := 32 * (11 / 4 : ℝ) ^ 2
    (∫ x in gridRegion.{u} n hn, (f x - gridSampleAverage.{u} n hn f) ^ 2 ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) ≤
      (((6 + 16 * V / L) * Q + 2 * V / radialVolume) * R * (289 * (36 / c.toReal))) * energy f := by
  intro L V Q R
  have hv := grid_volume_le.{u} n hn (fun s hs => (hcmp s hs).2)
  letI : IsFiniteMeasure (geometricMeasure 3 (conformalDouble.{u} n hn)) := ⟨hv.trans_lt (gridVolumeConst_lt_top (lt_top_iff_ne_top.mpr hb))⟩
  have hi (w : ℝ) : Integrable (fun x => (f x - w) ^ 2) (geometricMeasure 3 (conformalDouble.{u} n hn)) :=
    ((hf.continuous.sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have hV : ((geometricMeasure 3 (conformalDouble.{u} n hn))).real univ ≤ V := ENNReal.toReal_mono (gridVolumeConst_lt_top (lt_top_iff_ne_top.mpr hb)).ne hv
  have hL : 0 < L := ENNReal.toReal_pos
    (mul_ne_zero hc (Metric.measure_ball_pos volume _ (by norm_num : (0 : ℝ) < 1/4)).ne')
    (ENNReal.mul_ne_top hc' measure_ball_lt_top.ne)
  have hQ : 0 ≤ Q := by positivity
  have hV₀ : 0 ≤ V := ENNReal.toReal_nonneg
  have hE : 0 ≤ energy f := integral_nonneg fun x => sq_nonneg _
  let B := closedBall (0 : (Model 3)) (11 / 4)
  let T := ((gridDoubleChart.{u} n hn) (.inl (true, none))).symm '' probeBall
  let patch (i : Option Unit) := ((gridDoubleChart.{u} n hn) (.inl (true, i))).symm '' gridPatch.{u} n hn i
  let T' := ((gridDoubleChart.{u} n hn) (.inl (true, some ()))) '' T
  have hpb : probeBall ⊆ B := fun z hz => mem_closedBall_zero_iff.mpr (by
    linarith only [(probe_norm hz).2])
  have hp : probeBall ⊆ ((gridDoubleChart.{u} n hn) (.inl (true, none))).target := gridVolume_probe.{u} n hn true
  have hmT : MeasurableSet T := chart_image_target_measurable _ isOpen_ball.measurableSet hp
  have hT' : T ⊆ ((gridDoubleChart.{u} n hn) (.inl (true, some ()))).source := by
    rintro x ⟨z, hz, rfl⟩
    exact (grid_probe_transition.{u} n hn hz).1
  have hmT' : MeasurableSet T' := by
    let ee := (gridDoubleChart.{u} n hn) (.inl (true, some ()))
    have heq : T' = ee.target ∩ ee.symm ⁻¹' T := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨ee.map_source (hT' hy), by rwa [mem_preimage, ee.left_inv (hT' hy)]⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨ee.symm x, hx', ee.right_inv hx⟩
    let y₀ : (conformalDouble.{u} n hn) := NeckDouble.left (Conf.{u} n hn).seam (Classical.choice (Conf.{u} n hn).seam_nonempty).val
    classical
    have hm := ee.symm.continuousOn.measurable_piecewise (g := fun _ => y₀)
      continuousOn_const ee.open_target.measurableSet
    rw [heq]
    convert ee.open_target.measurableSet.inter (hm hmT) using 1
    ext x
    by_cases hx : x ∈ ee.target
    · simp only [mem_inter_iff, mem_preimage, hx, true_and]
      have hh : x ∈ ee.symm.source := hx
      rw [Set.piecewise_eq_of_mem _ _ _ hh]
    · simp [hx]
  have hT'B : T' ⊆ B := by rintro z ⟨x, ⟨w, hw, rfl⟩, rfl⟩; exact (grid_probe_transition.{u} n hn hw).2
  have hT't : T' ⊆ ((gridDoubleChart.{u} n hn) (.inl (true, some ()))).target :=
    image_subset_iff.mpr fun x hx => ((gridDoubleChart.{u} n hn) (.inl (true, some ()))).map_source (hT' hx)
  have hTT : ((gridDoubleChart.{u} n hn) (.inl (true, some ()))).symm '' T' = T := by
    rw [image_image]
    exact Set.EqOn.image_eq (fun x hx => ((gridDoubleChart.{u} n hn) (.inl (true, some ()))).left_inv (hT' hx)) |>.trans (Set.image_id T)
  have hLT : L ≤ ((geometricMeasure 3 (conformalDouble.{u} n hn))).real T := ENNReal.toReal_mono (measure_ne_top (geometricMeasure 3 (conformalDouble.{u} n hn)) _) <|
    ((hcmp probeBall isOpen_ball.measurableSet).1).trans
      (gridDoubleChart_volume_ge.{u} n hn (.inl (true, none)) 3 isOpen_ball.measurableSet hp)
  have hpm (i : Option Unit) : MeasurableSet (gridPatch.{u} n hn i) :=
    measurableSet_closedBall.inter ((gridDoubleChart.{u} n hn) (.inl (true, i))).open_target.measurableSet
  have hpt (i : Option Unit) : gridPatch.{u} n hn i ⊆ ((gridDoubleChart.{u} n hn) (.inl (true, i))).target := inter_subset_right
  have hpc (i : Option Unit) : gridPatch.{u} n hn i ⊆ B :=
    inter_subset_left.trans (closedBall_subset_closedBall (by norm_num))
  let A := (6 + 16 * V / L) * Q + 2 * V / radialVolume
  have hA₀ : 0 ≤ A := by
    have := radialVolume_pos
    dsimp only [A]
    positivity
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (A * R + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨F, hF, _, hFe, hFgrad⟩ := grid_fill_primary.{u} n hn hc hc' hb hcmp hf hδ
  obtain ⟨G, hG, _, hGe, hGgrad⟩ := grid_secondary_extension.{u} n hn hc hc' hb hcmp hf
  let mF := (∫ z in B, F z) / volume.real B
  let mG := (∫ z in B, G z) / volume.real B
  let D := R * (289 * (36 / c.toReal) * energy f + δ)
  let w := gridSampleAverage.{u} n hn f
  have hD (F' : (Model 3) → ℝ) (hF' : ContDiff ℝ 1 F')
      (hE' : (∫ z in B, ‖fderiv ℝ F' z‖ ^ 2) ≤ 289 * (36 / c.toReal) * energy f + δ) :
      (∫ z in B, (F' z - (∫ y in B, F' y) / volume.real B) ^ 2) ≤ D :=
    (NeckVariance.closedBall_variance hF' 0 (by norm_num : 0 < (11 / 4 : ℝ))).trans
      (mul_le_mul_of_nonneg_left hE' (by positivity))
  have hFv : (∫ z in B, (F z - mF) ^ 2) ≤ D := hD F hF hFgrad
  have hGv : (∫ z in B, (G z - mG) ^ 2) ≤ D := hD G hG (hGgrad.trans (by
    have := mul_nonneg (show 0 ≤ 36 / c.toReal by positivity) hE
    nlinarith only [this, hδ]))
  have hFagree {U : Set (Model 3)} (hUB : U ⊆ B) (hUt : U ⊆ ((gridDoubleChart.{u} n hn) (.inl (true, none))).target) :
      ∀ z ∈ U, F z = f (((gridDoubleChart.{u} n hn) (.inl (true, none))).symm z) := by
    intro z hz
    rw [grid_primary_inv.{u} n hn (hUt hz)]
    exact hFe z ⟨hUB hz, (grid_primary_safe.{u} n hn (hUt hz)).1⟩
  have hAc := (grid_variance_patch.{u} n hn hc hc' hb hcmp hF (hpm none) (hpt none) (hpc none)
    (hFagree (hpc none) (hpt none)) (hi mF)).trans (mul_le_mul_of_nonneg_left hFv hQ)
  have hBd := (grid_variance_patch.{u} n hn hc hc' hb hcmp hG (hpm (some ())) (hpt (some ())) (hpc (some ()))
    (fun z hz => hGe z (hpc (some ()) hz)) (hi mG)).trans (mul_le_mul_of_nonneg_left hGv hQ)
  have hTc := (grid_variance_patch.{u} n hn hc hc' hb hcmp hF isOpen_ball.measurableSet hp hpb
    (hFagree hpb hp) (hi mF)).trans (mul_le_mul_of_nonneg_left hFv hQ)
  have hTd := (grid_variance_patch.{u} n hn hc hc' hb hcmp hG hmT' hT't hT'B
    (fun z hz => hGe z (hT'B hz)) (hi mG)).trans (mul_le_mul_of_nonneg_left hGv hQ)
  rw [hTT] at hTd
  have hcv := NeckMetric.variance_two_patches
    (chart_image_target_measurable _ (hpm none) (hpt none))
    (chart_image_target_measurable _ (hpm (some ())) (hpt (some ())))
    hmT (grid_region_cover.{u} n hn) hi hV hL hLT (H := Q * D) (w := w) hAc hBd hTc hTd
  have hsample := sample_variance hn hF.continuous
  dsimp only at hsample
  have hw : ((∑ i : ((Fin 3 → Fin n)), (∫ z in NeckSphere.annulusAt (NeckGrid.position i) (sampleInner n) (sampleOuter n), F z) /
      volume.real (NeckSphere.annulusAt (NeckGrid.position i) (sampleInner n) (sampleOuter n))) /
      (n : ℝ) ^ 3) = w := by
    unfold w gridSampleAverage
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply setIntegral_congr_fun (sample_annulus_measurable _ _ _)
    intro z hz
    have hza : z ∈ NeckSphere.annulusAt (NeckGrid.position i) (NeckGrid.holeRadius n) (sampleOuter n) :=
      ⟨(sample_radii hn).2.1.le.trans hz.1, hz.2⟩
    exact hFe z ⟨sample_annulus_core hn i hza, sample_annulus_safe.{u} hn i hza⟩
  rw [hw] at hsample
  have hw₁ : (mF - w) ^ 2 ≤ D / radialVolume := by
    rw [show (mF - w) ^ 2 = (w - mF) ^ 2 by ring]
    exact hsample.trans (div_le_div_of_nonneg_right hFv radialVolume_pos.le)
  have hd := hcv.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hw₁ (by positivity : 0 ≤ 2 * V)) _)
  have hh : (6 + 16 * V / L) * (Q * D) + 2 * V * (D / radialVolume) =
      (A * R * (289 * (36 / c.toReal))) * energy f + A * R * δ := by
    dsimp only [A, D]
    ring
  rw [hh] at hd
  have hδε : A * R * δ ≤ ε := by
    dsimp only [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < A * R + 1)).mpr
    linarith only [show 0 ≤ ε from hε.le, show (A * R + 1) * ε = A * R * ε + ε by ring,
      show ε * (A * R + 1) = A * R * ε + ε by ring]
  exact hd.trans (add_le_add_right hδε _)

end
end NeckExample

open OMA.S_mo_75812 Set Metric MeasureTheory Filter Function Bundle Manifold
open scoped Interval Bundle ContDiff ENNReal Manifold NNReal Topology BigOperators

namespace NeckExample
noncomputable section

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

local instance : Nonempty (Conf.{u} n hn).seam := (Conf.{u} n hn).seam_nonempty
local instance : MetricSpace (conformalDouble.{u} n hn) := gridLengthMetric.{u} n hn
local instance : MetricSpace (gridSheet.{u} n hn) := gridSheetMetric.{u} n hn
local instance : ChartedSpace (Model 3) (conformalDouble.{u} n hn) := conformalAtlas.{u} n hn
local instance : IsManifold 𝓘(ℝ, Model 3) ∞ (conformalDouble.{u} n hn) := conformalSmooth.{u} n hn
local instance : RiemannianBundle (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
  ⟨(gridRiemannianMetric.{u} n hn).toRiemannianMetric⟩
local instance : MeasurableSpace (conformalDouble.{u} n hn) := borel _
local instance : BorelSpace (conformalDouble.{u} n hn) := ⟨rfl⟩
local instance : MeasurableSpace (gridSheet.{u} n hn) := borel _
local instance : BorelSpace (gridSheet.{u} n hn) := ⟨rfl⟩


variable {c b : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) (hb : b ≠ ⊤)
variable (hcmp : ∀ s : Set (Model 3), MeasurableSet s →
      c * volume s ≤ geometricMeasure 3 (Model 3) s ∧ geometricMeasure 3 (Model 3) s ≤ b * volume s)

include hc hc' hb hcmp

set_option maxHeartbeats 7500000 in
theorem grid_radial_deriv_bound {f : (conformalDouble.{u} n hn) → ℝ} (hf : ContMDiff 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) 1 f)
    {F : (Model 3) → ℝ} (hF : ContDiff ℝ 1 F)
    (hFe : ∀ z ∈ closedBall (0 : (Model 3)) (11 / 4) ∩ gridSafeCoords.{u} n hn, F z = f (gridLift.{u} n hn z)) :
    (∑ j : ((Fin 3 → Fin n)), ∫ z in NeckSphere.annulusAt (NeckGrid.position j) (NeckGrid.holeRadius n) (sampleOuter n),
      ‖fderiv ℝ F z‖ ^ 2) ≤ (36 / c.toReal) * energy f := by
  let A (j : ((Fin 3 → Fin n))) := NeckSphere.annulusAt (NeckGrid.position j) (NeckGrid.holeRadius n) (sampleOuter n)
  let U (j : ((Fin 3 → Fin n))) := A j \ sphere (NeckGrid.position j) (NeckGrid.holeRadius n)
  let j₀ : GridIndex n := .inl (true, none)
  have hU (j : ((Fin 3 → Fin n))) : MeasurableSet (U j) := (sample_annulus_measurable _ _ _).diff (isClosed_sphere.measurableSet)
  have htarget (j : ((Fin 3 → Fin n))) : U j ⊆ ((gridDoubleChart.{u} n hn) j₀).target := by
    intro z hz
    have ha : z ∈ A j := ((Set.mem_sdiff z).mp hz).1
    have hns : z ∉ Metric.sphere (NeckGrid.position j) (NeckGrid.holeRadius n) :=
      ((Set.mem_sdiff z).mp hz).2
    have hs := sample_annulus_safe.{u} hn j ha
    rw [gridPrimary_target.{u} n hn]
    refine ⟨?_, sample_annulus_avoids_holes hn j ha hns⟩
    simpa only [show (Conf.{u} n hn).chart.target = ball 0 3 from
      NeckStereo.pairChart_target pole.{u} gridIsometry.{u} true] using hs.1
  have hEq j : (∫ z in A j, ‖fderiv ℝ F z‖ ^ 2) =
      ∫ z in U j, ‖fderiv ℝ (f ∘ ((gridDoubleChart.{u} n hn) j₀).symm) z‖ ^ 2 := by
    rw [← NeckMetric.setIntegral_eq_of_null_sdiff (μ := volume) 
      (s := U j) (t := A j) (sample_annulus_measurable _ _ _) sdiff_subset (by
        refine measure_mono_null (t := sphere (NeckGrid.position j) (NeckGrid.holeRadius n))
          (fun z hz => ?_) (Measure.addHaar_sphere volume _ _)
        by_contra h
        exact hz.2 ⟨hz.1, h⟩) (fun z => ‖fderiv ℝ F z‖ ^ 2)]
    apply setIntegral_congr_fun (hU j)
    intro z hz
    have hzB := (sample_annulus_core hn j hz.1 : z ∈ closedBall (0 : (Model 3)) (11 / 4))
    have hzBi : z ∈ ball (0 : (Model 3)) (11 / 4) := by
      rw [mem_ball, dist_zero_right]
      have H := norm_add_le (z - NeckGrid.position j) (NeckGrid.position j)
      rw [sub_add_cancel] at H
      linarith only [H, grid_norm j, hz.1.2, (sample_radii hn).2.2.2]
    have he : F =ᶠ[𝓝 z] f ∘ ((gridDoubleChart.{u} n hn) j₀).symm := by
      filter_upwards [isOpen_ball.mem_nhds hzBi, ((gridDoubleChart.{u} n hn) j₀).open_target.mem_nhds (htarget j hz)] with w hw ht
      rw [Function.comp_apply, grid_primary_inv.{u} n hn ht]
      exact hFe w ⟨ball_subset_closedBall hw, (grid_primary_safe.{u} n hn ht).1⟩
    simp only [he.fderiv_eq]
  let T (j : ((Fin 3 → Fin n))) := ((gridDoubleChart.{u} n hn) j₀).symm '' U j
  have hT (j : ((Fin 3 → Fin n))) : MeasurableSet (T j) := chart_image_target_measurable _ (hU j) (htarget j)
  have hdisj : Pairwise (Disjoint on T) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro x ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    have hwz := ((gridDoubleChart.{u} n hn) j₀).symm.injOn (htarget j hw) (htarget i hz) he
    exact Set.disjoint_left.mp (sample_annuli_disjoint hn (NeckGrid.holeRadius n) hij) hz.1 (hwz ▸ hw.1)
  have hgi := grid_gradSq_integrable.{u} n hn hf
  calc
    _ ≤ ∑ j : ((Fin 3 → Fin n)), (36 / c.toReal) * ∫ x in T j, gradSq3 f x ∂(geometricMeasure 3 (conformalDouble.{u} n hn)) :=
      Finset.sum_le_sum fun j _ => (hEq j).trans_le
        (grid_coord_energy.{u} n hn hc hc' hb hcmp j₀ (hU j) (htarget j) hf).2
    _ = (36 / c.toReal) * ∫ x in ⋃ j, T j, gradSq3 f x ∂(geometricMeasure 3 (conformalDouble.{u} n hn)) := by
      rw [← Finset.mul_sum, integral_iUnion (f := gradSq3 f) hT hdisj hgi.integrableOn, tsum_fintype]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hgi (ae_of_all _ fun _ => sq_nonneg _)) (by positivity)

set_option maxHeartbeats 1900000 in
theorem grid_left_profiles {f : (conformalDouble.{u} n hn) → ℝ} (hf : ContMDiff 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) 1 f) :
    ∃ (r : ((Fin 3 → Fin n)) → ℝ) (u g : ((Fin 3 → Fin n)) → ℝ → ℝ),
      (∀ j, (NeckGrid.holeRadius n) ≤ r j) ∧
      (∀ j, Continuous (g j)) ∧
      (∀ j t, HasDerivAt (u j) (g j t) t) ∧
      (∀ j, u j (NeckGrid.holeRadius n) = NeckSphere.mean (fun z => f (gridLift.{u} n hn (NeckGrid.position j + z))) (NeckGrid.holeRadius n)) ∧
      ((∑ j, u j (r j)) / (n : ℝ) ^ 3 = gridSampleAverage.{u} n hn f) ∧
      ((∑ j, ∫ t in (NeckGrid.holeRadius n)..r j, t ^ 2 * g j t ^ 2) ≤
        ((36 / c.toReal) / NeckSphere.surface.real univ) * energy f) := by
  obtain ⟨F, hF, _, hFe, _⟩ := grid_fill_primary.{u} n hn hc hc' hb hcmp hf (δ := 1) zero_lt_one
  obtain ⟨ha, hal, hlb, _⟩ := sample_radii hn
  choose r hr hmean he using fun j : ((Fin 3 → Fin n)) => NeckSphere.sampled_profile (NeckGrid.position j) hF ha hal.le hlb
  let G (j : ((Fin 3 → Fin n))) (z : (Model 3)) := F (NeckGrid.position j + z)
  have hG j : ContDiff ℝ 1 (G j) := hF.comp (contDiff_const.add contDiff_id)
  refine ⟨r, fun j => NeckSphere.mean (G j), fun j => NeckSphere.slope (G j),
    fun j => hal.le.trans (hr j).1, fun j => NeckSphere.slope_continuous _ (hG j),
    ?_, ?_, ?_, ?_⟩
  · intro j t
    exact NeckSphere.mean_hasDerivAt _ (hG j) t
  · intro j
    unfold NeckSphere.mean
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    have hz : NeckGrid.position j + (NeckGrid.holeRadius n) • (z : (Model 3)) ∈
        NeckSphere.annulusAt (NeckGrid.position j) (NeckGrid.holeRadius n) (sampleOuter n) := by
      change ‖NeckGrid.position j + (NeckGrid.holeRadius n) • (z : (Model 3)) - NeckGrid.position j‖ ∈ Icc (NeckGrid.holeRadius n) (sampleOuter n)
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ha, NeckSphere.norm_sphere, mul_one]
      exact ⟨le_rfl, hal.le.trans hlb.le⟩
    exact hFe _ ⟨sample_annulus_core hn j hz, sample_annulus_safe.{u} hn j hz⟩
  · unfold gridSampleAverage
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    let T := NeckSphere.annulusAt (NeckGrid.position j) (sampleInner n) (sampleOuter n)
    have hv : volume.real T ≠ 0 := by
      intro h
      have H := sample_annulus_volume hn j
      change (n : ℝ) ^ 3 * volume.real T = radialVolume at H
      rw [h, mul_zero] at H
      exact radialVolume_pos.ne' H.symm
    have H := hmean j
    change (∫ z in T, F z) = volume.real T * NeckSphere.mean (G j) (r j) at H
    rw [mul_comm] at H
    apply (eq_div_iff hv).mpr
    rw [← H]
    apply setIntegral_congr_fun (sample_annulus_measurable _ _ _)
    intro z hz
    have hz' : z ∈ NeckSphere.annulusAt (NeckGrid.position j) (NeckGrid.holeRadius n) (sampleOuter n) :=
      ⟨hal.le.trans hz.1, hz.2⟩
    exact hFe z ⟨sample_annulus_core hn j hz', sample_annulus_safe.{u} hn j hz'⟩
  · have hs := (Finset.sum_le_sum (s := (Finset.univ : Finset ((Fin 3 → Fin n)))) fun j _ => he j).trans
        (grid_radial_deriv_bound.{u} n hn hc hc' hb hcmp hf hF hFe)
    rw [← Finset.mul_sum] at hs
    have hpos : 0 < NeckSphere.surface.real univ :=
      ENNReal.toReal_pos NeckSphere.surface_nonzero (measure_ne_top _ _)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    exact hs

end
end NeckExample

open OMA.S_mo_75812 Set Metric Filter Function MeasureTheory
open scoped ContDiff Topology

namespace NeckMetric
noncomputable section

def core : Set (Model 3) := closedBall 0 (11 / 4)
def shell : Set (Model 3) := core \ ball 0 2
def coreBump : ContDiffBump (0 : (Model 3)) := ⟨2, 5 / 2, by norm_num, by norm_num⟩

abbrev bumpProduct (F : (Model 3) → ℝ) : (Model 3) → ℝ := (coreBump : (Model 3) → ℝ) * F

theorem bumpProduct_eq (F : (Model 3) → ℝ) {z : (Model 3)} (hz : z ∈ closedBall (0 : (Model 3)) 2) :
    bumpProduct F z = F z := by
  exact congrArg (· * F z) (coreBump.one_of_mem_closedBall hz) |>.trans (one_mul _)

theorem bumpProduct_contDiff {F : (Model 3) → ℝ} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (bumpProduct F) :=
  coreBump.contDiff.mul hF

theorem bumpProduct_compact (F : (Model 3) → ℝ) : HasCompactSupport (bumpProduct F) :=
  coreBump.hasCompactSupport.mul_right

theorem bumpProduct_energy :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {F : (Model 3) → ℝ}, ContDiff ℝ 1 F →
      (∫ z, ‖fderiv ℝ (bumpProduct F) z‖ ^ 2) ≤
        2 * (∫ z in core, ‖fderiv ℝ F z‖ ^ 2) + M * ∫ z in shell, F z ^ 2 := by
  let χ := coreBump
  have hdχ : Continuous (fderiv ℝ (χ : (Model 3) → ℝ)) := (χ.contDiff (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : (Model 3)) (11 / 4)).exists_bound_of_continuousOn hdχ.continuousOn
  refine ⟨2 * M ^ 2, by positivity, ?_⟩
  intro F hF
  let H := bumpProduct F
  have hH : ContDiff ℝ 1 H := bumpProduct_contDiff hF
  have hC : ∀ z ∈ coreᶜ, fderiv ℝ H z = 0 := by
    intro z hz
    have hz' : z ∉ closedBall (0 : (Model 3)) χ.rOut := fun h =>
      hz (closedBall_subset_closedBall (by norm_num [χ, coreBump]) h)
    have hEq : H =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz'] with w hw
      have hχ : χ w = 0 := by
        apply notMem_support.mp
        rw [χ.support_eq]
        exact fun hw' => hw (ball_subset_closedBall hw')
      change χ w * F w = 0
      rw [hχ, zero_mul]
    rw [hEq.fderiv_eq]
    exact congrFun (fderiv_const (0 : ℝ)) z
  have he : (∫ z, ‖fderiv ℝ H z‖ ^ 2) = ∫ z in core, ‖fderiv ℝ H z‖ ^ 2 := by
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
    intro z hz
    simp only [hC z hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [he]
  let g (z : (Model 3)) := ‖fderiv ℝ F z‖ ^ 2
  let k (z : (Model 3)) := F z ^ 2
  have hcore : MeasurableSet core := measurableSet_closedBall
  have hshell : MeasurableSet shell := hcore.diff isOpen_ball.measurableSet
  have hSC : shell ⊆ core := sdiff_subset
  have gi : IntegrableOn g core :=
    ((hF.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have ki : IntegrableOn k core :=
    (hF.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hi : IntegrableOn (fun z => ‖fderiv ℝ H z‖ ^ 2) core :=
    ((hH.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hki : IntegrableOn (shell.indicator k) core := ki.indicator hshell
  have hp : ∀ z ∈ core, ‖fderiv ℝ H z‖ ^ 2 ≤ 2 * g z + (2 * M ^ 2) * shell.indicator k z := by
    intro z hz
    by_cases hb : z ∈ ball (0 : (Model 3)) 2
    · have hEq : H =ᶠ[𝓝 z] F := by
        filter_upwards [isOpen_ball.mem_nhds hb] with w hw
        exact bumpProduct_eq F (ball_subset_closedBall hw)
      rw [hEq.fderiv_eq, indicator_of_notMem (fun h => h.2 hb)]
      push_cast
      simp only [mul_zero, add_zero, g]
      nlinarith only [sq_nonneg ‖fderiv ℝ F z‖]
    · rw [indicator_of_mem (show z ∈ shell from ⟨hz, hb⟩)]
      have hu := norm_add_le (F z • fderiv ℝ (χ : (Model 3) → ℝ) z) (χ z • fderiv ℝ F z)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg χ.nonneg] at hu
      have hv : ‖fderiv ℝ H z‖ ≤ M * |F z| + ‖fderiv ℝ F z‖ := by
        rw [show H = (χ : (Model 3) → ℝ) * F from rfl,
          fderiv_mul ((χ.contDiff (n := 1)).differentiable one_ne_zero z)
            (hF.differentiable one_ne_zero z), add_comm]
        exact hu.trans (add_le_add
          (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hM z hz) (abs_nonneg (F z)))
          (by simpa using mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg (fderiv ℝ F z))))
      refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans ?_
      dsimp only [g, k]
      have hsquare : (M * |F z|) ^ 2 = M ^ 2 * F z ^ 2 := by
        rw [mul_pow, sq_abs]
      nlinarith only [sq_nonneg (M * |F z| - ‖fderiv ℝ F z‖), hsquare]
  have hh := setIntegral_mono_on hi ((gi.const_mul 2).add (hki.const_mul (2 * M ^ 2))) hcore hp
  simp only [Pi.add_apply] at hh
  rw [integral_add (gi.const_mul _) (hki.const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator hshell, Measure.restrict_restrict hshell, inter_eq_left.mpr hSC] at hh
  exact hh

end
end NeckMetric

open OMA.S_mo_75812 Set Metric MeasureTheory Filter Function Bundle Manifold
open scoped Interval Bundle ContDiff ENNReal Manifold NNReal Topology BigOperators

namespace NeckExample
noncomputable section

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

local instance instEpisodeSwap0 : Nonempty (Conf.{u} n hn).seam := (Conf.{u} n hn).seam_nonempty
local instance instEpisodeSwap1 : MetricSpace (conformalDouble.{u} n hn) := gridLengthMetric.{u} n hn
local instance instEpisodeSwap2 : MetricSpace (gridSheet.{u} n hn) := gridSheetMetric.{u} n hn
local instance instEpisodeSwap3 : ChartedSpace (Model 3) (conformalDouble.{u} n hn) := conformalAtlas.{u} n hn
local instance instEpisodeSwap4 : IsManifold 𝓘(ℝ, Model 3) ∞ (conformalDouble.{u} n hn) := conformalSmooth.{u} n hn
local instance instEpisodeSwap5 : RiemannianBundle (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
  ⟨(gridRiemannianMetric.{u} n hn).toRiemannianMetric⟩
local instance instEpisodeSwap6 : MeasurableSpace (conformalDouble.{u} n hn) := borel _
local instance instEpisodeSwap7 : BorelSpace (conformalDouble.{u} n hn) := ⟨rfl⟩
local instance instEpisodeSwap8 : MeasurableSpace (gridSheet.{u} n hn) := borel _
local instance instEpisodeSwap9 : BorelSpace (gridSheet.{u} n hn) := ⟨rfl⟩
local instance instEpisodeSwap10 : CompactSpace (conformalDouble.{u} n hn) :=
  inferInstanceAs (CompactSpace (NeckDouble.Double (Conf.{u} n hn).seam))


def gridSwap : (conformalDouble.{u} n hn) → (conformalDouble.{u} n hn) := NeckDouble.swap (Conf.{u} n hn).seam (Conf.{u} n hn).seam_closed

theorem gridSwap_involutive : Involutive (gridSwap.{u} n hn) :=
  NeckDouble.swap_involutive _ _

theorem gridSwap_smooth : ContMDiff 𝓘(ℝ, (Model 3)) 𝓘(ℝ, (Model 3)) 1 (gridSwap.{u} n hn) := by
  let P := Conf.{u} n hn
  exact NeckDouble.swap_contMDiff _ P.seam_closed P.radius_pos (gridInterior.{u} n hn) P.collar
    (P.baseCharts_avoid_seam _) (gridInterior_cover.{u} n hn) (fun _ => P.seam_covered)
    (gridInterior_smooth.{u} n hn) P.collarSource_disjoint (P.baseCharts_collar_compat _)

theorem gridSwap_measurePreserving : MeasurePreserving (gridSwap.{u} n hn) ((geometricMeasure 3 (conformalDouble.{u} n hn))) ((geometricMeasure 3 (conformalDouble.{u} n hn))) := by
  have hi : Isometry (gridSwap.{u} n hn) := gridLength_swap_isometry.{u} n hn
  refine ⟨hi.continuous.measurable, Measure.ext fun s hm => ?_⟩
  rw [Measure.map_apply hi.continuous.measurable hm]
  have he : (gridSwap.{u} n hn) '' ((gridSwap.{u} n hn) ⁻¹' s) = s :=
    Set.image_preimage_eq _ (gridSwap_involutive.{u} n hn).surjective
  rw [← NeckDouble.geometricMeasure_isometry hi, he]

set_option maxHeartbeats 1400000 in
theorem gridSwap_energy {f : (conformalDouble.{u} n hn) → ℝ} (hf : ContMDiff 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) 1 f) :
    energy (f ∘ gridSwap.{u} n hn) = energy f := by
  have hs := gridSwap_smooth.{u} n hn
  have H {g : (conformalDouble.{u} n hn) → ℝ} (hg : ContMDiff 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) 1 g) (x : (conformalDouble.{u} n hn)) :
      gradSq3 (g ∘ gridSwap.{u} n hn) x ≤ gradSq3 g (gridSwap.{u} n hn x) := by
    unfold gradSq3
    refine pow_le_pow_left₀ (norm_nonneg (mfderiv 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) (g ∘ gridSwap.{u} n hn) x)) ?_ 2
    rw [mfderiv_comp _ (hg.mdifferentiable (by norm_num) _) (hs.mdifferentiable (by norm_num) _)]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (mfderiv 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) g (gridSwap.{u} n hn x))) ?_
    intro v
    let P := Conf.{u} n hn
    have hnorm := NeckDouble.swap_norm _ P.seam_closed P.radius_pos (gridInterior.{u} n hn) P.collar
      (P.baseCharts_avoid_seam _) (gridInterior_cover.{u} n hn) (fun _ => P.seam_covered)
      (gridInterior_smooth.{u} n hn) P.collarSource_disjoint (P.baseCharts_collar_compat _)
      (gridInteriorWeight.{u} n hn) (gridWeight_smooth.{u} n hn) (fun i z _ => gridWeight_pos.{u} n hn i z)
      (gridInterior_weighted.{u} n hn) (gridInterior_collarWeight.{u} n hn) x v
    rw [ContinuousLinearMap.comp_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (congrArg (_ * ·) hnorm)
  have hgf : ContMDiff 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) 1 (f ∘ gridSwap.{u} n hn) :=
    hf.comp hs
  have he (x : (conformalDouble.{u} n hn)) : gradSq3 (f ∘ gridSwap.{u} n hn) x = gradSq3 f (gridSwap.{u} n hn x) := by
    refine le_antisymm (H hf x) ?_
    have h := H hgf (gridSwap.{u} n hn x)
    have hxx : f ∘ gridSwap.{u} n hn ∘ gridSwap.{u} n hn = f :=
      funext fun z => congrArg f (gridSwap_involutive.{u} n hn z)
    simpa only [Function.comp_assoc, hxx, gridSwap_involutive.{u} n hn x] using h
  unfold energy
  simp only [he]
  have hi : Isometry (gridSwap.{u} n hn) := gridLength_swap_isometry.{u} n hn
  let sw := gridSwap.{u} n hn
  let hh : (conformalDouble.{u} n hn) ≃ₜ (conformalDouble.{u} n hn) := ⟨⟨sw, sw, gridSwap_involutive.{u} n hn, gridSwap_involutive.{u} n hn⟩,
    hi.continuous, hi.continuous⟩
  exact (gridSwap_measurePreserving.{u} n hn).integral_comp hh.measurableEmbedding (gradSq3 f)

theorem gridSwap_waist (j : ((Fin 3 → Fin n))) {z : (Model 3)}
    (hz : ‖z - NeckGrid.position j‖ = NeckGrid.holeRadius n) :
    gridSwap.{u} n hn (gridLift.{u} n hn z) = gridLift.{u} n hn z := by
  let P := Conf.{u} n hn
  have ha := (sample_radii hn).1
  have hza : z ∈ NeckSphere.annulusAt (NeckGrid.position j) (NeckGrid.holeRadius n) (sampleOuter n) := by
    change ‖z - NeckGrid.position j‖ ∈ Icc (NeckGrid.holeRadius n) (sampleOuter n)
    rw [hz]
    exact ⟨le_rfl, (sample_radii hn).2.1.le.trans (sample_radii hn).2.2.1.le⟩
  have ht := sample_annulus_safe.{u} hn j hza
  have hseam : gridChartPoint.{u} n hn z ∈ P.seam := by
    change (gridChartPoint.{u} n hn z).val ∈ P.closedHoles P.radius
    rw [gridChartPoint_val.{u} n hn ht]
    apply (P.coord_in_closedHoles (P.chart.map_target ht.1) (by have hp := P.radius_pos; linarith only [hp])).mpr
    refine ⟨j, ?_⟩
    rw [P.chart.right_inv ht.1, dist_eq_norm]
    exact hz.le
  exact NeckDouble.swap_on_seam P.seam P.seam_closed
    ⟨⟨_, rfl⟩, ⟨_, (NeckDouble.same_on_seam P.seam hseam).symm⟩⟩

set_option maxHeartbeats 1900000 in
theorem gridSwap_side_integral (g : (conformalDouble.{u} n hn) → ℝ) :
    (∫ x in (gridRegion.{u} n hn)ᶜ, g x ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) =
      ∫ x in gridRegion.{u} n hn, g (gridSwap.{u} n hn x) ∂(geometricMeasure 3 (conformalDouble.{u} n hn)) := by
  let F := gridSwap.{u} n hn
  have hF := gridSwap_involutive.{u} n hn
  have hi : Isometry F := gridLength_swap_isometry.{u} n hn
  let H : (conformalDouble.{u} n hn) ≃ₜ (conformalDouble.{u} n hn) := ⟨⟨F, F, hF, hF⟩, hi.continuous, hi.continuous⟩
  have lr_left {x : (conformalDouble.{u} n hn)} (hx : x ∈ gridLeft.{u} n hn) : F x ∈ gridRight.{u} n hn := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, rfl⟩
  have lr_right {x : (conformalDouble.{u} n hn)} (hx : x ∈ gridRight.{u} n hn) : F x ∈ gridLeft.{u} n hn := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, rfl⟩
  have hs : F '' gridRegion.{u} n hn = gridRight.{u} n hn \ gridLeft.{u} n hn := by
    rw [gridRegion_eq.{u} n hn]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨lr_left hy.1, fun h => hy.2 (hF y ▸ lr_left h)⟩
    · intro hx
      exact ⟨F x, ⟨lr_right hx.1, fun h => hx.2 (hF x ▸ lr_right h)⟩, hF x⟩
  have hc : (gridRegion.{u} n hn)ᶜ = gridRight.{u} n hn := by
    rw [gridRegion_eq.{u} n hn]
    ext x
    refine ⟨fun hx => ?_, fun hx hh => hh.2 hx⟩
    rcases (show x ∈ gridLeft.{u} n hn ∪ gridRight.{u} n hn by
      rw [NeckDouble.union_ranges (Conf.{u} n hn).seam]; trivial) with h | h
    · by_contra hxr
      exact hx ⟨h, hxr⟩
    · exact h
  have hZ : ((geometricMeasure 3 (conformalDouble.{u} n hn))) (gridLeft.{u} n hn ∩ gridRight.{u} n hn) = 0 := by
    calc
      _ = ((geometricMeasure 3 (conformalDouble.{u} n hn))) (Subtype.val '' gridSeam.{u} n hn) := congrArg (geometricMeasure 3 (conformalDouble.{u} n hn)) (by
        ext x
        constructor
        · intro hx
          exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
        · rintro ⟨⟨x, hx⟩, hy, rfl⟩
          exact ⟨hx, hy⟩)
      _ = geometricMeasure 3 (gridSheet.{u} n hn) (gridSeam.{u} n hn) :=
        NeckDouble.geometricMeasure_isometry
          (isometry_subtype_coe (s := gridLeft.{u} n hn)) 3 (gridSeam.{u} n hn)
      _ = 0 := grid_seam_volume_zero.{u} n hn
  letI : Nonempty (conformalDouble.{u} n hn) := ⟨NeckDouble.left (Conf.{u} n hn).seam
    (Classical.choice (Conf.{u} n hn).seam_nonempty).val⟩
  have hnul : ((geometricMeasure 3 (conformalDouble.{u} n hn))) (gridRight.{u} n hn \ (gridRight.{u} n hn \ gridLeft.{u} n hn)) = 0 :=
    measure_mono_null (t := gridLeft.{u} n hn ∩ gridRight.{u} n hn) (fun x hx =>
      ⟨by by_contra h; exact hx.2 ⟨hx.1, h⟩, hx.1⟩) hZ
  calc
    _ = ∫ x in gridRight.{u} n hn, g x ∂(geometricMeasure 3 (conformalDouble.{u} n hn)) := by rw [hc]
    _ = ∫ x in gridRight.{u} n hn \ gridLeft.{u} n hn, g x ∂(geometricMeasure 3 (conformalDouble.{u} n hn)) :=
      (NeckMetric.setIntegral_eq_of_null_sdiff (gridRight_closed.{u} n hn).measurableSet
        sdiff_subset hnul g).symm
    _ = ∫ x in gridRegion.{u} n hn, g (F x) ∂(geometricMeasure 3 (conformalDouble.{u} n hn)) := by
      rw [← hs]
      exact (gridSwap_measurePreserving.{u} n hn).setIntegral_image_emb H.measurableEmbedding _ _

end
end NeckExample

open OMA.S_mo_75812 Set Metric MeasureTheory Filter Function Bundle Manifold
open scoped Interval Bundle ContDiff ENNReal Manifold NNReal Topology BigOperators

namespace NeckExample
noncomputable section

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

local instance instEpisodeSobolevPatches0 : Nonempty (Conf.{u} n hn).seam := (Conf.{u} n hn).seam_nonempty
local instance instEpisodeSobolevPatches1 : MetricSpace (conformalDouble.{u} n hn) := gridLengthMetric.{u} n hn
local instance instEpisodeSobolevPatches2 : MetricSpace (gridSheet.{u} n hn) := gridSheetMetric.{u} n hn
local instance instEpisodeSobolevPatches3 : ChartedSpace (Model 3) (conformalDouble.{u} n hn) := conformalAtlas.{u} n hn
local instance instEpisodeSobolevPatches4 : IsManifold 𝓘(ℝ, Model 3) ∞ (conformalDouble.{u} n hn) := conformalSmooth.{u} n hn
local instance instEpisodeSobolevPatches5 : RiemannianBundle (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
  ⟨(gridRiemannianMetric.{u} n hn).toRiemannianMetric⟩
local instance instEpisodeSobolevPatches6 : MeasurableSpace (conformalDouble.{u} n hn) := borel _
local instance instEpisodeSobolevPatches7 : BorelSpace (conformalDouble.{u} n hn) := ⟨rfl⟩
local instance instEpisodeSobolevPatches8 : MeasurableSpace (gridSheet.{u} n hn) := borel _
local instance instEpisodeSobolevPatches9 : BorelSpace (gridSheet.{u} n hn) := ⟨rfl⟩
local instance instEpisodeSobolevPatches10 : CompactSpace (conformalDouble.{u} n hn) :=
  inferInstanceAs (CompactSpace (NeckDouble.Double (Conf.{u} n hn).seam))


variable {c b : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) (hb : b ≠ ⊤)
variable (hcmp : ∀ s : Set (Model 3), MeasurableSet s →
      c * volume s ≤ geometricMeasure 3 (Model 3) s ∧ geometricMeasure 3 (Model 3) s ≤ b * volume s)

include hc hc' hb hcmp

set_option maxHeartbeats 1800000 in
theorem grid_left_extension_pair {f : (conformalDouble.{u} n hn) → ℝ} (hf : ContMDiff 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) 1 f)
    {M : ℝ} (hM : 0 ≤ M) (hcut : ∀ {F : (Model 3) → ℝ}, ContDiff ℝ 1 F →
      (∫ z, ‖fderiv ℝ (NeckMetric.bumpProduct F) z‖ ^ 2) ≤
        2 * (∫ z in NeckMetric.core, ‖fderiv ℝ F z‖ ^ 2) +
          M * ∫ z in NeckMetric.shell, F z ^ 2) :
    let C := 2 * (289 * (36 / c.toReal) + 1) + M / c.toReal
    let Q := 6 ^ 3 * b.toReal
    ∃ F : Option Unit → (Model 3) → ℝ, (∀ i, ContDiff ℝ 1 (F i) ∧ HasCompactSupport (F i)) ∧
      (∫ x in gridRegion.{u} n hn, f x ^ 6 ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) ≤ Q * ((∫ z, F none z ^ 6) + (∫ z, F (some ()) z ^ 6)) ∧
      ∀ i, (∫ z, ‖fderiv ℝ (F i) z‖ ^ 2) ≤
        C * ((∫ x, f x ^ 2 ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) + energy f) := by
  intro C Q
  let B := NeckMetric.core
  let S := NeckMetric.shell
  let T := (∫ x, f x ^ 2 ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) + energy f
  have hv := grid_volume_le.{u} n hn (fun s hs => (hcmp s hs).2)
  letI : IsFiniteMeasure (geometricMeasure 3 (conformalDouble.{u} n hn)) := ⟨hv.trans_lt (gridVolumeConst_lt_top (lt_top_iff_ne_top.mpr hb))⟩
  have hi (k : ℕ) : Integrable (fun x => f x ^ k) (geometricMeasure 3 (conformalDouble.{u} n hn)) :=
    (hf.continuous.pow k).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hS₂ : S ⊆ B := sdiff_subset
  have hB : B ⊆ ball (0 : (Model 3)) 3 := closedBall_subset_ball (by norm_num)
  have hSm : MeasurableSet S := measurableSet_closedBall.diff isOpen_ball.measurableSet
  have hSt (i : Option Unit) : S ⊆ ((gridDoubleChart.{u} n hn) (.inl (true, i))).target := by
    cases i with
    | none =>
      intro z hz
      rw [gridPrimary_target.{u} n hn]
      refine ⟨hB hz.1, ?_⟩
      intro hh
      obtain ⟨j, hj⟩ := mem_iUnion.mp hh
      have ha := (sample_radii hn).1
      have hh' : ‖z - NeckGrid.position j‖ ≤ 3 * NeckGrid.holeRadius n := by
        rw [← dist_eq_norm]
        exact (mem_closedBall.mp hj).trans (by linarith only [ha])
      exact hz.2 (mem_ball_zero_iff.mpr ((support_norm hn j hh').trans (by norm_num)))
    | some i =>
      cases i
      rw [show ((gridDoubleChart.{u} n hn) (.inl (true, some ()))).target = ball 0 3 from grid_secondary_target.{u} n hn]
      exact hS₂.trans hB
  have hN : 0 ≤ energy f := integral_nonneg fun _ => sq_nonneg _
  have hT₂ : 0 ≤ ∫ x, f x ^ 2 ∂(geometricMeasure 3 (conformalDouble.{u} n hn)) := integral_nonneg fun _ => sq_nonneg _
  by_cases hT : 0 < T
  · obtain ⟨P, hP, _, hPe, hPg⟩ := grid_fill_primary.{u} n hn hc hc' hb hcmp hf hT
    obtain ⟨G, hG, _, hGe, hGg⟩ := grid_secondary_extension.{u} n hn hc hc' hb hcmp hf
    let F : Option Unit → (Model 3) → ℝ := fun i => i.elim P fun _ => G
    have hF (i) : ContDiff ℝ 1 (F i) := by cases i <;> assumption
    have he (i) {z : (Model 3)} (hz : z ∈ B) (ht : z ∈ ((gridDoubleChart.{u} n hn) (.inl (true, i))).target) :
        F i z = f (((gridDoubleChart.{u} n hn) (.inl (true, i))).symm z) := by
      cases i with
      | none =>
        rw [grid_primary_inv.{u} n hn ht]
        exact hPe z ⟨hz, (grid_primary_safe.{u} n hn ht).1⟩
      | some i =>
        cases i
        exact hGe z hz
    have hE (i) : (∫ z in B, ‖fderiv ℝ (F i) z‖ ^ 2) ≤ 289 * (36 / c.toReal) * energy f + T := by
      cases i with
      | none => exact hPg
      | some i =>
        apply hGg.trans
        have HH := mul_nonneg (show 0 ≤ 36 / c.toReal by positivity) hN
        linarith only [HH, hT]
    refine ⟨fun i => NeckMetric.bumpProduct (F i),
      fun i => ⟨NeckMetric.bumpProduct_contDiff (hF i), NeckMetric.bumpProduct_compact _⟩, ?_, ?_⟩
    · have H (i : Option Unit) :
          (∫ x in ((gridDoubleChart.{u} n hn) (.inl (true, i))).symm '' gridPatch.{u} n hn i, f x ^ 6 ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) ≤
            Q * (∫ z, NeckMetric.bumpProduct (F i) z ^ 6) := by
        have hm : MeasurableSet (gridPatch.{u} n hn i) :=
          measurableSet_closedBall.inter ((gridDoubleChart.{u} n hn) (.inl (true, i))).open_target.measurableSet
        have H := (grid_integral_compare.{u} n hn hc hc' hb hcmp (.inl (true, i)) hm
          inter_subset_right (hi 6) (fun x => by positivity)).2.2
        have hh : (∫ z in gridPatch.{u} n hn i, f (((gridDoubleChart.{u} n hn) (.inl (true, i))).symm z) ^ 6) =
            ∫ z in gridPatch.{u} n hn i, NeckMetric.bumpProduct (F i) z ^ 6 := by
          apply setIntegral_congr_fun hm
          intro z hz
          change f (((gridDoubleChart.{u} n hn) (.inl (true, i))).symm z) ^ 6 = NeckMetric.bumpProduct (F i) z ^ 6
          rw [NeckMetric.bumpProduct_eq _ hz.1, he i (closedBall_subset_closedBall (by norm_num) hz.1) hz.2]
        rw [hh] at H
        have hcomp : HasCompactSupport (fun z => NeckMetric.bumpProduct (F i) z ^ 6) := by
          have heq : Function.support (fun z => NeckMetric.bumpProduct (F i) z ^ 6) =
              Function.support (NeckMetric.bumpProduct (F i)) := by
            ext z
            simp [Function.mem_support]
          change IsCompact (closure _)
          rw [heq]
          exact NeckMetric.bumpProduct_compact (F i)
        exact H.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral
          ((NeckMetric.bumpProduct_contDiff (hF i)).continuous.pow 6 |>.integrable_of_hasCompactSupport hcomp)
          (ae_of_all _ fun x => by positivity)) (by positivity))
      have hm (i : Option Unit) : MeasurableSet (((gridDoubleChart.{u} n hn) (.inl (true, i))).symm '' gridPatch.{u} n hn i) :=
        chart_image_target_measurable _ (measurableSet_closedBall.inter
          ((gridDoubleChart.{u} n hn) (.inl (true, i))).open_target.measurableSet) inter_subset_right
      have hr := (setIntegral_mono_set (hi 6).integrableOn (ae_of_all _ fun x => by positivity)
        (Eventually.of_forall (grid_region_cover.{u} n hn))).trans
        (NeckMetric.setIntegral_le_union_sum (hm none) (hm (some ())) (hi 6) (fun x => by positivity))
      rw [mul_add]
      exact hr.trans (add_le_add (H none) (H (some ())))
    · intro i
      have hL := (grid_integral_compare.{u} n hn hc hc' hb hcmp (.inl (true, i)) hSm (hSt i)
        (hi 2) (fun x => sq_nonneg _)).2.1
      have hh : (∫ z in S, f (((gridDoubleChart.{u} n hn) (.inl (true, i))).symm z) ^ 2) = ∫ z in S, F i z ^ 2 :=
        setIntegral_congr_fun hSm fun z hz => by rw [he i (hS₂ hz) (hSt i hz)]
      rw [hh] at hL
      have hc₀ := ENNReal.toReal_pos hc hc'
      have hh' : (∫ z in S, F i z ^ 2) ≤ T / c.toReal := by
        apply (le_div_iff₀ hc₀).mpr
        rw [mul_comm]
        exact hL.trans ((setIntegral_le_integral (hi 2) (ae_of_all _ fun x => sq_nonneg _)).trans
          (le_add_of_nonneg_right hN))
      calc
        _ ≤ 2 * (∫ z in B, ‖fderiv ℝ (F i) z‖ ^ 2) + M * ∫ z in S, F i z ^ 2 := hcut (hF i)
        _ ≤ 2 * (289 * (36 / c.toReal) * energy f + T) + M * (T / c.toReal) :=
          add_le_add (mul_le_mul_of_nonneg_left (hE i) (by norm_num)) (mul_le_mul_of_nonneg_left hh' hM)
        _ ≤ C * T := by
          dsimp only [C]
          have h := mul_le_mul_of_nonneg_left (show energy f ≤ T from le_add_of_nonneg_left hT₂)
            (show 0 ≤ 289 * (36 / c.toReal) by positivity)
          linarith only [h, show (2 * (289 * (36 / c.toReal) + 1) + M / c.toReal) * T =
            2 * (289 * (36 / c.toReal) * T + T) + M * (T / c.toReal) by ring]
  · have hz : (∫ x, f x ^ 2 ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) = 0 := by dsimp only [T] at hT; linarith only [hT, hN, hT₂]
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg (f x)) (hi 2)).mp hz
    have h0 : ∀ᵐ x ∂(geometricMeasure 3 (conformalDouble.{u} n hn)), f x = 0 := hae.mono fun x hx => eq_zero_of_pow_eq_zero hx
    have h6 : (∫ x, f x ^ 6 ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) = 0 := by
      have hz6 : (fun x => f x ^ 6) =ᵐ[(geometricMeasure 3 (conformalDouble.{u} n hn))] (fun _ => 0) := h0.mono fun x hx => by simp [hx]
      rw [integral_congr_ae hz6, integral_zero]
    refine ⟨fun _ _ => 0, fun _ => ⟨contDiff_const, by
      simp [HasCompactSupport, tsupport, Function.support]⟩, ?_, ?_⟩
    · simp only [zero_pow (by decide : 6 ≠ 0), integral_zero, add_zero, mul_zero]
      exact (setIntegral_le_integral (hi 6) (ae_of_all _ fun x => by positivity)).trans_eq h6
    · intro i
      simp only [show (fun _ : (Model 3) => (0 : ℝ)) = Function.const (Model 3) 0 from rfl, fderiv_const, Pi.zero_apply,
        norm_zero, zero_pow (by decide : 2 ≠ 0)]
      change (∫ _z : (Model 3), (0 : ℝ)) ≤ _
      rw [integral_zero]
      have hC : 0 ≤ C := by
        change 0 ≤ 2 * (289 * (36 / c.toReal) + 1) + M / c.toReal
        positivity
      exact mul_nonneg hC (add_nonneg hT₂ hN)

end
end NeckExample

open OMA.S_mo_75812 Set Metric MeasureTheory Filter Function Bundle Manifold
open scoped Interval Bundle ContDiff ENNReal Manifold NNReal Topology BigOperators

namespace NeckExample
noncomputable section

private def gridVarianceConstant (c b : ℝ≥0∞) : ℝ :=
  let L := (c * volume probeBall).toReal
  let V := (gridVolumeConst b).toReal
  let Q := 6 ^ 3 * b.toReal
  let R := 32 * (11 / 4 : ℝ) ^ 2
  ((6 + 16 * V / L) * Q + 2 * V / radialVolume) * R * (289 * (36 / c.toReal))

private def gridRadialConstant (c : ℝ≥0∞) : ℝ :=
  (36 / c.toReal) / NeckSphere.surface.real univ

private def gridExtensionConstant (c : ℝ≥0∞) (M : ℝ) : ℝ :=
  2 * (289 * (36 / c.toReal) + 1) + M / c.toReal

private def gridSixthConstant (b : ℝ≥0∞) : ℝ := 6 ^ 3 * b.toReal

variable (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin 3 → Fin n)]

local instance : Nonempty (Conf.{u} n hn).seam := (Conf.{u} n hn).seam_nonempty
local instance : MetricSpace (conformalDouble.{u} n hn) := gridLengthMetric.{u} n hn
local instance : MetricSpace (gridSheet.{u} n hn) := gridSheetMetric.{u} n hn
local instance : ChartedSpace (Model 3) (conformalDouble.{u} n hn) := conformalAtlas.{u} n hn
local instance : IsManifold 𝓘(ℝ, Model 3) ∞ (conformalDouble.{u} n hn) := conformalSmooth.{u} n hn
local instance : RiemannianBundle (fun x : conformalDouble.{u} n hn => TangentSpace 𝓘(ℝ, Model 3) x) :=
  ⟨(gridRiemannianMetric.{u} n hn).toRiemannianMetric⟩
local instance : MeasurableSpace (conformalDouble.{u} n hn) := borel _
local instance : BorelSpace (conformalDouble.{u} n hn) := ⟨rfl⟩


variable {c b : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) (hb : b ≠ ⊤)
variable (hcmp : ∀ s : Set (Model 3), MeasurableSet s →
      c * volume s ≤ geometricMeasure 3 (Model 3) s ∧ geometricMeasure 3 (Model 3) s ≤ b * volume s)

include hc hc' hb hcmp

set_option maxHeartbeats 2400000 in
private theorem grid_profiles {K : ℝ} (hKr : 2 * gridRadialConstant c ≤ K)
    (hKv : gridVarianceConstant c b ≤ K)
    {f : (conformalDouble.{u} n hn) → ℝ} (hf : ContMDiff 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) 1 f) :
    Nonempty (Profiles n K (gridRegion.{u} n hn) f) := by
  let f' := f ∘ gridSwap.{u} n hn
  have hf' : ContMDiff 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) 1 f' := hf.comp (gridSwap_smooth.{u} n hn)
  have henergy : energy f' = energy f := gridSwap_energy.{u} n hn hf
  obtain ⟨r, u, g, hr, hg, hu, hw, hs, he⟩ := grid_left_profiles.{u} n hn hc hc' hb hcmp hf
  obtain ⟨r', u', g', hr', hg', hu', hw', hs', he'⟩ := grid_left_profiles.{u} n hn hc hc' hb hcmp hf'
  let idx := (NeckGrid.index n).symm
  have ha : waist n = (NeckGrid.holeRadius n) := one_div _
  have hE : 0 ≤ energy f := integral_nonneg (fun _ => sq_nonneg _)
  have hjoin (j : ((Fin 3 → Fin n))) : u j (NeckGrid.holeRadius n) = u' j (NeckGrid.holeRadius n) := by
    rw [hw j, hw' j]
    unfold NeckSphere.mean
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change f (gridLift.{u} n hn (NeckGrid.position j + (NeckGrid.holeRadius n) • (z : (Model 3)))) =
      f (gridSwap.{u} n hn (gridLift.{u} n hn (NeckGrid.position j + (NeckGrid.holeRadius n) • (z : (Model 3)))))
    have hz : ‖NeckGrid.position j + (NeckGrid.holeRadius n) • (z : (Model 3)) - NeckGrid.position j‖ = (NeckGrid.holeRadius n) := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (sample_radii hn).1, NeckSphere.norm_sphere, mul_one]
    exact congrArg f (gridSwap_waist.{u} n hn j hz).symm
  have hsum (w : ((Fin 3 → Fin n)) → ℝ) : (∑ i, w (idx i)) = ∑ j, w j := idx.sum_comp w
  refine ⟨{
    endpoint := fun s i => if s then r (idx i) else r' (idx i)
    profile := fun s i => if s then u (idx i) else u' (idx i)
    slope := fun s i => if s then g (idx i) else g' (idx i)
    endpoint_ge := ?_
    slope_cont := ?_
    slope_deriv := ?_
    at_waist := ?_
    radial_energy_bound := ?_
    side_variance := ?_ }⟩
  · intro s i
    cases s
    · exact ha.trans_le (hr' _)
    · exact ha.trans_le (hr _)
  · intro s i
    cases s
    · exact (hg' _).continuousOn
    · exact (hg _).continuousOn
  · intro s i t _
    cases s
    · exact hu' _ _
    · exact hu _ _
  · intro i
    change u (idx i) (waist n) = u' (idx i) (waist n)
    rw [ha]
    exact hjoin (idx i)
  · change (∑ i, ((∫ t in waist n..r (idx i), t ^ 2 * g (idx i) t ^ 2) +
      (∫ t in waist n..r' (idx i), t ^ 2 * g' (idx i) t ^ 2))) ≤ K * energy f
    rw [ha]
    rw [Finset.sum_add_distrib]
    rw [hsum (fun j => ∫ t in (NeckGrid.holeRadius n)..r j, t ^ 2 * g j t ^ 2),
      hsum (fun j => ∫ t in (NeckGrid.holeRadius n)..r' j, t ^ 2 * g' j t ^ 2)]
    rw [henergy] at he'
    exact (add_le_add he he').trans (by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ hE
      change gridRadialConstant c + gridRadialConstant c ≤ K
      rw [← two_mul]
      exact hKr)
  · intro s
    cases s
    · change (∫ x in (gridRegion.{u} n hn)ᶜ,
          (f x - sampleMean (fun i => u' (idx i) (r' (idx i)))) ^ 2 ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) ≤ K * energy f
      rw [sampleMean, hsum (fun j => u' j (r' j)), hs', gridSwap_side_integral.{u} n hn]
      have h := grid_side_variance.{u} n hn hc hc' hb hcmp hf'
      change _ ≤ gridVarianceConstant c b * energy f' at h
      rw [henergy] at h
      exact h.trans (mul_le_mul_of_nonneg_right hKv hE)
    · change (∫ x in gridRegion.{u} n hn,
          (f x - sampleMean (fun i => u (idx i) (r (idx i)))) ^ 2 ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) ≤ K * energy f
      rw [sampleMean, hsum (fun j => u j (r j)), hs]
      have h := grid_side_variance.{u} n hn hc hc' hb hcmp hf
      exact h.trans (mul_le_mul_of_nonneg_right hKv hE)

set_option maxHeartbeats 1500000 in
private theorem grid_extensions {K M : ℝ} (hM : 0 ≤ M)
    (hcut : ∀ {F : (Model 3) → ℝ}, ContDiff ℝ 1 F →
      (∫ z, ‖fderiv ℝ (NeckMetric.bumpProduct F) z‖ ^ 2) ≤
        2 * (∫ z in NeckMetric.core, ‖fderiv ℝ F z‖ ^ 2) +
          M * ∫ z in NeckMetric.shell, F z ^ 2)
    (hKq : gridSixthConstant b ≤ K) (hKe : gridExtensionConstant c M ≤ K)
    (s : Bool) {f : (conformalDouble.{u} n hn) → ℝ} (hf : ContMDiff 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) 1 f) :
    SobolevExtensions (geometricMeasure 3 (conformalDouble.{u} n hn)) K ((∫ x, f x ^ 2 ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) + energy f) (side (gridRegion.{u} n hn) s) f := by
  let T (g : (conformalDouble.{u} n hn) → ℝ) := (∫ x, g x ^ 2 ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) + energy g
  have hT : 0 ≤ T f := add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
    (integral_nonneg (fun _ => sq_nonneg _))
  have hleft (g : (conformalDouble.{u} n hn) → ℝ) (hg : ContMDiff 𝓘(ℝ, (Model 3)) 𝓘(ℝ, ℝ) 1 g) (ht : T g = T f) :
      SobolevExtensions (geometricMeasure 3 (conformalDouble.{u} n hn)) K (T f) (gridRegion.{u} n hn) g := by
    obtain ⟨F, hF, h6, h2⟩ := grid_left_extension_pair.{u} n hn hc hc' hb hcmp hg hM hcut
    refine ⟨F, hF, h6.trans (mul_le_mul_of_nonneg_right hKq ?_), fun i => ?_⟩
    · exact add_nonneg (integral_nonneg (fun _ => by positivity)) (integral_nonneg (fun _ => by positivity))
    · have h := h2 i
      change _ ≤ gridExtensionConstant c M * T g at h
      rw [ht] at h
      exact h.trans (mul_le_mul_of_nonneg_right hKe hT)
  cases s
  · let sw := gridSwap.{u} n hn
    have hsw := gridSwap_involutive.{u} n hn
    have hi : Isometry sw := gridLength_swap_isometry.{u} n hn
    let e : (conformalDouble.{u} n hn) ≃ₜ (conformalDouble.{u} n hn) := ⟨⟨sw, sw, hsw, hsw⟩, hi.continuous, hi.continuous⟩
    have hL2 : (∫ x, f (sw x) ^ 2 ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) = ∫ x, f x ^ 2 ∂(geometricMeasure 3 (conformalDouble.{u} n hn)) :=
      (gridSwap_measurePreserving.{u} n hn).integral_comp e.measurableEmbedding (fun x => f x ^ 2)
    have ht : T (f ∘ sw) = T f :=
      congrArg₂ (· + ·) hL2 (gridSwap_energy.{u} n hn hf)
    obtain ⟨F, hF, h6, h2⟩ := hleft (f ∘ sw) (hf.comp (gridSwap_smooth.{u} n hn)) ht
    refine ⟨F, hF, ?_, h2⟩
    change (∫ x in (gridRegion.{u} n hn)ᶜ, f x ^ 6 ∂(geometricMeasure 3 (conformalDouble.{u} n hn))) ≤ _
    rw [gridSwap_side_integral.{u} n hn]
    exact h6
  · exact hleft f hf rfl

end
end NeckExample

private structure SheetModel (n : ℕ) (K : ℝ) (X : Type u)
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] [ChartedSpace (Model 3) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model 3) x)] where
  Y : Type u
  metric : MetricSpace Y
  compact : letI := metric; CompactSpace Y
  measurable : MeasurableSpace Y
  borelSpace : letI := metric; letI := measurable; BorelSpace Y
  seam : Set Y
  seam_nonempty : Nonempty seam
  seam_closed : letI := metric; IsClosed seam
  interior_connected : letI := metric; IsConnected seamᶜ
  identify : letI := metric; letI := seam_nonempty; NeckDouble.Double seam ≃ᵢ X
  finite_volume : letI := metric; letI := measurable; letI := borelSpace
    geometricMeasure 3 Y univ < ⊤
  volume_le : letI := metric; letI := measurable; letI := borelSpace
    (geometricMeasure 3 Y).real univ ≤ K / 2
  interior_volume_ge : letI := metric; letI := measurable; letI := borelSpace
    K⁻¹ ≤ (geometricMeasure 3 Y).real seamᶜ
  seam_area : letI := metric; letI := measurable; letI := borelSpace
    geometricMeasure 2 Y seam ≤ ENNReal.ofReal (K / (n : ℝ) ^ 3)
  balls : letI := metric; letI := measurable; letI := borelSpace
    ∀ (y : Y) (r : ℝ), 0 < r → r < 1 →
      K⁻¹ * r ^ 3 ≤ (geometricMeasure 3 Y).real (Metric.ball y r) ∧
      (geometricMeasure 3 Y).real (Metric.ball y r) ≤ K / 2 * r ^ 3
  gradient_integrable (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) 1 f) :
    Integrable (gradSq3 f) (geometricMeasure 3 X)
  extension (s : Bool) (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) 1 f) :
    letI := metric; letI := seam_nonempty
    SobolevExtensions (geometricMeasure 3 X) K ((∫ x, f x ^ 2 ∂geometricMeasure 3 X) + energy f)
      (side (identify '' NeckDouble.region seam) s) f
  profiles (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) 1 f) :
    letI := metric; letI := seam_nonempty
    Nonempty (Profiles n K (identify '' NeckDouble.region seam) f)

private noncomputable def SheetModel.toNeckGeometry {X : Type u}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] [ChartedSpace (Model 3) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model 3) x)]
    {n : ℕ} {K : ℝ} (P : SheetModel n K X) : NeckGeometry n K X := by
  letI := P.metric
  letI := P.compact
  letI := P.measurable
  letI := P.borelSpace
  letI := P.seam_nonempty
  let S := P.seam
  let e : NeckDouble.Double S ≃ᵢ X := P.identify
  let μ := geometricMeasure 3 X
  let ν := geometricMeasure 3 P.Y
  let Ω := e '' NeckDouble.region S
  have hregion : μ Ω = ν Sᶜ := by
    change μ (e '' NeckDouble.region S) = _
    rw [NeckDouble.geometricMeasure_isometry e.isometry, NeckDouble.region_measure S P.seam_closed]
  have htotal : μ univ = ν Sᶜ + ν univ := by
    have himage : e '' univ = (univ : Set X) := by
      rw [image_univ]
      exact range_eq_univ.mpr e.surjective
    rw [← himage, NeckDouble.geometricMeasure_isometry e.isometry, NeckDouble.total_measure S P.seam_closed]
  have hfinite : ν univ < ⊤ := P.finite_volume
  have hcomp : ν Sᶜ ≤ ν univ := measure_mono (subset_univ _)
  have hcomp_fin := hcomp.trans_lt hfinite
  have htotal_fin : μ univ < ⊤ := by
    rw [htotal]
    exact ENNReal.add_lt_top.mpr ⟨hcomp_fin, hfinite⟩
  have hregion_real : μ.real Ω = ν.real Sᶜ := congrArg ENNReal.toReal hregion
  have htotal_real : μ.real univ = ν.real Sᶜ + ν.real univ := by
    change (μ univ).toReal = _
    rw [htotal, ENNReal.toReal_add hcomp_fin.ne hfinite.ne]
    rfl
  have hcomp_real : ν.real Sᶜ ≤ ν.real univ := ENNReal.toReal_mono hfinite.ne hcomp
  have hYvol : ν.real univ ≤ K / 2 := P.volume_le
  refine
    { region := Ω
      region_open := e.toHomeomorph.isOpenMap _ (NeckDouble.region_open S)
      region_connected := (NeckDouble.region_connected S P.seam_closed P.interior_connected).image
        _ e.continuous.continuousOn
      finite_volume := htotal_fin
      total_volume_le := by change μ.real univ ≤ K; linarith only [htotal_real, hcomp_real, hYvol]
      region_volume_ge := by rw [hregion_real]; exact P.interior_volume_ge
      region_volume_le := by linarith only [hregion_real, htotal_real, hcomp_real]
      seam_area := ?_
      balls := ?_
      gradient_integrable := P.gradient_integrable
      extension := P.extension
      profiles := P.profiles }
  · have hfrontier : frontier Ω = e '' frontier (NeckDouble.region S) := by
      exact (e.toHomeomorph.image_frontier _).symm
    rw [hfrontier, NeckDouble.geometricMeasure_isometry e.isometry]
    exact (NeckDouble.area_frontier S P.seam_closed 2).trans P.seam_area
  · intro x r hr hr'
    obtain ⟨z, rfl⟩ := e.surjective x
    have hball : Metric.eball (e z) (ENNReal.ofReal r) = e '' Metric.ball z r := by
      rw [← Metric.eball_ofReal, e.image_eball]
    have heq : μ.real (Metric.eball (e z) (ENNReal.ofReal r)) =
        (geometricMeasure 3 (NeckDouble.Double S)).real (Metric.ball z r) := by
      unfold Measure.real
      rw [hball, NeckDouble.geometricMeasure_isometry e.isometry]
    obtain ⟨y, hlow, hupp⟩ := NeckDouble.ball_measure S 3 z r
    obtain ⟨h₁, h₂⟩ := P.balls y r hr hr'
    have hfin₁ : ν (Metric.ball y r) < ⊤ :=
      (measure_mono (subset_univ _)).trans_lt hfinite
    have hfin₂ : geometricMeasure 3 (NeckDouble.Double S) (Metric.ball z r) < ⊤ := by
      refine hupp.trans_lt ?_
      exact ENNReal.mul_lt_top (by norm_num) hfin₁
    rw [heq]
    refine ⟨h₁.trans (ENNReal.toReal_mono hfin₂.ne hlow), ?_⟩
    have hupper := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin₁.ne) hupp
    rw [ENNReal.toReal_mul] at hupper
    norm_num at hupper
    change _ ≤ 2 * ν.real (Metric.ball y r) at hupper
    have h₂' : ν.real (Metric.ball y r) ≤ K / 2 * r ^ 3 := h₂
    refine hupper.trans ?_
    convert mul_le_mul_of_nonneg_left h₂' (by norm_num : 0 ≤ (2 : ℝ)) using 1
    ring

open NeckExample in
set_option maxHeartbeats 2500000 in
private theorem neck_construction :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (X : Type u) (e : EMetricSpace X) (hc : @CompactSpace X e.toUniformSpace.toTopologicalSpace)
        (hs : @SecondCountableTopology X e.toUniformSpace.toTopologicalSpace)
        (chart : @ChartedSpace (Model 3) _ X e.toUniformSpace.toTopologicalSpace),
        letI : EMetricSpace X := e
        letI : ChartedSpace (Model 3) X := chart
        ∃ (smooth : IsManifold 𝓘(ℝ, Model 3) ∞ X)
          (g : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model 3) x)),
          letI : IsManifold 𝓘(ℝ, Model 3) ∞ X := smooth
          letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model 3) x) := g
          ∃ (gs : IsContMDiffRiemannianBundle 𝓘(ℝ, Model 3) ∞ (Model 3)
              (fun x : X => TangentSpace 𝓘(ℝ, Model 3) x))
            (gr : IsRiemannianManifold 𝓘(ℝ, Model 3) X)
            (meas : MeasurableSpace X),
            letI : MeasurableSpace X := meas
            ∃ (bor : BorelSpace X),
              letI : BorelSpace X := bor
              Nonempty (SheetModel n K X) := by
  obtain ⟨K₀, hK₀, hgeometry⟩ := grid_quantitative_geometry.{u}
  obtain ⟨c, b, hc, hb, hcompare⟩ := NeckMetric.geometricMeasure_euclidean_compare 3
  let a := min c 1
  have ha : 0 < a := lt_min hc zero_lt_one
  have ha' : a ≠ ⊤ := ((min_le_right c 1).trans_lt ENNReal.one_lt_top).ne
  have hcmp (s : Set (Model 3)) (hs : MeasurableSet s) :
      a * volume s ≤ geometricMeasure 3 (Model 3) s ∧
        geometricMeasure 3 (Model 3) s ≤ b * volume s :=
    ⟨(mul_le_mul_left (min_le_left c 1) _).trans (hcompare s hs).1, (hcompare s hs).2⟩
  obtain ⟨M, hM, hcut⟩ := NeckMetric.bumpProduct_energy
  let K := max K₀ (max (gridSixthConstant b) (max (gridExtensionConstant a M)
    (max (2 * gridRadialConstant a) (gridVarianceConstant a b))))
  have hK₀K : K₀ ≤ K := le_max_left _ _
  have hK : 1 ≤ K := hK₀.trans hK₀K
  have hKq : gridSixthConstant b ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKe : gridExtensionConstant a M ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKr : 2 * gridRadialConstant a ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hKv : gridVarianceConstant a b ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hKi : K⁻¹ ≤ K₀⁻¹ := inv_anti₀ (zero_lt_one.trans_le hK₀) hK₀K
  refine ⟨K, hK, ?_⟩
  intro n hn
  letI : Nonempty (Fin 3 → Fin n) := ⟨fun _ => ⟨0, by omega⟩⟩
  let X := conformalDouble.{u} n hn
  let Y := gridSheet.{u} n hn
  let S := gridSeam.{u} n hn
  letI := (Conf.{u} n hn).seam_nonempty
  letI : MetricSpace X := gridLengthMetric.{u} n hn
  letI : MetricSpace Y := gridSheetMetric.{u} n hn
  letI : CompactSpace X :=
    inferInstanceAs (CompactSpace (NeckDouble.Double (Conf.{u} n hn).seam))
  letI : ChartedSpace (Model 3) X := conformalAtlas.{u} n hn
  letI : IsManifold 𝓘(ℝ, Model 3) ∞ X := conformalSmooth.{u} n hn
  let G := gridRiemannianMetric.{u} n hn
  letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model 3) x) := ⟨G.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, Model 3) ∞ (Model 3)
      (fun x : X => TangentSpace 𝓘(ℝ, Model 3) x) := ⟨G.inner, G.contMDiff, fun _ _ _ => rfl⟩
  letI : IsRiemannianManifold 𝓘(ℝ, Model 3) X := gridLengthRiemannian.{u} n hn
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  have geom := hgeometry n hn
  have νfinite : geometricMeasure 3 Y univ < ⊤ := geom.finite_volume
  have νvol : (geometricMeasure 3 Y).real univ ≤ K / 2 := by
    exact geom.volume_le.trans (div_le_div_of_nonneg_right hK₀K (by norm_num))
  have νint : K⁻¹ ≤ (geometricMeasure 3 Y).real Sᶜ := hKi.trans geom.interior_volume_ge
  have νarea : geometricMeasure 2 Y S ≤ ENNReal.ofReal (K / (n : ℝ) ^ 3) :=
    geom.seam_area.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hK₀K (by positivity)))
  have νballs (y : Y) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
      K⁻¹ * r ^ 3 ≤ (geometricMeasure 3 Y).real (Metric.ball y r) ∧
      (geometricMeasure 3 Y).real (Metric.ball y r) ≤ K / 2 * r ^ 3 := by
    obtain ⟨hlo, hhi⟩ := geom.balls y r hr hr'
    exact ⟨(mul_le_mul_of_nonneg_right hKi (pow_nonneg hr.le _)).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK₀K (by norm_num)) (pow_nonneg hr.le _))⟩
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  exact
    { Y := Y
      metric := gridSheetMetric.{u} n hn
      compact := gridSheetCompact.{u} n hn
      measurable := borel Y
      borelSpace := ⟨rfl⟩
      seam := S
      seam_nonempty := inferInstance
      seam_closed := gridSeam_closed.{u} n hn
      interior_connected := gridSeam_compl_connected.{u} n hn
      identify := gridIdentify.{u} n hn
      finite_volume := νfinite
      volume_le := νvol
      interior_volume_ge := νint
      seam_area := νarea
      balls := νballs
      gradient_integrable := fun _ hf => grid_gradSq_integrable.{u} n hn hf
      extension := fun s _ hf => grid_extensions.{u} n hn ha.ne' ha' hb.ne hcmp hM hcut hKq hKe s hf
      profiles := fun _ hf => grid_profiles.{u} n hn ha.ne' ha' hb.ne hcmp hKr hKv hf }

section
variable {X : Type*} [EMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (Model 3) X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model 3) x)]
  {n : ℕ} {K : ℝ}

private theorem side_sixth (D : NeckGeometry n K X) (hK : 1 ≤ K) (s : Bool)
    (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) 1 f) :
    (∫ x in side D.region s, f x ^ 6 ∂geometricMeasure 3 X) ≤
      2 * (euclideanSobolevConstant * K ^ 2 * ((∫ x, f x ^ 2 ∂geometricMeasure 3 X) + energy f)) ^ 3 := by
  obtain ⟨F, hF, h6, h2⟩ := D.extension s f hf
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  let T := (∫ x, f x ^ 2 ∂geometricMeasure 3 X) + energy f
  have hT : 0 ≤ T := add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)
  let B := euclideanSobolevConstant * (K * T)
  have hB : 0 ≤ B := mul_nonneg euclideanSobolevConstant_nonneg (mul_nonneg hK0 hT)
  have hc (i : Option Unit) : (∫ x, F i x ^ 6) ≤ B ^ 3 := by
    have hF6 : 0 ≤ ∫ x, F i x ^ 6 := integral_nonneg fun _ =>
      Even.pow_nonneg (by decide : Even 6) _
    have hr : (∫ x, F i x ^ 6) ^ ((3 : ℝ)⁻¹) ≤ B :=
      (euclidean_sobolev (F i) (hF i).1 (hF i).2).trans
        (mul_le_mul_of_nonneg_left (h2 i) euclideanSobolevConstant_nonneg)
    simpa only [Real.rpow_ofNat] using
      (Real.rpow_inv_le_iff_of_pos hF6 hB (by norm_num : 0 < (3 : ℝ))).1 hr
  refine h6.trans ((mul_le_mul_of_nonneg_left (add_le_add (hc none) (hc (some ()))) hK0).trans ?_)
  rw [← two_mul]
  calc
    K * (2 * B ^ 3) ≤ K ^ 3 * (2 * B ^ 3) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by decide)) (by positivity)
    _ = _ := by dsimp only [B, T]; ring

private theorem geometry_sobolev (D : NeckGeometry n K X) (hK : 1 ≤ K)
    (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) 1 f) :
    (∫ x, f x ^ 6 ∂geometricMeasure 3 X) ^ ((3 : ℝ)⁻¹) ≤
      (2 * (euclideanSobolevConstant * K ^ 2)) * (∫ x, f x ^ 2 + gradSq3 f x ∂geometricMeasure 3 X) := by
  let μ := geometricMeasure 3 X
  letI : IsFiniteMeasure μ := ⟨D.finite_volume⟩
  have hi : Integrable (fun x => f x ^ 6) μ :=
    (hf.continuous.pow 6).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hf2 : Integrable (fun x => f x ^ 2) μ :=
    (hf.continuous.pow 2).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have heq : (∫ x, f x ^ 2 + gradSq3 f x ∂μ) =
      (∫ x, f x ^ 2 ∂μ) + energy f := integral_add hf2 (D.gradient_integrable f hf)
  rw [heq]
  let A := (euclideanSobolevConstant * K ^ 2) * ((∫ x, f x ^ 2 ∂μ) + energy f)
  have hA : 0 ≤ A :=
    mul_nonneg (mul_nonneg euclideanSobolevConstant_nonneg (sq_nonneg K)) (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _))
  have hA' : 0 ≤ 2 * A := mul_nonneg (by norm_num) hA
  have hI : 0 ≤ ∫ x, f x ^ 6 ∂μ :=
    integral_nonneg (fun _ => Even.pow_nonneg (by decide : Even 6) _)
  have hparts : (∫ x, f x ^ 6 ∂μ) ≤ 4 * A ^ 3 := by
    have h₁ : (∫ x in D.region, f x ^ 6 ∂μ) ≤ 2 * A ^ 3 := side_sixth D hK true f hf
    have h₂ : (∫ x in D.regionᶜ, f x ^ 6 ∂μ) ≤ 2 * A ^ 3 := side_sixth D hK false f hf
    rw [← integral_add_compl D.region_open.measurableSet hi]
    linarith only [h₁, h₂]
  have hcube : (∫ x, f x ^ 6 ∂μ) ≤ (2 * A) ^ 3 := by
    refine hparts.trans ?_
    rw [mul_pow]
    norm_num
    linarith only [pow_nonneg hA 3]
  have hroot := (Real.rpow_inv_le_iff_of_pos hI hA' (by norm_num : 0 < (3 : ℝ))).2
    (by simpa only [Real.rpow_ofNat] using hcube)
  simpa only [A, mul_assoc] using hroot

private theorem geometry_poincare (D : NeckGeometry n K X) (hK : 0 < K)
    (hn : 0 < n) (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) 1 f) :
    (∫ x, f x ^ 2 ∂geometricMeasure 3 X) ≤
      (3 * K + 256 * K ^ 2) *
        (energy f + (∫ x, f x ∂geometricMeasure 3 X) ^ 2) := by
  let μ := geometricMeasure 3 X
  letI : IsFiniteMeasure μ := ⟨D.finite_volume⟩
  let V := μ.real univ
  have hVlower : K⁻¹ ≤ V := by
    have h₁ := D.region_volume_ge
    have h₂ := D.region_volume_le
    have h₃ : 0 ≤ V := ENNReal.toReal_nonneg
    change _ ≤ V / 2 at h₂
    linarith only [h₁, h₂, h₃]
  have hV : 0 < V := (inv_pos.mpr hK).trans_le hVlower
  have hf1 : Integrable f μ :=
    hf.continuous.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hf2 : Integrable (fun x => f x ^ 2) μ :=
    (hf.continuous.pow 2).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  obtain ⟨P⟩ := D.profiles f hf
  let a (s : Bool) := sampleMean (fun i => P.profile s i (P.endpoint s i))
  have hdiff : (a true - a false) ^ 2 ≤ 128 * (K * energy f) := by
    refine (profile_means hn (P.profile true) (P.profile false) (P.slope true)
      (P.slope false) (P.endpoint true) (P.endpoint false) (P.endpoint_ge true)
      (P.endpoint_ge false) (P.slope_deriv true) (P.slope_deriv false)
      (P.slope_cont true) (P.slope_cont false) P.at_waist).trans ?_
    exact mul_le_mul_of_nonneg_left P.radial_energy_bound (by norm_num)
  have hpos : 0 ≤ energy f := integral_nonneg fun _ => sq_nonneg _
  have hInt (c : ℝ) : Integrable (fun x => (f x - c) ^ 2) μ :=
    ((hf.continuous.sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have h₁ : (∫ x in D.region, (f x - a true) ^ 2 ∂μ) ≤ K * energy f :=
    P.side_variance true
  have h₂ : (∫ x in D.regionᶜ, (f x - a false) ^ 2 ∂μ) ≤ K * energy f :=
    P.side_variance false
  have hvol : μ.real D.region ≤ K := by
    have ht := D.total_volume_le
    have hs := D.region_volume_le
    change V ≤ K at ht
    change μ.real D.region ≤ V / 2 at hs
    linarith only [hs, ht, hV.le]
  have hs : (∫ x in D.region, (f x - a false) ^ 2 ∂μ) ≤
      (2 * K + 256 * K ^ 2) * energy f := by
    calc
      _ ≤ ∫ x in D.region, 2 * (f x - a true) ^ 2 + 2 * (a true - a false) ^ 2 ∂μ := by
        apply integral_mono (hInt _).integrableOn ((hInt _).integrableOn.const_mul _ |>.add
          (integrable_const _))
        intro x
        change (f x - a false) ^ 2 ≤ 2 * (f x - a true) ^ 2 + 2 * (a true - a false) ^ 2
        nlinarith only [sq_nonneg ((f x - a true) - (a true - a false))]
      _ = 2 * (∫ x in D.region, (f x - a true) ^ 2 ∂μ) +
          μ.real D.region * (2 * (a true - a false) ^ 2) := by
        rw [integral_add ((hInt _).integrableOn.const_mul _) (integrable_const _),
          integral_const_mul, setIntegral_const, smul_eq_mul]
      _ ≤ 2 * (K * energy f) + K * (2 * (128 * (K * energy f))) := by
        apply add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
        exact mul_le_mul hvol (mul_le_mul_of_nonneg_left hdiff (by norm_num))
          (mul_nonneg (by norm_num) (sq_nonneg _)) hK.le
      _ = _ := by ring
  have hcenter : (∫ x, (f x - a false) ^ 2 ∂μ) ≤
      (3 * K + 256 * K ^ 2) * energy f := by
    rw [← integral_add_compl D.region_open.measurableSet (hInt _)]
    nlinarith only [hs, h₂]
  have hIV : V⁻¹ ≤ K := by
    apply inv_le_of_inv_le₀ hK
    exact hVlower
  have hmean : (∫ x, f x ∂μ) ^ 2 / V ≤ K * (∫ x, f x ∂μ) ^ 2 := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hIV (sq_nonneg _)
  calc
    _ ≤ (∫ x, (f x - a false) ^ 2 ∂μ) + (∫ x, f x ∂μ) ^ 2 / V :=
      integral_sq_le_centered hV hf1 hf2 _
    _ ≤ (3 * K + 256 * K ^ 2) * energy f + K * (∫ x, f x ∂μ) ^ 2 :=
      add_le_add hcenter hmean
    _ ≤ _ := by
      rw [mul_add]
      have hcoef : K ≤ 3 * K + 256 * K ^ 2 := by
        exact (by linarith only [hK.le] : K ≤ 3 * K).trans
          (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg K)))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75812.main) := by
  intro claim
  obtain ⟨K, hK, hmodel⟩ := neck_construction
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨I, hI, hi⟩ := claim 3 (by decide) K⁻¹ (2 * (euclideanSobolevConstant * K ^ 2)) (3 * K + 256 * K ^ 2)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (K ^ 5 / I))
  have hn₂ : 2 ≤ n := by
    exact_mod_cast (le_of_lt ((le_max_left (2 : ℝ) (K ^ 5 / I)).trans_lt hn))
  have hnpos : 0 < n := by omega
  obtain ⟨X, e, hc, hs, chart, smooth, g, gs, gr, meas, bor, ⟨P⟩⟩ := hmodel n hn₂
  letI : EMetricSpace X := e
  letI : CompactSpace X := hc
  letI : SecondCountableTopology X := hs
  letI : ChartedSpace (Model 3) X := chart
  letI : IsManifold 𝓘(ℝ, Model 3) ∞ X := smooth
  letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model 3) x) := g
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, Model 3) ∞ (Model 3)
    (fun x : X => TangentSpace 𝓘(ℝ, Model 3) x) := gs
  letI : IsRiemannianManifold 𝓘(ℝ, Model 3) X := gr
  letI : MeasurableSpace X := meas
  letI : BorelSpace X := bor
  let D := P.toNeckGeometry
  have hb : ENNReal.ofReal I ≤
      (geometricMeasure 2 X (frontier D.region)) ^ 3 /
        (ENNReal.ofReal ((geometricMeasure 3 X).real D.region)) ^ 2 := by
    refine @hi X e hc hs chart smooth g gs gr meas bor ?_ ?_ ?_ D.region D.region_open D.region_connected D.region_volume_le
    · intro x r hr hr'
      simpa only [inv_inv, Measure.real] using D.balls x r hr hr'
    · intro f hf
      have h6 (x : X) : |f x| ^ (6 : ℝ) = f x ^ 6 := by
        rw [Real.rpow_ofNat]
        exact Even.pow_abs (by decide : Even 6) _
      norm_num only [Nat.cast_ofNat, show (2 * 3 / (3 - 2) : ℝ) = 6 by norm_num,
        show ((3 - 2) / 3 : ℝ) = 3⁻¹ by norm_num, h6, sq_abs]
      simpa only [gradSq3, one_div] using geometry_sobolev D hK f hf
    · intro f hf
      simpa only [sq_abs, energy, gradSq3] using geometry_poincare D hKpos hnpos f hf
  have hnreal : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hdiv : (geometricMeasure 2 X (frontier D.region)) ^ 3 /
        (ENNReal.ofReal ((geometricMeasure 3 X).real D.region)) ^ 2 ≤
      (ENNReal.ofReal (K / (n : ℝ) ^ 3)) ^ 3 / (ENNReal.ofReal K⁻¹) ^ 2 := by
    exact ENNReal.div_le_div (pow_le_pow_left' D.seam_area 3)
      (pow_le_pow_left' (ENNReal.ofReal_le_ofReal D.region_volume_ge) 2)
  have hre : (ENNReal.ofReal (K / (n : ℝ) ^ 3)) ^ 3 / (ENNReal.ofReal K⁻¹) ^ 2 =
      ENNReal.ofReal (K ^ 5 / (n : ℝ) ^ 9) := by
    rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ K / (n : ℝ) ^ 3),
      ← ENNReal.ofReal_pow (by positivity : 0 ≤ K⁻¹),
      ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos (inv_pos.mpr hKpos))]
    congr 1
    field_simp
    <;> ring
  have hn' : K ^ 5 / I < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn9 : (n : ℝ) ≤ (n : ℝ) ^ 9 := le_self_pow₀ hn1 (by decide)
  have hlt : K ^ 5 / (n : ℝ) ^ 9 < I := by
    apply (div_lt_iff₀ (pow_pos hnreal _)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hI).mp (hn'.trans_le hn9)
  exact (not_lt_of_ge (hb.trans (hdiv.trans_eq hre))) ((ENNReal.ofReal_lt_ofReal_iff hI).mpr hlt)
