import OMAStatements.S_mo_223382
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Martingale.Upcrossing
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Proof of `mo-223382`

We prove that every sequence `(X n)` of càdlàg martingales on `[0, 1]` sharing common
one-dimensional marginal distributions `μ t` admits a subsequence converging in all
finite-dimensional distributions to a càdlàg martingale `X'` with the same marginals.

Outline:
1. Using the strictly convex test function `φ(x) = √(1 + x²)` and the algebraic identity
   `φ(y) - φ(x) - φ'(x)(y - x) = (y - x)² / (√(1+x²) (√(1+x²)√(1+y²) + 1 + xy))`,
   prove uniform-in-`n` right-continuity in probability of `(X n)` from the right-continuity
   of `t ↦ ∫ φ d(μ t)`.
2. Push forward `(X n)` restricted to `Q = [0, 1] ∩ ℚ` to a tight sequence of probability
   measures on the Polish space `Q → ℝ`; extract a weakly convergent subsequence `ν ∘ φ → ν`
   via Prokhorov's theorem and the Lévy–Prokhorov metrization theorem.
3. Show the canonical coordinate process `Y` on `(Q → ℝ, ν)` is a martingale on `Q`, and
   deduce almost sure boundedness and finite rational upcrossings along `Q` from Doob's
   maximal and upcrossing inequalities on finite exhaustions of `Q`.
4. Regularize `Y` deterministically via right limits along `Q` to obtain a càdlàg process
   `X'` on `[0, 1]` satisfying `X' q =ᵐ[ν] Y q` for all `q ∈ Q`.
5. Upgrade finite-dimensional weak convergence from `Q` to all of `[0, 1]` using the uniform
   right-continuity in probability from Step 1, and deduce that `X'` is a càdlàg martingale
   with marginals `μ`.
-/

namespace OMA.P_mo_223382

open OMA.S_mo_223382 MeasureTheory Filter Topology

private abbrev Time := Set.Icc (0 : ℝ) 1
private abbrev Q := Set.Icc (0 : ℚ) 1

private def qToTime (q : Q) : Time :=
  ⟨(q.1 : ℝ), by exact_mod_cast q.2.1, by exact_mod_cast q.2.2⟩

private lemma qToTime_strictMono : StrictMono qToTime := by
  intro a b hab
  exact (Rat.cast_lt (K := ℝ)).mpr hab

private def tOne : Time := ⟨1, zero_le_one, le_rfl⟩
private def qOne : Q := ⟨1, zero_le_one, le_rfl⟩

private noncomputable def mkProb {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (hμ : IsProbabilityMeasure μ) : ProbabilityMeasure α := ⟨μ, hμ⟩

/-! ### Section 1: Strict convexity, uniform integrability, and uniform right-continuity -/

section StrictConvexity

private noncomputable def phi (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2)
private noncomputable def phiDeriv (x : ℝ) : ℝ := x / Real.sqrt (1 + x ^ 2)

private lemma sqrt_one_add_sq_pos (x : ℝ) : 0 < Real.sqrt (1 + x ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := Real.sqrt_nonneg _

private lemma phi_le_one_add_abs (x : ℝ) : phi x ≤ 1 + |x| := by
  unfold phi
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs x, abs_nonneg x]

private lemma phi_continuous : Continuous phi :=
  Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))

private lemma phiDeriv_continuous : Continuous phiDeriv :=
  continuous_id.div phi_continuous (fun x => (sqrt_one_add_sq_pos x).ne')

private lemma abs_phiDeriv_le_one (x : ℝ) : |phiDeriv x| ≤ 1 := by
  unfold phiDeriv
  rw [abs_div, abs_of_pos (sqrt_one_add_sq_pos x), div_le_one (sqrt_one_add_sq_pos x)]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma cauchy_schwarz_one_add (x y : ℝ) :
    |1 + x * y| ≤ Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) := by
  have h1 : 0 ≤ Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) := by positivity
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x - y)])

private lemma phi_bregman_nonneg (x y : ℝ) :
    0 ≤ phi y - phi x - phiDeriv x * (y - x) := by
  have hx : 0 < Real.sqrt (1 + x ^ 2) := sqrt_one_add_sq_pos x
  have hcs := cauchy_schwarz_one_add x y
  have hle : 1 + x * y ≤ Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) :=
    (le_abs_self _).trans hcs
  have hnum : (phi y - phi x - phiDeriv x * (y - x)) * Real.sqrt (1 + x ^ 2) =
      Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) - (1 + x * y) := by
    unfold phi phiDeriv
    have hsq : Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) = 1 + x ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    field_simp [hx.ne']
    nlinarith
  nlinarith

private lemma phi_bregman_lower_bound {M x y : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    (y - x) ^ 2 / (2 * (1 + M ^ 2) ^ 2) ≤ phi y - phi x - phiDeriv x * (y - x) := by
  have hsx : 0 < Real.sqrt (1 + x ^ 2) := sqrt_one_add_sq_pos x
  have hsy : 0 < Real.sqrt (1 + y ^ 2) := sqrt_one_add_sq_pos y
  have hcs := cauchy_schwarz_one_add x y
  have hden_pos : 0 < Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) + (1 + x * y) := by
    have hneg : -(Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) ≤ 1 + x * y := neg_le_of_abs_le hcs
    by_contra hle
    push Not at hle
    have heq : 1 + x * y = -(Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) := le_antisymm (by linarith) hneg
    have hsq : (1 + x * y) ^ 2 = (1 + x ^ 2) * (1 + y ^ 2) := by
      rw [heq, neg_sq, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hxy : x = y := by nlinarith [sq_nonneg (x - y)]
    subst hxy
    nlinarith [sq_nonneg x]
  have hid : phi y - phi x - phiDeriv x * (y - x) =
      (y - x) ^ 2 / (Real.sqrt (1 + x ^ 2) *
        (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) + (1 + x * y))) := by
    rw [eq_div_iff (mul_pos hsx hden_pos).ne']
    have hnum : (phi y - phi x - phiDeriv x * (y - x)) * Real.sqrt (1 + x ^ 2) =
        Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) - (1 + x * y) := by
      unfold phi phiDeriv
      have hsq : Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) = 1 + x ^ 2 :=
        Real.mul_self_sqrt (by positivity)
      field_simp [hsx.ne']
      nlinarith
    have hsqx : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    have hsqy : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
    calc (phi y - phi x - phiDeriv x * (y - x)) *
          (Real.sqrt (1 + x ^ 2) * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) + (1 + x * y)))
        = ((phi y - phi x - phiDeriv x * (y - x)) * Real.sqrt (1 + x ^ 2)) *
          (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) + (1 + x * y)) := by ring
      _ = (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) - (1 + x * y)) *
          (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) + (1 + x * y)) := by rw [hnum]
      _ = (Real.sqrt (1 + x ^ 2) ^ 2) * (Real.sqrt (1 + y ^ 2) ^ 2) - (1 + x * y) ^ 2 := by ring
      _ = (1 + x ^ 2) * (1 + y ^ 2) - (1 + x * y) ^ 2 := by rw [hsqx, hsqy]
      _ = (y - x) ^ 2 := by ring
  rw [hid]
  have hx2 : x ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  have hy2 : y ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  have hsxM : Real.sqrt (1 + x ^ 2) ≤ 1 + M ^ 2 := by
    have h1 : Real.sqrt (1 + x ^ 2) ≤ Real.sqrt (1 + M ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (1 + M ^ 2) ≤ 1 + M ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    exact h1.trans h2
  have hprodM : Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) + (1 + x * y) ≤ 2 * (1 + M ^ 2) := by
    have h1 : Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) ≤ 1 + M ^ 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hmul : (1 + x ^ 2) * (1 + y ^ 2) ≤ (1 + M ^ 2) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt hmul).trans (by rw [Real.sqrt_sq (by positivity)])
    have h2 : 1 + x * y ≤ 1 + M ^ 2 := by
      have : x * y ≤ |x| * |y| := by
        calc x * y ≤ |x * y| := le_abs_self _
          _ = |x| * |y| := abs_mul x y
      nlinarith [abs_nonneg x, abs_nonneg y]
    linarith
  have hden_le :
      Real.sqrt (1 + x ^ 2) * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) + (1 + x * y)) ≤
        2 * (1 + M ^ 2) ^ 2 := by
    calc Real.sqrt (1 + x ^ 2) * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) + (1 + x * y))
        ≤ (1 + M ^ 2) * (2 * (1 + M ^ 2)) :=
          mul_le_mul hsxM hprodM hden_pos.le (by positivity)
      _ = 2 * (1 + M ^ 2) ^ 2 := by ring
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hsx hden_pos) hden_le

private lemma martingale_abs_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration Time ‹MeasurableSpace Ω›}
    {Z : Time → Ω → ℝ} (hZ : Martingale Z ℱ P) (t : Time) {M : ℝ} (hM : 0 ≤ M) :
    ∫ ω, max (|Z t ω| - M) 0 ∂P ≤ ∫ ω, max (|Z tOne ω| - M) 0 ∂P := by
  have ht1 : t ≤ tOne := t.2.2
  have hZt_int : Integrable (Z t) P := hZ.integrable t
  have hZ1_int : Integrable (Z tOne) P := hZ.integrable tOne
  have hZt_sm : StronglyMeasurable[ℱ t] (Z t) := hZ.1 t
  have hpos_meas : MeasurableSet[ℱ t] {ω | M < Z t ω} :=
    hZt_sm.measurable (isOpen_Ioi.measurableSet)
  have hneg_meas : MeasurableSet[ℱ t] {ω | Z t ω < -M} :=
    hZt_sm.measurable (isOpen_Iio.measurableSet)
  have hdisj : Disjoint {ω | M < Z t ω} {ω | Z t ω < -M} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    change M < Z t ω at h1
    change Z t ω < -M at h2
    linarith
  have h_eq_lhs : ∀ ω, max (|Z t ω| - M) 0 =
      ({ω | M < Z t ω}).indicator (fun ω => Z t ω - M) ω +
      ({ω | Z t ω < -M}).indicator (fun ω => -Z t ω - M) ω := by
    intro ω
    by_cases h1 : M < Z t ω
    · have h2 : ¬ Z t ω < -M := by linarith
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, if_pos h1, if_neg h2, add_zero,
        abs_of_pos (by linarith : 0 < Z t ω), max_eq_left (by linarith : 0 ≤ Z t ω - M)]
    · by_cases h2 : Z t ω < -M
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, if_neg h1, if_pos h2, zero_add,
          abs_of_neg (by linarith : Z t ω < 0), max_eq_left (by linarith : 0 ≤ -Z t ω - M)]
      · have habs : |Z t ω| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, if_neg h1, if_neg h2, add_zero,
          max_eq_right (by linarith : |Z t ω| - M ≤ 0)]
  have h_int_pos : Integrable (({ω | M < Z t ω}).indicator (fun ω => Z t ω - M)) P :=
    (hZt_int.sub (integrable_const M)).indicator (ℱ.le t _ hpos_meas)
  have h_int_neg : Integrable (({ω | Z t ω < -M}).indicator (fun ω => -Z t ω - M)) P :=
    (hZt_int.neg.sub (integrable_const M)).indicator (ℱ.le t _ hneg_meas)
  have hlhs : ∫ ω, max (|Z t ω| - M) 0 ∂P =
      (∫ ω in {ω | M < Z t ω}, (Z t ω - M) ∂P) +
      (∫ ω in {ω | Z t ω < -M}, (-Z t ω - M) ∂P) := by
    simp_rw [h_eq_lhs]
    rw [integral_add h_int_pos h_int_neg,
      integral_indicator (ℱ.le t _ hpos_meas), integral_indicator (ℱ.le t _ hneg_meas)]
  have h1 : ∫ ω in {ω | M < Z t ω}, (Z t ω - M) ∂P =
      ∫ ω in {ω | M < Z t ω}, (Z tOne ω - M) ∂P := by
    rw [integral_sub hZt_int.integrableOn (integrable_const M).integrableOn,
      integral_sub hZ1_int.integrableOn (integrable_const M).integrableOn,
      hZ.setIntegral_eq ht1 hpos_meas]
  have h2 : ∫ ω in {ω | Z t ω < -M}, (-Z t ω - M) ∂P =
      ∫ ω in {ω | Z t ω < -M}, (-Z tOne ω - M) ∂P := by
    rw [integral_sub (f := fun ω => -Z t ω) hZt_int.neg.integrableOn (integrable_const M).integrableOn,
      integral_sub (f := fun ω => -Z tOne ω) hZ1_int.neg.integrableOn (integrable_const M).integrableOn,
      integral_neg, integral_neg, hZ.setIntegral_eq ht1 hneg_meas]
  have h_rhs_int : Integrable (fun ω => max (|Z tOne ω| - M) 0) P :=
    (hZ1_int.abs.sub (integrable_const M)).sup (integrable_const 0)
  have hle1 : ∫ ω in {ω | M < Z t ω}, (Z tOne ω - M) ∂P ≤
      ∫ ω in {ω | M < Z t ω}, max (|Z tOne ω| - M) 0 ∂P := by
    apply setIntegral_mono_on (hZ1_int.sub (integrable_const M)).integrableOn
      h_rhs_int.integrableOn (ℱ.le t _ hpos_meas)
    intro ω _
    change Z tOne ω - M ≤ max (|Z tOne ω| - M) 0
    exact le_trans (by linarith [le_abs_self (Z tOne ω)]) (le_max_left _ _)
  have hle2 : ∫ ω in {ω | Z t ω < -M}, (-Z tOne ω - M) ∂P ≤
      ∫ ω in {ω | Z t ω < -M}, max (|Z tOne ω| - M) 0 ∂P := by
    apply setIntegral_mono_on (f := fun ω => -Z tOne ω - M)
      (hZ1_int.neg.sub (integrable_const M)).integrableOn
      h_rhs_int.integrableOn (ℱ.le t _ hneg_meas)
    intro ω _
    change -Z tOne ω - M ≤ max (|Z tOne ω| - M) 0
    exact le_trans (by linarith [neg_le_abs (Z tOne ω)]) (le_max_left _ _)
  rw [hlhs, h1, h2]
  calc (∫ ω in {ω | M < Z t ω}, (Z tOne ω - M) ∂P) +
        (∫ ω in {ω | Z t ω < -M}, (-Z tOne ω - M) ∂P)
      ≤ (∫ ω in {ω | M < Z t ω}, max (|Z tOne ω| - M) 0 ∂P) +
        (∫ ω in {ω | Z t ω < -M}, max (|Z tOne ω| - M) 0 ∂P) := add_le_add hle1 hle2
    _ = ∫ ω in {ω | M < Z t ω} ∪ {ω | Z t ω < -M}, max (|Z tOne ω| - M) 0 ∂P :=
        (setIntegral_union hdisj (ℱ.le t _ hneg_meas) h_rhs_int.integrableOn
          h_rhs_int.integrableOn).symm
    _ ≤ ∫ ω, max (|Z tOne ω| - M) 0 ∂P :=
        setIntegral_le_integral h_rhs_int (ae_of_all _ fun _ => le_max_right _ _)

private lemma integral_phiDeriv_mul_diff_eq_zero {ι : Type*} [Preorder ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ι ‹MeasurableSpace Ω›}
    {Z : ι → Ω → ℝ} (hZ : Martingale Z ℱ P) {t r : ι} (htr : t ≤ r) :
    ∫ ω, phiDeriv (Z t ω) * (Z r ω - Z t ω) ∂P = 0 := by
  have h_sm : StronglyMeasurable[ℱ t] (fun ω => phiDeriv (Z t ω)) :=
    phiDeriv_continuous.comp_stronglyMeasurable (hZ.1 t)
  have h_bdd : ∀ ω, ‖phiDeriv (Z t ω)‖ ≤ 1 := fun ω => abs_phiDeriv_le_one (Z t ω)
  have h_diff_int : Integrable (fun ω => Z r ω - Z t ω) P :=
    (hZ.integrable r).sub (hZ.integrable t)
  have h_prod_int : Integrable (fun ω => phiDeriv (Z t ω) * (Z r ω - Z t ω)) P :=
    h_diff_int.bdd_mul (h_sm.mono (ℱ.le t)).aestronglyMeasurable (ae_of_all _ h_bdd)
  have h_cond_eq : P[fun ω => phiDeriv (Z t ω) * (Z r ω - Z t ω) | ℱ t] =ᵐ[P] 0 := by
    have h1 := condExp_mul_of_stronglyMeasurable_left h_sm h_prod_int h_diff_int
    have h2 : P[fun ω => Z r ω - Z t ω | ℱ t] =ᵐ[P] 0 := by
      have hsub := condExp_sub (hZ.integrable r) (hZ.integrable t) (ℱ t)
      have hcr := hZ.condExp_ae_eq htr
      have hct : P[Z t | ℱ t] =ᵐ[P] Z t :=
        Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t) (hZ.1 t) (hZ.integrable t))
      filter_upwards [hsub, hcr, hct] with ω hsubω hcrω hctω
      change P[Z r - Z t | ℱ t] ω = 0
      rw [hsubω, Pi.sub_apply, hcrω, hctω, sub_self]
    filter_upwards [h1, h2] with ω h1ω h2ω
    change P[(fun ω => phiDeriv (Z t ω)) * (fun ω => Z r ω - Z t ω) | ℱ t] ω = 0
    rw [h1ω, Pi.mul_apply, h2ω, Pi.zero_apply, mul_zero]
  calc ∫ ω, phiDeriv (Z t ω) * (Z r ω - Z t ω) ∂P
      = ∫ ω, P[fun ω => phiDeriv (Z t ω) * (Z r ω - Z t ω) | ℱ t] ω ∂P :=
        (integral_condExp (ℱ.le t)).symm
    _ = ∫ ω, (0 : ℝ) ∂P := integral_congr_ae h_cond_eq
    _ = 0 := integral_zero _ _

private lemma integrable_phi_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (fun ω => phi (f ω)) P := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hf.abs)
    (phi_continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (phi_nonneg _)]
  exact phi_le_one_add_abs (f ω)

private lemma martingale_phi_diff_bound {ι : Type*} [Preorder ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ι ‹MeasurableSpace Ω›}
    {Z : ι → Ω → ℝ} (hZ : Martingale Z ℱ P) {t r : ι} (htr : t ≤ r)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    (P {ω | ε ≤ |Z r ω - Z t ω|}).toReal ≤
      (P {ω | M < |Z t ω|}).toReal + (P {ω | M < |Z r ω|}).toReal +
        (2 * (1 + M ^ 2) ^ 2 / ε ^ 2) * (∫ ω, phi (Z r ω) ∂P - ∫ ω, phi (Z t ω) ∂P) := by
  set E : Set Ω := {ω | ε ≤ |Z r ω - Z t ω|}
  set A : Set Ω := {ω | M < |Z t ω|}
  set B : Set Ω := {ω | M < |Z r ω|}
  set G : Set Ω := {ω | ε ≤ |Z r ω - Z t ω| ∧ |Z t ω| ≤ M ∧ |Z r ω| ≤ M}
  have hG_meas : MeasurableSet G := by
    have hmt : Measurable (Z t) := (hZ.1 t).measurable.mono (ℱ.le t) le_rfl
    have hmr : Measurable (Z r) := (hZ.1 r).measurable.mono (ℱ.le r) le_rfl
    exact ((continuous_abs.measurable.comp (hmr.sub hmt)) measurableSet_Ici).inter
      (((continuous_abs.measurable.comp hmt) measurableSet_Iic).inter
        ((continuous_abs.measurable.comp hmr) measurableSet_Iic))
  have hE_sub : E ⊆ A ∪ B ∪ G := by
    intro ω hω
    by_cases h1 : M < |Z t ω|
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : M < |Z r ω|
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨hω, le_of_not_gt h1, le_of_not_gt h2⟩
  have hP_le : (P E).toReal ≤ (P A).toReal + (P B).toReal + (P G).toReal := by
    have h1 : P E ≤ P A + P B + P G := by
      calc P E ≤ P (A ∪ B ∪ G) := measure_mono hE_sub
        _ ≤ P (A ∪ B) + P G := measure_union_le _ _
        _ ≤ (P A + P B) + P G := add_le_add (measure_union_le _ _) le_rfl
    have hfin : P A + P B + P G ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩,
        measure_ne_top _ _⟩
    have h2 := ENNReal.toReal_mono hfin h1
    rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_ne_top _ _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
  have h_sm : StronglyMeasurable[ℱ t] (fun ω => phiDeriv (Z t ω)) :=
    phiDeriv_continuous.comp_stronglyMeasurable (hZ.1 t)
  have h_prod : Integrable (fun ω => phiDeriv (Z t ω) * (Z r ω - Z t ω)) P :=
    ((hZ.integrable r).sub (hZ.integrable t)).bdd_mul
      (h_sm.mono (ℱ.le t)).aestronglyMeasurable (ae_of_all _ fun ω => abs_phiDeriv_le_one _)
  have h_phi_diff : Integrable (fun ω => phi (Z r ω) - phi (Z t ω)) P :=
    (integrable_phi_of_integrable (hZ.integrable r)).sub
      (integrable_phi_of_integrable (hZ.integrable t))
  have h_breg_int : Integrable (fun ω => phi (Z r ω) - phi (Z t ω) - phiDeriv (Z t ω) * (Z r ω - Z t ω)) P :=
    h_phi_diff.sub h_prod
  have h_breg_eq : ∫ ω, (phi (Z r ω) - phi (Z t ω) - phiDeriv (Z t ω) * (Z r ω - Z t ω)) ∂P =
      ∫ ω, phi (Z r ω) ∂P - ∫ ω, phi (Z t ω) ∂P := by
    rw [integral_sub (f := fun ω => phi (Z r ω) - phi (Z t ω)) h_phi_diff h_prod,
      integral_sub (integrable_phi_of_integrable (hZ.integrable r))
        (integrable_phi_of_integrable (hZ.integrable t)),
      integral_phiDeriv_mul_diff_eq_zero hZ htr, sub_zero]
  have hG_bound : (ε ^ 2 / (2 * (1 + M ^ 2) ^ 2)) * (P G).toReal ≤
      ∫ ω, phi (Z r ω) ∂P - ∫ ω, phi (Z t ω) ∂P := by
    rw [← h_breg_eq]
    calc (ε ^ 2 / (2 * (1 + M ^ 2) ^ 2)) * (P G).toReal
        = ∫ _ in G, (ε ^ 2 / (2 * (1 + M ^ 2) ^ 2)) ∂P := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      _ ≤ ∫ ω in G, (phi (Z r ω) - phi (Z t ω) - phiDeriv (Z t ω) * (Z r ω - Z t ω)) ∂P := by
          apply setIntegral_mono_on (integrable_const _).integrableOn h_breg_int.integrableOn hG_meas
          intro ω ⟨hωε, hωt, hωr⟩
          have hsq : ε ^ 2 ≤ (Z r ω - Z t ω) ^ 2 :=
            sq_le_sq.mpr (show |ε| ≤ |Z r ω - Z t ω| by rwa [abs_of_pos hε])
          exact (div_le_div_of_nonneg_right hsq (by positivity)).trans
            (phi_bregman_lower_bound hM hωt hωr)
      _ ≤ ∫ ω, (phi (Z r ω) - phi (Z t ω) - phiDeriv (Z t ω) * (Z r ω - Z t ω)) ∂P :=
          setIntegral_le_integral h_breg_int (ae_of_all _ fun ω => phi_bregman_nonneg _ _)
  have hG_le : (P G).toReal ≤
      (2 * (1 + M ^ 2) ^ 2 / ε ^ 2) * (∫ ω, phi (Z r ω) ∂P - ∫ ω, phi (Z t ω) ∂P) := by
    have hpos : 0 < ε ^ 2 / (2 * (1 + M ^ 2) ^ 2) := by positivity
    have hinv : (ε ^ 2 / (2 * (1 + M ^ 2) ^ 2))⁻¹ = 2 * (1 + M ^ 2) ^ 2 / ε ^ 2 := by
      field_simp [hε.ne']
    calc (P G).toReal
        = (ε ^ 2 / (2 * (1 + M ^ 2) ^ 2))⁻¹ * ((ε ^ 2 / (2 * (1 + M ^ 2) ^ 2)) * (P G).toReal) := by
          field_simp [hpos.ne']
      _ ≤ (ε ^ 2 / (2 * (1 + M ^ 2) ^ 2))⁻¹ * (∫ ω, phi (Z r ω) ∂P - ∫ ω, phi (Z t ω) ∂P) :=
          mul_le_mul_of_nonneg_left hG_bound (inv_nonneg.mpr hpos.le)
      _ = (2 * (1 + M ^ 2) ^ 2 / ε ^ 2) * (∫ ω, phi (Z r ω) ∂P - ∫ ω, phi (Z t ω) ∂P) := by
          rw [hinv]
  linarith

private lemma cadlag_martingale_phi_right_continuous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration Time ‹MeasurableSpace Ω›}
    {Z : Time → Ω → ℝ} (hZ : Martingale Z ℱ P) (hcad : ∀ ω, IsCadlag (fun t => Z t ω))
    (t : Time) :
    ContinuousWithinAt (fun r => ∫ ω, phi (Z r ω) ∂P) (Set.Ici t) t := by
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  have hZ1_int : Integrable (Z tOne) P := hZ.integrable tOne
  have htail_lim : Tendsto (fun M : ℕ => ∫ ω, max (|Z tOne ω| - (M : ℝ)) 0 ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun ω => |Z tOne ω|)
      (F := fun M : ℕ => fun ω => max (|Z tOne ω| - (M : ℝ)) 0)
      (f := fun _ => (0 : ℝ))
      (fun M => ((hZ1_int.aestronglyMeasurable.norm.sub aestronglyMeasurable_const).sup
        aestronglyMeasurable_const))
      hZ1_int.abs (fun M => ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (abs_nonneg _))
      (ae_of_all _ fun ω => by
        refine tendsto_atTop_of_eventually_const (i₀ := ⌈|Z tOne ω|⌉₊) fun M hM => ?_
        have hle : |Z tOne ω| ≤ (M : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
        exact max_eq_right (by linarith))
    simpa only [integral_zero] using h
  rw [Metric.tendsto_atTop] at htail_lim
  obtain ⟨M, hM⟩ := htail_lim (η / 4) (by linarith)
  have hM_bound : ∫ ω, max (|Z tOne ω| - (M : ℝ)) 0 ∂P < η / 4 := by
    have := hM M le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => le_max_right _ _)] at this
  set K : ℝ := (M : ℝ) + 1
  have htrunc_cont : ContinuousWithinAt (fun r => ∫ ω, min (phi (Z r ω)) K ∂P) (Set.Ici t) t := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K)
      (Eventually.of_forall fun r =>
        ((phi_continuous.comp_aestronglyMeasurable (hZ.integrable r).aestronglyMeasurable).inf
          aestronglyMeasurable_const))
      (Eventually.of_forall fun r => ae_of_all _ fun ω => ?_)
      (integrable_const K)
      (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_of_nonneg (le_min (phi_nonneg _) (by positivity))]
      exact min_le_right _ _
    · exact (phi_continuous.continuousAt.comp_continuousWithinAt ((hcad ω).1 t)).min
        continuousWithinAt_const
  rw [Metric.continuousWithinAt_iff] at htrunc_cont
  obtain ⟨δ, hδ, hδ_bound⟩ := htrunc_cont (η / 4) (by linarith)
  refine ⟨δ, hδ, fun r hr hdist => ?_⟩
  have hsplit : ∀ s : Time, ∫ ω, phi (Z s ω) ∂P =
      (∫ ω, min (phi (Z s ω)) K ∂P) + ∫ ω, max (phi (Z s ω) - K) 0 ∂P := by
    intro s
    have h1 : Integrable (fun ω => min (phi (Z s ω)) K) P :=
      (integrable_phi_of_integrable (hZ.integrable s)).inf (integrable_const K)
    have h2 : Integrable (fun ω => max (phi (Z s ω) - K) 0) P :=
      ((integrable_phi_of_integrable (hZ.integrable s)).sub (integrable_const K)).sup
        (integrable_const 0)
    rw [← integral_add h1 h2]
    congr 1; ext ω
    by_cases h : phi (Z s ω) ≤ K
    · simp [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    · push Not at h
      simp [min_eq_right h.le, max_eq_left (sub_nonneg.mpr h.le)]
  have htail_s : ∀ s : Time, ∫ ω, max (phi (Z s ω) - K) 0 ∂P < η / 4 := by
    intro s
    have hle : ∫ ω, max (phi (Z s ω) - K) 0 ∂P ≤ ∫ ω, max (|Z s ω| - (M : ℝ)) 0 ∂P := by
      apply integral_mono
        (((integrable_phi_of_integrable (hZ.integrable s)).sub (integrable_const K)).sup
          (integrable_const 0))
        (((hZ.integrable s).abs.sub (integrable_const (M : ℝ))).sup (integrable_const 0))
      intro ω
      change max (phi (Z s ω) - K) 0 ≤ max (|Z s ω| - (M : ℝ)) 0
      exact max_le_max_right 0 (by linarith [phi_le_one_add_abs (Z s ω)])
    exact (hle.trans (martingale_abs_tail_le hZ s (Nat.cast_nonneg M))).trans_lt hM_bound
  have htr := hδ_bound hr hdist
  rw [Real.dist_eq] at htr ⊢
  rw [hsplit r, hsplit t]
  have h0r : 0 ≤ ∫ ω, max (phi (Z r ω) - K) 0 ∂P := integral_nonneg fun _ => le_max_right _ _
  have h0t : 0 ≤ ∫ ω, max (phi (Z t ω) - K) 0 ∂P := integral_nonneg fun _ => le_max_right _ _
  have htr_r := htail_s r
  have htr_t := htail_s t
  have htri : ∀ a b c d : ℝ, |(a + b) - (c + d)| ≤ |a - c| + |b - d| := fun a b c d => by
    calc |(a + b) - (c + d)| = |(a - c) + (b - d)| := by ring_nf
      _ ≤ |a - c| + |b - d| := abs_add_le _ _
  have hdiff_tail : |∫ ω, max (phi (Z r ω) - K) 0 ∂P - ∫ ω, max (phi (Z t ω) - K) 0 ∂P| < η / 4 := by
    rw [abs_lt]
    constructor <;> linarith
  linarith [htri (∫ ω, min (phi (Z r ω)) K ∂P) (∫ ω, max (phi (Z r ω) - K) 0 ∂P)
    (∫ ω, min (phi (Z t ω)) K ∂P) (∫ ω, max (phi (Z t ω) - K) 0 ∂P)]

end StrictConvexity

/-! ### Section 2: Reusable π-λ martingale criterion & Prokhorov extraction on `Q → ℝ` -/

section MartingaleCriterion

private lemma martingale_of_forall_integral_bc_eq
    {ι : Type*} [LinearOrder ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : ι → Ω → ℝ) (hZ : ∀ t, Measurable (Z t)) (hZ_int : ∀ t, Integrable (Z t) P)
    (hbc : ∀ (m : ℕ) (s : Fin m → ι) (t₀ t₁ : ι),
      (∀ i, s i ≤ t₀) → t₀ ≤ t₁ →
      ∀ g : BoundedContinuousFunction (Fin m → ℝ) ℝ,
        ∫ ω, g (fun i => Z (s i) ω) * Z t₁ ω ∂P =
        ∫ ω, g (fun i => Z (s i) ω) * Z t₀ ω ∂P) :
    Martingale Z (Filtration.natural Z (fun t => (hZ t).stronglyMeasurable)) P := by
  set ℱ := Filtration.natural Z (fun t => (hZ t).stronglyMeasurable)
  have hadapt : StronglyAdapted ℱ Z :=
    Filtration.stronglyAdapted_natural (fun t => (hZ t).stronglyMeasurable)
  refine ⟨hadapt, fun t₀ t₁ ht => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t₀) (hZ_int t₁)
    (fun s _ _ => (hZ_int t₀).integrableOn) ?_ (hadapt t₀).aestronglyMeasurable).symm
  let C : Set (Set Ω) :=
    {A | ∃ (m : ℕ) (s : Fin m → ι) (U : Fin m → Set ℝ),
      (∀ i, s i ≤ t₀) ∧ (∀ i, IsOpen (U i)) ∧
      A = (fun ω i => Z (s i) ω) ⁻¹' (Set.univ.pi U)}
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨m₁, s₁, U₁, hs₁, hU₁, rfl⟩ _ ⟨m₂, s₂, U₂, hs₂, hU₂, rfl⟩ _
    refine ⟨m₁ + m₂, Fin.append s₁ s₂, Fin.append U₁ U₂, ?_, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [Fin.append_left, hs₁ j]
      · simp [Fin.append_right, hs₂ j]
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [Fin.append_left, hU₁ j]
      · simp [Fin.append_right, hU₂ j]
    · ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro ⟨h1, h2⟩ i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [Fin.append_left, h1 j]
        · simp [Fin.append_right, h2 j]
      · intro h
        exact ⟨fun j => by simpa [Fin.append_left] using h (Fin.castAdd m₂ j),
               fun j => by simpa [Fin.append_right] using h (Fin.natAdd m₁ j)⟩
  have hℱ_eq : ℱ t₀ = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · rw [Filtration.natural_eq_comap]
      change MeasurableSpace.comap (fun ω (j : {j // j ≤ t₀}) => Z j.1 ω) (⨆ j, MeasurableSpace.comap (fun f => f j) inferInstance) ≤ _
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun ⟨s, hs⟩ => ?_
      rw [MeasurableSpace.comap_comp]
      rw [MeasurableSpace.comap_le_iff_le_map]
      rw [BorelSpace.measurable_eq (α := ℝ)]
      refine MeasurableSpace.generateFrom_le fun U hU => ?_
      change MeasurableSet[MeasurableSpace.generateFrom C] (Z s ⁻¹' U)
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨1, fun _ => s, fun _ => U, fun _ => hs, fun _ => hU, ?_⟩
      ext ω
      simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨m, s, U, hs, hU, rfl⟩
      have hmeas : @Measurable Ω (Fin m → ℝ) (ℱ t₀) _ (fun ω i => Z (s i) ω) :=
        @measurable_pi_lambda Ω (Fin m) (fun _ => ℝ) (ℱ t₀) _ (fun ω i => Z (s i) ω) fun i =>
          ((hadapt (s i)).mono (ℱ.mono (hs i))).measurable
      exact hmeas (isOpen_set_pi Set.finite_univ (fun i _ => hU i)).measurableSet
  have hC_eq : ∀ A ∈ C, ∫ ω in A, Z t₀ ω ∂P = ∫ ω in A, Z t₁ ω ∂P := by
    rintro _ ⟨m, s, U, hs, hU, rfl⟩
    set V : Set (Fin m → ℝ) := Set.univ.pi U
    have hV_open : IsOpen V := isOpen_set_pi Set.finite_univ (fun i _ => hU i)
    set f : Ω → Fin m → ℝ := fun ω i => Z (s i) ω
    have hf_meas : Measurable f := measurable_pi_lambda _ fun i => hZ (s i)
    by_cases hVc : Vᶜ = ∅
    · have hVuniv : V = Set.univ := Set.compl_empty_iff.mp hVc
      rw [hVuniv, Set.preimage_univ, setIntegral_univ, setIntegral_univ]
      simpa using (hbc m s t₀ t₁ hs ht (BoundedContinuousFunction.const _ 1)).symm
    · have hVc_ne : Vᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hVc
      let g : ℕ → BoundedContinuousFunction (Fin m → ℝ) ℝ := fun n =>
        BoundedContinuousFunction.mkOfBound
          ⟨fun x => min ((n : ℝ) * Metric.infDist x Vᶜ) 1,
            (continuous_const.mul (Metric.continuous_infDist_pt Vᶜ)).min continuous_const⟩
          1 (fun x y => by
            have hx0 : 0 ≤ min ((n : ℝ) * Metric.infDist x Vᶜ) 1 :=
              le_min (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg) zero_le_one
            have hy0 : 0 ≤ min ((n : ℝ) * Metric.infDist y Vᶜ) 1 :=
              le_min (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg) zero_le_one
            have hx1 : min ((n : ℝ) * Metric.infDist x Vᶜ) 1 ≤ 1 := min_le_right _ _
            have hy1 : min ((n : ℝ) * Metric.infDist y Vᶜ) 1 ≤ 1 := min_le_right _ _
            dsimp only [ContinuousMap.coe_mk]
            rw [Real.dist_eq, abs_le]
            constructor <;> linarith)
      have h_tendsto : ∀ t : ι, Tendsto (fun n => ∫ ω, g n (f ω) * Z t ω ∂P) atTop
          (𝓝 (∫ ω in f ⁻¹' V, Z t ω ∂P)) := by
        intro t
        rw [← integral_indicator (hf_meas hV_open.measurableSet)]
        refine tendsto_integral_of_dominated_convergence (fun ω => |Z t ω|)
          (fun n => (((g n).continuous.measurable.comp hf_meas).mul (hZ t)).aestronglyMeasurable)
          (hZ_int t).abs (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
        · rw [Real.norm_eq_abs, abs_mul]
          have hg0 : 0 ≤ g n (f ω) :=
            le_min (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg) zero_le_one
          have hg1 : g n (f ω) ≤ 1 := min_le_right _ _
          rw [abs_of_nonneg hg0]
          exact mul_le_of_le_one_left (abs_nonneg _) hg1
        · by_cases hmem : f ω ∈ V
          · have hpos : 0 < Metric.infDist (f ω) Vᶜ := by
              rw [← hV_open.isClosed_compl.notMem_iff_infDist_pos hVc_ne]
              exact not_not.mpr hmem
            refine tendsto_atTop_of_eventually_const (i₀ := ⌈(Metric.infDist (f ω) Vᶜ)⁻¹⌉₊)
              fun n hn => ?_
            have hge : 1 ≤ (n : ℝ) * Metric.infDist (f ω) Vᶜ := by
              have h1 : (Metric.infDist (f ω) Vᶜ)⁻¹ ≤ (n : ℝ) :=
                (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
              exact (inv_mul_cancel₀ hpos.ne').symm.trans_le
                (mul_le_mul_of_nonneg_right h1 hpos.le)
            change min ((n : ℝ) * Metric.infDist (f ω) Vᶜ) 1 * Z t ω =
              (f ⁻¹' V).indicator (Z t) ω
            rw [Set.indicator_of_mem (show ω ∈ f ⁻¹' V from hmem), min_eq_right hge, one_mul]
          · have h0 : Metric.infDist (f ω) Vᶜ = 0 := Metric.infDist_zero_of_mem hmem
            refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
            change min ((n : ℝ) * Metric.infDist (f ω) Vᶜ) 1 * Z t ω =
              (f ⁻¹' V).indicator (Z t) ω
            rw [Set.indicator_of_notMem (show ω ∉ f ⁻¹' V from hmem), h0, mul_zero,
              min_eq_left zero_le_one, zero_mul]
      have heq_n : ∀ n, ∫ ω, g n (f ω) * Z t₀ ω ∂P = ∫ ω, g n (f ω) * Z t₁ ω ∂P :=
        fun n => (hbc m s t₀ t₁ hs ht (g n)).symm
      exact tendsto_nhds_unique (h_tendsto t₀) ((h_tendsto t₁).congr fun n => (heq_n n).symm)
  intro s hs _
  refine MeasurableSpace.induction_on_inter
    (C := fun A _ => ∫ ω in A, Z t₀ ω ∂P = ∫ ω in A, Z t₁ ω ∂P)
    hℱ_eq hC_pi ?_ hC_eq ?_ ?_ s hs
  · simp
  · intro A hA hA_eq
    have hA_meas : MeasurableSet A := ℱ.le t₀ A hA
    have h1 := integral_add_compl hA_meas (hZ_int t₁)
    have h0 := integral_add_compl hA_meas (hZ_int t₀)
    have huniv : ∫ ω, Z t₁ ω ∂P = ∫ ω, Z t₀ ω ∂P := by
      simpa using hbc 0 Fin.elim0 t₀ t₁ (fun i => Fin.elim0 i) ht (BoundedContinuousFunction.const _ 1)
    linarith
  · intro f hf_disj hf_meas hf_eq
    have hf_meas0 : ∀ n, MeasurableSet (f n) := fun n => ℱ.le t₀ _ (hf_meas n)
    rw [integral_iUnion hf_meas0 hf_disj (hZ_int t₀).integrableOn,
      integral_iUnion hf_meas0 hf_disj (hZ_int t₁).integrableOn]
    simp_rw [hf_eq]

private lemma isTight_pushforward_Q
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Time → Ω n → ℝ) (hX : ∀ n t, Measurable (X n t))
    (μ : Time → ProbabilityMeasure ℝ)
    (hmarg : ∀ n t, (P n).map (X n t) = (μ t : Measure ℝ)) :
    let ν : ℕ → ProbabilityMeasure (Q → ℝ) := fun n =>
      ⟨(P n).map (fun ω q => X n (qToTime q) ω),
        Measure.isProbabilityMeasure_map (measurable_pi_lambda _ fun q => hX n (qToTime q)).aemeasurable⟩
    IsTightMeasureSet {((m : ProbabilityMeasure (Q → ℝ)) : Measure (Q → ℝ)) | m ∈ Set.range ν} := by
  intro ν
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨e, he⟩ := Countable.exists_injective_nat Q
  have hK_exists : ∀ q : Q, ∃ K : Set ℝ, IsCompact K ∧
      ((μ (qToTime q) : Measure ℝ) Kᶜ) ≤ ε / 2 ^ (e q + 2) := by
    intro q
    have ht : IsTightMeasureSet {(μ (qToTime q) : Measure ℝ)} := isTightMeasureSet_singleton
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht
    have hpos : (0 : ENNReal) < ε / 2 ^ (e q + 2) :=
      ENNReal.div_pos hε.ne' (ENNReal.pow_ne_top (by norm_num))
    obtain ⟨K, hKc, hK⟩ := ht (ε / 2 ^ (e q + 2)) hpos
    exact ⟨K, hKc, hK _ rfl⟩
  choose K hKc hK using hK_exists
  refine ⟨Set.univ.pi K, isCompact_univ_pi hKc, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  have hcompl : (Set.univ.pi K)ᶜ = ⋃ q : Q, (fun f : Q → ℝ => f q) ⁻¹' (K q)ᶜ := by
    ext f
    simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall,
      Set.mem_iUnion, Set.mem_preimage]
  rw [hcompl]
  calc ((ν n : ProbabilityMeasure (Q → ℝ)) : Measure (Q → ℝ))
        (⋃ q : Q, (fun f : Q → ℝ => f q) ⁻¹' (K q)ᶜ)
      ≤ ∑' q : Q, ((ν n : ProbabilityMeasure (Q → ℝ)) : Measure (Q → ℝ))
          ((fun f : Q → ℝ => f q) ⁻¹' (K q)ᶜ) := measure_iUnion_le _
    _ = ∑' q : Q, (μ (qToTime q) : Measure ℝ) (K q)ᶜ := by
        congr 1; ext q
        have hmap : ((ν n : ProbabilityMeasure (Q → ℝ)) : Measure (Q → ℝ)).map
            (fun f : Q → ℝ => f q) = (μ (qToTime q) : Measure ℝ) := by
          change ((P n).map (fun ω q => X n (qToTime q) ω)).map (fun f => f q) = _
          rw [Measure.map_map (measurable_pi_apply q)
            (measurable_pi_lambda _ fun q' => hX n (qToTime q'))]
          exact hmarg n (qToTime q)
        rw [← hmap, Measure.map_apply (measurable_pi_apply q) (hKc q).isClosed.measurableSet.compl]
    _ ≤ ∑' q : Q, ε / 2 ^ (e q + 2) := ENNReal.tsum_le_tsum hK
    _ ≤ ∑' k : ℕ, ε / 2 ^ (k + 2) := ENNReal.tsum_comp_le_tsum_of_injective he _
    _ ≤ ε := by
        have hsum : (∑' k : ℕ, (2 : ENNReal)⁻¹ ^ (k + 2)) ≤ 1 := by
          have h1 : ∀ k : ℕ, (2 : ENNReal)⁻¹ ^ (k + 2) =
              ((2 : ENNReal)⁻¹ ^ 2) * (2 : ENNReal)⁻¹ ^ k := fun k => by
            rw [pow_add, mul_comm]
          rw [tsum_congr h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
          have hhalf : (1 : ENNReal) - 2⁻¹ = 2⁻¹ := by
            refine ENNReal.sub_eq_of_eq_add (by norm_num) ?_
            exact ENNReal.inv_two_add_inv_two.symm
          rw [hhalf, inv_inv, sq, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
          exact ENNReal.inv_le_one.mpr (by norm_num)
        have h2 : ∀ k : ℕ, ε / 2 ^ (k + 2) = ε * (2 : ENNReal)⁻¹ ^ (k + 2) := fun k => by
          rw [div_eq_mul_inv, ENNReal.inv_pow]
        rw [tsum_congr h2, ENNReal.tsum_mul_left]
        calc ε * (∑' k : ℕ, (2 : ENNReal)⁻¹ ^ (k + 2)) ≤ ε * 1 :=
              mul_le_mul_right hsum ε
          _ = ε := mul_one ε

private lemma exists_subseq_tendsto_Q
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Time → Ω n → ℝ) (hX : ∀ n t, Measurable (X n t))
    (μ : Time → ProbabilityMeasure ℝ)
    (hmarg : ∀ n t, (P n).map (X n t) = (μ t : Measure ℝ)) :
    let ν : ℕ → ProbabilityMeasure (Q → ℝ) := fun n =>
      mkProb ((P n).map (fun ω q => X n (qToTime q) ω))
        (Measure.isProbabilityMeasure_map (measurable_pi_lambda _ fun q => hX n (qToTime q)).aemeasurable)
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (νLim : ProbabilityMeasure (Q → ℝ)),
      Tendsto (ν ∘ φ) atTop (𝓝 νLim) := by
  intro ν
  have hcomp : IsCompact (closure (Set.range ν)) :=
    isCompact_closure_of_isTightMeasureSet (isTight_pushforward_Q P X hX μ hmarg)
  have hseq : IsSeqCompact (closure (Set.range ν)) := hcomp.isSeqCompact
  obtain ⟨νLim, -, φ, hφ, hlim⟩ := hseq (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨φ, hφ, νLim, hlim⟩

end MartingaleCriterion

/-! ### Section 3: Uniform integrability limit, martingale on `Q`, and Doob path bounds -/

section CanonicalOnQ

private lemma integral_bc_mul_clamp_err
    {m : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (f₀ : Ω₀ → Fin m → ℝ) (hf₀ : Measurable f₀) (y₀ : Ω₀ → ℝ) (hy₀ : Measurable y₀)
    {μy : Measure ℝ} [IsProbabilityMeasure μy] (hμy_int : Integrable id μy)
    (hmy₀ : P₀.map y₀ = μy)
    (g : BoundedContinuousFunction (Fin m → ℝ) ℝ) (M : ℕ) {ε : ℝ}
    (hM_lt : ∫ x, max (|x| - (M : ℝ)) 0 ∂μy < ε / (3 * (‖g‖ + 1))) :
    |∫ ω, g (f₀ ω) * y₀ ω ∂P₀ -
      ∫ ω, g (f₀ ω) * max (-(M : ℝ)) (min (M : ℝ) (y₀ ω)) ∂P₀| < ε / 3 := by
  set C : ℝ := ‖g‖ + 1
  have hC_pos : 0 < C := by positivity
  let clamp : ℝ → ℝ := fun x => max (-(M : ℝ)) (min (M : ℝ) x)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_abs : ∀ x : ℝ, |clamp x| ≤ (M : ℝ) := fun x => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
  have hclamp_diff : ∀ x : ℝ, |x - clamp x| = max (|x| - (M : ℝ)) 0 := fun x => by
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    by_cases h1 : (M : ℝ) < x
    · have hc : clamp x = (M : ℝ) := by
        simp [clamp, min_eq_left h1.le]
      rw [hc, abs_of_pos (by linarith), abs_of_pos (by linarith), max_eq_left (by linarith)]
    · by_cases h2 : x < -(M : ℝ)
      · have hc : clamp x = -(M : ℝ) := by
          simp [clamp, min_eq_right (by linarith : x ≤ (M : ℝ)), max_eq_left h2.le]
        rw [hc, abs_of_neg (by linarith), abs_of_neg (by linarith), max_eq_left (by linarith)]
        ring
      · have habs : |x| ≤ (M : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
        have hc : clamp x = x := by
          simp [clamp, min_eq_right (by linarith : x ≤ (M : ℝ)), max_eq_right (by linarith : -(M : ℝ) ≤ x)]
        rw [hc, sub_self, abs_zero, max_eq_right (by linarith)]
  have hμy_sm : AEStronglyMeasurable id (P₀.map y₀) := hmy₀.symm ▸ hμy_int.aestronglyMeasurable
  have hy₀_int : Integrable y₀ P₀ :=
    (integrable_map_measure hμy_sm hy₀.aemeasurable).mp (by rwa [hmy₀])
  have h1 : Integrable (fun ω => g (f₀ ω) * y₀ ω) P₀ :=
    hy₀_int.bdd_mul (g.continuous.measurable.comp hf₀).aestronglyMeasurable
      (ae_of_all _ fun ω => g.norm_coe_le_norm _)
  have h2 : Integrable (fun ω => g (f₀ ω) * clamp (y₀ ω)) P₀ :=
    (integrable_const (‖g‖ * (M : ℝ))).mono'
      (((g.continuous.measurable.comp hf₀).mul (hclamp_cont.measurable.comp hy₀)).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (g.norm_coe_le_norm _) (hclamp_abs _) (abs_nonneg _) (norm_nonneg g))
  rw [← integral_sub h1 h2]
  have hdiff_int : Integrable (fun ω => max (|y₀ ω| - (M : ℝ)) 0) P₀ :=
    (hy₀_int.abs.sub (integrable_const (M : ℝ))).sup (integrable_const 0)
  have hmap_eq : ∫ ω, max (|y₀ ω| - (M : ℝ)) 0 ∂P₀ = ∫ x, max (|x| - (M : ℝ)) 0 ∂μy := by
    have h := integral_map (μ := P₀) (f := fun x : ℝ => max (|x| - (M : ℝ)) 0) hy₀.aemeasurable
      ((continuous_abs.sub continuous_const).max continuous_const).measurable.aestronglyMeasurable
    rw [hmy₀] at h
    exact h.symm
  calc |∫ ω, (g (f₀ ω) * y₀ ω - g (f₀ ω) * clamp (y₀ ω)) ∂P₀|
      ≤ ∫ ω, |g (f₀ ω) * y₀ ω - g (f₀ ω) * clamp (y₀ ω)| ∂P₀ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, C * max (|y₀ ω| - (M : ℝ)) 0 ∂P₀ := by
        apply integral_mono (h1.sub h2).abs (hdiff_int.const_mul C)
        intro ω
        dsimp only [Pi.sub_apply]
        rw [← mul_sub, abs_mul, hclamp_diff]
        exact mul_le_mul_of_nonneg_right ((g.norm_coe_le_norm _).trans (by linarith))
          (le_max_right _ _)
    _ = C * ∫ ω, max (|y₀ ω| - (M : ℝ)) 0 ∂P₀ := integral_const_mul _ _
    _ = C * ∫ x, max (|x| - (M : ℝ)) 0 ∂μy := by rw [hmap_eq]
    _ < C * (ε / (3 * C)) := mul_lt_mul_of_pos_left hM_lt hC_pos
    _ = ε / 3 := by field_simp [hC_pos.ne']

private lemma tendsto_integral_bc_mul_coord
    {m : ℕ} {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)]
    (Pk : ∀ k, Measure (Ωk k)) [∀ k, IsProbabilityMeasure (Pk k)]
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (fk : ∀ k, Ωk k → Fin m → ℝ) (hfk : ∀ k, Measurable (fk k))
    (yk : ∀ k, Ωk k → ℝ) (hyk : ∀ k, Measurable (yk k))
    (f' : Ω' → Fin m → ℝ) (hf' : Measurable f')
    (y' : Ω' → ℝ) (hy' : Measurable y')
    (μy : Measure ℝ) [IsProbabilityMeasure μy] (hμy_int : Integrable (id : ℝ → ℝ) μy)
    (hmyk : ∀ k, (Pk k).map (yk k) = μy)
    (hmy' : P'.map y' = μy)
    (hweak : ∀ h : BoundedContinuousFunction ((Fin m → ℝ) × ℝ) ℝ,
      Tendsto (fun k => ∫ ω, h (fk k ω, yk k ω) ∂(Pk k)) atTop
        (𝓝 (∫ ω, h (f' ω, y' ω) ∂P')))
    (g : BoundedContinuousFunction (Fin m → ℝ) ℝ) :
    Tendsto (fun k => ∫ ω, g (fk k ω) * yk k ω ∂(Pk k)) atTop
      (𝓝 (∫ ω, g (f' ω) * y' ω ∂P')) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := ‖g‖ + 1
  have hC_pos : 0 < C := by positivity
  -- Tail ∫ max (|x| - M) 0 dμy → 0
  have htail_lim : Tendsto (fun M : ℕ => ∫ x, max (|x| - (M : ℝ)) 0 ∂μy) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun x : ℝ => |x|)
      (F := fun M : ℕ => fun x : ℝ => max (|x| - (M : ℝ)) 0)
      (f := fun _ => (0 : ℝ))
      (fun M => ((continuous_abs.sub continuous_const).max continuous_const).measurable.aestronglyMeasurable)
      hμy_int.abs (fun M => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (abs_nonneg _))
      (ae_of_all _ fun x => by
        refine tendsto_atTop_of_eventually_const (i₀ := ⌈|x|⌉₊) fun M hM => ?_
        have hle : |x| ≤ (M : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
        exact max_eq_right (by linarith))
    simpa only [integral_zero] using h
  rw [Metric.tendsto_atTop] at htail_lim
  obtain ⟨M, hM⟩ := htail_lim (ε / (3 * C)) (by positivity)
  have hM_lt : ∫ x, max (|x| - (M : ℝ)) 0 ∂μy < ε / (3 * C) := by
    have := hM M le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => le_max_right _ _)] at this
  let clamp : ℝ → ℝ := fun x => max (-(M : ℝ)) (min (M : ℝ) x)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_abs : ∀ x : ℝ, |clamp x| ≤ (M : ℝ) := fun x => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
  have hclamp_diff : ∀ x : ℝ, |x - clamp x| = max (|x| - (M : ℝ)) 0 := fun x => by
    unfold clamp
    by_cases h1 : (M : ℝ) ≤ x
    · have h0 : -(M : ℝ) ≤ (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
      rw [min_eq_left h1, max_eq_right h0, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M]), max_eq_left (by linarith)]
    · push Not at h1
      rw [min_eq_right h1.le]
      by_cases h2 : x ≤ -(M : ℝ)
      · rw [max_eq_left h2, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) M]), max_eq_left (by linarith)]
        ring
      · push Not at h2
        rw [max_eq_right h2.le, sub_self, abs_zero]
        have habs : |x| ≤ (M : ℝ) := abs_le.mpr ⟨h2.le, h1.le⟩
        exact (max_eq_right (by linarith)).symm
  let hbc : BoundedContinuousFunction ((Fin m → ℝ) × ℝ) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun p => g p.1 * clamp p.2, (g.continuous.comp continuous_fst).mul (hclamp_cont.comp continuous_snd)⟩
      (2 * (‖g‖ * (M : ℝ))) (fun p q => by
        dsimp only [ContinuousMap.coe_mk]
        rw [Real.dist_eq]
        have hp : |g p.1 * clamp p.2| ≤ ‖g‖ * (M : ℝ) := by
          rw [abs_mul]
          exact mul_le_mul (g.norm_coe_le_norm p.1) (hclamp_abs p.2) (abs_nonneg _) (norm_nonneg g)
        have hq : |g q.1 * clamp q.2| ≤ ‖g‖ * (M : ℝ) := by
          rw [abs_mul]
          exact mul_le_mul (g.norm_coe_le_norm q.1) (hclamp_abs q.2) (abs_nonneg _) (norm_nonneg g)
        calc |g p.1 * clamp p.2 - g q.1 * clamp q.2|
            ≤ |g p.1 * clamp p.2| + |g q.1 * clamp q.2| := abs_sub _ _
          _ ≤ ‖g‖ * (M : ℝ) + ‖g‖ * (M : ℝ) := add_le_add hp hq
          _ = 2 * (‖g‖ * (M : ℝ)) := by ring)
  have hlim_bc := hweak hbc
  rw [Metric.tendsto_atTop] at hlim_bc
  obtain ⟨N, hN⟩ := hlim_bc (ε / 3) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have h1 := integral_bc_mul_clamp_err (Pk k) (fk k) (hfk k) (yk k) (hyk k) hμy_int (hmyk k) g M hM_lt
  have h2 := integral_bc_mul_clamp_err P' f' hf' y' hy' hμy_int hmy' g M hM_lt
  have h3 := hN k hk
  rw [Real.dist_eq] at h3 ⊢
  change |∫ ω, g (fk k ω) * clamp (yk k ω) ∂(Pk k) - ∫ ω, g (f' ω) * clamp (y' ω) ∂P'| < ε / 3 at h3
  have htri : ∀ a b c d : ℝ, |a - d| ≤ |a - b| + |b - c| + |c - d| := fun a b c d => by
    calc |a - d| = |(a - b) + (b - c) + (c - d)| := by ring_nf
      _ ≤ |(a - b) + (b - c)| + |c - d| := abs_add_le _ _
      _ ≤ |a - b| + |b - c| + |c - d| := add_le_add (abs_add_le _ _) le_rfl
  have h2' : |∫ ω, g (f' ω) * clamp (y' ω) ∂P' - ∫ ω, g (f' ω) * y' ω ∂P'| < ε / 3 := by
    rwa [abs_sub_comm]
  linarith [htri (∫ ω, g (fk k ω) * yk k ω ∂(Pk k)) (∫ ω, g (fk k ω) * clamp (yk k ω) ∂(Pk k))
    (∫ ω, g (f' ω) * clamp (y' ω) ∂P') (∫ ω, g (f' ω) * y' ω ∂P')]

/-- An upcrossing chain of length `m` for `f : Q → ℝ` across `[a, b]`. -/
private def IsUpcrossingChain (f : Q → ℝ) (a b : ℝ) (m : ℕ) (u v : Fin m → Q) : Prop :=
  (∀ i, u i < v i) ∧
  (∀ (i : Fin m) (hi : i.1 + 1 < m), v i < u ⟨i.1 + 1, hi⟩) ∧
  (∀ i, f (u i) ≤ a) ∧
  (∀ i, b ≤ f (v i))

private lemma upcrossingsBefore_ge_of_chain {Ω : Type*} {f : ℕ → Ω → ℝ} {a b : ℝ} (hab : a < b)
    {N m : ℕ} {ω : Ω} {α β : Fin m → ℕ}
    (hαβ : ∀ i, α i < β i)
    (hβα : ∀ (i : Fin m) (hi : i.1 + 1 < m), β i < α ⟨i.1 + 1, hi⟩)
    (hβN : ∀ i, β i < N)
    (hfα : ∀ i, f (α i) ω ≤ a)
    (hfβ : ∀ i, b ≤ f (β i) ω) :
    m ≤ upcrossingsBefore a b f N ω := by
  have hle : ∀ (j : ℕ) (hj : j ≤ m),
      (∀ (hpos : 0 < j), upperCrossingTime a b f N j ω ≤ β ⟨j - 1, by omega⟩) ∧
      (∀ (hlt : j < m), lowerCrossingTime a b f N j ω ≤ α ⟨j, hlt⟩) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun h => (lt_irrefl 0 h).elim, fun hlt => ?_⟩
      rw [lowerCrossingTime_zero]
      exact hittingBtwn_le_of_mem (Nat.zero_le _) (le_trans (hαβ ⟨0, hlt⟩).le (hβN ⟨0, hlt⟩).le)
        (hfα ⟨0, hlt⟩)
    | succ j ih =>
      intro hj
      obtain ⟨_, hlow⟩ := ih (Nat.le_of_succ_le hj)
      have hlow_j : lowerCrossingTime a b f N j ω ≤ α ⟨j, hj⟩ := hlow hj
      have hup_j : upperCrossingTime a b f N (j + 1) ω ≤ β ⟨j, hj⟩ := by
        rw [upperCrossingTime_succ_eq]
        exact hittingBtwn_le_of_mem (hlow_j.trans (hαβ ⟨j, hj⟩).le) (hβN ⟨j, hj⟩).le (hfβ ⟨j, hj⟩)
      refine ⟨fun _ => hup_j, fun hlt => ?_⟩
      unfold lowerCrossingTime
      exact hittingBtwn_le_of_mem (hup_j.trans (hβα ⟨j, hj⟩ hlt).le)
        (le_trans (hαβ ⟨j + 1, hlt⟩).le (hβN ⟨j + 1, hlt⟩).le) (hfα ⟨j + 1, hlt⟩)
  cases m with
  | zero => exact Nat.zero_le _
  | succ m' =>
    have hup := (hle (m' + 1) le_rfl).1 (Nat.succ_pos m')
    have hltN : upperCrossingTime a b f N (m' + 1) ω < N := lt_of_le_of_lt hup (hβN ⟨m', by omega⟩)
    by_contra hlt
    push Not at hlt
    have heq : upperCrossingTime a b f N (m' + 1) ω = N :=
      upperCrossingTime_eq_of_upcrossingsBefore_lt hab hlt
    exact hltN.ne heq

private lemma canonical_Q_martingale_and_good_paths
    {Ω : ℕ → Type*} [instM : ∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (ℱ : ∀ n, Filtration Time (instM n))
    (X : ∀ n, Time → Ω n → ℝ) (hX : ∀ n t, Measurable (X n t))
    (hmart : ∀ n, Martingale (X n) (ℱ n) (P n))
    (μ : Time → ProbabilityMeasure ℝ)
    (hmarg : ∀ n t, (P n).map (X n t) = (μ t : Measure ℝ))
    {φ : ℕ → ℕ} {νLim : ProbabilityMeasure (Q → ℝ)}
    (hν : Tendsto (fun k : ℕ =>
      mkProb ((P (φ k)).map (fun ω q => X (φ k) (qToTime q) ω))
        (Measure.isProbabilityMeasure_map
          (measurable_pi_lambda _ fun q => hX (φ k) (qToTime q)).aemeasurable))
      atTop (𝓝 νLim)) :
    let P' : Measure (Q → ℝ) := (νLim : Measure (Q → ℝ))
    let Y : Q → (Q → ℝ) → ℝ := fun q ω => ω q
    (∀ q : Q, P'.map (Y q) = (μ (qToTime q) : Measure ℝ)) ∧
    Martingale Y (Filtration.natural Y (fun q => (measurable_pi_apply q).stronglyMeasurable)) P' ∧
    (∀ᵐ ω ∂P', (∃ M : ℝ, ∀ q : Q, |ω q| ≤ M) ∧
      (∀ a b : ℚ, a < b → ∃ K : ℕ, ∀ m u v, IsUpcrossingChain ω (a : ℝ) (b : ℝ) m u v → m ≤ K)) := by
  intro P' Y
  have hν_int : ∀ h : BoundedContinuousFunction (Q → ℝ) ℝ,
      Tendsto (fun k => ∫ ω, h (fun q => X (φ k) (qToTime q) ω) ∂(P (φ k))) atTop
        (𝓝 (∫ ω, h ω ∂P')) := by
    intro h
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) h
    refine h1.congr fun k => ?_
    exact integral_map (measurable_pi_lambda _ fun q => hX (φ k) (qToTime q)).aemeasurable
      h.continuous.aestronglyMeasurable
  -- 1. Marginals of P' at q : Q equal μ (qToTime q)
  have hP'_marg : ∀ q : Q, P'.map (Y q) = (μ (qToTime q) : Measure ℝ) := by
    intro q
    let νq : ProbabilityMeasure ℝ :=
      mkProb (P'.map (Y q)) (Measure.isProbabilityMeasure_map (measurable_pi_apply q).aemeasurable)
    have hlim1 : Tendsto (fun _ : ℕ => μ (qToTime q)) atTop (𝓝 νq) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro h
      let hQ : BoundedContinuousFunction (Q → ℝ) ℝ :=
        h.compContinuous ⟨fun ω => ω q, continuous_apply q⟩
      have hlim := hν_int hQ
      have h_lhs : ∀ k, ∫ ω, hQ (fun q' => X (φ k) (qToTime q') ω) ∂(P (φ k)) =
          ∫ x, h x ∂(μ (qToTime q)) := fun k => by
        change ∫ ω, h (X (φ k) (qToTime q) ω) ∂(P (φ k)) = _
        rw [← hmarg (φ k) (qToTime q),
          integral_map (hX (φ k) (qToTime q)).aemeasurable h.continuous.aestronglyMeasurable]
      have h_rhs : ∫ ω, hQ ω ∂P' = ∫ x, h x ∂νq := by
        change ∫ ω, h (Y q ω) ∂P' = ∫ x, h x ∂(P'.map (Y q))
        rw [integral_map (measurable_pi_apply q).aemeasurable h.continuous.aestronglyMeasurable]
      simpa only [h_lhs, h_rhs] using hlim
    have heq : νq = μ (qToTime q) :=
      tendsto_nhds_unique hlim1 tendsto_const_nhds
    exact congrArg Subtype.val heq
  -- Integrability of μ t and Y q
  have hμ_int : ∀ t : Time, Integrable (id : ℝ → ℝ) (μ t : Measure ℝ) := by
    intro t
    have h0 := (hmart 0).integrable t
    rw [← hmarg 0 t]
    exact (integrable_map_measure aestronglyMeasurable_id (hX 0 t).aemeasurable).mpr h0
  have hY_int : ∀ q : Q, Integrable (Y q) P' := by
    intro q
    exact (integrable_map_measure aestronglyMeasurable_id (measurable_pi_apply q).aemeasurable).mp
      (by rw [hP'_marg q]; exact hμ_int (qToTime q))
  -- 2. Y is a martingale on Q
  have hY_mart : Martingale Y (Filtration.natural Y (fun q => (measurable_pi_apply q).stronglyMeasurable)) P' := by
    refine martingale_of_forall_integral_bc_eq Y (fun q => measurable_pi_apply q) hY_int ?_
    intro m s q₀ q₁ hs hq g
    have hweak : ∀ (r : Q) (h : BoundedContinuousFunction ((Fin m → ℝ) × ℝ) ℝ),
        Tendsto (fun k => ∫ ω, h (fun i => X (φ k) (qToTime (s i)) ω, X (φ k) (qToTime r) ω) ∂(P (φ k)))
          atTop (𝓝 (∫ ω, h (fun i => Y (s i) ω, Y r ω) ∂P')) := by
      intro r h
      let hQ : BoundedContinuousFunction (Q → ℝ) ℝ :=
        h.compContinuous ⟨fun ω => (fun i => ω (s i), ω r),
          (continuous_pi fun i => continuous_apply (s i)).prodMk (continuous_apply r)⟩
      exact hν_int hQ
    have hlim1 := tendsto_integral_bc_mul_coord (fun k => P (φ k)) P'
      (fun k ω i => X (φ k) (qToTime (s i)) ω)
      (fun k => measurable_pi_lambda _ fun i => hX (φ k) (qToTime (s i)))
      (fun k => X (φ k) (qToTime q₁)) (fun k => hX (φ k) (qToTime q₁))
      (fun ω i => Y (s i) ω) (measurable_pi_lambda _ fun i => measurable_pi_apply (s i))
      (Y q₁) (measurable_pi_apply q₁) (μ (qToTime q₁)) (hμ_int (qToTime q₁))
      (fun k => hmarg (φ k) (qToTime q₁)) (hP'_marg q₁) (hweak q₁) g
    have hlim0 := tendsto_integral_bc_mul_coord (fun k => P (φ k)) P'
      (fun k ω i => X (φ k) (qToTime (s i)) ω)
      (fun k => measurable_pi_lambda _ fun i => hX (φ k) (qToTime (s i)))
      (fun k => X (φ k) (qToTime q₀)) (fun k => hX (φ k) (qToTime q₀))
      (fun ω i => Y (s i) ω) (measurable_pi_lambda _ fun i => measurable_pi_apply (s i))
      (Y q₀) (measurable_pi_apply q₀) (μ (qToTime q₀)) (hμ_int (qToTime q₀))
      (fun k => hmarg (φ k) (qToTime q₀)) (hP'_marg q₀) (hweak q₀) g
    have heq_k : ∀ k, ∫ ω, g (fun i => X (φ k) (qToTime (s i)) ω) * X (φ k) (qToTime q₁) ω ∂(P (φ k)) =
        ∫ ω, g (fun i => X (φ k) (qToTime (s i)) ω) * X (φ k) (qToTime q₀) ω ∂(P (φ k)) := by
      intro k
      set t₀ := qToTime q₀
      set t₁ := qToTime q₁
      have ht : t₀ ≤ t₁ := qToTime_strictMono.monotone hq
      have h_sm : StronglyMeasurable[ℱ (φ k) t₀] (fun ω => g (fun i => X (φ k) (qToTime (s i)) ω)) := by
        refine g.continuous.comp_stronglyMeasurable ?_
        exact (@measurable_pi_lambda _ (Fin m) (fun _ => ℝ) (ℱ (φ k) t₀) _
          (fun ω i => X (φ k) (qToTime (s i)) ω) fun i =>
            (((hmart (φ k)).1 (qToTime (s i))).mono
              ((ℱ (φ k)).mono (qToTime_strictMono.monotone (hs i)))).measurable).stronglyMeasurable
      have h_int1 : Integrable (fun ω => g (fun i => X (φ k) (qToTime (s i)) ω) * X (φ k) t₁ ω) (P (φ k)) :=
        ((hmart (φ k)).integrable t₁).bdd_mul (h_sm.mono ((ℱ (φ k)).le t₀)).aestronglyMeasurable
          (ae_of_all _ fun ω => g.norm_coe_le_norm _)
      have h_ce := condExp_mul_of_stronglyMeasurable_left h_sm h_int1 ((hmart (φ k)).integrable t₁)
      have h_mart_k := (hmart (φ k)).condExp_ae_eq ht
      calc ∫ ω, g (fun i => X (φ k) (qToTime (s i)) ω) * X (φ k) t₁ ω ∂(P (φ k))
          = ∫ ω, (P (φ k))[fun ω => g (fun i => X (φ k) (qToTime (s i)) ω) * X (φ k) t₁ ω | ℱ (φ k) t₀] ω ∂(P (φ k)) :=
            (integral_condExp ((ℱ (φ k)).le t₀)).symm
        _ = ∫ ω, g (fun i => X (φ k) (qToTime (s i)) ω) * X (φ k) t₀ ω ∂(P (φ k)) := by
            refine integral_congr_ae ?_
            filter_upwards [h_ce, h_mart_k] with ω hceω hmkω
            change (P (φ k))[(fun ω => g (fun i => X (φ k) (qToTime (s i)) ω)) * X (φ k) t₁ | ℱ (φ k) t₀] ω = _
            rw [hceω, Pi.mul_apply, hmkω]
    exact tendsto_nhds_unique hlim1 (hlim0.congr fun k => (heq_k k).symm)
  -- 3. Exhaust Q by increasing finsets F n containing qOne
  obtain ⟨enum, henum⟩ := exists_surjective_nat Q
  let F : ℕ → Finset Q := fun n => insert qOne ((Finset.range (n + 1)).image enum)
  have hF_one : ∀ n, qOne ∈ F n := fun n => Finset.mem_insert_self _ _
  have hF_mono : Monotone F := fun m n hmn =>
    Finset.insert_subset_insert qOne (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1)))
  have hF_cover : ∀ q : Q, ∃ n, q ∈ F n := fun q => by
    obtain ⟨n, rfl⟩ := henum q
    exact ⟨n, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self n)))⟩
  -- Helper: build ℕ-indexed martingale from F n
  let seqOf : ∀ n, ℕ → Q := fun n k =>
    (F n).orderEmbOfFin rfl ⟨min k ((F n).card - 1), by
      have hpos : 0 < (F n).card := Finset.card_pos.mpr ⟨qOne, hF_one n⟩
      omega⟩
  have hseq_mono : ∀ n, Monotone (seqOf n) := fun n i j hij =>
    ((F n).orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (min_le_min_right _ hij))
  have hseq_last : ∀ n k, (F n).card - 1 ≤ k → seqOf n k = qOne := by
    intro n k hk
    have hpos : 0 < (F n).card := Finset.card_pos.mpr ⟨qOne, hF_one n⟩
    apply le_antisymm
    · exact Subtype.coe_le_coe.mp (seqOf n k).2.2
    · -- qOne ∈ F n, so qOne = orderEmbOfFin j for some j ≤ card - 1
      have hmem_range : qOne ∈ Set.range ((F n).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hF_one n
      obtain ⟨j, hj⟩ := hmem_range
      rw [← hj]
      refine ((F n).orderEmbOfFin rfl).monotone ?_
      change j.1 ≤ min k ((F n).card - 1)
      rw [min_eq_right hk]
      omega
  let ℱ_Y := Filtration.natural Y (fun q => (measurable_pi_apply q).stronglyMeasurable)
  let 𝒢 : ℕ → Filtration ℕ (inferInstance : MeasurableSpace (Q → ℝ)) := fun n =>
    { seq := fun k => ℱ_Y (seqOf n k)
      mono' := fun i j hij => ℱ_Y.mono (hseq_mono n hij)
      le' := fun k => ℱ_Y.le (seqOf n k) }
  have hZ_mart : ∀ n, Martingale (fun k ω => Y (seqOf n k) ω) (𝒢 n) P' := fun n =>
    ⟨fun k => hY_mart.1 (seqOf n k), fun i j hij => hY_mart.2 (seqOf n i) (seqOf n j) (hseq_mono n hij)⟩
  -- 3a. Almost sure boundedness along Q
  have hbdd_ae : ∀ᵐ ω ∂P', ∃ M : ℝ, ∀ q : Q, |ω q| ≤ M := by
    have hbad : P' {ω | ∀ M : ℕ, ∃ q : Q, (M : ℝ) ≤ |ω q|} = 0 := by
      set B : ℕ → Set (Q → ℝ) := fun M => {ω | ∃ q : Q, (M : ℝ) ≤ |ω q|}
      have hB_le : ∀ M : ℕ, 0 < M → (M : ENNReal) * P' (B M) ≤ ENNReal.ofReal (∫ ω, |Y qOne ω| ∂P') := by
        intro M hMpos
        have hB_eq : B M = ⋃ n : ℕ, {ω | ∃ q ∈ F n, (M : ℝ) ≤ |ω q|} := by
          ext ω
          simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion]
          constructor
          · rintro ⟨q, hq⟩
            obtain ⟨n, hn⟩ := hF_cover q
            exact ⟨n, q, hn, hq⟩
          · rintro ⟨_, q, _, hq⟩
            exact ⟨q, hq⟩
        have hmono : Monotone (fun n => {ω : Q → ℝ | ∃ q ∈ F n, (M : ℝ) ≤ |ω q|}) := by
          intro i j hij ω ⟨q, hq, hle⟩
          exact ⟨q, hF_mono hij hq, hle⟩
        rw [hB_eq, hmono.measure_iUnion, ENNReal.mul_iSup]
        refine iSup_le fun n => ?_
        set N := (F n).card - 1
        have hsub : Submartingale (fun k ω => |Y (seqOf n k) ω|) (𝒢 n) P' := by
          have h1 := (hZ_mart n).submartingale
          have h2 := (hZ_mart n).neg.submartingale
          have hsup := h1.sup h2
          refine hsup.congr (fun k => continuous_abs.comp_stronglyMeasurable ((hZ_mart n).1 k))
            (fun k => ae_of_all _ fun ω => by simp [abs_eq_max_neg])
        have hmax := maximal_ineq hsub (fun k ω => abs_nonneg _) (ε := (M : NNReal)) N
        have hsub_set : {ω : Q → ℝ | ∃ q ∈ F n, (M : ℝ) ≤ |ω q|} ⊆
            {ω : Q → ℝ | ((M : NNReal) : ℝ) ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
              (fun k => |Y (seqOf n k) ω|)} := by
          intro ω ⟨q, hq, hle⟩
          have hmem_range : q ∈ Set.range ((F n).orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact hq
          obtain ⟨j, rfl⟩ := hmem_range
          have hjN : j.1 ∈ Finset.range (N + 1) := by
            rw [Finset.mem_range]; have hpos : 0 < (F n).card := Finset.card_pos.mpr ⟨qOne, hF_one n⟩; omega
          have hseqj : seqOf n j.1 = (F n).orderEmbOfFin rfl j := by
            dsimp only [seqOf]
            congr 1; ext
            have hpos : 0 < (F n).card := Finset.card_pos.mpr ⟨qOne, hF_one n⟩
            exact min_eq_left (by omega)
          calc ((M : NNReal) : ℝ) = (M : ℝ) := rfl
            _ ≤ |Y (seqOf n j.1) ω| := by rwa [hseqj]
            _ ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k => |Y (seqOf n k) ω|) :=
                Finset.le_sup' (fun k => |Y (seqOf n k) ω|) hjN
        calc (M : ENNReal) * P' {ω | ∃ q ∈ F n, (M : ℝ) ≤ |ω q|}
            ≤ (M : ENNReal) * P' {ω | ((M : NNReal) : ℝ) ≤
                (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k => |Y (seqOf n k) ω|)} :=
              mul_le_mul_right (measure_mono hsub_set) _
          _ ≤ ENNReal.ofReal (∫ ω in _, |Y (seqOf n N) ω| ∂P') := hmax
          _ ≤ ENNReal.ofReal (∫ ω, |Y qOne ω| ∂P') := by
              rw [hseq_last n N le_rfl]
              exact ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hY_int qOne).abs
                (ae_of_all _ fun _ => abs_nonneg _))
      have h_le : P' {ω | ∀ M : ℕ, ∃ q : Q, (M : ℝ) ≤ |ω q|} ≤ 0 := by
        apply le_of_forall_pos_le_add
        intro ε hε
        rw [zero_add]
        -- Pick M large enough that ofReal (∫ |Y qOne|) / M ≤ ε
        set C : ℝ := ∫ ω, |Y qOne ω| ∂P'
        obtain ⟨M, hM⟩ := exists_nat_gt (C / ε.toReal + 1)
        by_cases hεtop : ε = ⊤
        · rw [hεtop]; exact le_top
        have hεpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
        have hMpos : 0 < M := by
          have : (0 : ℝ) < C / ε.toReal + 1 := by
            have hC0 : 0 ≤ C := integral_nonneg fun _ => abs_nonneg _
            positivity
          exact_mod_cast this.trans hM
        have hsub : {ω : Q → ℝ | ∀ M : ℕ, ∃ q : Q, (M : ℝ) ≤ |ω q|} ⊆ B M := fun ω hω => hω M
        have hmul := hB_le M hMpos
        have hMne : (M : ENNReal) ≠ 0 := by exact_mod_cast hMpos.ne'
        have hMtop : (M : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top M
        calc P' {ω | ∀ M : ℕ, ∃ q : Q, (M : ℝ) ≤ |ω q|}
            ≤ P' (B M) := measure_mono hsub
          _ ≤ ENNReal.ofReal C / (M : ENNReal) := by
              rw [ENNReal.le_div_iff_mul_le (Or.inl hMne) (Or.inl hMtop), mul_comm]
              exact hmul
          _ ≤ ε := by
              rw [ENNReal.div_le_iff_le_mul (Or.inl hMne) (Or.inl hMtop)]
              rw [← ENNReal.ofReal_toReal hεtop, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul hεpos.le]
              apply ENNReal.ofReal_le_ofReal
              have h1 : C / ε.toReal < (M : ℝ) := by linarith
              rw [div_lt_iff₀ hεpos, mul_comm] at h1
              exact h1.le
      exact le_antisymm h_le zero_le
    rw [ae_iff]
    refine measure_mono_null ?_ hbad
    intro ω hω M
    push Not at hω
    obtain ⟨q, hq⟩ := hω (M : ℝ)
    exact ⟨q, hq.le⟩
  -- 3b. Almost sure finite rational upcrossings along Q
  have hup_ae : ∀ᵐ ω ∂P', ∀ a b : ℚ, a < b →
      ∃ K : ℕ, ∀ m u v, IsUpcrossingChain ω (a : ℝ) (b : ℝ) m u v → m ≤ K := by
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro b
    by_cases hab : a < b
    · have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      have hbad : P' {ω | ∀ K : ℕ, ∃ m u v, IsUpcrossingChain ω (a : ℝ) (b : ℝ) m u v ∧ K < m} = 0 := by
        set C : ℝ := (∫ ω, (Y qOne ω - (a : ℝ))⁺ ∂P') / ((b : ℝ) - (a : ℝ))
        have hC_nonneg : 0 ≤ C := div_nonneg (integral_nonneg fun _ => posPart_nonneg _) (by linarith)
        set E : ℕ → Set (Q → ℝ) := fun K =>
          {ω | ∃ m u v, IsUpcrossingChain ω (a : ℝ) (b : ℝ) m u v ∧ K < m}
        have hE_le : ∀ K : ℕ, ((K + 1 : ℕ) : ENNReal) * P' (E K) ≤ ENNReal.ofReal C := by
          intro K
          set En : ℕ → Set (Q → ℝ) := fun n =>
            {ω | ∃ m u v, (∀ i, u i ∈ F n ∧ v i ∈ F n) ∧
              IsUpcrossingChain ω (a : ℝ) (b : ℝ) m u v ∧ K < m}
          have hE_eq : E K = ⋃ n : ℕ, En n := by
            ext ω
            simp only [E, En, Set.mem_ofPred_eq, Set.mem_iUnion]
            constructor
            · rintro ⟨m, u, v, hch, hKm⟩
              have hu : ∀ i : Fin m, ∃ n, u i ∈ F n := fun i => hF_cover (u i)
              have hv : ∀ i : Fin m, ∃ n, v i ∈ F n := fun i => hF_cover (v i)
              choose nu hnu using hu
              choose nv hnv using hv
              let N₀ : ℕ := (Finset.univ.sup nu) ⊔ (Finset.univ.sup nv)
              refine ⟨N₀, m, u, v, fun i => ⟨hF_mono (le_trans (Finset.le_sup (Finset.mem_univ i)) le_sup_left) (hnu i),
                hF_mono (le_trans (Finset.le_sup (Finset.mem_univ i)) le_sup_right) (hnv i)⟩, hch, hKm⟩
            · rintro ⟨_, m, u, v, _, hch, hKm⟩
              exact ⟨m, u, v, hch, hKm⟩
          have hEn_mono : Monotone En := fun i j hij ω ⟨m, u, v, hmem, hch, hKm⟩ =>
            ⟨m, u, v, fun k => ⟨hF_mono hij (hmem k).1, hF_mono hij (hmem k).2⟩, hch, hKm⟩
          rw [hE_eq, hEn_mono.measure_iUnion, ENNReal.mul_iSup]
          refine iSup_le fun n => ?_
          set N := (F n).card
          have hsub_set : En n ⊆ {ω | ((K + 1 : ℕ) : ℝ) ≤ (upcrossingsBefore (a : ℝ) (b : ℝ)
              (fun k ω => Y (seqOf n k) ω) N ω : ℝ)} := by
            intro ω ⟨m, u, v, hmem, ⟨huv, hvu, hfa, hfb⟩, hKm⟩
            have hex : ∀ q ∈ F n, ∃ j : Fin (F n).card, (F n).orderEmbOfFin rfl j = q := fun q hq => by
              have : q ∈ Set.range ((F n).orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hq
              exact this
            choose α hα using fun i => hex (u i) (hmem i).1
            choose β hβ using fun i => hex (v i) (hmem i).2
            have hseq_eq : ∀ j : Fin (F n).card, seqOf n j.1 = (F n).orderEmbOfFin rfl j := fun j => by
              dsimp only [seqOf]
              congr 1; ext
              exact min_eq_left (by omega)
            have hm_le : m ≤ upcrossingsBefore (a : ℝ) (b : ℝ) (fun k ω => Y (seqOf n k) ω) N ω := by
              refine upcrossingsBefore_ge_of_chain habR (α := fun i => (α i).1) (β := fun i => (β i).1)
                ?_ ?_ ?_ ?_ ?_
              · intro i
                have : α i < β i := ((F n).orderEmbOfFin rfl).lt_iff_lt.mp (by rw [hα i, hβ i]; exact huv i)
                exact this
              · intro i hi
                have : β i < α ⟨i.1 + 1, hi⟩ :=
                  ((F n).orderEmbOfFin rfl).lt_iff_lt.mp (by rw [hβ i, hα _]; exact hvu i hi)
                exact this
              · intro i; exact (β i).2
              · intro i; change ω (seqOf n (α i).1) ≤ (a : ℝ); rw [hseq_eq (α i), hα i]; exact hfa i
              · intro i; change (b : ℝ) ≤ ω (seqOf n (β i).1); rw [hseq_eq (β i), hβ i]; exact hfb i
            exact_mod_cast Nat.succ_le_of_lt (lt_of_lt_of_le hKm hm_le)
          have hdoob := (hZ_mart n).submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part
            (a : ℝ) (b : ℝ) N
          have hseqN : seqOf n N = qOne := hseq_last n N (Nat.sub_le _ _)
          have hint_up : Integrable (fun ω => (upcrossingsBefore (a : ℝ) (b : ℝ)
              (fun k ω => Y (seqOf n k) ω) N ω : ℝ)) P' :=
            ((hZ_mart n).1.integrable_upcrossingsBefore (N := N) habR)
          have hint_le : ∫ ω, (upcrossingsBefore (a : ℝ) (b : ℝ)
              (fun k ω => Y (seqOf n k) ω) N ω : ℝ) ∂P' ≤ C := by
            rw [le_div_iff₀ (by linarith : (0 : ℝ) < (b : ℝ) - (a : ℝ)), mul_comm]
            simpa only [hseqN] using hdoob
          have hmarkov : ((K + 1 : ℕ) : ℝ) * (P' {ω | ((K + 1 : ℕ) : ℝ) ≤
              (upcrossingsBefore (a : ℝ) (b : ℝ) (fun k ω => Y (seqOf n k) ω) N ω : ℝ)}).toReal ≤ C := by
            have hmeas_set : MeasurableSet {ω | ((K + 1 : ℕ) : ℝ) ≤
                (upcrossingsBefore (a : ℝ) (b : ℝ) (fun k ω => Y (seqOf n k) ω) N ω : ℝ)} :=
              (measurable_from_top.comp ((hZ_mart n).1.measurable_upcrossingsBefore (N := N) habR)) measurableSet_Ici
            calc ((K + 1 : ℕ) : ℝ) * (P' _).toReal
                = ∫ _ in _, ((K + 1 : ℕ) : ℝ) ∂P' := by
                  rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
              _ ≤ ∫ ω in _, (upcrossingsBefore (a : ℝ) (b : ℝ)
                    (fun k ω => Y (seqOf n k) ω) N ω : ℝ) ∂P' := by
                  apply setIntegral_mono_on (integrable_const _).integrableOn hint_up.integrableOn hmeas_set
                  intro ω hω; exact hω
              _ ≤ ∫ ω, (upcrossingsBefore (a : ℝ) (b : ℝ)
                    (fun k ω => Y (seqOf n k) ω) N ω : ℝ) ∂P' :=
                  setIntegral_le_integral hint_up (ae_of_all _ fun _ => Nat.cast_nonneg _)
              _ ≤ C := hint_le
          calc ((K + 1 : ℕ) : ENNReal) * P' (En n)
              ≤ ((K + 1 : ℕ) : ENNReal) * P' {ω | ((K + 1 : ℕ) : ℝ) ≤
                  (upcrossingsBefore (a : ℝ) (b : ℝ) (fun k ω => Y (seqOf n k) ω) N ω : ℝ)} :=
                mul_le_mul_right (measure_mono hsub_set) _
            _ = ENNReal.ofReal (((K + 1 : ℕ) : ℝ) * (P' {ω | ((K + 1 : ℕ) : ℝ) ≤
                  (upcrossingsBefore (a : ℝ) (b : ℝ) (fun k ω => Y (seqOf n k) ω) N ω : ℝ)}).toReal) := by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
                  ENNReal.ofReal_toReal (measure_ne_top _ _)]
            _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hmarkov
        have h_le : P' {ω | ∀ K : ℕ, ∃ m u v, IsUpcrossingChain ω (a : ℝ) (b : ℝ) m u v ∧ K < m} ≤ 0 := by
          apply le_of_forall_pos_le_add
          intro ε hε
          rw [zero_add]
          by_cases hεtop : ε = ⊤
          · rw [hεtop]; exact le_top
          have hεpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
          obtain ⟨K, hK⟩ := exists_nat_gt (C / ε.toReal)
          have hsub : {ω | ∀ K : ℕ, ∃ m u v, IsUpcrossingChain ω (a : ℝ) (b : ℝ) m u v ∧ K < m} ⊆ E K :=
            fun ω hω => hω K
          have hKne : ((K + 1 : ℕ) : ENNReal) ≠ 0 := by positivity
          have hKtop : ((K + 1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
          calc P' _ ≤ P' (E K) := measure_mono hsub
            _ ≤ ENNReal.ofReal C / ((K + 1 : ℕ) : ENNReal) := by
                rw [ENNReal.le_div_iff_mul_le (Or.inl hKne) (Or.inl hKtop), mul_comm]
                exact hE_le K
            _ ≤ ε := by
                rw [ENNReal.div_le_iff_le_mul (Or.inl hKne) (Or.inl hKtop)]
                rw [← ENNReal.ofReal_toReal hεtop, ← ENNReal.ofReal_natCast,
                  ← ENNReal.ofReal_mul hεpos.le]
                apply ENNReal.ofReal_le_ofReal
                have h1 : C / ε.toReal < ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
                rw [div_lt_iff₀ hεpos, mul_comm] at h1
                exact h1.le
        exact le_antisymm h_le zero_le
      filter_upwards [compl_mem_ae_iff.mpr hbad] with ω hω _
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_lt] at hω
      exact hω
    · exact ae_of_all _ fun _ h => (hab h).elim
  exact ⟨hP'_marg, hY_mart, hbdd_ae.and hup_ae⟩

end CanonicalOnQ

/-! ### Section 4: Deterministic càdlàg regularization along `Q` -/

section CadlagRegularization

private def IsGoodPath (f : Q → ℝ) : Prop :=
  (∃ M : ℝ, ∀ q : Q, |f q| ≤ M) ∧
  (∀ a b : ℚ, a < b → ∃ K : ℕ, ∀ m u v, IsUpcrossingChain f (a : ℝ) (b : ℝ) m u v → m ≤ K)

private lemma exists_rat_between_of_lt {x y : ℝ} (hxy : x < y) :
    ∃ a b : ℚ, x < (a : ℝ) ∧ (a : ℝ) < (b : ℝ) ∧ (b : ℝ) < y := by
  obtain ⟨a, hxa, hay⟩ := exists_rat_btwn hxy
  obtain ⟨b, hab, hby⟩ := exists_rat_btwn hay
  exact ⟨a, b, hxa, hab, hby⟩

private lemma exists_right_limit_of_good {f : Q → ℝ} (hf : IsGoodPath f)
    {t : Time} (ht : t.1 < 1) :
    ∃ r : ℝ, Tendsto f (comap qToTime (𝓝[>] t)) (𝓝 r) := by
  obtain ⟨⟨M, hM⟩, hup⟩ := hf
  have hM0 : 0 ≤ M := (abs_nonneg (f qOne)).trans (hM qOne)
  -- The filter comap qToTime (𝓝[>] t) is NeBot because Q is dense in [0, 1]
  have hne : (comap qToTime (𝓝[>] t)).NeBot := by
    rw [comap_neBot_iff]
    intro s hs
    rw [Metric.mem_nhdsWithin_iff] at hs
    obtain ⟨ε, hε, hsub⟩ := hs
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t.1 < min 1 (t.1 + ε) from lt_min ht (by linarith))
    have hq_mem : q ∈ Set.Icc (0 : ℚ) 1 := by
      refine ⟨?_, ?_⟩
      · exact_mod_cast (le_trans t.2.1 hq1.le)
      · exact_mod_cast (hq2.le.trans (min_le_left _ _))
    refine ⟨⟨q, hq_mem⟩, hsub ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |(q : ℝ) - t.1| < ε
      rw [abs_of_pos (sub_pos.mpr hq1)]
      linarith [min_le_right 1 (t.1 + ε)]
    · exact hq1
  -- Compactness of [-M, M] gives a cluster point r
  have hmem_Icc : ∀ᶠ q in comap qToTime (𝓝[>] t), f q ∈ Set.Icc (-M) M :=
    Eventually.of_forall fun q => abs_le.mp (hM q)
  obtain ⟨r, -, hr_cl⟩ := isCompact_Icc.exists_clusterPt (f := map f (comap qToTime (𝓝[>] t)))
    (le_principal_iff.mpr hmem_Icc)
  refine ⟨r, ?_⟩
  by_contra hnot
  -- If f doesn't converge to r, there is a second cluster point r' ≠ r in [-M, M]
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq_set : ∃ᶠ q in comap qToTime (𝓝[>] t), f q ∈ Set.Icc (-M) M \ Metric.ball r ε := by
    refine hfreq.mono fun q hq => ⟨abs_le.mp (hM q), ?_⟩
    rw [Metric.mem_ball, not_lt]
    exact hq
  have hcomp2 : IsCompact (Set.Icc (-M) M \ Metric.ball r ε) :=
    isCompact_Icc.diff Metric.isOpen_ball
  have hne2 : (map f (comap qToTime (𝓝[>] t)) ⊓ 𝓟 (Set.Icc (-M) M \ Metric.ball r ε)).NeBot :=
    Filter.inf_principal_neBot_iff.mpr fun U hU => by
      obtain ⟨q, hq1, hq2⟩ := (hfreq_set.and_eventually hU).exists
      exact ⟨f q, hq2, hq1⟩
  obtain ⟨r', hr'_mem, hr'_cl⟩ := hcomp2.exists_clusterPt (f := map f (comap qToTime (𝓝[>] t)) ⊓
    𝓟 (Set.Icc (-M) M \ Metric.ball r ε)) inf_le_right
  have hr'_cl2 : ClusterPt r' (map f (comap qToTime (𝓝[>] t))) := hr'_cl.mono inf_le_left
  have hrr' : r ≠ r' := by
    intro heq; subst heq
    exact hr'_mem.2 (Metric.mem_ball_self hε)
  -- Order the two cluster points c₁ < c₂ and pick rationals c₁ < a < b < c₂
  obtain ⟨c₁, c₂, hc₁, hc₂, hlt⟩ :
      ∃ c₁ c₂, ClusterPt c₁ (map f (comap qToTime (𝓝[>] t))) ∧
        ClusterPt c₂ (map f (comap qToTime (𝓝[>] t))) ∧ c₁ < c₂ := by
    rcases lt_or_gt_of_ne hrr' with h | h
    · exact ⟨r, r', hr_cl, hr'_cl2, h⟩
    · exact ⟨r', r, hr'_cl2, hr_cl, h⟩
  obtain ⟨a, b, hca, hab, hbc⟩ := exists_rat_between_of_lt hlt
  have habQ : a < b := by exact_mod_cast hab
  obtain ⟨K, hK⟩ := hup a b habQ
  -- Helper: in any (t, s), we can find q ∈ Q with f q ≤ a and q' ∈ Q with b ≤ f q'
  have hfind_a : ∀ s : Q, t.1 < (s.1 : ℝ) → ∃ q : Q, t.1 < (q.1 : ℝ) ∧ q < s ∧ f q ≤ (a : ℝ) := by
    intro s hs
    have h1 : ∃ᶠ q in comap qToTime (𝓝[>] t), f q < (a : ℝ) := by
      have := (clusterPt_iff_frequently.mp hc₁) (Set.Iio (a : ℝ)) (Iio_mem_nhds hca)
      exact this
    have h2 : ∀ᶠ q in comap qToTime (𝓝[>] t), t.1 < (q.1 : ℝ) ∧ q < s := by
      rw [eventually_comap]
      have hts : t < qToTime s := Subtype.coe_lt_coe.mp hs
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hts)] with x hx1 hx2 q hq
      subst hq
      exact ⟨hx1, qToTime_strictMono.lt_iff_lt.mp hx2⟩
    obtain ⟨q, hfq, hqt, hqs⟩ := (h1.and_eventually h2).exists
    exact ⟨q, hqt, hqs, hfq.le⟩
  have hfind_b : ∀ s : Q, t.1 < (s.1 : ℝ) → ∃ q : Q, t.1 < (q.1 : ℝ) ∧ q < s ∧ (b : ℝ) ≤ f q := by
    intro s hs
    have h1 : ∃ᶠ q in comap qToTime (𝓝[>] t), (b : ℝ) < f q :=
      (clusterPt_iff_frequently.mp hc₂) (Set.Ioi (b : ℝ)) (Ioi_mem_nhds hbc)
    have h2 : ∀ᶠ q in comap qToTime (𝓝[>] t), t.1 < (q.1 : ℝ) ∧ q < s := by
      rw [eventually_comap]
      have hts : t < qToTime s := Subtype.coe_lt_coe.mp hs
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hts)] with x hx1 hx2 q hq
      subst hq
      exact ⟨hx1, qToTime_strictMono.lt_iff_lt.mp hx2⟩
    obtain ⟨q, hfq, hqt, hqs⟩ := (h1.and_eventually h2).exists
    exact ⟨q, hqt, hqs, hfq.le⟩
  -- Build a decreasing sequence of K + 1 pairs (v_j, u_j) approaching t from the right
  have hbuild : ∀ m : ℕ, ∃ (u v : Fin m → Q),
      (∀ i, t.1 < ((u i).1 : ℝ)) ∧ IsUpcrossingChain f (a : ℝ) (b : ℝ) m u v := by
    intro m
    induction m with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      obtain ⟨u, v, hut, huv, hvu, hfa, hfb⟩ := ih
      -- Pick upper bound s > t strictly below u 0 (or qOne if m = 0)
      have hs : ∃ s : Q, t.1 < (s.1 : ℝ) ∧ (∀ (hm : 0 < m), s < u ⟨0, hm⟩) := by
        cases m with
        | zero => exact ⟨qOne, by simpa [qOne] using ht, fun h => (lt_irrefl 0 h).elim⟩
        | succ m' =>
          have h0 := hut ⟨0, Nat.succ_pos m'⟩
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h0
          have hu1 : ((u ⟨0, Nat.succ_pos m'⟩).1 : ℝ) ≤ 1 := by exact_mod_cast (u ⟨0, Nat.succ_pos m'⟩).2.2
          have hq_mem : q ∈ Set.Icc (0 : ℚ) 1 :=
            ⟨by exact_mod_cast (le_trans t.2.1 hq1.le), by exact_mod_cast (hq2.le.trans hu1)⟩
          exact ⟨⟨q, hq_mem⟩, hq1, fun _ => (Rat.cast_lt (K := ℝ)).mp hq2⟩
      obtain ⟨s, hst, hsu⟩ := hs
      obtain ⟨v0, hv0t, hv0s, hfv0⟩ := hfind_b s hst
      obtain ⟨u0, hu0t, hu0v0, hfu0⟩ := hfind_a v0 hv0t
      refine ⟨Fin.cons u0 u, Fin.cons v0 v, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases hu0t (fun j => hut j) i
      · intro i; refine Fin.cases hu0v0 (fun j => huv j) i
      · intro i hi
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = 0 := Fin.ext hi0
          subst hi_eq
          have hm0 : 0 < m := Nat.lt_of_succ_lt_succ hi
          change Fin.cons (α := fun _ => Q) v0 v 0 < Fin.cons (α := fun _ => Q) u0 u (Fin.succ ⟨0, hm0⟩)
          rw [Fin.cons_zero, Fin.cons_succ]
          exact hv0s.trans (hsu hm0)
        · obtain ⟨j, hj_eq⟩ := Fin.eq_succ_of_ne_zero (i := i) (fun h => hi0 (by rw [h]; rfl))
          subst hj_eq
          have hj : j.1 + 1 < m := Nat.lt_of_succ_lt_succ hi
          change Fin.cons (α := fun _ => Q) v0 v j.succ < Fin.cons (α := fun _ => Q) u0 u (Fin.succ ⟨j.1 + 1, hj⟩)
          rw [Fin.cons_succ, Fin.cons_succ]
          exact hvu j hj
      · intro i; refine Fin.cases hfu0 (fun j => hfa j) i
      · intro i; refine Fin.cases hfv0 (fun j => hfb j) i
  obtain ⟨u, v, -, hch⟩ := hbuild (K + 1)
  have := hK (K + 1) u v hch
  omega

private lemma exists_left_limit_of_good {f : Q → ℝ} (hf : IsGoodPath f)
    {t : Time} (ht : 0 < t.1) :
    ∃ l : ℝ, Tendsto f (comap qToTime (𝓝[<] t)) (𝓝 l) := by
  obtain ⟨⟨M, hM⟩, hup⟩ := hf
  have hne : (comap qToTime (𝓝[<] t)).NeBot := by
    rw [comap_neBot_iff]
    intro s hs
    rw [Metric.mem_nhdsWithin_iff] at hs
    obtain ⟨ε, hε, hsub⟩ := hs
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (t.1 - ε) < t.1 from max_lt ht (by linarith))
    have hq_mem : q ∈ Set.Icc (0 : ℚ) 1 :=
      ⟨by exact_mod_cast ((le_max_left 0 (t.1 - ε)).trans hq1.le),
       by exact_mod_cast (hq2.le.trans t.2.2)⟩
    refine ⟨⟨q, hq_mem⟩, hsub ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |(q : ℝ) - t.1| < ε
      rw [abs_of_neg (sub_neg.mpr hq2)]
      linarith [le_max_right 0 (t.1 - ε)]
    · exact hq2
  have hmem_Icc : ∀ᶠ q in comap qToTime (𝓝[<] t), f q ∈ Set.Icc (-M) M :=
    Eventually.of_forall fun q => abs_le.mp (hM q)
  obtain ⟨l, -, hl_cl⟩ := isCompact_Icc.exists_clusterPt (f := map f (comap qToTime (𝓝[<] t)))
    (le_principal_iff.mpr hmem_Icc)
  refine ⟨l, ?_⟩
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq_set : ∃ᶠ q in comap qToTime (𝓝[<] t), f q ∈ Set.Icc (-M) M \ Metric.ball l ε :=
    hfreq.mono fun q hq => ⟨abs_le.mp (hM q), by rw [Metric.mem_ball, not_lt]; exact hq⟩
  have hne2 : (map f (comap qToTime (𝓝[<] t)) ⊓ 𝓟 (Set.Icc (-M) M \ Metric.ball l ε)).NeBot :=
    Filter.inf_principal_neBot_iff.mpr fun U hU => by
      obtain ⟨q, hq1, hq2⟩ := (hfreq_set.and_eventually hU).exists
      exact ⟨f q, hq2, hq1⟩
  obtain ⟨l', hl'_mem, hl'_cl⟩ := (isCompact_Icc.diff Metric.isOpen_ball).exists_clusterPt
    (f := map f (comap qToTime (𝓝[<] t)) ⊓ 𝓟 (Set.Icc (-M) M \ Metric.ball l ε)) inf_le_right
  have hl'_cl2 : ClusterPt l' (map f (comap qToTime (𝓝[<] t))) := hl'_cl.mono inf_le_left
  have hll' : l ≠ l' := fun heq => hl'_mem.2 (heq ▸ Metric.mem_ball_self hε)
  obtain ⟨c₁, c₂, hc₁, hc₂, hlt⟩ :
      ∃ c₁ c₂, ClusterPt c₁ (map f (comap qToTime (𝓝[<] t))) ∧
        ClusterPt c₂ (map f (comap qToTime (𝓝[<] t))) ∧ c₁ < c₂ := by
    rcases lt_or_gt_of_ne hll' with h | h
    · exact ⟨l, l', hl_cl, hl'_cl2, h⟩
    · exact ⟨l', l, hl'_cl2, hl_cl, h⟩
  obtain ⟨a, b, hca, hab, hbc⟩ := exists_rat_between_of_lt hlt
  have habQ : a < b := by exact_mod_cast hab
  obtain ⟨K, hK⟩ := hup a b habQ
  have hfind_a : ∀ s : Q, (s.1 : ℝ) < t.1 → ∃ q : Q, s < q ∧ (q.1 : ℝ) < t.1 ∧ f q ≤ (a : ℝ) := by
    intro s hs
    have h1 : ∃ᶠ q in comap qToTime (𝓝[<] t), f q < (a : ℝ) :=
      (clusterPt_iff_frequently.mp hc₁) (Set.Iio (a : ℝ)) (Iio_mem_nhds hca)
    have h2 : ∀ᶠ q in comap qToTime (𝓝[<] t), s < q ∧ (q.1 : ℝ) < t.1 := by
      rw [eventually_comap]
      have hst : qToTime s < t := Subtype.coe_lt_coe.mp hs
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hst)] with x hx1 hx2 q hq
      subst hq
      exact ⟨qToTime_strictMono.lt_iff_lt.mp hx2, hx1⟩
    obtain ⟨q, hfq, hsq, hqt⟩ := (h1.and_eventually h2).exists
    exact ⟨q, hsq, hqt, hfq.le⟩
  have hfind_b : ∀ s : Q, (s.1 : ℝ) < t.1 → ∃ q : Q, s < q ∧ (q.1 : ℝ) < t.1 ∧ (b : ℝ) ≤ f q := by
    intro s hs
    have h1 : ∃ᶠ q in comap qToTime (𝓝[<] t), (b : ℝ) < f q :=
      (clusterPt_iff_frequently.mp hc₂) (Set.Ioi (b : ℝ)) (Ioi_mem_nhds hbc)
    have h2 : ∀ᶠ q in comap qToTime (𝓝[<] t), s < q ∧ (q.1 : ℝ) < t.1 := by
      rw [eventually_comap]
      have hst : qToTime s < t := Subtype.coe_lt_coe.mp hs
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hst)] with x hx1 hx2 q hq
      subst hq
      exact ⟨qToTime_strictMono.lt_iff_lt.mp hx2, hx1⟩
    obtain ⟨q, hfq, hsq, hqt⟩ := (h1.and_eventually h2).exists
    exact ⟨q, hsq, hqt, hfq.le⟩
  -- Build an increasing sequence of K + 1 pairs (u_i, v_i) approaching t from the left
  have hbuild : ∀ m : ℕ, ∃ (u v : Fin m → Q),
      (∀ i, ((v i).1 : ℝ) < t.1) ∧ IsUpcrossingChain f (a : ℝ) (b : ℝ) m u v := by
    intro m
    induction m with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      obtain ⟨u, v, hvt, huv, hvu, hfa, hfb⟩ := ih
      have hs : ∃ s : Q, (s.1 : ℝ) < t.1 ∧ (∀ (hm : 0 < m), v ⟨m - 1, by omega⟩ < s) := by
        cases m with
        | zero =>
          exact ⟨⟨0, le_rfl, zero_le_one⟩, by simpa using ht, fun h => (lt_irrefl 0 h).elim⟩
        | succ m' =>
          have hlast := hvt ⟨m', Nat.lt_succ_self m'⟩
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlast
          have hv0 : (0 : ℝ) ≤ ((v ⟨m', Nat.lt_succ_self m'⟩).1 : ℝ) := by exact_mod_cast (v ⟨m', Nat.lt_succ_self m'⟩).2.1
          have hq_mem : q ∈ Set.Icc (0 : ℚ) 1 :=
            ⟨by exact_mod_cast (hv0.trans hq1.le), by exact_mod_cast (hq2.le.trans t.2.2)⟩
          exact ⟨⟨q, hq_mem⟩, hq2, fun _ => (Rat.cast_lt (K := ℝ)).mp hq1⟩
      obtain ⟨s, hst, hsv⟩ := hs
      obtain ⟨um, hsum, humt, hfum⟩ := hfind_a s hst
      obtain ⟨vm, humvm, hvmt, hfvm⟩ := hfind_b um humt
      refine ⟨Fin.snoc u um, Fin.snoc v vm, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.lastCases (by simpa using hvmt) (fun j => by simpa using hvt j) i
      · intro i; refine Fin.lastCases (by simpa using humvm) (fun j => by simpa using huv j) i
      · intro i hi
        by_cases hlast : i.1 + 1 = m
        · have hm0 : 0 < m := by omega
          have hi_cast : i = Fin.castSucc ⟨m - 1, by omega⟩ := by ext; simp; omega
          have hi1_eq : (⟨i.1 + 1, hi⟩ : Fin (m + 1)) = Fin.last m := by ext; simp [hlast]
          rw [hi1_eq, hi_cast, Fin.snoc_castSucc, Fin.snoc_last]
          exact (hsv hm0).trans hsum
        · have hi_lt : i.1 < m := by omega
          have hi1_lt : i.1 + 1 < m := by omega
          have hi_cast : i = Fin.castSucc ⟨i.1, hi_lt⟩ := by ext; rfl
          have hi1_cast : (⟨i.1 + 1, hi⟩ : Fin (m + 1)) = Fin.castSucc ⟨i.1 + 1, hi1_lt⟩ := by ext; rfl
          have hL : Fin.snoc (α := fun _ => Q) v vm i = v ⟨i.1, hi_lt⟩ := by
            conv_lhs => rw [hi_cast]
            simp only [Fin.snoc_castSucc]
          rw [hi1_cast, Fin.snoc_castSucc, hL]
          exact hvu ⟨i.1, hi_lt⟩ hi1_lt
      · intro i; refine Fin.lastCases (by simpa using hfum) (fun j => by simpa using hfa j) i
      · intro i; refine Fin.lastCases (by simpa using hfvm) (fun j => by simpa using hfb j) i
  obtain ⟨u, v, -, hch⟩ := hbuild (K + 1)
  have := hK (K + 1) u v hch
  omega

/-- Deterministic càdlàg regularization of a function `f : Q → ℝ`. -/
private noncomputable def cadlagReg (f : Q → ℝ) (t : Time) : ℝ :=
  if t.1 < 1 then limUnder (comap qToTime (𝓝[>] t)) f else f qOne

private lemma cadlagReg_tendsto_right {f : Q → ℝ} (hf : IsGoodPath f) {t : Time} (ht : t.1 < 1) :
    Tendsto f (comap qToTime (𝓝[>] t)) (𝓝 (cadlagReg f t)) := by
  simp only [cadlagReg, if_pos ht]
  exact tendsto_nhds_limUnder (exists_right_limit_of_good hf ht)

private lemma cadlagReg_isCadlag {f : Q → ℝ} (hf : IsGoodPath f) :
    IsCadlag (cadlagReg f) := by
  refine ⟨fun t => ?_, fun t ht => ?_⟩
  · -- Right-continuity at t
    by_cases ht1 : t.1 < 1
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hlim := cadlagReg_tendsto_right hf ht1
      rw [Metric.tendsto_nhds] at hlim
      have hev := hlim (ε / 2) (by linarith)
      rw [eventually_comap, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hδ_sub⟩ := hev
      refine ⟨δ, hδ, fun u hu hdist => ?_⟩
      rcases eq_or_lt_of_le (show t ≤ u from hu) with rfl | htu
      · simp [hε]
      · have hu1 : u.1 < 1 → dist (cadlagReg f u) (cadlagReg f t) < ε := by
          intro hu1
          have hlim_u := cadlagReg_tendsto_right hf hu1
          have hball : ∀ᶠ q in comap qToTime (𝓝[>] u), dist (f q) (cadlagReg f t) ≤ ε / 2 := by
            rw [eventually_comap]
            -- For x near u from the right, x ∈ (t, t + δ) ∩ (t, 1]
            have hball_u : Metric.ball t δ ∈ 𝓝[>] u :=
              nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hdist)
            have hgt_t : Set.Ioi t ∈ 𝓝[>] u :=
              nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds htu)
            filter_upwards [hball_u, hgt_t] with x hx1 hx2 q hq
            exact (hδ_sub hx1 hx2 q hq).le
          have hne : (comap qToTime (𝓝[>] u)).NeBot := by
            rw [comap_neBot_iff]
            intro s' hs'
            rw [Metric.mem_nhdsWithin_iff] at hs'
            obtain ⟨δ', hδ', hsub'⟩ := hs'
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show u.1 < min 1 (u.1 + δ') from lt_min hu1 (by linarith))
            have hqm : q ∈ Set.Icc (0 : ℚ) 1 :=
              ⟨by exact_mod_cast (le_trans u.2.1 hq1.le),
               by exact_mod_cast (hq2.le.trans (min_le_left _ _))⟩
            refine ⟨⟨q, hqm⟩, hsub' ⟨?_, hq1⟩⟩
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
            change |(q : ℝ) - u.1| < δ'
            rw [abs_of_pos (sub_pos.mpr hq1)]
            linarith [min_le_right 1 (u.1 + δ')]
          have hle : dist (cadlagReg f u) (cadlagReg f t) ≤ ε / 2 :=
            le_of_tendsto (hlim_u.dist tendsto_const_nhds) hball
          linarith
        by_cases hlt1 : u.1 < 1
        · exact hu1 hlt1
        · have hu_eq : u = qToTime qOne := by
            ext; simp only [qToTime, qOne, Rat.cast_one]; exact le_antisymm u.2.2 (le_of_not_gt hlt1)
          have h1 := hδ_sub hdist htu qOne hu_eq.symm
          have hreg : cadlagReg f u = f qOne := by simp [cadlagReg, hlt1]
          rw [hreg]
          linarith
    · -- t = 1: Set.Ici t = {t}
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨1, zero_lt_one, fun u hu _ => ?_⟩
      have hut : u = t := le_antisymm (Subtype.coe_le_coe.mp (u.2.2.trans (le_of_not_gt ht1))) hu
      simp [hut, hε]
  · -- Left limit at t > 0
    obtain ⟨l, hl⟩ := exists_left_limit_of_good hf ht
    refine ⟨l, ?_⟩
    rw [Metric.tendsto_nhds] at hl ⊢
    intro ε hε
    have hev := hl (ε / 2) (by linarith)
    rw [eventually_comap, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_sub⟩ := hev
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun u hdist hut => ?_⟩
    have hu1 : u.1 < 1 := lt_of_lt_of_le hut t.2.2
    have hlim_u := cadlagReg_tendsto_right hf hu1
    have hball : ∀ᶠ q in comap qToTime (𝓝[>] u), dist (f q) l ≤ ε / 2 := by
      rw [eventually_comap]
      have hball_u : Metric.ball t δ ∈ 𝓝[>] u :=
        nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hdist)
      have hlt_t : Set.Iio t ∈ 𝓝[>] u :=
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hut)
      filter_upwards [hball_u, hlt_t] with x hx1 hx2 q hq
      exact (hδ_sub hx1 hx2 q hq).le
    have hne : (comap qToTime (𝓝[>] u)).NeBot := by
      rw [comap_neBot_iff]
      intro s' hs'
      rw [Metric.mem_nhdsWithin_iff] at hs'
      obtain ⟨δ', hδ', hsub'⟩ := hs'
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show u.1 < min 1 (u.1 + δ') from lt_min hu1 (by linarith))
      have hqm : q ∈ Set.Icc (0 : ℚ) 1 :=
        ⟨by exact_mod_cast (le_trans u.2.1 hq1.le),
         by exact_mod_cast (hq2.le.trans (min_le_left _ _))⟩
      refine ⟨⟨q, hqm⟩, hsub' ⟨?_, hq1⟩⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |(q : ℝ) - u.1| < δ'
      rw [abs_of_pos (sub_pos.mpr hq1)]
      linarith [min_le_right 1 (u.1 + δ')]
    have hle : dist (cadlagReg f u) l ≤ ε / 2 :=
      le_of_tendsto (hlim_u.dist tendsto_const_nhds) hball
    linarith

private lemma cadlagReg_eq_lim_seq {f : Q → ℝ} (hf : IsGoodPath f) (t : Time)
    (q : ℕ → Q) (hq_ge : ∀ k, t < qToTime (q k))
    (hq_lim : Tendsto (fun k => qToTime (q k)) atTop (𝓝 t)) :
    Tendsto (fun k => f (q k)) atTop (𝓝 (cadlagReg f t)) := by
  have ht1 : t.1 < 1 := lt_of_lt_of_le (hq_ge 0) (qToTime (q 0)).2.2
  have h1 := cadlagReg_tendsto_right hf ht1
  have h2 : Tendsto q atTop (comap qToTime (𝓝[>] t)) := by
    rw [tendsto_comap_iff]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
      (Eventually.of_forall hq_ge)
  exact h1.comp h2

end CadlagRegularization

/-! ### Section 5: Upgrade finite-dimensional convergence to `[0, 1]` and assemble `OMA.solution` -/

section MainProof

private lemma exists_rat_seq_approaching (t : Time) (ht : t.1 < 1) :
    ∃ q : ℕ → Q, (∀ k, t < qToTime (q k)) ∧ Tendsto (fun k => qToTime (q k)) atTop (𝓝 t) := by
  have hstep : ∀ k : ℕ, ∃ q : Q, t < qToTime q ∧ (qToTime q).1 < t.1 + 1 / ((k : ℝ) + 1) := by
    intro k
    have hlt : t.1 < min 1 (t.1 + 1 / ((k : ℝ) + 1)) := lt_min ht (lt_add_of_pos_right _ (by positivity))
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
    have hr_mem : r ∈ Set.Icc (0 : ℚ) 1 :=
      ⟨by exact_mod_cast (le_trans t.2.1 hr1.le),
       by exact_mod_cast (hr2.le.trans (min_le_left _ _))⟩
    exact ⟨⟨r, hr_mem⟩, hr1, lt_of_lt_of_le hr2 (min_le_right _ _)⟩
  choose q hq1 hq2 using hstep
  refine ⟨q, hq1, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk => ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hq1 k)))]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hk_pos]
    have h2 : 1 / ε < (k : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_trans hk (Nat.le_succ k))
    rwa [div_lt_iff₀ hε, mul_comm] at h2
  linarith [hq2 k]

private lemma finDim_approx_err
    {m' : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (Z : Time → Ω₀ → ℝ) (hZ : ∀ s, Measurable (Z s))
    (t : Fin (m' + 1) → Time) (q : Fin (m' + 1) → Q)
    (f : BoundedContinuousFunction (Fin (m' + 1) → ℝ) ℝ)
    {ε R η₀ η : ℝ} (hε : 0 < ε) (hη₀_pos : 0 < η₀)
    (hη_le_η₀ : η ≤ η₀) (hη_le_one : η ≤ 1)
    (hη_le_eps : η ≤ ε / (24 * ((m' + 1 : ℕ) : ℝ) * (‖f‖ + 1)))
    (hη₀ : ∀ x ∈ Set.univ.pi (fun _ : Fin (m' + 1) => Set.Icc (-(R + 1)) (R + 1)),
      ∀ y ∈ Set.univ.pi (fun _ : Fin (m' + 1) => Set.Icc (-(R + 1)) (R + 1)),
      dist x y < η₀ → dist (f x) (f y) < ε / 12)
    (hR_Z : ∀ i, (P₀ {ω | R < |Z (qToTime (q i)) ω|}).toReal <
      ε / (24 * ((m' + 1 : ℕ) : ℝ) * (‖f‖ + 1)))
    (hη_Z : ∀ i, (P₀ {ω | η / 2 ≤ |Z (qToTime (q i)) ω - Z (t i) ω|}).toReal < η) :
    |∫ ω, f (fun i => Z (t i) ω) ∂P₀ - ∫ ω, f (fun i => Z (qToTime (q i)) ω) ∂P₀| < ε / 3 := by
  set Mf : ℝ := ‖f‖ + 1
  have hMf_pos : 0 < Mf := by positivity
  have hf_int : ∀ (s : Fin (m' + 1) → Time), Integrable (fun ω => f (fun i => Z (s i) ω)) P₀ := fun s =>
    (integrable_const ‖f‖).mono'
      (f.continuous.measurable.comp (measurable_pi_lambda _ fun i => hZ (s i))).aestronglyMeasurable
      (ae_of_all _ fun ω => f.norm_coe_le_norm _)
  rw [← integral_sub (hf_int t) (hf_int (fun i => qToTime (q i)))]
  set Bad : Set Ω₀ :=
    (⋃ i : Fin (m' + 1), {ω | R < |Z (qToTime (q i)) ω|}) ∪
    (⋃ i : Fin (m' + 1), {ω | η / 2 ≤ |Z (qToTime (q i)) ω - Z (t i) ω|})
  have hBad_meas : MeasurableSet Bad :=
    (MeasurableSet.iUnion fun i => (continuous_abs.measurable.comp (hZ (qToTime (q i)))) isOpen_Ioi.measurableSet).union
    (MeasurableSet.iUnion fun i => (continuous_abs.measurable.comp ((hZ (qToTime (q i))).sub (hZ (t i)))) measurableSet_Ici)
  have hBad_prob : (P₀ Bad).toReal < ε / (12 * Mf) := by
    have h1 : P₀ Bad ≤ (∑ i : Fin (m' + 1), P₀ {ω | R < |Z (qToTime (q i)) ω|}) +
        (∑ i : Fin (m' + 1), P₀ {ω | η / 2 ≤ |Z (qToTime (q i)) ω - Z (t i) ω|}) :=
      (measure_union_le _ _).trans (add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _))
    have hfin1 : (∑ i : Fin (m' + 1), P₀ {ω | R < |Z (qToTime (q i)) ω|}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top _ _
    have hfin2 : (∑ i : Fin (m' + 1), P₀ {ω | η / 2 ≤ |Z (qToTime (q i)) ω - Z (t i) ω|}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top _ _
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) h1
    rw [ENNReal.toReal_add hfin1 hfin2,
      ENNReal.toReal_sum (fun i _ => measure_ne_top _ _),
      ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)] at h2
    have hs1 : ∑ i : Fin (m' + 1), (P₀ {ω | R < |Z (qToTime (q i)) ω|}).toReal <
        ((m' + 1 : ℕ) : ℝ) * (ε / (24 * ((m' + 1 : ℕ) : ℝ) * Mf)) := by
      have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hR_Z i)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
    have hs2 : ∑ i : Fin (m' + 1), (P₀ {ω | η / 2 ≤ |Z (qToTime (q i)) ω - Z (t i) ω|}).toReal <
        ((m' + 1 : ℕ) : ℝ) * η := by
      have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hη_Z i)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
    have hcalc : ((m' + 1 : ℕ) : ℝ) * (ε / (24 * ((m' + 1 : ℕ) : ℝ) * Mf)) = ε / (24 * Mf) := by
      rw [← mul_div_assoc,
        show 24 * ((m' + 1 : ℕ) : ℝ) * Mf = (24 * Mf) * ((m' + 1 : ℕ) : ℝ) by ring,
        mul_comm ((m' + 1 : ℕ) : ℝ) ε, mul_div_mul_right _ _ (by positivity)]
    have hcalc2 : ((m' + 1 : ℕ) : ℝ) * η ≤ ε / (24 * Mf) := by
      calc ((m' + 1 : ℕ) : ℝ) * η
          ≤ ((m' + 1 : ℕ) : ℝ) * (ε / (24 * ((m' + 1 : ℕ) : ℝ) * Mf)) :=
            mul_le_mul_of_nonneg_left hη_le_eps (Nat.cast_nonneg _)
        _ = ε / (24 * Mf) := hcalc
    have hhalf : ε / (24 * Mf) + ε / (24 * Mf) = ε / (12 * Mf) := by
      rw [← add_div, show ε + ε = 2 * ε by ring, show 24 * Mf = 2 * (12 * Mf) by ring,
        mul_div_mul_left _ _ two_ne_zero]
    linarith
  have hgood_pt : ∀ ω ∉ Bad, |f (fun i => Z (t i) ω) - f (fun i => Z (qToTime (q i)) ω)| < ε / 12 := by
    intro ω hω
    simp only [Bad, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_lt, not_le] at hω
    obtain ⟨hRω, hηω⟩ := hω
    have hq_cube : (fun i => Z (qToTime (q i)) ω) ∈
        Set.univ.pi (fun _ : Fin (m' + 1) => Set.Icc (-(R + 1)) (R + 1)) := by
      intro i _; exact abs_le.mp ((hRω i).trans (by linarith))
    have ht_cube : (fun i => Z (t i) ω) ∈
        Set.univ.pi (fun _ : Fin (m' + 1) => Set.Icc (-(R + 1)) (R + 1)) := by
      intro i _
      have h1 : |Z (t i) ω| ≤ |Z (qToTime (q i)) ω| + |Z (qToTime (q i)) ω - Z (t i) ω| := by
        have := abs_sub_le (Z (t i) ω) (Z (qToTime (q i)) ω) 0
        rw [sub_zero, sub_zero, abs_sub_comm (Z (t i) ω)] at this
        linarith
      exact abs_le.mp (by linarith [hRω i, hηω i, hη_le_one])
    have hdist : dist (fun i => Z (t i) ω) (fun i => Z (qToTime (q i)) ω) < η₀ := by
      rw [dist_pi_lt_iff hη₀_pos]
      intro i
      rw [Real.dist_eq, abs_sub_comm]
      exact (hηω i).trans_le (by linarith [hη_le_η₀])
    exact (Real.dist_eq _ _).symm ▸ hη₀ _ ht_cube _ hq_cube hdist
  have h_abs_int : Integrable (fun ω => |f (fun i => Z (t i) ω) - f (fun i => Z (qToTime (q i)) ω)|) P₀ :=
    ((hf_int t).sub (hf_int (fun i => qToTime (q i)))).abs
  calc |∫ ω, (f (fun i => Z (t i) ω) - f (fun i => Z (qToTime (q i)) ω)) ∂P₀|
      ≤ ∫ ω, |f (fun i => Z (t i) ω) - f (fun i => Z (qToTime (q i)) ω)| ∂P₀ := abs_integral_le_integral_abs
    _ = (∫ ω in Bad, |f (fun i => Z (t i) ω) - f (fun i => Z (qToTime (q i)) ω)| ∂P₀) +
        (∫ ω in Badᶜ, |f (fun i => Z (t i) ω) - f (fun i => Z (qToTime (q i)) ω)| ∂P₀) :=
        (integral_add_compl hBad_meas h_abs_int).symm
    _ ≤ (2 * Mf * (P₀ Bad).toReal) + (ε / 12) := by
        apply add_le_add
        · calc ∫ ω in Bad, |f (fun i => Z (t i) ω) - f (fun i => Z (qToTime (q i)) ω)| ∂P₀
              ≤ ∫ _ in Bad, (2 * Mf) ∂P₀ := by
                apply setIntegral_mono_on h_abs_int.integrableOn (integrable_const _).integrableOn hBad_meas
                intro ω _
                calc |f (fun i => Z (t i) ω) - f (fun i => Z (qToTime (q i)) ω)|
                    ≤ |f (fun i => Z (t i) ω)| + |f (fun i => Z (qToTime (q i)) ω)| := abs_sub _ _
                  _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
                  _ ≤ 2 * Mf := by linarith
            _ = 2 * Mf * (P₀ Bad).toReal := by
                rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        · calc ∫ ω in Badᶜ, |f (fun i => Z (t i) ω) - f (fun i => Z (qToTime (q i)) ω)| ∂P₀
              ≤ ∫ _ in Badᶜ, (ε / 12) ∂P₀ := by
                apply setIntegral_mono_on h_abs_int.integrableOn (integrable_const _).integrableOn hBad_meas.compl
                intro ω hω; exact (hgood_pt ω hω).le
            _ = (P₀ Badᶜ).toReal * (ε / 12) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real]
            _ ≤ 1 * (ε / 12) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                have hle1 : P₀ Badᶜ ≤ 1 := (measure_mono (Set.subset_univ _)).trans (by simp)
                exact (ENNReal.toReal_mono ENNReal.one_ne_top hle1).trans (by simp)
            _ = ε / 12 := one_mul _
    _ < 2 * Mf * (ε / (12 * Mf)) + ε / 12 :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hBad_prob (mul_pos two_pos hMf_pos)) le_rfl
    _ = ε / 4 := by
        have h1 : 2 * Mf * (ε / (12 * Mf)) = ε / 6 := by
          rw [← mul_div_assoc, show 2 * Mf * ε = ε * (2 * Mf) by ring,
            show 12 * Mf = 6 * (2 * Mf) by ring,
            mul_div_mul_right _ _ (mul_ne_zero two_ne_zero hMf_pos.ne')]
        rw [h1]; ring
    _ < ε / 3 := by linarith

private theorem main_proof : type_of% @OMA.S_mo_223382.main := by
  classical
  intro Ω _ P _ ℱ X hX hcad hmart μ hmarg
  -- Step 1: Extract subsequence converging on Q → ℝ via Prokhorov
  obtain ⟨φ, hφ, νLim, hν⟩ := exists_subseq_tendsto_Q P X hX μ hmarg
  set P' : Measure (Q → ℝ) := (νLim : Measure (Q → ℝ))
  let Y : Q → (Q → ℝ) → ℝ := fun q ω => ω q
  -- Step 2: Canonical martingale Y on Q and a.s. good paths
  obtain ⟨hP'_marg, hY_mart, hgood_ae⟩ := canonical_Q_martingale_and_good_paths P ℱ X hX hmart μ hmarg hν
  -- Find a measurable full-measure subset Ω₀ ⊆ {ω | IsGoodPath ω}
  obtain ⟨Ω₀, hΩ₀_sub, hΩ₀_meas, hΩ₀_full⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood_ae)
  set Gset : Set (Q → ℝ) := Ω₀ᶜ
  have hG_meas : MeasurableSet Gset := hΩ₀_meas.compl
  have hG_good : ∀ ω ∈ Gset, IsGoodPath ω := fun ω hω =>
    by_contra fun hnot => hω (hΩ₀_sub hnot)
  have hG_ae : ∀ᵐ ω ∂P', ω ∈ Gset := compl_mem_ae_iff.mpr (by simpa [Gset] using hΩ₀_full)
  -- Step 3: Define càdlàg process X' on [0, 1]
  let X' : Time → (Q → ℝ) → ℝ := fun t ω => if ω ∈ Gset then cadlagReg ω t else 0
  have hX'_cadlag : ∀ ω, IsCadlag (fun t => X' t ω) := by
    intro ω
    by_cases hω : ω ∈ Gset
    · simp only [X', if_pos hω]
      exact cadlagReg_isCadlag (hG_good ω hω)
    · simp only [X', if_neg hω]
      exact ⟨fun t => continuousWithinAt_const, fun t _ => ⟨0, tendsto_const_nhds⟩⟩
  -- Measurability of X' t (pointwise limit of measurable functions along a rational sequence!)
  have hX'_meas : ∀ t : Time, Measurable (X' t) := by
    intro t
    by_cases ht1 : t.1 < 1
    · obtain ⟨q, hq_gt, hq_lim⟩ := exists_rat_seq_approaching t ht1
      refine measurable_of_tendsto_metrizable
        (f := fun k ω => if ω ∈ Gset then ω (q k) else 0)
        (fun k => Measurable.ite hG_meas (measurable_pi_apply (q k)) measurable_const) ?_
      rw [tendsto_pi_nhds]
      intro ω
      by_cases hω : ω ∈ Gset
      · simp only [X', if_pos hω]
        exact cadlagReg_eq_lim_seq (hG_good ω hω) t q hq_gt hq_lim
      · simp only [X', if_neg hω]
        exact tendsto_const_nhds
    · have ht_eq : X' t = fun ω => if ω ∈ Gset then ω qOne else 0 := by
        ext ω; dsimp only [X', cadlagReg]; simp only [ht1, ite_false]
      rw [ht_eq]
      exact Measurable.ite hG_meas (measurable_pi_apply qOne) measurable_const
  -- Step 4: Uniform-in-n right-continuity in probability from Section 1
  have hμ_int : ∀ t : Time, Integrable (id : ℝ → ℝ) (μ t : Measure ℝ) := fun t => by
    rw [← hmarg 0 t]
    exact (integrable_map_measure aestronglyMeasurable_id (hX 0 t).aemeasurable).mpr
      ((hmart 0).integrable t)
  have hphi_eq : ∀ (n : ℕ) (t : Time), ∫ ω, phi (X n t ω) ∂(P n) = ∫ x, phi x ∂(μ t) := fun n t => by
    rw [← hmarg n t, integral_map (hX n t).aemeasurable phi_continuous.aestronglyMeasurable]
  have hphi_eq_Y : ∀ (q : Q), ∫ ω, phi (Y q ω) ∂P' = ∫ x, phi x ∂(μ (qToTime q)) := fun q => by
    rw [← hP'_marg q, integral_map (measurable_pi_apply q).aemeasurable phi_continuous.aestronglyMeasurable]
  have hphi_rc : ∀ t : Time, ContinuousWithinAt (fun r => ∫ x, phi x ∂(μ r)) (Set.Ici t) t := by
    intro t
    have h0 := cadlag_martingale_phi_right_continuous (hmart 0) (hcad 0) t
    simpa only [hphi_eq 0] using h0
  -- Uniform tail bound: for any t, (μ t) {x | M < |x|} ≤ (∫ |x| dμ_1) / M
  have htail_unif : ∀ (t : Time) (M : ℝ), 0 < M →
      ((μ t : Measure ℝ) {x | M < |x|}).toReal ≤ (∫ x, |x| ∂(μ tOne)) / M := by
    intro t M hM
    have hle := martingale_abs_tail_le (hmart 0) t (M := 0) le_rfl
    have h0 : ∀ s : Time, ∫ ω, max (|X 0 s ω| - 0) 0 ∂(P 0) = ∫ x, |x| ∂(μ s) := fun s => by
      have heq : (fun ω => max (|X 0 s ω| - 0) 0) = fun ω => |X 0 s ω| := by
        ext ω; simp [abs_nonneg]
      rw [heq, ← hmarg 0 s, integral_map (hX 0 s).aemeasurable continuous_abs.aestronglyMeasurable]
    rw [h0 t, h0 tOne] at hle
    have hmark : M * ((μ t : Measure ℝ) {x | M < |x|}).toReal ≤ ∫ x, |x| ∂(μ t) := by
      have hm : MeasurableSet {x : ℝ | M < |x|} := continuous_abs.measurable isOpen_Ioi.measurableSet
      calc M * ((μ t : Measure ℝ) {x | M < |x|}).toReal
          = ∫ _ in {x | M < |x|}, M ∂(μ t) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        _ ≤ ∫ x in {x | M < |x|}, |x| ∂(μ t) := by
            apply setIntegral_mono_on (integrable_const M).integrableOn (hμ_int t).abs.integrableOn hm
            intro x hx; exact le_of_lt hx
        _ ≤ ∫ x, |x| ∂(μ t) :=
            setIntegral_le_integral (hμ_int t).abs (ae_of_all _ fun _ => abs_nonneg _)
    rw [le_div_iff₀ hM, mul_comm]
    exact hmark.trans hle
  -- Uniform right-continuity in probability for X n (uniformly in n)
  have hunif_rc : ∀ (t : Time) {ε : ℝ}, 0 < ε →
      ∃ δ > 0, ∀ (r : Time), t ≤ r → dist r t < δ →
        ∀ n, ((P n) {ω | ε ≤ |X n r ω - X n t ω|}).toReal < ε := by
    intro t ε hε
    set C₁ : ℝ := ∫ x, |x| ∂(μ tOne)
    have hC₁ : 0 ≤ C₁ := integral_nonneg fun _ => abs_nonneg _
    set M : ℝ := max 1 (4 * (C₁ + 1) / ε)
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have htail_M : ∀ s : Time, ((μ s : Measure ℝ) {x | M < |x|}).toReal < ε / 3 := by
      intro s
      have h1 := htail_unif s M hMpos
      have h2 : 4 * (C₁ + 1) / ε ≤ M := le_max_right _ _
      have h3 : C₁ / M < ε / 3 := by
        rw [div_lt_iff₀ hMpos]
        have h4 : C₁ < (ε / 3) * (4 * (C₁ + 1) / ε) := by
          have : (ε / 3) * (4 * (C₁ + 1) / ε) = 4 / 3 * (C₁ + 1) := by
            rw [div_mul_div_comm, show ε * (4 * (C₁ + 1)) = (4 * (C₁ + 1)) * ε by ring,
              mul_div_mul_right _ _ hε.ne']; ring
          linarith
        exact lt_of_lt_of_le h4 (mul_le_mul_of_nonneg_left h2 (by positivity))
      exact lt_of_le_of_lt h1 h3
    have hrc := Metric.continuousWithinAt_iff.mp (hphi_rc t)
      (ε ^ 3 / (6 * (1 + M ^ 2) ^ 2)) (by positivity)
    obtain ⟨δ, hδ, hδ_prop⟩ := hrc
    refine ⟨δ, hδ, fun r hr hdist n => ?_⟩
    have hbound := martingale_phi_diff_bound (hmart n) hr hMpos.le hε
    have hPt : ((P n) {ω | M < |X n t ω|}).toReal = ((μ t : Measure ℝ) {x | M < |x|}).toReal := by
      congr 1
      rw [← hmarg n t, Measure.map_apply (hX n t) (s := {x : ℝ | M < |x|}) (continuous_abs.measurable isOpen_Ioi.measurableSet)]
      rfl
    have hPr : ((P n) {ω | M < |X n r ω|}).toReal = ((μ r : Measure ℝ) {x | M < |x|}).toReal := by
      congr 1
      rw [← hmarg n r, Measure.map_apply (hX n r) (s := {x : ℝ | M < |x|}) (continuous_abs.measurable isOpen_Ioi.measurableSet)]
      rfl
    rw [hPt, hPr, hphi_eq n r, hphi_eq n t] at hbound
    have hphi_lt := hδ_prop hr hdist
    rw [Real.dist_eq] at hphi_lt
    have hdiff_le : ∫ x, phi x ∂(μ r) - ∫ x, phi x ∂(μ t) < ε ^ 3 / (6 * (1 + M ^ 2) ^ 2) :=
      lt_of_le_of_lt (le_abs_self _) hphi_lt
    have hterm3 : (2 * (1 + M ^ 2) ^ 2 / ε ^ 2) * (∫ x, phi x ∂(μ r) - ∫ x, phi x ∂(μ t)) < ε / 3 := by
      calc (2 * (1 + M ^ 2) ^ 2 / ε ^ 2) * (∫ x, phi x ∂(μ r) - ∫ x, phi x ∂(μ t))
          < (2 * (1 + M ^ 2) ^ 2 / ε ^ 2) * (ε ^ 3 / (6 * (1 + M ^ 2) ^ 2)) :=
            mul_lt_mul_of_pos_left hdiff_le (by positivity)
        _ = ε / 3 := by
            rw [div_mul_div_comm,
              show 2 * (1 + M ^ 2) ^ 2 * ε ^ 3 = ε * (2 * (1 + M ^ 2) ^ 2 * ε ^ 2) by ring,
              show ε ^ 2 * (6 * (1 + M ^ 2) ^ 2) = 3 * (2 * (1 + M ^ 2) ^ 2 * ε ^ 2) by ring,
              mul_div_mul_right _ _ (by positivity)]
    linarith [htail_M t, htail_M r]
  -- Step 5: Show X' (qToTime q) =ᵐ[P'] Y q for every q : Q
  have hX'_eq_Y : ∀ q : Q, X' (qToTime q) =ᵐ[P'] Y q := by
    intro q
    by_cases hq1 : (qToTime q).1 < 1
    · obtain ⟨qs, hqs_gt, hqs_lim⟩ := exists_rat_seq_approaching (qToTime q) hq1
      -- Show P' {ω | ε ≤ |X' (qToTime q) ω - Y q ω|} = 0 for every ε > 0
      have hzero : ∀ ε : ℝ, 0 < ε → P' {ω | ε ≤ |X' (qToTime q) ω - Y q ω|} = 0 := by
        intro ε hε
        -- For each k, bound P' {ω | ε / 2 ≤ |Y (qs k) ω - Y q ω|} using martingale_phi_diff_bound on Y
        have hY_rc : Tendsto (fun k => (P' {ω | ε / 2 ≤ |Y (qs k) ω - Y q ω|}).toReal) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro η hη
          set C₁ : ℝ := ∫ x, |x| ∂(μ tOne)
          have hC₁ : 0 ≤ C₁ := integral_nonneg fun _ => abs_nonneg _
          set M : ℝ := max 1 (4 * (C₁ + 1) / η)
          have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have htail_M : ∀ s : Time, ((μ s : Measure ℝ) {x | M < |x|}).toReal < η / 3 := by
            intro s
            have h1 := htail_unif s M hMpos
            have h2 : 4 * (C₁ + 1) / η ≤ M := le_max_right _ _
            have h3 : C₁ / M < η / 3 := by
              rw [div_lt_iff₀ hMpos]
              have h4 : C₁ < (η / 3) * (4 * (C₁ + 1) / η) := by
                have : (η / 3) * (4 * (C₁ + 1) / η) = 4 / 3 * (C₁ + 1) := by
                  rw [div_mul_div_comm, show η * (4 * (C₁ + 1)) = (4 * (C₁ + 1)) * η by ring,
                    mul_div_mul_right _ _ hη.ne']; ring
                linarith
              exact lt_of_lt_of_le h4 (mul_le_mul_of_nonneg_left h2 (by positivity))
            exact lt_of_le_of_lt h1 h3
          have hrc := Metric.continuousWithinAt_iff.mp (hphi_rc (qToTime q))
            (η * (ε / 2) ^ 2 / (6 * (1 + M ^ 2) ^ 2)) (by positivity)
          obtain ⟨δ, hδ, hδ_prop⟩ := hrc
          rw [Metric.tendsto_atTop] at hqs_lim
          obtain ⟨N, hN⟩ := hqs_lim δ hδ
          refine ⟨N, fun k hk => ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
          have hqle : q ≤ qs k := (qToTime_strictMono.lt_iff_lt.mp (hqs_gt k)).le
          have hbound := martingale_phi_diff_bound hY_mart hqle hMpos.le (by positivity : 0 < ε / 2)
          have hPq : (P' {ω | M < |Y q ω|}).toReal = ((μ (qToTime q) : Measure ℝ) {x | M < |x|}).toReal := by
            congr 1
            rw [← hP'_marg q, Measure.map_apply (f := Y q) (measurable_pi_apply q) (s := {x : ℝ | M < |x|})
              (continuous_abs.measurable isOpen_Ioi.measurableSet)]
            rfl
          have hPqs : (P' {ω | M < |Y (qs k) ω|}).toReal =
              ((μ (qToTime (qs k)) : Measure ℝ) {x | M < |x|}).toReal := by
            congr 1
            rw [← hP'_marg (qs k), Measure.map_apply (f := Y (qs k)) (measurable_pi_apply (qs k)) (s := {x : ℝ | M < |x|})
              (continuous_abs.measurable isOpen_Ioi.measurableSet)]
            rfl
          rw [hPq, hPqs, hphi_eq_Y (qs k), hphi_eq_Y q] at hbound
          have hphi_lt := hδ_prop (hqs_gt k).le (hN k hk)
          rw [Real.dist_eq] at hphi_lt
          have hdiff_le : ∫ x, phi x ∂(μ (qToTime (qs k))) - ∫ x, phi x ∂(μ (qToTime q)) <
              η * (ε / 2) ^ 2 / (6 * (1 + M ^ 2) ^ 2) := lt_of_le_of_lt (le_abs_self _) hphi_lt
          have hterm3 : (2 * (1 + M ^ 2) ^ 2 / (ε / 2) ^ 2) *
              (∫ x, phi x ∂(μ (qToTime (qs k))) - ∫ x, phi x ∂(μ (qToTime q))) < η / 3 := by
            calc _ < (2 * (1 + M ^ 2) ^ 2 / (ε / 2) ^ 2) * (η * (ε / 2) ^ 2 / (6 * (1 + M ^ 2) ^ 2)) :=
                  mul_lt_mul_of_pos_left hdiff_le (by positivity)
              _ = η / 3 := by
                  rw [div_mul_div_comm,
                    show 2 * (1 + M ^ 2) ^ 2 * (η * (ε / 2) ^ 2) = η * (2 * (1 + M ^ 2) ^ 2 * (ε / 2) ^ 2) by ring,
                    show (ε / 2) ^ 2 * (6 * (1 + M ^ 2) ^ 2) = 3 * (2 * (1 + M ^ 2) ^ 2 * (ε / 2) ^ 2) by ring,
                    mul_div_mul_right _ _ (by positivity)]
          linarith [htail_M (qToTime q), htail_M (qToTime (qs k))]
        -- Also Y (qs k) → X' (qToTime q) a.s. on Gset, hence in probability
        have hae_lim : ∀ᵐ ω ∂P', Tendsto (fun k => Y (qs k) ω) atTop (𝓝 (X' (qToTime q) ω)) := by
          filter_upwards [hG_ae] with ω hω
          simp only [X', if_pos hω]
          exact cadlagReg_eq_lim_seq (hG_good ω hω) (qToTime q) qs hqs_gt hqs_lim
        have hprob_lim : Tendsto (fun k => (P' {ω | ε / 2 ≤ |Y (qs k) ω - X' (qToTime q) ω|}).toReal)
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun k => P' {ω | ε / 2 ≤ |Y (qs k) ω - X' (qToTime q) ω|}) atTop (𝓝 0) := by
            have h_in_m := tendstoInMeasure_of_tendsto_ae (fun k => (measurable_pi_apply (qs k)).aestronglyMeasurable) hae_lim
            rw [tendstoInMeasure_iff_dist] at h_in_m
            have h2 := h_in_m (ε / 4) (by linarith)
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
              (fun _ => bot_le) (fun k => measure_mono fun ω hω => ?_)
            change ε / 4 ≤ dist (Y (qs k) ω) (X' (qToTime q) ω)
            change ε / 2 ≤ |Y (qs k) ω - X' (qToTime q) ω| at hω
            rw [Real.dist_eq]
            linarith
          simpa only [Function.comp_def, ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
        have hle_k : ∀ k, (P' {ω | ε ≤ |X' (qToTime q) ω - Y q ω|}).toReal ≤
            (P' {ω | ε / 2 ≤ |Y (qs k) ω - X' (qToTime q) ω|}).toReal +
            (P' {ω | ε / 2 ≤ |Y (qs k) ω - Y q ω|}).toReal := by
          intro k
          have hsub : {ω : Q → ℝ | ε ≤ |X' (qToTime q) ω - Y q ω|} ⊆
              {ω | ε / 2 ≤ |Y (qs k) ω - X' (qToTime q) ω|} ∪
              {ω | ε / 2 ≤ |Y (qs k) ω - Y q ω|} := by
            intro ω hω
            by_contra hnot
            simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
            change ε ≤ |X' (qToTime q) ω - Y q ω| at hω
            have htri : |X' (qToTime q) ω - Y q ω| ≤
                |Y (qs k) ω - X' (qToTime q) ω| + |Y (qs k) ω - Y q ω| := by
              rw [abs_sub_comm (Y (qs k) ω) (X' (qToTime q) ω)]
              exact abs_sub_le _ _ _
            linarith [hnot.1, hnot.2]
          have h1 : P' {ω | ε ≤ |X' (qToTime q) ω - Y q ω|} ≤
              P' {ω | ε / 2 ≤ |Y (qs k) ω - X' (qToTime q) ω|} +
              P' {ω | ε / 2 ≤ |Y (qs k) ω - Y q ω|} :=
            (measure_mono hsub).trans (measure_union_le _ _)
          have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
          rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
        have h0le : (P' {ω | ε ≤ |X' (qToTime q) ω - Y q ω|}).toReal ≤ 0 :=
          ge_of_tendsto (by simpa using hprob_lim.add hY_rc) (Eventually.of_forall hle_k)
        exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm h0le ENNReal.toReal_nonneg) |>.resolve_right
          (measure_ne_top _ _)
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {ω : Q → ℝ | ¬ X' (qToTime q) ω = Y q ω} ⊆
          ⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 1) ≤ |X' (qToTime q) ω - Y q ω|} := by
        intro ω hω
        rw [Set.mem_iUnion]
        have hpos : 0 < |X' (qToTime q) ω - Y q ω| := abs_pos.mpr (sub_ne_zero.mpr hω)
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / |X' (qToTime q) ω - Y q ω|)
        refine ⟨n, ?_⟩
        change 1 / ((n : ℝ) + 1) ≤ |X' (qToTime q) ω - Y q ω|
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have h1 : 1 / |X' (qToTime q) ω - Y q ω| < (n : ℝ) + 1 := lt_of_lt_of_le hn (by linarith)
        rw [div_lt_iff₀ hpos, mul_comm] at h1
        exact h1.le
      exact measure_mono_null hsub (measure_iUnion_null fun n => hzero _ (by positivity))
    · have hq_eq : q = qOne := by
        have h1 : (q.1 : ℝ) = 1 := le_antisymm (qToTime q).2.2 (le_of_not_gt hq1)
        exact Subtype.ext (show q.1 = (1 : ℚ) by exact_mod_cast h1)
      filter_upwards [hG_ae] with ω hω
      simp only [X', cadlagReg, if_pos hω, Y, hq_eq, qToTime, qOne, Rat.cast_one, lt_irrefl, ite_false]
  -- Step 6: Full finite-dimensional weak convergence at all t : Fin m → Time
  have hfinDim : ∀ (m : ℕ) (t : Fin m → Time),
      Tendsto (fun k => finDimLaw (P (φ k)) (X (φ k)) (hX (φ k)) t) atTop
        (𝓝 (finDimLaw P' X' hX'_meas t)) := by
    intro m t
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    -- Rewrite integrals on Fin m → ℝ as integrals over Ω (φ k) and Ω'
    have h_lhs : ∀ k, ∫ x, f x ∂(finDimLaw (P (φ k)) (X (φ k)) (hX (φ k)) t) =
        ∫ ω, f (fun i => X (φ k) (t i) ω) ∂(P (φ k)) := fun k =>
      integral_map (measurable_pi_lambda _ fun i => hX (φ k) (t i)).aemeasurable
        f.continuous.aestronglyMeasurable
    have h_rhs : ∫ x, f x ∂(finDimLaw P' X' hX'_meas t) =
        ∫ ω, f (fun i => X' (t i) ω) ∂P' :=
      integral_map (measurable_pi_lambda _ fun i => hX'_meas (t i)).aemeasurable
        f.continuous.aestronglyMeasurable
    simp_rw [h_lhs, h_rhs]
    cases m with
    | zero =>
      have hconst : ∀ k, (∫ ω, f (fun i => X (φ k) (t i) ω) ∂(P (φ k))) = f Fin.elim0 := fun k => by
        have : (fun ω => f (fun i => X (φ k) (t i) ω)) = fun _ => f Fin.elim0 := by
          ext ω; congr 1; ext i; exact Fin.elim0 i
        rw [this, integral_const, probReal_univ, one_smul]
      have hrhs0 : (∫ ω, f (fun i => X' (t i) ω) ∂P') = f Fin.elim0 := by
        have : (fun ω => f (fun i => X' (t i) ω)) = fun _ => f Fin.elim0 := by
          ext ω; congr 1; ext i; exact Fin.elim0 i
        rw [this, integral_const, probReal_univ, one_smul]
      simp_rw [hconst, hrhs0]
      exact tendsto_const_nhds
    | succ m' =>
      set Mf : ℝ := ‖f‖ + 1
      have hMf_pos : 0 < Mf := by positivity
      rw [Metric.tendsto_atTop]
      intro ε hε
      set C₁ : ℝ := ∫ x, |x| ∂(μ tOne)
      have hC₁ : 0 ≤ C₁ := integral_nonneg fun _ => abs_nonneg _
      -- Choose R large enough that μ_s {|x| > R} < ε / (24 * (m' + 1) * Mf) for all s
      set R : ℝ := max 1 (24 * ((m' + 1 : ℕ) : ℝ) * Mf * (C₁ + 1) / ε)
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have htail_R : ∀ s : Time, ((μ s : Measure ℝ) {x | R < |x|}).toReal <
          ε / (24 * ((m' + 1 : ℕ) : ℝ) * Mf) := by
        intro s
        have h1 := htail_unif s R hR_pos
        have h2 : 24 * ((m' + 1 : ℕ) : ℝ) * Mf * (C₁ + 1) / ε ≤ R := le_max_right _ _
        have h3 : C₁ / R < ε / (24 * ((m' + 1 : ℕ) : ℝ) * Mf) := by
          rw [div_lt_iff₀ hR_pos]
          have h4 : C₁ < (ε / (24 * ((m' + 1 : ℕ) : ℝ) * Mf)) *
              (24 * ((m' + 1 : ℕ) : ℝ) * Mf * (C₁ + 1) / ε) := by
            have : (ε / (24 * ((m' + 1 : ℕ) : ℝ) * Mf)) *
                (24 * ((m' + 1 : ℕ) : ℝ) * Mf * (C₁ + 1) / ε) = C₁ + 1 := by
              rw [div_mul_div_comm,
                show ε * (24 * ((m' + 1 : ℕ) : ℝ) * Mf * (C₁ + 1)) =
                  (C₁ + 1) * (24 * ((m' + 1 : ℕ) : ℝ) * Mf * ε) by ring,
                mul_div_cancel_right₀ _ (by positivity)]
            linarith
          exact lt_of_lt_of_le h4 (mul_le_mul_of_nonneg_left h2 (by positivity))
        exact lt_of_le_of_lt h1 h3
      -- Uniform continuity of f on the compact cube [-R - 1, R + 1]^(m'+1)
      have hcube_comp : IsCompact (Set.univ.pi fun _ : Fin (m' + 1) => Set.Icc (-(R + 1)) (R + 1)) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have huc := Metric.uniformContinuousOn_iff.mp (hcube_comp.uniformContinuousOn_of_continuous f.continuous.continuousOn)
        (ε / 12) (by positivity)
      obtain ⟨η₀, hη₀_pos, hη₀⟩ := huc
      set η : ℝ := min (min η₀ 1) (ε / (24 * ((m' + 1 : ℕ) : ℝ) * Mf))
      have hη_pos : 0 < η := lt_min (lt_min hη₀_pos zero_lt_one) (by positivity)
      have hη_le_η₀ : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
      have hη_le_one : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      have hη_le_eps : η ≤ ε / (24 * ((m' + 1 : ℕ) : ℝ) * Mf) := min_le_right _ _
      -- For each coordinate i : Fin (m' + 1), pick a rational q i ≥ t i close enough
      have hq_exists : ∀ i : Fin (m' + 1), ∃ q : Q, t i ≤ qToTime q ∧
          (∀ n, ((P n) {ω | η / 2 ≤ |X n (qToTime q) ω - X n (t i) ω|}).toReal < η) ∧
          (P' {ω | η / 2 ≤ |X' (qToTime q) ω - X' (t i) ω|}).toReal < η := by
        intro i
        by_cases hti1 : (t i).1 < 1
        · obtain ⟨δ, hδ, hδ_prop⟩ := hunif_rc (t i) (ε := η / 2) (by positivity)
          obtain ⟨qs, hqs_gt, hqs_lim⟩ := exists_rat_seq_approaching (t i) hti1
          have hprob_X' : Tendsto (fun j => (P' {ω | η / 2 ≤ |X' (qToTime (qs j)) ω - X' (t i) ω|}).toReal)
              atTop (𝓝 0) := by
            have hae : ∀ᵐ ω ∂P', Tendsto (fun j => X' (qToTime (qs j)) ω) atTop (𝓝 (X' (t i) ω)) :=
              ae_of_all _ fun ω => ((hX'_cadlag ω).1 (t i)).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqs_lim
                  (Eventually.of_forall fun j => (hqs_gt j).le))
            have h1 : Tendsto (fun j => P' {ω | η / 2 ≤ |X' (qToTime (qs j)) ω - X' (t i) ω|}) atTop (𝓝 0) := by
              have h_in_m := tendstoInMeasure_of_tendsto_ae
                (fun j => (hX'_meas (qToTime (qs j))).aestronglyMeasurable) hae
              rw [tendstoInMeasure_iff_dist] at h_in_m
              refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
                (h_in_m (η / 4) (by positivity)) (fun _ => bot_le) (fun j => measure_mono fun ω hω => ?_)
              change η / 4 ≤ dist (X' (qToTime (qs j)) ω) (X' (t i) ω)
              change η / 2 ≤ |X' (qToTime (qs j)) ω - X' (t i) ω| at hω
              rw [Real.dist_eq]
              linarith
            simpa only [Function.comp_def, ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
          rw [Metric.tendsto_atTop] at hqs_lim hprob_X'
          obtain ⟨N₁, hN₁⟩ := hqs_lim δ hδ
          obtain ⟨N₂, hN₂⟩ := hprob_X' η hη_pos
          let j := max N₁ N₂
          refine ⟨qs j, (hqs_gt j).le, fun n => (hδ_prop (qToTime (qs j)) (hqs_gt j).le (hN₁ j (le_max_left _ _)) n).trans (by linarith), ?_⟩
          have h2 := hN₂ j (le_max_right _ _)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h2
        · have hteq : t i = qToTime qOne := by
            ext; simp only [qToTime, qOne, Rat.cast_one]; exact le_antisymm (t i).2.2 (le_of_not_gt hti1)
          refine ⟨qOne, hteq.le, fun n => ?_, ?_⟩
          · rw [hteq]; simp [show ¬ η / 2 ≤ (0 : ℝ) by linarith, hη_pos]
          · rw [hteq]; simp [show ¬ η / 2 ≤ (0 : ℝ) by linarith, hη_pos]
      choose q hq_ge hq_Pn hq_P' using hq_exists
      -- Convergence along q on Q → ℝ
      let fQ : BoundedContinuousFunction (Q → ℝ) ℝ :=
        f.compContinuous ⟨fun ω i => ω (q i), continuous_pi fun i => continuous_apply (q i)⟩
      have hlim_q : Tendsto (fun k => ∫ ω, f (fun i => X (φ k) (qToTime (q i)) ω) ∂(P (φ k)))
          atTop (𝓝 (∫ ω, f (fun i => X' (qToTime (q i)) ω) ∂P')) := by
        have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) fQ
        have h_l : ∀ k, ∫ ω, fQ ω ∂((P (φ k)).map (fun ω q' => X (φ k) (qToTime q') ω)) =
            ∫ ω, f (fun i => X (φ k) (qToTime (q i)) ω) ∂(P (φ k)) := fun k =>
          integral_map (measurable_pi_lambda _ fun q' => hX (φ k) (qToTime q')).aemeasurable
            fQ.continuous.aestronglyMeasurable
        have h_r : ∫ ω, fQ ω ∂P' = ∫ ω, f (fun i => X' (qToTime (q i)) ω) ∂P' := by
          refine integral_congr_ae ?_
          have hall : ∀ᵐ ω ∂P', ∀ i : Fin (m' + 1), X' (qToTime (q i)) ω = Y (q i) ω :=
            ae_all_iff.mpr fun i => hX'_eq_Y (q i)
          filter_upwards [hall] with ω hω
          change f (fun i => ω (q i)) = f (fun i => X' (qToTime (q i)) ω)
          congr 1; ext i; exact (hω i).symm
        rw [h_r] at h1
        exact h1.congr fun k => h_l k
      rw [Metric.tendsto_atTop] at hlim_q
      obtain ⟨N, hN⟩ := hlim_q (ε / 3) (by positivity)
      refine ⟨N, fun k hk => ?_⟩
      have hA1 : |∫ ω, f (fun i => X (φ k) (t i) ω) ∂(P (φ k)) -
          ∫ ω, f (fun i => X (φ k) (qToTime (q i)) ω) ∂(P (φ k))| < ε / 3 := by
        refine finDim_approx_err (P (φ k)) (X (φ k)) (hX (φ k)) t q f hε hη₀_pos
          hη_le_η₀ hη_le_one hη_le_eps hη₀ (fun i => ?_) (fun i => hq_Pn i (φ k))
        have heq : (P (φ k)) {ω | R < |X (φ k) (qToTime (q i)) ω|} =
            (μ (qToTime (q i)) : Measure ℝ) {x | R < |x|} := by
          rw [← hmarg (φ k) (qToTime (q i)),
            Measure.map_apply (hX (φ k) (qToTime (q i))) (s := {x : ℝ | R < |x|}) (continuous_abs.measurable isOpen_Ioi.measurableSet)]
          rfl
        rw [heq]
        exact htail_R (qToTime (q i))
      have hA2 : |∫ ω, f (fun i => X' (t i) ω) ∂P' -
          ∫ ω, f (fun i => X' (qToTime (q i)) ω) ∂P'| < ε / 3 := by
        refine finDim_approx_err P' X' hX'_meas t q f hε hη₀_pos
          hη_le_η₀ hη_le_one hη_le_eps hη₀ (fun i => ?_) (fun i => hq_P' i)
        have hmap_eq : P'.map (X' (qToTime (q i))) = (μ (qToTime (q i)) : Measure ℝ) := by
          rw [Measure.map_congr (hX'_eq_Y (q i)), hP'_marg (q i)]
        have heq : P' {ω | R < |X' (qToTime (q i)) ω|} =
            (μ (qToTime (q i)) : Measure ℝ) {x | R < |x|} := by
          rw [← hmap_eq, Measure.map_apply (hX'_meas (qToTime (q i))) (s := {x : ℝ | R < |x|})
            (continuous_abs.measurable isOpen_Ioi.measurableSet)]
          rfl
        rw [heq]
        exact htail_R (qToTime (q i))
      have hA3 := hN k hk
      rw [Real.dist_eq] at hA3 ⊢
      have htri : ∀ a b c d : ℝ, |a - d| ≤ |a - b| + |b - c| + |c - d| := fun a b c d => by
        calc |a - d| = |(a - b) + (b - c) + (c - d)| := by ring_nf
          _ ≤ |(a - b) + (b - c)| + |c - d| := abs_add_le _ _
          _ ≤ |a - b| + |b - c| + |c - d| := add_le_add (abs_add_le _ _) le_rfl
      rw [abs_sub_comm] at hA2
      linarith [htri (∫ ω, f (fun i => X (φ k) (t i) ω) ∂(P (φ k)))
        (∫ ω, f (fun i => X (φ k) (qToTime (q i)) ω) ∂(P (φ k)))
        (∫ ω, f (fun i => X' (qToTime (q i)) ω) ∂P')
        (∫ ω, f (fun i => X' (t i) ω) ∂P')]
  -- Step 7: Marginals of X' equal μ t for all t : Time
  have hX'_marg : ∀ t : Time, P'.map (X' t) = (μ t : Measure ℝ) := by
    intro t
    have hfd1 := hfinDim 1 (fun _ => t)
    let νt : ProbabilityMeasure ℝ :=
      mkProb (P'.map (X' t)) (Measure.isProbabilityMeasure_map (hX'_meas t).aemeasurable)
    have hlim : Tendsto (fun _ : ℕ => μ t) atTop (𝓝 νt) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro h
      let h1 : BoundedContinuousFunction (Fin 1 → ℝ) ℝ :=
        h.compContinuous ⟨fun v => v 0, continuous_apply 0⟩
      have hlim1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hfd1) h1
      have h_l : ∀ k, ∫ v, h1 v ∂(finDimLaw (P (φ k)) (X (φ k)) (hX (φ k)) (fun _ : Fin 1 => t)) =
          ∫ x, h x ∂(μ t) := fun k => by
        change ∫ v, h1 v ∂((P (φ k)).map (fun ω (_ : Fin 1) => X (φ k) t ω)) = _
        rw [integral_map (measurable_pi_lambda _ fun _ => hX (φ k) t).aemeasurable
          h1.continuous.aestronglyMeasurable, ← hmarg (φ k) t,
          integral_map (hX (φ k) t).aemeasurable h.continuous.aestronglyMeasurable]
        rfl
      have h_r : ∫ v, h1 v ∂(finDimLaw P' X' hX'_meas (fun _ : Fin 1 => t)) = ∫ x, h x ∂νt := by
        change ∫ v, h1 v ∂(P'.map (fun ω (_ : Fin 1) => X' t ω)) = ∫ x, h x ∂(P'.map (X' t))
        rw [integral_map (measurable_pi_lambda _ fun _ => hX'_meas t).aemeasurable
          h1.continuous.aestronglyMeasurable,
          integral_map (hX'_meas t).aemeasurable h.continuous.aestronglyMeasurable]
        rfl
      simpa only [h_l, h_r] using hlim1
    have heq : νt = μ t := tendsto_nhds_unique hlim tendsto_const_nhds
    exact congrArg Subtype.val heq
  -- Step 8: X' is a martingale on Time with respect to its natural filtration
  have hX'_int : ∀ t : Time, Integrable (X' t) P' := fun t =>
    (integrable_map_measure aestronglyMeasurable_id (hX'_meas t).aemeasurable).mp
      (by rw [hX'_marg t]; exact hμ_int t)
  have hX'_mart : Martingale X' (Filtration.natural X' (fun t => (hX'_meas t).stronglyMeasurable)) P' := by
    refine martingale_of_forall_integral_bc_eq X' hX'_meas hX'_int ?_
    intro m s t₀ t₁ hs ht g
    have hweak : ∀ (r : Time) (h : BoundedContinuousFunction ((Fin m → ℝ) × ℝ) ℝ),
        Tendsto (fun k => ∫ ω, h (fun i => X (φ k) (s i) ω, X (φ k) r ω) ∂(P (φ k)))
          atTop (𝓝 (∫ ω, h (fun i => X' (s i) ω, X' r ω) ∂P')) := by
      intro r h
      let ts : Fin (m + 1) → Time := Fin.snoc s r
      let hf : BoundedContinuousFunction (Fin (m + 1) → ℝ) ℝ :=
        h.compContinuous ⟨fun v => (fun i => v i.castSucc, v (Fin.last m)),
          (continuous_pi fun i => continuous_apply i.castSucc).prodMk (continuous_apply (Fin.last m))⟩
      have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hfinDim (m + 1) ts)) hf
      have h_l : ∀ k, ∫ v, hf v ∂(finDimLaw (P (φ k)) (X (φ k)) (hX (φ k)) ts) =
          ∫ ω, h (fun i => X (φ k) (s i) ω, X (φ k) r ω) ∂(P (φ k)) := fun k => by
        change ∫ v, hf v ∂((P (φ k)).map (fun ω i => X (φ k) (ts i) ω)) = _
        rw [integral_map (measurable_pi_lambda _ fun i => hX (φ k) (ts i)).aemeasurable
          hf.continuous.aestronglyMeasurable]
        congr 1; ext ω; change h (fun i => X (φ k) (ts i.castSucc) ω, X (φ k) (ts (Fin.last m)) ω) = _
        simp [ts]
      have h_r : ∫ v, hf v ∂(finDimLaw P' X' hX'_meas ts) =
          ∫ ω, h (fun i => X' (s i) ω, X' r ω) ∂P' := by
        change ∫ v, hf v ∂(P'.map (fun ω i => X' (ts i) ω)) = _
        rw [integral_map (measurable_pi_lambda _ fun i => hX'_meas (ts i)).aemeasurable
          hf.continuous.aestronglyMeasurable]
        congr 1; ext ω; change h (fun i => X' (ts i.castSucc) ω, X' (ts (Fin.last m)) ω) = _
        simp [ts]
      simpa only [h_l, h_r] using hlim
    have hlim1 := tendsto_integral_bc_mul_coord (fun k => P (φ k)) P'
      (fun k ω i => X (φ k) (s i) ω) (fun k => measurable_pi_lambda _ fun i => hX (φ k) (s i))
      (fun k => X (φ k) t₁) (fun k => hX (φ k) t₁)
      (fun ω i => X' (s i) ω) (measurable_pi_lambda _ fun i => hX'_meas (s i))
      (X' t₁) (hX'_meas t₁) (μ t₁) (hμ_int t₁)
      (fun k => hmarg (φ k) t₁) (hX'_marg t₁) (hweak t₁) g
    have hlim0 := tendsto_integral_bc_mul_coord (fun k => P (φ k)) P'
      (fun k ω i => X (φ k) (s i) ω) (fun k => measurable_pi_lambda _ fun i => hX (φ k) (s i))
      (fun k => X (φ k) t₀) (fun k => hX (φ k) t₀)
      (fun ω i => X' (s i) ω) (measurable_pi_lambda _ fun i => hX'_meas (s i))
      (X' t₀) (hX'_meas t₀) (μ t₀) (hμ_int t₀)
      (fun k => hmarg (φ k) t₀) (hX'_marg t₀) (hweak t₀) g
    have heq_k : ∀ k, ∫ ω, g (fun i => X (φ k) (s i) ω) * X (φ k) t₁ ω ∂(P (φ k)) =
        ∫ ω, g (fun i => X (φ k) (s i) ω) * X (φ k) t₀ ω ∂(P (φ k)) := by
      intro k
      have h_sm : StronglyMeasurable[ℱ (φ k) t₀] (fun ω => g (fun i => X (φ k) (s i) ω)) := by
        refine g.continuous.comp_stronglyMeasurable ?_
        exact (@measurable_pi_lambda _ (Fin m) (fun _ => ℝ) (ℱ (φ k) t₀) _
          (fun ω i => X (φ k) (s i) ω) fun i =>
            (((hmart (φ k)).1 (s i)).mono ((ℱ (φ k)).mono (hs i))).measurable).stronglyMeasurable
      have h_int1 : Integrable (fun ω => g (fun i => X (φ k) (s i) ω) * X (φ k) t₁ ω) (P (φ k)) :=
        ((hmart (φ k)).integrable t₁).bdd_mul (h_sm.mono ((ℱ (φ k)).le t₀)).aestronglyMeasurable
          (ae_of_all _ fun ω => g.norm_coe_le_norm _)
      have h_ce := condExp_mul_of_stronglyMeasurable_left h_sm h_int1 ((hmart (φ k)).integrable t₁)
      have h_mart_k := (hmart (φ k)).condExp_ae_eq ht
      calc ∫ ω, g (fun i => X (φ k) (s i) ω) * X (φ k) t₁ ω ∂(P (φ k))
          = ∫ ω, (P (φ k))[fun ω => g (fun i => X (φ k) (s i) ω) * X (φ k) t₁ ω | ℱ (φ k) t₀] ω ∂(P (φ k)) :=
            (integral_condExp ((ℱ (φ k)).le t₀)).symm
        _ = ∫ ω, g (fun i => X (φ k) (s i) ω) * X (φ k) t₀ ω ∂(P (φ k)) := by
            refine integral_congr_ae ?_
            filter_upwards [h_ce, h_mart_k] with ω hceω hmkω
            change (P (φ k))[(fun ω => g (fun i => X (φ k) (s i) ω)) * X (φ k) t₁ | ℱ (φ k) t₀] ω = _
            rw [hceω, Pi.mul_apply, hmkω]
    exact tendsto_nhds_unique hlim1 (hlim0.congr fun k => (heq_k k).symm)
  exact ⟨φ, hφ, (Q → ℝ), inferInstance, P', inferInstance,
    Filtration.natural X' (fun t => (hX'_meas t).stronglyMeasurable), X', hX'_meas,
    hX'_cadlag, hX'_mart, hX'_marg, hfinDim⟩

end MainProof

end OMA.P_mo_223382

theorem OMA.solution : type_of% @OMA.S_mo_223382.main :=
  OMA.P_mo_223382.main_proof
