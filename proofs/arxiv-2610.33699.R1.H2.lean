import OMAReductions.R_arxiv_2610_33699_R1
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ZetaValues

-- Step arxiv-2610.33699.R1.H2 of reduction arxiv-2610.33699.R1.
-- Body A below is the ACCEPTED root proof proofs/arxiv-2610.33699.lean and body B the ACCEPTED step proof
-- proofs/arxiv-2610.33699.R1.H1.lean, both vendored verbatim; only their final theorems are renamed
-- (OMA.solution -> oma_root_main_arxiv_2610_33699 / oma_step_arxiv_2610_33699_R1_H1). All credit for those proofs goes to their authors.
-- The step is derived from both in the tail at the end of the file.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).

-- ===== body A: proofs/arxiv-2610.33699.lean (vendored verbatim) =====

namespace Arxiv261033699

open Filter Set MeasureTheory
open scoped ContDiff Nat Topology

/-- Complete monotonicity of a function on the positive real axis. -/
def CompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi 0) ∧
    ∀ (j : ℕ) (x : ℝ), 0 < x → 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j f x

/-- The completely monotonic degree of `f` on `(0, ∞)`. -/
noncomputable def degreeCM (f : ℝ → ℝ) : ℝ :=
  sSup {ρ : ℝ | 0 ≤ ρ ∧ CompletelyMonotone (fun x => x ^ ρ * f x)}

/-- The sign-normalized `n`-th Stirling series remainder `R_n(x)` for `log Γ(x)`. -/
noncomputable def remainder (n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ n *
    (Real.log (Real.Gamma x) - (x - 1 / 2) * Real.log x + x -
      (1 / 2) * Real.log (2 * Real.pi) -
      ∑ k ∈ Finset.Icc 1 n,
        (bernoulli (2 * k) : ℝ) / (2 * (k : ℝ) * (2 * (k : ℝ) - 1) * x ^ (2 * k - 1)))

/-- The fractional completely monotonic degree excess `δ_{n,m}` of `(-1)^m R_n^{(m)}`. -/
noncomputable def fractionalExcess (n m : ℕ) : ℝ :=
  degreeCM (fun x => (-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x) -
    (2 * (n : ℝ) + (m : ℝ) - 2)

/-- The cosine-integral constant `J = ∫_0^{2π} (1 - cos w) / w dw ≈ 2.4376533931`. -/
noncomputable def krasniqiJ : ℝ :=
  ∫ w in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos w) / w

/-- The universal scaled limit constant `2 π^2 / J ≈ 8.0976273566`. -/
noncomputable def limitConst : ℝ :=
  2 * Real.pi ^ 2 / krasniqiJ

/-! ### Section 1: Parametric Laplace transforms, CM closure, and Post-Widder concentration -/

private noncomputable def laplace (phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), phi t * Real.exp (-x * t)

private noncomputable def laplacePow (phi : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (-t) ^ k * phi t * Real.exp (-x * t)

private def LaplaceBound (phi : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable phi (volume.restrict (Ioi (0 : ℝ))) ∧
    ∀ (k : ℕ) (a : ℝ), 0 < a →
      IntegrableOn (fun t : ℝ => t ^ k * ‖phi t‖ * Real.exp (-a * t)) (Ioi 0)

private lemma integral_pow_mul_exp_neg (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-a * t) = (k ! : ℝ) / a ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := a) (by positivity) ha
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-a * t) =
      ∫ t in Ioi (0 : ℝ), t ^ ((k : ℝ) + 1 - 1) * Real.exp (-(a * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [add_sub_cancel_right, Real.rpow_natCast (x := t), neg_mul]
  rw [hcongr, h, Real.Gamma_nat_eq_factorial, one_div, Real.inv_rpow ha.le,
    show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast, inv_mul_eq_div]

private lemma integrableOn_pow_mul_exp_neg (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-a * t)) (Ioi 0) := by
  by_contra h
  have h0 : ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-a * t) = 0 := integral_undef h
  rw [integral_pow_mul_exp_neg k ha] at h0
  have hpos : (0 : ℝ) < (k ! : ℝ) / a ^ (k + 1) := by positivity
  exact hpos.ne' h0

private lemma integrableOn_rpow_mul_exp_neg {s a : ℝ} (hs : -1 < s) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-a * t)) (Ioi 0) := by
  by_contra h
  have h0 : ∫ t in Ioi (0 : ℝ), t ^ s * Real.exp (-a * t) = 0 := integral_undef h
  have heq : ∫ t in Ioi (0 : ℝ), t ^ s * Real.exp (-a * t) =
      (1 / a) ^ (s + 1) * Real.Gamma (s + 1) := by
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) ha]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [add_sub_cancel_right, neg_mul]
  rw [heq] at h0
  have hpos : 0 < (1 / a) ^ (s + 1) * Real.Gamma (s + 1) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith))
  exact hpos.ne' h0

private lemma laplaceBound_of_le_pow {phi : ℝ → ℝ}
    (hm : AEStronglyMeasurable phi (volume.restrict (Ioi (0 : ℝ))))
    {C : ℝ} {p : ℕ} (_hC : 0 ≤ C) (hb : ∀ t : ℝ, 0 < t → |phi t| ≤ C * (1 + t ^ p)) :
    LaplaceBound phi := by
  refine ⟨hm, fun k a ha => ?_⟩
  have hdom : IntegrableOn
      (fun t : ℝ => C * (t ^ k * Real.exp (-a * t)) + C * (t ^ (k + p) * Real.exp (-a * t)))
      (Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg k ha).const_mul C).add
      ((integrableOn_pow_mul_exp_neg (k + p) ha).const_mul C)
  refine hdom.mono' ?_ ?_
  · exact (((measurable_id.pow_const k).aestronglyMeasurable.mul hm.norm).mul
      ((measurable_id.const_mul (-a)).exp.aestronglyMeasurable))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hnn : 0 ≤ t ^ k * ‖phi t‖ * Real.exp (-a * t) := by positivity
    rw [Real.norm_of_nonneg hnn, Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left (hb t ht0) (show 0 ≤ t ^ k from by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-a * t)).le
    calc t ^ k * |phi t| * Real.exp (-a * t)
        ≤ t ^ k * (C * (1 + t ^ p)) * Real.exp (-a * t) := h2
      _ = C * (t ^ k * Real.exp (-a * t)) + C * (t ^ (k + p) * Real.exp (-a * t)) := by
          rw [pow_add]; ring

private lemma integrableOn_laplacePow {phi : ℝ → ℝ} (hphi : LaplaceBound phi) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => (-t) ^ k * phi t * Real.exp (-x * t)) (Ioi 0) := by
  refine (hphi.2 k x hx).mono' ?_ ?_
  · exact (((measurable_id.neg.pow_const k).aestronglyMeasurable.mul hphi.1).mul
      ((measurable_id.const_mul (-x)).exp.aestronglyMeasurable))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma hasDerivAt_laplacePow {phi : ℝ → ℝ} (hphi : LaplaceBound phi) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (laplacePow phi k) (laplacePow phi (k + 1) x) x := by
  have hx2 : 0 < x / 2 := half_pos hx
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun y t => (-t) ^ k * phi t * Real.exp (-y * t))
    (F' := fun y t => (-t) ^ (k + 1) * phi t * Real.exp (-y * t))
    (x₀ := x) (s := Ioi (x / 2))
    (bound := fun t => t ^ (k + 1) * ‖phi t‖ * Real.exp (-(x / 2) * t))
    (Ioi_mem_nhds (by linarith)) ?_ (integrableOn_laplacePow hphi k hx)
    (integrableOn_laplacePow hphi (k + 1) hx).aestronglyMeasurable ?_ (hphi.2 (k + 1) _ hx2) ?_).2
  · exact Filter.Eventually.of_forall fun y =>
      (((measurable_id.neg.pow_const k).aestronglyMeasurable.mul hphi.1).mul
        ((measurable_id.const_mul (-y)).exp.aestronglyMeasurable))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) y (hy : x / 2 < y)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ y _
    have hd : HasDerivAt (fun z : ℝ => Real.exp (-z * t)) ((-t) * Real.exp (-y * t)) y :=
      (((hasDerivAt_neg y).mul_const t).exp).congr_deriv (by ring)
    refine (hd.const_mul ((-t) ^ k * phi t)).congr_deriv ?_
    rw [pow_succ]; ring

private lemma contDiffOn_laplacePow {phi : ℝ → ℝ} (hphi : LaplaceBound phi) :
    ∀ (n k : ℕ), ContDiffOn ℝ n (laplacePow phi k) (Ioi 0)
  | 0, k => contDiffOn_zero.mpr fun x (hx : 0 < x) =>
      (hasDerivAt_laplacePow hphi k hx).continuousAt.continuousWithinAt
  | n + 1, k => by
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x (hx : 0 < x) =>
        (hasDerivAt_laplacePow hphi k hx).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, ?_⟩
      exact (contDiffOn_laplacePow hphi n (k + 1)).congr fun x (hx : 0 < x) =>
        (hasDerivAt_laplacePow hphi k hx).deriv

private lemma contDiffOn_laplace {phi : ℝ → ℝ} (hphi : LaplaceBound phi) :
    ContDiffOn ℝ ∞ (laplace phi) (Ioi 0) := by
  have heq : laplace phi = laplacePow phi 0 := by ext x; simp [laplace, laplacePow]
  rw [heq, contDiffOn_infty]
  exact fun n => contDiffOn_laplacePow hphi n 0

private lemma iteratedDeriv_laplacePow {phi : ℝ → ℝ} (hphi : LaplaceBound phi) :
    ∀ (j k : ℕ) {x : ℝ}, 0 < x → iteratedDeriv j (laplacePow phi k) x = laplacePow phi (k + j) x
  | 0, k, _, _ => by simp
  | j + 1, k, x, hx => by
      rw [iteratedDeriv_succ']
      have hev : deriv (laplacePow phi k) =ᶠ[𝓝 x] laplacePow phi (k + 1) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy using (hasDerivAt_laplacePow hphi k hy).deriv
      rw [hev.iteratedDeriv_eq, iteratedDeriv_laplacePow hphi j (k + 1) hx, add_right_comm,
        add_assoc]

private lemma neg_one_pow_iteratedDeriv_laplace {phi : ℝ → ℝ} (hphi : LaplaceBound phi) (j : ℕ)
    {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ j * iteratedDeriv j (laplace phi) x =
      ∫ t in Ioi (0 : ℝ), t ^ j * phi t * Real.exp (-x * t) := by
  have heq : laplace phi = laplacePow phi 0 := by ext y; simp [laplace, laplacePow]
  rw [heq, iteratedDeriv_laplacePow hphi j 0 hx, zero_add, laplacePow, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have : (-1 : ℝ) ^ j * (-t) ^ j = t ^ j := by rw [← mul_pow]; ring_nf
  rw [← mul_assoc, ← mul_assoc, this]

private lemma completelyMonotone_of_eqOn_laplace {f phi : ℝ → ℝ} (hphi : LaplaceBound phi)
    (hnn : ∀ t : ℝ, 0 < t → 0 ≤ phi t) (heq : EqOn f (laplace phi) (Ioi 0)) :
    CompletelyMonotone f := by
  refine ⟨(contDiffOn_laplace hphi).congr heq, fun j x hx => ?_⟩
  have hev : f =ᶠ[𝓝 x] laplace phi := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using heq hy
  rw [hev.iteratedDeriv_eq, neg_one_pow_iteratedDeriv_laplace hphi j hx]
  refine setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => ?_
  exact mul_nonneg (mul_nonneg (pow_nonneg ht.le j) (hnn t ht)) (Real.exp_pos _).le

private lemma completelyMonotone_rpow_neg {α : ℝ} (hα : 0 < α) :
    CompletelyMonotone (fun x : ℝ => x ^ (-α)) := by
  refine ⟨contDiffOn_id.rpow_const_of_ne fun x (hx : 0 < x) => hx.ne', fun j => ?_⟩
  suffices h : ∀ (β : ℝ), 0 < β → ∀ x : ℝ, 0 < x →
      iteratedDeriv j (fun y : ℝ => y ^ (-β)) x =
        (-1 : ℝ) ^ j * (∏ i ∈ Finset.range j, (β + (i : ℝ))) * x ^ (-β - (j : ℝ)) by
    intro x hx
    rw [h α hα x hx, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    exact mul_nonneg (Finset.prod_nonneg fun i _ => by positivity) (Real.rpow_pos_of_pos hx _).le
  induction j with
  | zero => intro β _ x _; simp
  | succ j ih =>
      intro β hβ x hx
      rw [iteratedDeriv_succ']
      have hev : deriv (fun y : ℝ => y ^ (-β)) =ᶠ[𝓝 x] fun y : ℝ => (-β) * y ^ (-(β + 1)) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        simpa [neg_add_rev, sub_eq_add_neg, add_comm] using (Real.hasDerivAt_rpow_const
          (p := -β) (Or.inl hy.ne')).deriv
      rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field, ih (β + 1) (by linarith) x hx,
        Finset.prod_range_succ']
      push_cast
      have hsub : -(β + 1) - (j : ℝ) = -β - ((j : ℝ) + 1) := by ring
      have hprod : ∏ k ∈ Finset.range j, (β + 1 + (k : ℝ)) =
          ∏ k ∈ Finset.range j, (β + ((k : ℝ) + 1)) :=
        Finset.prod_congr rfl fun k _ => by ring
      rw [hsub, hprod, pow_succ]
      ring

private lemma completelyMonotone_mul {f g : ℝ → ℝ}
    (hf : CompletelyMonotone f) (hg : CompletelyMonotone g) :
    CompletelyMonotone (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun j x hx => ?_⟩
  have hfx : ContDiffAt ℝ j f x :=
    (hf.1.contDiffAt (Ioi_mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hgx : ContDiffAt ℝ j g x :=
    (hg.1.contDiffAt (Ioi_mem_nhds hx)).of_le (by exact_mod_cast le_top)
  rw [show (fun x => f x * g x) = f * g from rfl, iteratedDeriv_mul hfx hgx, Finset.mul_sum]
  refine Finset.sum_nonneg fun i hi => ?_
  have hij : i ≤ j := Finset.mem_range_succ_iff.mp hi
  have hsign : (-1 : ℝ) ^ j = (-1 : ℝ) ^ i * (-1 : ℝ) ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_of_le hij]
  have hrew : (-1 : ℝ) ^ j * ((j.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (j - i) g x) =
      (j.choose i : ℝ) * ((-1 : ℝ) ^ i * iteratedDeriv i f x) *
        ((-1 : ℝ) ^ (j - i) * iteratedDeriv (j - i) g x) := by
    rw [hsign]; ring
  rw [hrew]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf.2 i x hx)) (hg.2 (j - i) x hx)

private lemma completelyMonotone_congr {f g : ℝ → ℝ} (h : EqOn f g (Ioi 0))
    (hf : CompletelyMonotone f) : CompletelyMonotone g := by
  refine ⟨hf.1.congr h.symm, fun j x hx => ?_⟩
  have hev : g =ᶠ[𝓝 x] f := by filter_upwards [Ioi_mem_nhds hx] with y hy using (h hy).symm
  rw [hev.iteratedDeriv_eq]
  exact hf.2 j x hx

private lemma degreeCM_le_of_not_cm {f : ℝ → ℝ} (hf0 : CompletelyMonotone f) {ρ₀ : ℝ}
    (_hρ₀ : 0 ≤ ρ₀) (hnot : ¬ CompletelyMonotone (fun x => x ^ ρ₀ * f x)) :
    degreeCM f ≤ ρ₀ := by
  refine csSup_le ⟨0, le_rfl, by simpa using hf0⟩ ?_
  rintro ρ ⟨_, hcm⟩
  by_contra hlt
  push Not at hlt
  apply hnot
  have hmul := completelyMonotone_mul (completelyMonotone_rpow_neg (sub_pos.mpr hlt)) hcm
  refine completelyMonotone_congr (fun x (hx : 0 < x) => ?_) hmul
  rw [← mul_assoc, ← Real.rpow_add hx]
  ring_nf

private lemma degreeCM_ge_of_cm {f : ℝ → ℝ} (_hf0 : CompletelyMonotone f) {ρ ρ₁ : ℝ}
    (hρ : 0 ≤ ρ) (hcm : CompletelyMonotone (fun x => x ^ ρ * f x))
    (hnot : ¬ CompletelyMonotone (fun x => x ^ ρ₁ * f x)) :
    ρ ≤ degreeCM f := by
  refine le_csSup ⟨ρ₁, ?_⟩ ⟨hρ, hcm⟩
  rintro σ ⟨_, hσ⟩
  by_contra hlt
  push Not at hlt
  apply hnot
  have hmul := completelyMonotone_mul (completelyMonotone_rpow_neg (sub_pos.mpr hlt)) hσ
  refine completelyMonotone_congr (fun x (hx : 0 < x) => ?_) hmul
  rw [← mul_assoc, ← Real.rpow_add hx]
  ring_nf

/-- Elementary Post-Widder concentration: if a continuous Laplace density `Ψ` of at most linear
growth is strictly negative at some `t₀ > 0`, then some high-order Laplace moment is negative,
refuting complete monotonicity without invoking Bernstein's theorem. -/
private lemma not_completelyMonotone_of_neg_density {f Ψ : ℝ → ℝ}
    (hcont : ContinuousOn Ψ (Ioi 0)) {M : ℝ} (hM : 0 ≤ M)
    (hlin : ∀ t : ℝ, 0 < t → |Ψ t| ≤ M * (1 + t))
    (heq : EqOn f (laplace Ψ) (Ioi 0)) {t₀ : ℝ} (ht₀ : 0 < t₀) (hneg : Ψ t₀ < 0) :
    ¬ CompletelyMonotone f := by
  have hΨ : LaplaceBound Ψ :=
    laplaceBound_of_le_pow (hcont.aestronglyMeasurable measurableSet_Ioi) (p := 1) hM fun t ht => by
      simpa using hlin t ht
  set η : ℝ := -Ψ t₀ / 2
  have hη : 0 < η := by simp only [η]; linarith
  have hnhds : Ψ ⁻¹' Iio (-η) ∈ 𝓝 t₀ :=
    (hcont.continuousAt (Ioi_mem_nhds ht₀)).preimage_mem_nhds
      (Iio_mem_nhds (by simp only [η]; linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  set K : ℝ := (M + η) / δ ^ 2
  have hK : 0 ≤ K := by positivity
  have hpwise : ∀ t : ℝ, 0 < t → Ψ t ≤ -η + K * (t - t₀) ^ 2 * (1 + t) := by
    intro t ht
    by_cases hd : |t - t₀| < δ
    · have ht' : Ψ t < -η := hball (by simpa [Real.dist_eq] using hd)
      have hterm : 0 ≤ K * (t - t₀) ^ 2 * (1 + t) := by positivity
      linarith
    · push Not at hd
      have hsq : δ ^ 2 ≤ (t - t₀) ^ 2 := by
        rw [← sq_abs (t - t₀)]
        exact pow_le_pow_left₀ hδ.le hd 2
      have h1 : 1 ≤ (t - t₀) ^ 2 / δ ^ 2 := (one_le_div (sq_pos_of_pos hδ)).mpr hsq
      have h2 : M + η ≤ K * (t - t₀) ^ 2 := by
        have : K * (t - t₀) ^ 2 = (M + η) * ((t - t₀) ^ 2 / δ ^ 2) := by simp [K]; ring
        rw [this]
        exact le_mul_of_one_le_right (by positivity) h1
      have h3 : (M + η) * (1 + t) ≤ K * (t - t₀) ^ 2 * (1 + t) :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      have h4 : Ψ t ≤ M * (1 + t) := (le_abs_self _).trans (hlin t ht)
      nlinarith
  have hrat : ∀ c : ℕ, Tendsto (fun k : ℕ => ((k : ℝ) + (c : ℝ)) / (k : ℝ)) atTop (𝓝 1) := by
    intro c
    have h1 : Tendsto (fun k : ℕ => 1 + (c : ℝ) / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hμ1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / (k : ℝ) * t₀) atTop (𝓝 t₀) := by
    simpa using (hrat 1).mul_const t₀
  have hμ2 : Tendsto (fun k : ℕ =>
      (((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2) atTop (𝓝 (t₀ ^ 2)) := by
    simpa using ((hrat 1).mul (hrat 2)).mul_const (t₀ ^ 2)
  have hμ3 : Tendsto (fun k : ℕ =>
      (((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) *
        (((k : ℝ) + 3) / (k : ℝ)) * t₀ ^ 3) atTop (𝓝 (t₀ ^ 3)) := by
    simpa using (((hrat 1).mul (hrat 2)).mul (hrat 3)).mul_const (t₀ ^ 3)
  have herr : Tendsto (fun k : ℕ =>
      -η + K * ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2 -
        2 * t₀ * (((k : ℝ) + 1) / (k : ℝ) * t₀) + t₀ ^ 2 +
        ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) *
          (((k : ℝ) + 3) / (k : ℝ)) * t₀ ^ 3 -
          2 * t₀ * ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2) +
          t₀ ^ 2 * (((k : ℝ) + 1) / (k : ℝ) * t₀)))) atTop (𝓝 (-η)) := by
    have hlim : -η + K * ((t₀ ^ 2 - 2 * t₀ * t₀ + t₀ ^ 2) +
        (t₀ ^ 3 - 2 * t₀ * t₀ ^ 2 + t₀ ^ 2 * t₀)) = -η := by ring
    nth_rw 2 [← hlim]
    exact (tendsto_const_nhds (x := -η)).add ((tendsto_const_nhds (x := K)).mul
      (((hμ2.sub (hμ1.const_mul (2 * t₀))).add (tendsto_const_nhds (x := t₀ ^ 2))).add
        ((hμ3.sub (hμ2.const_mul (2 * t₀))).add (hμ1.const_mul (t₀ ^ 2)))))
  obtain ⟨k, hk1, hklt⟩ : ∃ k : ℕ, 1 ≤ k ∧
      -η + K * ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2 -
        2 * t₀ * (((k : ℝ) + 1) / (k : ℝ) * t₀) + t₀ ^ 2 +
        ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) *
          (((k : ℝ) + 3) / (k : ℝ)) * t₀ ^ 3 -
          2 * t₀ * ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2) +
          t₀ ^ 2 * (((k : ℝ) + 1) / (k : ℝ) * t₀))) < 0 := by
    exact ((eventually_ge_atTop (1 : ℕ)).and
      (herr.eventually (gt_mem_nhds (by linarith)))).exists
  intro hcm
  set x : ℝ := (k : ℝ) / t₀
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 < x := div_pos hk0 ht₀
  have hnonneg := hcm.2 k x hx
  have hevf : f =ᶠ[𝓝 x] laplace Ψ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using heq hy
  rw [hevf.iteratedDeriv_eq, neg_one_pow_iteratedDeriv_laplace hΨ k hx] at hnonneg
  have hint := fun r : ℕ => integrableOn_pow_mul_exp_neg r hx
  set g : ℝ → ℝ := fun t =>
    (-η + K * t₀ ^ 2) * (t ^ k * Real.exp (-x * t)) +
    (K * (t₀ ^ 2 - 2 * t₀)) * (t ^ (k + 1) * Real.exp (-x * t)) +
    (K * (1 - 2 * t₀)) * (t ^ (k + 2) * Real.exp (-x * t)) +
    K * (t ^ (k + 3) * Real.exp (-x * t))
  have hg_int : IntegrableOn g (Ioi 0) :=
    ((((hint k).const_mul _).add ((hint (k + 1)).const_mul _)).add
      ((hint (k + 2)).const_mul _)).add ((hint (k + 3)).const_mul _)
  have hΨ_int : IntegrableOn (fun t : ℝ => t ^ k * Ψ t * Real.exp (-x * t)) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((integrableOn_laplacePow hΨ k hx).const_mul ((-1 : ℝ) ^ k))
      (fun t _ => ?_) measurableSet_Ioi
    have : (-1 : ℝ) ^ k * (-t) ^ k = t ^ k := by rw [← mul_pow]; ring_nf
    rw [← mul_assoc, ← mul_assoc, this]
  have hle : ∫ t in Ioi (0 : ℝ), t ^ k * Ψ t * Real.exp (-x * t) ≤ ∫ t in Ioi (0 : ℝ), g t := by
    refine setIntegral_mono_on hΨ_int hg_int measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have h1 := mul_le_mul_of_nonneg_left (hpwise t ht) (pow_nonneg ht.le k)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x * t)).le
    refine h2.trans_eq ?_
    simp only [g, pow_add, pow_one]
    ring
  have hg_val : ∫ t in Ioi (0 : ℝ), g t = ((k ! : ℝ) / x ^ (k + 1)) *
      (-η + K * ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2 -
        2 * t₀ * (((k : ℝ) + 1) / (k : ℝ) * t₀) + t₀ ^ 2 +
        ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) *
          (((k : ℝ) + 3) / (k : ℝ)) * t₀ ^ 3 -
          2 * t₀ * ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2) +
          t₀ ^ 2 * (((k : ℝ) + 1) / (k : ℝ) * t₀)))) := by
    have hsplit : ∫ t in Ioi (0 : ℝ), g t =
        (-η + K * t₀ ^ 2) * (∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-x * t)) +
        (K * (t₀ ^ 2 - 2 * t₀)) * (∫ t in Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-x * t)) +
        (K * (1 - 2 * t₀)) * (∫ t in Ioi (0 : ℝ), t ^ (k + 2) * Real.exp (-x * t)) +
        K * (∫ t in Ioi (0 : ℝ), t ^ (k + 3) * Real.exp (-x * t)) := by
      have hi0 := (hint k).const_mul (-η + K * t₀ ^ 2)
      have hi1 := (hint (k + 1)).const_mul (K * (t₀ ^ 2 - 2 * t₀))
      have hi2 := (hint (k + 2)).const_mul (K * (1 - 2 * t₀))
      have hi3 := (hint (k + 3)).const_mul K
      calc ∫ t in Ioi (0 : ℝ), g t
          = (∫ t in Ioi (0 : ℝ),
              ((-η + K * t₀ ^ 2) * (t ^ k * Real.exp (-x * t)) +
                (K * (t₀ ^ 2 - 2 * t₀)) * (t ^ (k + 1) * Real.exp (-x * t)) +
                (K * (1 - 2 * t₀)) * (t ^ (k + 2) * Real.exp (-x * t)))) +
              ∫ t in Ioi (0 : ℝ), K * (t ^ (k + 3) * Real.exp (-x * t)) :=
            integral_add ((hi0.add hi1).add hi2) hi3
        _ = (∫ t in Ioi (0 : ℝ),
              ((-η + K * t₀ ^ 2) * (t ^ k * Real.exp (-x * t)) +
                (K * (t₀ ^ 2 - 2 * t₀)) * (t ^ (k + 1) * Real.exp (-x * t)))) +
              (∫ t in Ioi (0 : ℝ), (K * (1 - 2 * t₀)) * (t ^ (k + 2) * Real.exp (-x * t))) +
              ∫ t in Ioi (0 : ℝ), K * (t ^ (k + 3) * Real.exp (-x * t)) := by
            exact congr_arg (· + ∫ t in Ioi (0 : ℝ), K * (t ^ (k + 3) * Real.exp (-x * t)))
              (integral_add (hi0.add hi1) hi2)
        _ = _ := by
            rw [integral_add hi0 hi1, integral_const_mul, integral_const_mul,
              integral_const_mul, integral_const_mul]
    rw [hsplit, integral_pow_mul_exp_neg k hx, integral_pow_mul_exp_neg (k + 1) hx,
      integral_pow_mul_exp_neg (k + 2) hx, integral_pow_mul_exp_neg (k + 3) hx]
    have hf1 : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf2 : ((k + 2)! : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hf3 : ((k + 3)! : ℝ) = ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [hf1, hf2, hf3]
    have hxne : x ≠ 0 := hx.ne'
    have hkne : (k : ℝ) ≠ 0 := hk0.ne'
    have ht0ne : t₀ ≠ 0 := ht₀.ne'
    have hxt : 1 / x = t₀ / (k : ℝ) := by simp [x]
    simp only [pow_succ _ (k + 1), pow_succ _ (k + 2), pow_succ _ (k + 3)]
    have hx1 : (k ! : ℝ) / x ^ (k + 1) ≠ 0 := by positivity
    rw [show x ^ (k + 1) * x * x * x = x ^ (k + 1) * x ^ 3 by ring,
      show x ^ (k + 1) * x * x = x ^ (k + 1) * x ^ 2 by ring]
    simp only [x]
    field_simp
    ring
  have hpos : (0 : ℝ) < (k ! : ℝ) / x ^ (k + 1) := by positivity
  have : ∫ t in Ioi (0 : ℝ), g t < 0 := by
    rw [hg_val]; exact mul_neg_of_pos_of_neg hpos hklt
  linarith

/-! ### Section 2: Binet's second log-Gamma integral and Stirling remainder representation -/

private noncomputable def twoPiMul (j : ℕ) : ℝ :=
  2 * Real.pi * ((j : ℝ) + 1)

private lemma twoPiMul_pos (j : ℕ) : 0 < twoPiMul j := by
  unfold twoPiMul; positivity

private lemma two_pi_le_twoPiMul (j : ℕ) : 2 * Real.pi ≤ twoPiMul j := by
  unfold twoPiMul
  have : (1 : ℝ) ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
  nlinarith [Real.pi_pos]

private noncomputable def binetKernel (n : ℕ) (t : ℝ) : ℝ :=
  2 * ∑' j : ℕ, t ^ (2 * n) / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2))

private lemma summable_inv_twoPiMul_pow {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun j : ℕ => 1 / twoPiMul j ^ p) := by
  have hs : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ p) := by
    have h0 : Summable (fun j : ℕ => 1 / (j : ℝ) ^ p) :=
      Real.summable_one_div_nat_pow.mpr (by omega : 1 < p)
    exact ((summable_nat_add_iff 1).mpr h0).congr fun j => by push_cast; rfl
  refine (hs.mul_left (1 / (2 * Real.pi) ^ p)).congr fun j => ?_
  unfold twoPiMul; field_simp; rw [mul_pow]

private lemma summable_binetKernel (n : ℕ) (t : ℝ) :
    Summable (fun j : ℕ => t ^ (2 * n) / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2))) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    ((summable_inv_twoPiMul_pow (show 2 ≤ 2 * n + 2 by omega)).mul_left (t ^ (2 * n)))
  · have : 0 ≤ t ^ (2 * n) := Even.pow_nonneg (even_two_mul n) t
    have hc := twoPiMul_pos j
    positivity
  · have ht : 0 ≤ t ^ (2 * n) := Even.pow_nonneg (even_two_mul n) t
    have hc := twoPiMul_pos j
    rw [mul_one_div, pow_add]
    exact div_le_div_of_nonneg_left ht (by positivity)
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) (by positivity))

private lemma binetKernel_nonneg (n : ℕ) (t : ℝ) : 0 ≤ binetKernel n t := by
  unfold binetKernel
  refine mul_nonneg zero_le_two (tsum_nonneg fun j => ?_)
  have ht : 0 ≤ t ^ (2 * n) := Even.pow_nonneg (even_two_mul n) t
  have hc := twoPiMul_pos j
  positivity

private lemma binetKernel_le (n : ℕ) (t : ℝ) :
    binetKernel n t ≤ (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * n + 2)) * t ^ (2 * n) := by
  unfold binetKernel
  rw [mul_assoc, ← tsum_mul_right]
  refine mul_le_mul_of_nonneg_left
    ((summable_binetKernel n t).tsum_le_tsum (fun j => ?_)
      ((summable_inv_twoPiMul_pow (by omega)).mul_right _)) zero_le_two
  have ht : 0 ≤ t ^ (2 * n) := Even.pow_nonneg (even_two_mul n) t
  have hc := twoPiMul_pos j
  rw [one_div_mul_eq_div, pow_add]
  exact div_le_div_of_nonneg_left ht (by positivity)
    (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) (by positivity))

private lemma continuous_binetKernel (n : ℕ) : Continuous (binetKernel n) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set R : ℝ := |t₀| + 1
  have hR : 0 < R := by positivity
  have hcont : ContinuousOn (binetKernel n) (Metric.closedBall 0 R) := by
    unfold binetKernel
    refine continuousOn_const.mul (continuousOn_tsum (fun j => ?_)
      ((summable_inv_twoPiMul_pow (show 2 ≤ 2 * n + 2 by omega)).mul_left (R ^ (2 * n))) ?_)
    · refine (continuousOn_pow (2 * n)).div ?_ fun t _ => ?_
      · exact continuousOn_const.mul ((continuousOn_pow 2).add continuousOn_const)
      · have hc := twoPiMul_pos j
        positivity
    · intro j t ht
      have htabs : |t| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using ht
      have hc := twoPiMul_pos j
      have hnn : 0 ≤ t ^ (2 * n) := Even.pow_nonneg (even_two_mul n) t
      have hpow : t ^ (2 * n) ≤ R ^ (2 * n) :=
        calc t ^ (2 * n) = |t ^ (2 * n)| := (abs_of_nonneg hnn).symm
          _ = |t| ^ (2 * n) := abs_pow t (2 * n)
          _ ≤ R ^ (2 * n) := pow_le_pow_left₀ (abs_nonneg t) htabs (2 * n)
      rw [Real.norm_of_nonneg (by positivity), mul_one_div, pow_add]
      refine div_le_div₀ (by positivity) hpow (by positivity)
        (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) (by positivity))
  exact hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem
    (by simp [Metric.mem_ball, R]))

private lemma laplaceBound_mul_binetKernel (n m : ℕ) :
    LaplaceBound (fun t : ℝ => t ^ m * binetKernel n t) := by
  set C : ℝ := 2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * n + 2)
  have hC : 0 ≤ C := mul_nonneg zero_le_two (tsum_nonneg fun j => by
    have := twoPiMul_pos j; positivity)
  refine laplaceBound_of_le_pow (p := 2 * n + m)
    (((continuous_pow m).mul (continuous_binetKernel n)).aestronglyMeasurable) hC
    fun t (ht : 0 < t) => ?_
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg ht.le m) (binetKernel_nonneg n t))]
  calc t ^ m * binetKernel n t
      ≤ t ^ m * (C * t ^ (2 * n)) :=
        mul_le_mul_of_nonneg_left (binetKernel_le n t) (pow_nonneg ht.le m)
    _ = C * t ^ (2 * n + m) := by rw [pow_add]; ring
    _ ≤ C * (1 + t ^ (2 * n + m)) := by linarith

private lemma laplaceBound_binetKernel (n : ℕ) : LaplaceBound (binetKernel n) := by
  simpa using laplaceBound_mul_binetKernel n 0

private lemma hasSum_inv_twoPiMul_pow {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun j : ℕ => 2 / twoPiMul j ^ (2 * k))
      ((-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) := by
  have hz : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ (2 * k))
      ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat hk)
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega : 2 * k ≠ 0),
      div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h0
    exact h0
  have hval : 2 / (2 * Real.pi) ^ (2 * k) *
      ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) =
      (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) := by
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (2 * k - 1) = (2 : ℝ) ^ (2 * k) := by
      cases k with
      | zero => contradiction
      | succ r =>
          have : 2 * (r + 1) - 1 + 1 = 2 * (r + 1) := by omega
          rw [← pow_succ', this]
    have hpi : Real.pi ^ (2 * k) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
    have h2p : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
    rw [mul_pow]
    calc 2 / (2 ^ (2 * k) * Real.pi ^ (2 * k)) *
          ((-1 : ℝ) ^ (k + 1) * 2 ^ (2 * k - 1) * Real.pi ^ (2 * k) *
            (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ))
        = (2 * 2 ^ (2 * k - 1)) * Real.pi ^ (2 * k) * (-1 : ℝ) ^ (k + 1) *
            (bernoulli (2 * k) : ℝ) /
            ((2 ^ (2 * k) * Real.pi ^ (2 * k)) * ((2 * k)! : ℝ)) := by ring
      _ = (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) := by
          rw [h2]; field_simp
  rw [← hval]
  refine (hz.mul_left (2 / (2 * Real.pi) ^ (2 * k))).congr_fun fun j => ?_
  unfold twoPiMul; field_simp; rw [← mul_pow]

private lemma hasSum_cos_div_twoPiMul_sq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ => Real.cos (twoPiMul j * u) / twoPiMul j ^ 2)
      ((u ^ 2 - u + 1 / 6) / 4) := by
  have hc := (hasSum_nat_add_iff' 1).mpr (hasSum_one_div_nat_pow_mul_cos one_ne_zero hu)
  simp only [Nat.mul_one, Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one] at hc
  have hpoly : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval u =
      u ^ 2 - u + 1 / 6 := by
    rw [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [Nat.choose, bernoulli_one, bernoulli_two]
    ring
  rw [hpoly] at hc
  have hval : 1 / (2 * Real.pi) ^ 2 *
      ((-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ 2 / 2 / ((2 * 1)! : ℝ) *
        (u ^ 2 - u + 1 / 6)) = (u ^ 2 - u + 1 / 6) / 4 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    norm_num [Nat.factorial]
    field_simp
    ring
  rw [← hval]
  refine (hc.mul_left (1 / (2 * Real.pi) ^ 2)).congr_fun fun j => ?_
  unfold twoPiMul; field_simp

private lemma binetKernel_zero_identity {t : ℝ} (ht : 0 < t) :
    t ^ 2 * (1 - Real.exp (-t)) * binetKernel 0 t =
      t / 2 * (1 + Real.exp (-t)) - (1 - Real.exp (-t)) := by
  have hterm : ∀ j : ℕ,
      ∫ u in (0 : ℝ)..1, (Real.cos (twoPiMul j * u) / twoPiMul j ^ 2) *
          (t * Real.exp (-t * u)) =
        (1 - Real.exp (-t)) * (1 / twoPiMul j ^ 2 - 1 / (t ^ 2 + twoPiMul j ^ 2)) := by
    intro j
    set c : ℝ := twoPiMul j
    have hc : 0 < c := twoPiMul_pos j
    have hpos : 0 < t ^ 2 + c ^ 2 := by positivity
    set F : ℝ → ℝ := fun u =>
      t / (c ^ 2 * (t ^ 2 + c ^ 2)) *
        (Real.exp (-t * u) * (-t * Real.cos (c * u) + c * Real.sin (c * u)))
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F ((Real.cos (c * u) / c ^ 2) * (t * Real.exp (-t * u))) u := by
      intro u _
      have he : HasDerivAt (fun v : ℝ => Real.exp (-t * v)) (-t * Real.exp (-t * u)) u :=
        (((hasDerivAt_id' u).const_mul (-t)).exp).congr_deriv (by ring)
      have hc1 : HasDerivAt (fun v : ℝ => c * v) c u := by
        simpa using (hasDerivAt_id' u).const_mul c
      have hcs : HasDerivAt (fun v : ℝ => -t * Real.cos (c * v) + c * Real.sin (c * v))
          ((-t) * (-Real.sin (c * u) * c) + c * (Real.cos (c * u) * c)) u :=
        (hc1.cos.const_mul (-t)).add (hc1.sin.const_mul c)
      refine ((he.mul hcs).const_mul (t / (c ^ 2 * (t ^ 2 + c ^ 2)))).congr_deriv ?_
      have hne : t ^ 2 + c ^ 2 ≠ 0 := hpos.ne'
      have hcne : c ≠ 0 := hc.ne'
      field_simp
      ring
    have hint : IntervalIntegrable
        (fun u : ℝ => (Real.cos (c * u) / c ^ 2) * (t * Real.exp (-t * u))) volume 0 1 :=
      ((((Real.continuous_cos.comp (continuous_const.mul continuous_id')).div_const _).mul
        (continuous_const.mul (continuous_const.mul continuous_id').rexp))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hcos : Real.cos (c * 1) = 1 := by
      rw [mul_one]; simp only [c, twoPiMul]
      have : 2 * Real.pi * ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.cos_nat_mul_two_pi]
    have hsin : Real.sin (c * 1) = 0 := by
      rw [mul_one]; simp only [c, twoPiMul]
      have : 2 * Real.pi * ((j : ℝ) + 1) = ((2 * (j + 1) : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [this, Real.sin_int_mul_pi]
    simp only [F]
    rw [hcos, hsin]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, Real.exp_zero, mul_one]
    have hne : t ^ 2 + c ^ 2 ≠ 0 := hpos.ne'
    have hcne : c ≠ 0 := hc.ne'
    field_simp
    ring
  have hlhs : ∫ u in (0 : ℝ)..1, ((u ^ 2 - u + 1 / 6) / 4) * (t * Real.exp (-t * u)) =
      (1 - Real.exp (-t)) / 24 - (1 + Real.exp (-t)) / (4 * t) +
        (1 - Real.exp (-t)) / (2 * t ^ 2) := by
    set H : ℝ → ℝ := fun u => Real.exp (-t * u) *
      (-(u ^ 2 - u + 1 / 6) / 4 - (2 * u - 1) / (4 * t) - 1 / (2 * t ^ 2))
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt H (((u ^ 2 - u + 1 / 6) / 4) * (t * Real.exp (-t * u))) u := by
      intro u _
      have he : HasDerivAt (fun v : ℝ => Real.exp (-t * v)) (-t * Real.exp (-t * u)) u :=
        (((hasDerivAt_id' u).const_mul (-t)).exp).congr_deriv (by ring)
      have hp : HasDerivAt
          (fun v : ℝ => -(v ^ 2 - v + 1 / 6) / 4 - (2 * v - 1) / (4 * t) - 1 / (2 * t ^ 2))
          (-(2 * u - 1) / 4 - 2 / (4 * t)) u := by
        have h1 : HasDerivAt (fun v : ℝ => v ^ 2 - v + 1 / 6) (2 * u - 1) u := by
          simpa using (((hasDerivAt_pow 2 u).sub (hasDerivAt_id' u)).add_const (1 / 6 : ℝ))
        have h2 : HasDerivAt (fun v : ℝ => 2 * v - 1) 2 u := by
          simpa using ((hasDerivAt_id' u).const_mul 2).sub_const (1 : ℝ)
        simpa using ((h1.neg.div_const 4).sub (h2.div_const (4 * t))).sub_const (1 / (2 * t ^ 2))
      refine (he.mul hp).congr_deriv ?_
      have htne : t ≠ 0 := ht.ne'
      field_simp
      ring
    have hint : IntervalIntegrable
        (fun u : ℝ => ((u ^ 2 - u + 1 / 6) / 4) * (t * Real.exp (-t * u))) volume 0 1 := by
      exact (((((continuous_pow 2).sub continuous_id').add continuous_const).div_const 4).mul
        (continuous_const.mul (continuous_const.mul continuous_id').rexp)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [H, mul_one, mul_zero, Real.exp_zero]
    have htne : t ≠ 0 := ht.ne'
    field_simp
    ring
  have hsum_int : HasSum (fun j : ℕ =>
      ∫ u in (0 : ℝ)..1, (Real.cos (twoPiMul j * u) / twoPiMul j ^ 2) *
        (t * Real.exp (-t * u)))
      (∫ u in (0 : ℝ)..1, ((u ^ 2 - u + 1 / 6) / 4) * (t * Real.exp (-t * u))) := by
    have hbound_sum : Summable (fun j : ℕ => t / twoPiMul j ^ 2) :=
      ((summable_inv_twoPiMul_pow (show 2 ≤ 2 from le_rfl)).mul_left t).congr fun j => by ring
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun j _ => t / twoPiMul j ^ 2) (fun j => ?_) (fun j => ?_)
      (Filter.Eventually.of_forall fun _ _ => hbound_sum)
      intervalIntegrable_const ?_
    · exact (((Real.continuous_cos.comp (continuous_const.mul continuous_id')).div_const _).mul
        (continuous_const.mul (continuous_const.mul continuous_id').rexp)).aestronglyMeasurable
    · filter_upwards with u hu
      have hu' : u ∈ Ioc (0 : ℝ) 1 := by simpa using hu
      have hc := twoPiMul_pos j
      have hexp : Real.exp (-t * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu'.1])
      rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (by positivity)]
      calc |Real.cos (twoPiMul j * u)| / twoPiMul j ^ 2 * (t * Real.exp (-t * u))
          ≤ 1 / twoPiMul j ^ 2 * (t * 1) := by
            gcongr
            exact Real.abs_cos_le_one _
        _ = t / twoPiMul j ^ 2 := by ring
    · filter_upwards with u hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa using hu)
      exact (hasSum_cos_div_twoPiMul_sq hu').mul_right (t * Real.exp (-t * u))
  have hz1 : HasSum (fun j : ℕ => 1 / twoPiMul j ^ 2) (1 / 24 : ℝ) := by
    have h := (hasSum_inv_twoPiMul_pow one_ne_zero).div_const 2
    have hv : (-1 : ℝ) ^ (1 + 1) * (bernoulli (2 * 1) : ℝ) / ((2 * 1)! : ℝ) / 2 = 1 / 24 := by
      norm_num [bernoulli_two, Nat.factorial]
    rw [hv] at h
    exact h.congr_fun fun j => by ring
  have hb0 : HasSum (fun j : ℕ => 1 / (t ^ 2 + twoPiMul j ^ 2)) (binetKernel 0 t / 2) := by
    have h := (summable_binetKernel 0 t).hasSum
    simp only [mul_zero, pow_zero, one_mul] at h
    have hv : binetKernel 0 t / 2 = ∑' j : ℕ, 1 / (t ^ 2 + twoPiMul j ^ 2) := by
      unfold binetKernel; simp
    rw [hv]; exact h
  have hrhs : HasSum (fun j : ℕ =>
      (1 - Real.exp (-t)) * (1 / twoPiMul j ^ 2 - 1 / (t ^ 2 + twoPiMul j ^ 2)))
      ((1 - Real.exp (-t)) * (1 / 24 - binetKernel 0 t / 2)) :=
    (hz1.sub hb0).mul_left (1 - Real.exp (-t))
  have heq : (1 - Real.exp (-t)) / 24 - (1 + Real.exp (-t)) / (4 * t) +
      (1 - Real.exp (-t)) / (2 * t ^ 2) =
      (1 - Real.exp (-t)) * (1 / 24 - binetKernel 0 t / 2) := by
    rw [← hlhs]
    exact hsum_int.unique (hrhs.congr_fun fun j => hterm j)
  have htne : t ≠ 0 := ht.ne'
  have h1 : (1 - Real.exp (-t)) * (binetKernel 0 t / 2) =
      (1 + Real.exp (-t)) / (4 * t) - (1 - Real.exp (-t)) / (2 * t ^ 2) := by linarith
  have h2 := congr_arg (fun z : ℝ => 2 * t ^ 2 * z) h1
  field_simp at h2 ⊢
  linarith

private lemma eq_zero_of_hasDerivAt_zero_tendsto {g : ℝ → ℝ}
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt g 0 x) (ht : Tendsto g atTop (𝓝 0)) :
    ∀ x : ℝ, 0 < x → g x = 0 := by
  intro x hx
  have hconst : ∀ y : ℝ, 0 < y → g y = g x := fun y hy =>
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun z (hz : 0 < z) => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z (hz : 0 < z) => by
        rw [(hd z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (isOpen_Ioi.uniqueDiffWithinAt hz)]
        ext; simp)
      hy hx
  have hev : g =ᶠ[atTop] fun _ => g x := by
    filter_upwards [eventually_gt_atTop 0] with y hy using hconst y hy
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) ht

private lemma laplace_binetKernel_zero_le {x : ℝ} (hx : 0 < x) :
    laplace (binetKernel 0) x ≤ (2 * ∑' j : ℕ, 1 / twoPiMul j ^ 2) / x := by
  set C : ℝ := 2 * ∑' j : ℕ, 1 / twoPiMul j ^ 2
  have h1 : ∫ t in Ioi (0 : ℝ), binetKernel 0 t * Real.exp (-x * t) ≤
      ∫ t in Ioi (0 : ℝ), C * (t ^ 0 * Real.exp (-x * t)) := by
    refine setIntegral_mono_on
      ((integrableOn_laplacePow (laplaceBound_binetKernel 0) 0 hx).congr_fun
        (fun t _ => by simp) measurableSet_Ioi)
      ((integrableOn_pow_mul_exp_neg 0 hx).const_mul C) measurableSet_Ioi fun t _ => ?_
    simp only [pow_zero, one_mul]
    have hb := binetKernel_le 0 t
    simp only [mul_zero, pow_zero, mul_one] at hb
    exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  rw [integral_const_mul, integral_pow_mul_exp_neg 0 hx] at h1
  simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, mul_one_div] at h1
  exact h1

private lemma laplace_binetKernel_zero_diff {x : ℝ} (hx : 0 < x) :
    laplace (binetKernel 0) x - laplace (binetKernel 0) (x + 1) =
      (x + 1 / 2) * Real.log (1 + 1 / x) - 1 := by
  have hb0 := laplaceBound_binetKernel 0
  set B : ℝ → ℝ := laplace (binetKernel 0)
  set B1 : ℝ → ℝ := laplacePow (binetKernel 0) 1
  set B2 : ℝ → ℝ := laplacePow (binetKernel 0) 2
  have hB : B = laplacePow (binetKernel 0) 0 := by ext y; simp [B, laplace, laplacePow]
  set R : ℝ → ℝ := fun y => (y + 1 / 2) * Real.log (1 + 1 / y) - 1
  set R1 : ℝ → ℝ := fun y => Real.log (1 + 1 / y) - (2 * y + 1) / (2 * y * (y + 1))
  set R2 : ℝ → ℝ := fun y => 1 / (2 * y ^ 2 * (y + 1) ^ 2)
  have hR_d : ∀ y : ℝ, 0 < y → HasDerivAt R (R1 y) y := by
    intro y hy
    have h1y : 0 < 1 + 1 / y := by positivity
    have hlog : HasDerivAt (fun z : ℝ => Real.log (1 + 1 / z))
        ((-1 / y ^ 2) / (1 + 1 / y)) y := by
      have hi : HasDerivAt (fun z : ℝ => 1 + 1 / z) (-1 / y ^ 2) y :=
        (((hasDerivAt_inv hy.ne').const_add (1 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z => by simp [one_div])).congr_deriv (by ring)
      exact hi.log h1y.ne'
    have hlin : HasDerivAt (fun z : ℝ => z + 1 / 2) 1 y := by
      simpa using (hasDerivAt_id' y).add_const (1 / 2 : ℝ)
    refine ((hlin.mul hlog).sub_const (1 : ℝ)).congr_deriv ?_
    simp only [R1]
    have hyne : y ≠ 0 := hy.ne'
    have hy1 : y + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hR1_d : ∀ y : ℝ, 0 < y → HasDerivAt R1 (R2 y) y := by
    intro y hy
    have h1y : 0 < 1 + 1 / y := by positivity
    have hlog : HasDerivAt (fun z : ℝ => Real.log (1 + 1 / z))
        ((-1 / y ^ 2) / (1 + 1 / y)) y := by
      have hi : HasDerivAt (fun z : ℝ => 1 + 1 / z) (-1 / y ^ 2) y :=
        (((hasDerivAt_inv hy.ne').const_add (1 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z => by simp [one_div])).congr_deriv (by ring)
      exact hi.log h1y.ne'
    have hfrac : HasDerivAt (fun z : ℝ => 1 / (2 * z) + 1 / (2 * (z + 1)))
        (-1 / (2 * y ^ 2) - 1 / (2 * (y + 1) ^ 2)) y := by
      have h1 : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) * z⁻¹) ((1 / 2 : ℝ) * (-(y ^ 2)⁻¹)) y :=
        (hasDerivAt_inv hy.ne').const_mul (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) * (z + 1)⁻¹)
          ((1 / 2 : ℝ) * (-((y + 1) ^ 2)⁻¹)) y := by
        have h2a : HasDerivAt (fun z : ℝ => z + 1) 1 y := (hasDerivAt_id' y).add_const 1
        exact ((h2a.inv (by positivity)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      refine (h1.add h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => by simp only [Pi.add_apply]; field_simp)
        |>.congr_deriv ?_
      have hyne : y ≠ 0 := hy.ne'
      have hy1 : y + 1 ≠ 0 := by positivity
      field_simp; ring
    have heqR1 : R1 =ᶠ[𝓝 y] fun z => Real.log (1 + 1 / z) - (1 / (2 * z) + 1 / (2 * (z + 1))) := by
      filter_upwards [Ioi_mem_nhds hy] with z (hz : 0 < z)
      simp only [R1]
      have hzne : z ≠ 0 := hz.ne'
      have hz1 : z + 1 ≠ 0 := by positivity
      field_simp; ring
    refine (hlog.sub hfrac).congr_of_eventuallyEq heqR1 |>.congr_deriv ?_
    simp only [R2]
    have hyne : y ≠ 0 := hy.ne'
    have hy1 : y + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hB2_eq : ∀ y : ℝ, 0 < y → B2 y - B2 (y + 1) = R2 y := by
    intro y hy
    have hy1 : 0 < y + 1 := by linarith
    simp only [B2, laplacePow]
    rw [← integral_sub (integrableOn_laplacePow hb0 2 hy) (integrableOn_laplacePow hb0 2 hy1)]
    have hcongr : ∫ t in Ioi (0 : ℝ),
        ((-t) ^ 2 * binetKernel 0 t * Real.exp (-y * t) -
          (-t) ^ 2 * binetKernel 0 t * Real.exp (-(y + 1) * t)) =
        ∫ t in Ioi (0 : ℝ),
          ((1 / 2 : ℝ) * (t ^ 1 * Real.exp (-y * t)) +
            (1 / 2 : ℝ) * (t ^ 1 * Real.exp (-(y + 1) * t)) -
            (t ^ 0 * Real.exp (-y * t) - t ^ 0 * Real.exp (-(y + 1) * t))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      have hexp : Real.exp (-(y + 1) * t) = Real.exp (-t) * Real.exp (-y * t) := by
        rw [← Real.exp_add]; ring_nf
      have hlhs : (-t) ^ 2 * binetKernel 0 t * Real.exp (-y * t) -
          (-t) ^ 2 * binetKernel 0 t * Real.exp (-(y + 1) * t) =
          (t ^ 2 * (1 - Real.exp (-t)) * binetKernel 0 t) * Real.exp (-y * t) := by
        rw [hexp]; ring
      rw [hlhs, binetKernel_zero_identity ht, hexp]
      ring
    rw [hcongr]
    have hi10 := integrableOn_pow_mul_exp_neg 1 hy
    have hi11 := integrableOn_pow_mul_exp_neg 1 hy1
    have hi00 := integrableOn_pow_mul_exp_neg 0 hy
    have hi01 := integrableOn_pow_mul_exp_neg 0 hy1
    have hsub_i : ∫ t in Ioi (0 : ℝ),
        ((1 / 2 : ℝ) * (t ^ 1 * Real.exp (-y * t)) +
          (1 / 2 : ℝ) * (t ^ 1 * Real.exp (-(y + 1) * t)) -
          (t ^ 0 * Real.exp (-y * t) - t ^ 0 * Real.exp (-(y + 1) * t))) =
        (1 / 2 : ℝ) * (∫ t in Ioi (0 : ℝ), t ^ 1 * Real.exp (-y * t)) +
        (1 / 2 : ℝ) * (∫ t in Ioi (0 : ℝ), t ^ 1 * Real.exp (-(y + 1) * t)) -
        ((∫ t in Ioi (0 : ℝ), t ^ 0 * Real.exp (-y * t)) -
          (∫ t in Ioi (0 : ℝ), t ^ 0 * Real.exp (-(y + 1) * t))) := by
      have h1 := integral_sub ((hi10.const_mul (1 / 2 : ℝ)).add (hi11.const_mul (1 / 2 : ℝ)))
        (hi00.sub hi01)
      have h2 := integral_add (hi10.const_mul (1 / 2 : ℝ)) (hi11.const_mul (1 / 2 : ℝ))
      have h3 := integral_sub hi00 hi01
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
      rw [h1, h2, h3, integral_const_mul, integral_const_mul]
    rw [hsub_i, integral_pow_mul_exp_neg 1 hy, integral_pow_mul_exp_neg 1 hy1,
      integral_pow_mul_exp_neg 0 hy, integral_pow_mul_exp_neg 0 hy1]
    simp only [R2, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
    have hyne : y ≠ 0 := hy.ne'
    have hy1ne : y + 1 ≠ 0 := hy1.ne'
    field_simp
    ring
  set C0 : ℝ := 2 * ∑' j : ℕ, 1 / twoPiMul j ^ 2
  have hB1_t : Tendsto B1 atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y => C0 / y ^ 2) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with y (hy : 0 < y)
      calc ‖B1 y‖
          ≤ ∫ t in Ioi (0 : ℝ), ‖(-t) ^ 1 * binetKernel 0 t * Real.exp (-y * t)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (0 : ℝ), C0 * (t ^ 1 * Real.exp (-y * t)) := by
            refine setIntegral_mono_on (integrableOn_laplacePow hb0 1 hy).norm
              ((integrableOn_pow_mul_exp_neg 1 hy).const_mul C0) measurableSet_Ioi
              fun t (ht : 0 < t) => ?_
            rw [norm_mul, norm_mul, pow_one, norm_neg, Real.norm_of_nonneg ht.le,
              Real.norm_of_nonneg (binetKernel_nonneg 0 t),
              Real.norm_of_nonneg (Real.exp_pos _).le]
            have hle := binetKernel_le 0 t
            simp only [mul_zero, pow_zero, mul_one] at hle
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle ht.le) (Real.exp_pos (-y * t)).le
            linarith
        _ = C0 / y ^ 2 := by
            rw [integral_const_mul, integral_pow_mul_exp_neg 1 hy]
            simp [Nat.factorial]; ring
    · simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : 2 ≠ 0))
  have hB_t : Tendsto B atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun y : ℝ => C0 / y) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop 0] with y _
      exact setIntegral_nonneg measurableSet_Ioi fun t _ =>
        mul_nonneg (binetKernel_nonneg 0 t) (Real.exp_pos _).le
    · filter_upwards [eventually_gt_atTop 0] with y hy using laplace_binetKernel_zero_le hy
  have hlog_t : Tendsto (fun y : ℝ => Real.log (1 + 1 / y)) atTop (𝓝 0) := by
    rw [← Real.log_one]
    refine (Real.continuousAt_log one_ne_zero).tendsto.comp ?_
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
  have hR1_t : Tendsto R1 atTop (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => (1 / 2 : ℝ) * y⁻¹ + (1 / 2 : ℝ) * (y + 1)⁻¹)
        atTop (𝓝 0) := by
      have ha : Tendsto (fun y : ℝ => (1 / 2 : ℝ) * y⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul (1 / 2 : ℝ)
      have hb : Tendsto (fun y : ℝ => (1 / 2 : ℝ) * (y + 1)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))
          |>.const_mul (1 / 2 : ℝ)
      simpa using ha.add hb
    have h12 : Tendsto (fun y : ℝ => Real.log (1 + 1 / y) -
        ((1 / 2 : ℝ) * y⁻¹ + (1 / 2 : ℝ) * (y + 1)⁻¹)) atTop (𝓝 0) := by
      simpa using hlog_t.sub h2
    refine h12.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y (hy : 0 < y)
    simp only [R1]
    have hyne : y ≠ 0 := hy.ne'
    have hy1 : y + 1 ≠ 0 := by positivity
    field_simp; ring
  have hR_t : Tendsto R atTop (𝓝 0) := by
    have hsub : Tendsto (fun y : ℝ => y * Real.log (1 + 1 / y) - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun y => 1 / y) ?_
        (tendsto_const_nhds.div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop 1] with y (hy : 1 < y)
      have hy0 : 0 < y := by linarith
      have hu : 0 < 1 / y := by positivity
      have hup : Real.log (1 + 1 / y) ≤ 1 / y := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / y by positivity)]
      have hlo : 1 / y - (1 / y) ^ 2 ≤ Real.log (1 + 1 / y) := by
        have h1 : 1 - 1 / (1 + 1 / y) ≤ Real.log (1 + 1 / y) := by
          have := Real.log_le_sub_one_of_pos (show 0 < (1 + 1 / y)⁻¹ by positivity)
          rw [Real.log_inv] at this; simp only [one_div] at this ⊢; linarith
        have h2 : 1 / y - (1 / y) ^ 2 ≤ 1 - 1 / (1 + 1 / y) := by
          have : 1 - 1 / (1 + 1 / y) - (1 / y - (1 / y) ^ 2) = 1 / (y ^ 2 * (y + 1)) := by
            field_simp; ring
          have hpos : 0 ≤ 1 / (y ^ 2 * (y + 1)) := by positivity
          linarith
        linarith
      rw [Real.norm_eq_abs, abs_le]
      have hm1 := mul_le_mul_of_nonneg_left hup hy0.le
      have hm2 := mul_le_mul_of_nonneg_left hlo hy0.le
      have hc1 : y * (1 / y) = 1 := mul_one_div_cancel hy0.ne'
      have hc2 : y * (1 / y - (1 / y) ^ 2) = 1 - 1 / y := by field_simp
      rw [hc1] at hm1; rw [hc2] at hm2
      constructor <;> linarith
    have hsum : Tendsto (fun y : ℝ => (y * Real.log (1 + 1 / y) - 1) +
        (1 / 2 : ℝ) * Real.log (1 + 1 / y)) atTop (𝓝 0) := by
      simpa using hsub.add (hlog_t.const_mul (1 / 2 : ℝ))
    exact hsum.congr fun y => by simp only [R]; ring
  have hd1_zero : ∀ y : ℝ, 0 < y → B1 y - B1 (y + 1) - R1 y = 0 := by
    refine eq_zero_of_hasDerivAt_zero_tendsto (fun y hy => ?_) ?_
    · have hsh : HasDerivAt (fun z : ℝ => B1 (z + 1)) (B2 (y + 1)) y :=
        (hasDerivAt_laplacePow hb0 1 (show 0 < y + 1 by linarith)).comp_add_const y 1
      exact (((hasDerivAt_laplacePow hb0 1 hy).sub hsh).sub (hR1_d y hy)).congr_deriv
        (by linarith [hB2_eq y hy])
    · simpa using (hB1_t.sub (hB1_t.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))).sub hR1_t
  have hd0_zero : ∀ y : ℝ, 0 < y → B y - B (y + 1) - R y = 0 := by
    refine eq_zero_of_hasDerivAt_zero_tendsto (fun y hy => ?_) ?_
    · have h0 : HasDerivAt B (B1 y) y := by rw [hB]; exact hasDerivAt_laplacePow hb0 0 hy
      have hsh : HasDerivAt (fun z : ℝ => B (z + 1)) (B1 (y + 1)) y := by
        have h1 : HasDerivAt B (B1 (y + 1)) (y + 1) := by
          rw [hB]; exact hasDerivAt_laplacePow hb0 0 (by linarith)
        exact h1.comp_add_const y 1
      exact ((h0.sub hsh).sub (hR_d y hy)).congr_deriv (by linarith [hd1_zero y hy])
    · simpa using (hB_t.sub (hB_t.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))).sub hR_t
  have h0x := hd0_zero x hx; simp only [B, R] at h0x; linarith

/-- Binet's second log-Gamma formula (`n = 0`), proved via the Bohr-Mollerup characterization
and Stirling's asymptotic formula. -/
private lemma remainder_zero_eq_laplace {x : ℝ} (hx : 0 < x) :
    remainder 0 x = laplace (binetKernel 0) x := by
  set B : ℝ → ℝ := laplace (binetKernel 0)
  have hb0 := laplaceBound_binetKernel 0
  have hB : B = laplacePow (binetKernel 0) 0 := by ext y; simp [B, laplace, laplacePow]
  set g : ℝ → ℝ := fun y =>
    (y - 1 / 2) * Real.log y - y + (1 / 2) * Real.log (2 * Real.pi) + B y
  set f : ℝ → ℝ := fun y => Real.exp (g y)
  have hfeq : ∀ {y : ℝ}, 0 < y → f (y + 1) = y * f y := by
    intro y hy
    have hdiff := laplace_binetKernel_zero_diff hy
    have hlog : Real.log (1 + 1 / y) = Real.log (y + 1) - Real.log y := by
      have : 1 + 1 / y = (y + 1) / y := by field_simp
      rw [this, Real.log_div (by positivity) hy.ne']
    rw [hlog] at hdiff
    have hgeq : g (y + 1) = Real.log y + g y := by simp only [g, B] at hdiff ⊢; linarith
    simp only [f, hgeq, Real.exp_add, Real.exp_log hy]
  have hf_conv : ConvexOn ℝ (Ioi 0) (Real.log ∘ f) := by
    have hlg : EqOn (Real.log ∘ f) g (Ioi 0) := fun y _ => Real.log_exp (g y)
    refine (convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0) ?_
      (f' := fun y => Real.log y - 1 / (2 * y) + laplacePow (binetKernel 0) 1 y)
      (f'' := fun y => 1 / y + 1 / (2 * y ^ 2) + laplacePow (binetKernel 0) 2 y)
      ?_ ?_ ?_).congr hlg.symm
    · intro y (hy : 0 < y)
      have hc1 : ContinuousAt (fun z : ℝ =>
          (z - 1 / 2) * Real.log z - z + (1 / 2) * Real.log (2 * Real.pi)) y :=
        ((((continuousAt_id.sub continuousAt_const).mul (Real.continuousAt_log hy.ne')).sub
          continuousAt_id).add continuousAt_const)
      rw [show g = fun z => ((z - 1 / 2) * Real.log z - z + (1 / 2) * Real.log (2 * Real.pi)) +
        laplacePow (binetKernel 0) 0 z by ext z; simp [g, hB]]
      exact (hc1.add (hasDerivAt_laplacePow hb0 0 hy).continuousAt).continuousWithinAt
    · intro y hy
      rw [interior_Ioi] at hy
      have hy0 : 0 < y := hy
      have h1 : HasDerivAt (fun z : ℝ => (z - 1 / 2) * Real.log z)
          (1 * Real.log y + (y - 1 / 2) * y⁻¹) y :=
        ((hasDerivAt_id' y).sub_const (1 / 2 : ℝ)).mul (Real.hasDerivAt_log hy0.ne')
      have hd := (((h1.sub (hasDerivAt_id' y)).add_const
        ((1 / 2 : ℝ) * Real.log (2 * Real.pi))).add (hasDerivAt_laplacePow hb0 0 hy0))
      refine (hd.congr_of_eventuallyEq ?_ |>.congr_deriv ?_).hasDerivWithinAt
      · exact Filter.Eventually.of_forall fun z => by simp [g, hB]
      · have hyne : y ≠ 0 := hy0.ne'
        field_simp; ring
    · intro y hy
      rw [interior_Ioi] at hy
      have hy0 : 0 < y := hy
      have h1 := Real.hasDerivAt_log hy0.ne'
      have h2 : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) * z⁻¹) ((1 / 2 : ℝ) * (-(y ^ 2)⁻¹)) y :=
        (hasDerivAt_inv hy0.ne').const_mul (1 / 2 : ℝ)
      have hd := (h1.sub h2).add (hasDerivAt_laplacePow hb0 1 hy0)
      refine (hd.congr_of_eventuallyEq ?_ |>.congr_deriv ?_).hasDerivWithinAt
      · exact Filter.Eventually.of_forall fun z => by simp only [Pi.add_apply, Pi.sub_apply]; ring
      · have hyne : y ≠ 0 := hy0.ne'
        field_simp; ring
    · intro y hy
      rw [interior_Ioi] at hy
      have hy0 : 0 < y := hy
      have hB2 : 0 ≤ laplacePow (binetKernel 0) 2 y :=
        setIntegral_nonneg measurableSet_Ioi fun t _ =>
          mul_nonneg (mul_nonneg (sq_nonneg _) (binetKernel_nonneg 0 t)) (Real.exp_pos _).le
      have hrat : 0 ≤ 1 / y + 1 / (2 * y ^ 2) := by positivity
      linarith
  have hfact : ∀ k : ℕ, f ((k : ℝ) + 1) = (k ! : ℝ) * f 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have h1 : f (((k : ℝ) + 1) + 1) = ((k : ℝ) + 1) * f ((k : ℝ) + 1) :=
          hfeq (by positivity)
        push_cast [Nat.factorial_succ] at ih ⊢
        rw [show (k : ℝ) + 1 + 1 = ((k : ℝ) + 1) + 1 from rfl, h1, ih]; ring
  have hf1 : f 1 = 1 := by
    have hlogf1 : ∀ k : ℕ, 1 ≤ k →
        g 1 = Real.log (Real.sqrt Real.pi) - Real.log (Stirling.stirlingSeq k) + B (k : ℝ) := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hfk := congr_arg Real.log (hfact m)
      simp only [f, Real.log_exp] at hfk
      rw [Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (Real.exp_pos _).ne',
        Real.log_exp] at hfk
      have hfk2 : ((m + 1 : ℕ) : ℝ) * f ((m : ℝ) + 1) = ((m + 1)! : ℝ) * f 1 := by
        rw [hfact m, Nat.factorial_succ]; push_cast; ring
      have hst : Real.log (Stirling.stirlingSeq (m + 1)) =
          Real.log ((m + 1)! : ℝ) - (1 / 2) * Real.log (2 * ((m : ℝ) + 1)) -
            ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) - 1) := by
        unfold Stirling.stirlingSeq
        have hn : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        have hpos1 : (0 : ℝ) < ((m + 1)! : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) := by positivity
        have hpos3 : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
        rw [Real.log_div hpos1.ne' (mul_pos hpos2 hpos3).ne',
          Real.log_mul hpos2.ne' hpos3.ne', Real.log_sqrt (by positivity),
          Real.log_pow, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp, hn]
        ring
      have hlogpi : (1 / 2 : ℝ) * Real.log (2 * Real.pi) =
          (1 / 2) * Real.log 2 + Real.log (Real.sqrt Real.pi) := by
        rw [Real.log_mul two_ne_zero Real.pi_pos.ne', Real.log_sqrt Real.pi_pos.le]; ring
      have hlog2m : (1 / 2 : ℝ) * Real.log (2 * ((m : ℝ) + 1)) =
          (1 / 2) * Real.log 2 + (1 / 2) * Real.log ((m : ℝ) + 1) := by
        rw [Real.log_mul two_ne_zero hm1.ne']; ring
      have hfac_succ : Real.log ((m + 1)! : ℝ) =
          Real.log ((m : ℝ) + 1) + Real.log (m ! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul,
          Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
        push_cast; ring
      have hn : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hn, hst, hfac_succ, hlog2m]
      simp only [g, B, Real.log_one, mul_zero, zero_sub] at hfk ⊢
      linarith
    have hst_lim : Tendsto (fun k : ℕ =>
        Real.log (Real.sqrt Real.pi) - Real.log (Stirling.stirlingSeq k) + B (k : ℝ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq k)) atTop
          (𝓝 (Real.log (Real.sqrt Real.pi))) :=
        (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
          Stirling.tendsto_stirlingSeq_sqrt_pi
      have h2 : Tendsto (fun k : ℕ => B (k : ℝ)) atTop (𝓝 0) := by
        set C0 : ℝ := 2 * ∑' j : ℕ, 1 / twoPiMul j ^ 2
        refine squeeze_zero' ?_ ?_
          (show Tendsto (fun k : ℕ => C0 / (k : ℝ)) atTop (𝓝 0) from
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        · filter_upwards [eventually_ge_atTop 1] with k _
          exact setIntegral_nonneg measurableSet_Ioi fun t _ =>
            mul_nonneg (binetKernel_nonneg 0 t) (Real.exp_pos _).le
        · filter_upwards [eventually_ge_atTop 1] with k hk
          exact laplace_binetKernel_zero_le (Nat.cast_pos.mpr (by omega))
      simpa using ((tendsto_const_nhds (x := Real.log (Real.sqrt Real.pi))).sub h1).add h2
    have hg1 : g 1 = 0 := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hst_lim
      filter_upwards [eventually_ge_atTop 1] with k hk using hlogf1 k hk
    simp [f, hg1]
  have heq := Real.eq_Gamma_of_log_convex hf_conv hfeq
    (fun {_} _ => Real.exp_pos _) hf1 hx
  have hlog := congr_arg Real.log heq
  simp only [f, Real.log_exp, g] at hlog
  simp only [remainder, pow_zero, one_mul, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
    Finset.sum_empty, sub_zero]
  linarith

/-- Truncated Binet-Stirling integral representation for all `n : ℕ` and `x > 0`. -/
private lemma remainder_eq_laplace (n : ℕ) {x : ℝ} (hx : 0 < x) :
    remainder n x = laplace (binetKernel n) x := by
  induction n with
  | zero => exact remainder_zero_eq_laplace hx
  | succ n ih =>
      have hrec : remainder (n + 1) x =
          -(remainder n x - (-1 : ℝ) ^ n * (bernoulli (2 * (n + 1)) : ℝ) /
            (2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) * x ^ (2 * (n + 1) - 1))) := by
        unfold remainder
        rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), pow_succ]
        ring
      rw [hrec, ih]
      have hker : ∀ t : ℝ, binetKernel n t + binetKernel (n + 1) t =
          (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1))) * t ^ (2 * n) := by
        intro t
        unfold binetKernel
        have hts : (∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1))) * t ^ (2 * n) =
            ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1)) * t ^ (2 * n) := tsum_mul_right.symm
        rw [← mul_add, ← (summable_binetKernel n t).tsum_add (summable_binetKernel (n + 1) t),
          mul_assoc, hts]
        congr 1; exact tsum_congr fun j => by
          have hc : 0 < twoPiMul j := twoPiMul_pos j
          have hpos : t ^ 2 + twoPiMul j ^ 2 ≠ 0 := by positivity
          have hcne : twoPiMul j ≠ 0 := hc.ne'
          rw [show 2 * (n + 1) = 2 * n + 2 from rfl, pow_add, pow_add]
          field_simp; ring
      have hadd : laplace (binetKernel n) x + laplace (binetKernel (n + 1)) x =
          (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1))) *
            ((2 * n)! : ℝ) / x ^ (2 * n + 1) := by
        simp only [laplace]
        have hi1 : IntegrableOn (fun t => binetKernel n t * Real.exp (-x * t)) (Ioi 0) := by
          simpa using integrableOn_laplacePow (laplaceBound_binetKernel n) 0 hx
        have hi2 : IntegrableOn (fun t => binetKernel (n + 1) t * Real.exp (-x * t)) (Ioi 0) := by
          simpa using integrableOn_laplacePow (laplaceBound_binetKernel (n + 1)) 0 hx
        rw [← integral_add hi1 hi2]
        have hc : ∫ t in Ioi (0 : ℝ),
            (binetKernel n t * Real.exp (-x * t) + binetKernel (n + 1) t * Real.exp (-x * t)) =
            ∫ t in Ioi (0 : ℝ), (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1))) *
              (t ^ (2 * n) * Real.exp (-x * t)) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ => by
            rw [← add_mul, hker t, mul_assoc]
        rw [hc, integral_const_mul, integral_pow_mul_exp_neg (2 * n) hx, mul_div_assoc]
      have hzeta : 2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1)) =
          (-1 : ℝ) ^ n * (bernoulli (2 * (n + 1)) : ℝ) / ((2 * (n + 1))! : ℝ) := by
        have h := (hasSum_inv_twoPiMul_pow (Nat.succ_ne_zero n)).tsum_eq
        have h1 : 2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1)) =
            ∑' j : ℕ, 2 / twoPiMul j ^ (2 * (n + 1)) := by
          rw [← tsum_mul_left]; exact tsum_congr fun j => by ring
        have h2 : (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ n := by rw [pow_succ, pow_succ]; ring
        rw [h1, h, h2]
      have hfac : ((2 * (n + 1))! : ℝ) =
          2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) * ((2 * n)! : ℝ) := by
        rw [show 2 * (n + 1) = 2 * n + 2 from rfl, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hterm : (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1))) *
          ((2 * n)! : ℝ) / x ^ (2 * n + 1) =
          (-1 : ℝ) ^ n * (bernoulli (2 * (n + 1)) : ℝ) /
            (2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) *
              x ^ (2 * (n + 1) - 1)) := by
        rw [hzeta, hfac, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
        have hfne : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h1ne : (2 * ((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        have h2ne : (2 * ((n + 1 : ℕ) : ℝ) - 1) ≠ 0 := by
          have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          linarith
        have hxne : x ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hx.ne'
        field_simp
      linarith

private lemma deriv_remainder_eq_laplace (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x =
      laplace (fun t => t ^ m * binetKernel n t) x := by
  have hev : remainder n =ᶠ[𝓝 x] laplace (binetKernel n) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using remainder_eq_laplace n hy
  rw [hev.iteratedDeriv_eq, neg_one_pow_iteratedDeriv_laplace (laplaceBound_binetKernel n) m hx]
  rfl

private lemma completelyMonotone_deriv_remainder (n m : ℕ) :
    CompletelyMonotone (fun x => (-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x) :=
  completelyMonotone_of_eqOn_laplace (laplaceBound_mul_binetKernel n m)
    (fun t (ht : 0 < t) => mul_nonneg (pow_nonneg ht.le m) (binetKernel_nonneg n t))
    (fun _ hx => deriv_remainder_eq_laplace n m hx)

/-! ### Section 3: Exact Riemann-Liouville fractional Laplace kernel via Fubini -/

private noncomputable def hSin (k : ℕ) (s : ℝ) : ℝ :=
  (1 + s ^ 2) ^ (-(k : ℝ) / 2) * Real.sin ((k : ℝ) * Real.arctan s)

private noncomputable def hCos (k : ℕ) (s : ℝ) : ℝ :=
  (1 + s ^ 2) ^ (-(k : ℝ) / 2) * Real.cos ((k : ℝ) * Real.arctan s)

private lemma abs_hSin_le (k : ℕ) (s : ℝ) : |hSin k s| ≤ (1 + s ^ 2) ^ (-(k : ℝ) / 2) := by
  have hp : 0 < (1 + s ^ 2) ^ (-(k : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  unfold hSin
  rw [abs_mul, abs_of_pos hp]
  exact mul_le_of_le_one_right hp.le (Real.abs_sin_le_one _)

private lemma abs_hSin_le_one (k : ℕ) (s : ℝ) : |hSin k s| ≤ 1 :=
  (abs_hSin_le k s).trans <| Real.rpow_le_one_of_one_le_of_nonpos
    (by nlinarith [sq_nonneg s]) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)

private lemma abs_hCos_le_one (k : ℕ) (s : ℝ) : |hCos k s| ≤ 1 := by
  have hp : 0 < (1 + s ^ 2) ^ (-(k : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  unfold hCos
  rw [abs_mul, abs_of_pos hp]
  exact (mul_le_of_le_one_right hp.le (Real.abs_cos_le_one _)).trans <|
    Real.rpow_le_one_of_one_le_of_nonpos
      (by nlinarith [sq_nonneg s]) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)

private lemma hasDerivAt_hCos (k : ℕ) (s : ℝ) :
    HasDerivAt (hCos k) (-(k : ℝ) * hSin (k + 1) s) s := by
  have h1s : 0 < 1 + s ^ 2 := by positivity
  have hr : HasDerivAt (fun u : ℝ => (1 + u ^ 2) ^ (-(k : ℝ) / 2))
      ((1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * ((-(k : ℝ) / 2) * (2 * s))) s := by
    have hq : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add (1 : ℝ)
    exact (hq.rpow_const (Or.inl h1s.ne')).congr_deriv (by ring)
  have hc : HasDerivAt (fun u : ℝ => Real.cos ((k : ℝ) * Real.arctan u))
      (-Real.sin ((k : ℝ) * Real.arctan s) * ((k : ℝ) * (1 + s ^ 2)⁻¹)) s := by
    simpa [one_div] using ((Real.hasDerivAt_arctan s).const_mul (k : ℝ)).cos
  refine (hr.mul hc).congr_deriv ?_
  unfold hSin
  push_cast
  have hsin_add : Real.sin (((k : ℝ) + 1) * Real.arctan s) =
      Real.sin ((k : ℝ) * Real.arctan s) * Real.cos (Real.arctan s) +
        Real.cos ((k : ℝ) * Real.arctan s) * Real.sin (Real.arctan s) := by
    rw [add_mul, one_mul, Real.sin_add]
  rw [hsin_add, Real.cos_arctan, Real.sin_arctan, Real.sqrt_eq_rpow]
  have hp1 : (1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ)) =
      (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) := by
    rw [one_div, ← Real.rpow_neg h1s.le, ← Real.rpow_add h1s]; congr 1; ring
  have hp2 : (1 + s ^ 2) ^ (-(k : ℝ) / 2) * (1 + s ^ 2)⁻¹ =
      (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1s]; ring_nf
  have hrew : -(k : ℝ) * ((1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) *
      (Real.sin ((k : ℝ) * Real.arctan s) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ)) +
        Real.cos ((k : ℝ) * Real.arctan s) * (s / (1 + s ^ 2) ^ (1 / 2 : ℝ)))) =
      -(k : ℝ) * ((1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ))) *
        (Real.sin ((k : ℝ) * Real.arctan s) + s * Real.cos ((k : ℝ) * Real.arctan s)) := by ring
  have hrew2 : (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * (-(k : ℝ) / 2 * (2 * s)) *
        Real.cos ((k : ℝ) * Real.arctan s) +
      (1 + s ^ 2) ^ (-(k : ℝ) / 2) *
        (-Real.sin ((k : ℝ) * Real.arctan s) * ((k : ℝ) * (1 + s ^ 2)⁻¹)) =
      -(k : ℝ) * (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * s * Real.cos ((k : ℝ) * Real.arctan s) -
        (k : ℝ) * ((1 + s ^ 2) ^ (-(k : ℝ) / 2) * (1 + s ^ 2)⁻¹) *
          Real.sin ((k : ℝ) * Real.arctan s) := by ring
  rw [hrew, hp1, hrew2, hp2]
  ring

private lemma hasDerivAt_hSin (k : ℕ) (s : ℝ) :
    HasDerivAt (hSin k) ((k : ℝ) * hCos (k + 1) s) s := by
  have h1s : 0 < 1 + s ^ 2 := by positivity
  have hr : HasDerivAt (fun u : ℝ => (1 + u ^ 2) ^ (-(k : ℝ) / 2))
      ((1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * ((-(k : ℝ) / 2) * (2 * s))) s := by
    have hq : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add (1 : ℝ)
    exact (hq.rpow_const (Or.inl h1s.ne')).congr_deriv (by ring)
  have hs : HasDerivAt (fun u : ℝ => Real.sin ((k : ℝ) * Real.arctan u))
      (Real.cos ((k : ℝ) * Real.arctan s) * ((k : ℝ) * (1 + s ^ 2)⁻¹)) s := by
    simpa [one_div] using ((Real.hasDerivAt_arctan s).const_mul (k : ℝ)).sin
  refine (hr.mul hs).congr_deriv ?_
  unfold hCos
  push_cast
  have hcos_add : Real.cos (((k : ℝ) + 1) * Real.arctan s) =
      Real.cos ((k : ℝ) * Real.arctan s) * Real.cos (Real.arctan s) -
        Real.sin ((k : ℝ) * Real.arctan s) * Real.sin (Real.arctan s) := by
    rw [add_mul, one_mul, Real.cos_add]
  rw [hcos_add, Real.cos_arctan, Real.sin_arctan, Real.sqrt_eq_rpow]
  have hp1 : (1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ)) =
      (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) := by
    rw [one_div, ← Real.rpow_neg h1s.le, ← Real.rpow_add h1s]; congr 1; ring
  have hp2 : (1 + s ^ 2) ^ (-(k : ℝ) / 2) * (1 + s ^ 2)⁻¹ =
      (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1s]; ring_nf
  have hrew : (k : ℝ) * ((1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) *
      (Real.cos ((k : ℝ) * Real.arctan s) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ)) -
        Real.sin ((k : ℝ) * Real.arctan s) * (s / (1 + s ^ 2) ^ (1 / 2 : ℝ)))) =
      (k : ℝ) * ((1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ))) *
        (Real.cos ((k : ℝ) * Real.arctan s) - s * Real.sin ((k : ℝ) * Real.arctan s)) := by ring
  have hrew2 : (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * (-(k : ℝ) / 2 * (2 * s)) *
        Real.sin ((k : ℝ) * Real.arctan s) +
      (1 + s ^ 2) ^ (-(k : ℝ) / 2) *
        (Real.cos ((k : ℝ) * Real.arctan s) * ((k : ℝ) * (1 + s ^ 2)⁻¹)) =
      -(k : ℝ) * (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * s * Real.sin ((k : ℝ) * Real.arctan s) +
        (k : ℝ) * ((1 + s ^ 2) ^ (-(k : ℝ) / 2) * (1 + s ^ 2)⁻¹) *
          Real.cos ((k : ℝ) * Real.arctan s) := by ring
  rw [hrew, hp1, hrew2, hp2]
  ring

private lemma continuous_hSin (k : ℕ) : Continuous (hSin k) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_hSin k s).continuousAt

private lemma continuous_hCos (k : ℕ) : Continuous (hCos k) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_hCos k s).continuousAt

private lemma ibp_hCos (k : ℕ) {y : ℝ} (hy : 0 < y) :
    (k : ℝ) * ∫ s in Ioi (0 : ℝ), hSin (k + 1) s * Real.exp (-y * s) =
      1 - y * ∫ s in Ioi (0 : ℝ), hCos k s * Real.exp (-y * s) := by
  have hint1 : IntegrableOn (fun s : ℝ => hSin (k + 1) s * Real.exp (-y * s)) (Ioi 0) :=
    (show IntegrableOn (fun s : ℝ => Real.exp (-y * s)) (Ioi 0) volume from
      by simpa using integrableOn_pow_mul_exp_neg 0 hy).mono'
      ((show Continuous fun s : ℝ => hSin (k + 1) s * Real.exp (-y * s) from
        (continuous_hSin (k + 1)).mul
          (continuous_const.mul continuous_id').rexp).aestronglyMeasurable)
      (by filter_upwards with s
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hSin_le_one _ s))
  have hint2 : IntegrableOn (fun s : ℝ => hCos k s * Real.exp (-y * s)) (Ioi 0) :=
    (show IntegrableOn (fun s : ℝ => Real.exp (-y * s)) (Ioi 0) volume from
      by simpa using integrableOn_pow_mul_exp_neg 0 hy).mono'
      ((show Continuous fun s : ℝ => hCos k s * Real.exp (-y * s) from
        (continuous_hCos k).mul
          (continuous_const.mul continuous_id').rexp).aestronglyMeasurable)
      (by filter_upwards with s
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hCos_le_one _ s))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun s => hCos k s * Real.exp (-y * s))
    (f' := fun s => (-(k : ℝ) * hSin (k + 1) s - y * hCos k s) * Real.exp (-y * s))
    (fun s _ => by
      exact ((hasDerivAt_hCos k s).mul
        (show HasDerivAt (fun u => Real.exp (-y * u)) (-y * Real.exp (-y * s)) s from
          ((hasDerivAt_id' s).const_mul (-y)).exp.congr_deriv (by ring))).congr_deriv (by ring))
    (MeasureTheory.IntegrableOn.congr_fun ((hint1.const_mul (-(k : ℝ))).sub (hint2.const_mul y))
      (fun s _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi)
    (squeeze_zero_norm (fun s => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hCos_le_one k s))
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hy))))
  have hf0 : hCos k 0 * Real.exp (-y * 0) = 1 := by simp [hCos]
  rw [hf0] at hftc
  have hsplit : ∫ s in Ioi (0 : ℝ),
      (-(k : ℝ) * hSin (k + 1) s - y * hCos k s) * Real.exp (-y * s) =
      -(k : ℝ) * (∫ s in Ioi (0 : ℝ), hSin (k + 1) s * Real.exp (-y * s)) -
        y * (∫ s in Ioi (0 : ℝ), hCos k s * Real.exp (-y * s)) := by
    have heq : (fun s : ℝ => (-(k : ℝ) * hSin (k + 1) s - y * hCos k s) * Real.exp (-y * s)) =
        fun s => -(k : ℝ) * (hSin (k + 1) s * Real.exp (-y * s)) -
          y * (hCos k s * Real.exp (-y * s)) := by ext s; ring
    rw [heq, integral_sub (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsplit] at hftc
  linarith

private lemma ibp_hSin (k : ℕ) {y : ℝ} (hy : 0 < y) :
    (k : ℝ) * ∫ s in Ioi (0 : ℝ), hCos (k + 1) s * Real.exp (-y * s) =
      y * ∫ s in Ioi (0 : ℝ), hSin k s * Real.exp (-y * s) := by
  have hint1 : IntegrableOn (fun s : ℝ => hCos (k + 1) s * Real.exp (-y * s)) (Ioi 0) :=
    (show IntegrableOn (fun s : ℝ => Real.exp (-y * s)) (Ioi 0) volume from
      by simpa using integrableOn_pow_mul_exp_neg 0 hy).mono'
      ((show Continuous fun s : ℝ => hCos (k + 1) s * Real.exp (-y * s) from
        (continuous_hCos (k + 1)).mul
          (continuous_const.mul continuous_id').rexp).aestronglyMeasurable)
      (by filter_upwards with s
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hCos_le_one _ s))
  have hint2 : IntegrableOn (fun s : ℝ => hSin k s * Real.exp (-y * s)) (Ioi 0) :=
    (show IntegrableOn (fun s : ℝ => Real.exp (-y * s)) (Ioi 0) volume from
      by simpa using integrableOn_pow_mul_exp_neg 0 hy).mono'
      ((show Continuous fun s : ℝ => hSin k s * Real.exp (-y * s) from
        (continuous_hSin k).mul
          (continuous_const.mul continuous_id').rexp).aestronglyMeasurable)
      (by filter_upwards with s
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hSin_le_one _ s))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun s => hSin k s * Real.exp (-y * s))
    (f' := fun s => ((k : ℝ) * hCos (k + 1) s - y * hSin k s) * Real.exp (-y * s))
    (fun s _ => by
      exact ((hasDerivAt_hSin k s).mul
        (show HasDerivAt (fun u => Real.exp (-y * u)) (-y * Real.exp (-y * s)) s from
          ((hasDerivAt_id' s).const_mul (-y)).exp.congr_deriv (by ring))).congr_deriv (by ring))
    (MeasureTheory.IntegrableOn.congr_fun ((hint1.const_mul (k : ℝ)).sub (hint2.const_mul y))
      (fun s _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi)
    (squeeze_zero_norm (fun s => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hSin_le_one k s))
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hy))))
  have hf0 : hSin k 0 * Real.exp (-y * 0) = 0 := by simp [hSin]
  rw [hf0] at hftc
  have hsplit : ∫ s in Ioi (0 : ℝ),
      ((k : ℝ) * hCos (k + 1) s - y * hSin k s) * Real.exp (-y * s) =
      (k : ℝ) * (∫ s in Ioi (0 : ℝ), hCos (k + 1) s * Real.exp (-y * s)) -
        y * (∫ s in Ioi (0 : ℝ), hSin k s * Real.exp (-y * s)) := by
    have heq : (fun s : ℝ => ((k : ℝ) * hCos (k + 1) s - y * hSin k s) * Real.exp (-y * s)) =
        fun s => (k : ℝ) * (hCos (k + 1) s * Real.exp (-y * s)) -
          y * (hSin k s * Real.exp (-y * s)) := by ext s; ring
    rw [heq, integral_sub (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsplit] at hftc
  linarith

private lemma laplace_rat_eq_hSin :
    ∀ (N : ℕ), 1 ≤ N → ∀ {y : ℝ}, 0 < y →
      y ^ (N - 1) * (∫ s in Ioi (0 : ℝ), s ^ N / (1 + s ^ 2) * Real.exp (-y * s)) =
        ((N - 1)! : ℝ) * ∫ s in Ioi (0 : ℝ), hSin N s * Real.exp (-y * s)
  | 0, h, _, _ => by omega
  | 1, _, y, _ => by
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      have h1s : 0 < 1 + s ^ 2 := by positivity
      simp only [hSin, Nat.cast_one, one_mul, Real.sin_arctan, Real.sqrt_eq_rpow, pow_one]
      have hrew : (1 + s ^ 2) ^ (-(1 : ℝ) / 2) * (s / (1 + s ^ 2) ^ (1 / 2 : ℝ)) =
          s * ((1 + s ^ 2) ^ (-(1 : ℝ) / 2) * ((1 + s ^ 2) ^ (1 / 2 : ℝ))⁻¹) := by ring
      rw [hrew, ← Real.rpow_neg h1s.le, ← Real.rpow_add h1s]
      norm_num
      rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  | 2, _, y, hy => by
      have hibp := ibp_hCos 1 hy
      simp only [Nat.cast_one, one_mul, show 2 - 1 = 1 from rfl, pow_one, Nat.factorial_one]
        at hibp ⊢
      have hc1 : ∀ s : ℝ, hCos 1 s = 1 / (1 + s ^ 2) := fun s => by
        have h1s : 0 < 1 + s ^ 2 := by positivity
        simp only [hCos, Nat.cast_one, one_mul, Real.cos_arctan, Real.sqrt_eq_rpow, one_div,
          ← Real.rpow_neg h1s.le, ← Real.rpow_add h1s]
        norm_num
        rw [Real.rpow_neg_one]
      have hint0 := integrableOn_pow_mul_exp_neg 0 hy
      have hintc : IntegrableOn (fun s : ℝ => 1 / (1 + s ^ 2) * Real.exp (-y * s)) (Ioi 0) :=
        hint0.mono'
          (((continuous_const.div (continuous_const.add (continuous_pow 2))
            fun s : ℝ => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg s))).mul
            (Real.continuous_exp.comp
              (continuous_const.mul continuous_id'))).aestronglyMeasurable)
          (by filter_upwards with s
              simp only [pow_zero, one_mul, norm_mul,
                Real.norm_of_nonneg (Real.exp_pos _).le]
              refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
              rw [Real.norm_of_nonneg (by positivity)]
              exact div_le_one_of_le₀ (by nlinarith [sq_nonneg s]) (by positivity))
      have hdecomp : ∫ s in Ioi (0 : ℝ), s ^ 2 / (1 + s ^ 2) * Real.exp (-y * s) =
          (∫ s in Ioi (0 : ℝ), s ^ 0 * Real.exp (-y * s)) -
            ∫ s in Ioi (0 : ℝ), 1 / (1 + s ^ 2) * Real.exp (-y * s) := by
        rw [← integral_sub hint0 hintc]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        have : 1 + s ^ 2 ≠ 0 := by positivity
        field_simp; ring
      rw [hdecomp, integral_pow_mul_exp_neg 0 hy, hibp]
      simp_rw [hc1]
      have hyne : y ≠ 0 := hy.ne'
      simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
      field_simp
  | N + 3, _, y, hy => by
      have ih := laplace_rat_eq_hSin (N + 1) (by omega) hy
      set m : ℕ := N + 1
      have hm1 : 1 ≤ m := by omega
      have hintm := integrableOn_pow_mul_exp_neg m hy
      have hintr : IntegrableOn (fun s : ℝ => s ^ m / (1 + s ^ 2) * Real.exp (-y * s)) (Ioi 0) :=
        hintm.mono'
          ((((continuous_pow m).div (continuous_const.add (continuous_pow 2))
            fun s : ℝ => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg s))).mul
            (Real.continuous_exp.comp
              (continuous_const.mul continuous_id'))).aestronglyMeasurable)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
              rw [norm_mul, norm_div, Real.norm_of_nonneg (pow_nonneg hs.le m),
                Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
              gcongr
              exact div_le_self (pow_nonneg hs.le m) (by nlinarith [sq_nonneg s]))
      have hdecomp : ∫ s in Ioi (0 : ℝ), s ^ (m + 2) / (1 + s ^ 2) * Real.exp (-y * s) =
          (∫ s in Ioi (0 : ℝ), s ^ m * Real.exp (-y * s)) -
            ∫ s in Ioi (0 : ℝ), s ^ m / (1 + s ^ 2) * Real.exp (-y * s) := by
        rw [← integral_sub hintm hintr]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        have : 1 + s ^ 2 ≠ 0 := by positivity
        rw [pow_add]; field_simp; ring
      have hlhs : y ^ (m + 1) *
          (∫ s in Ioi (0 : ℝ), s ^ (m + 2) / (1 + s ^ 2) * Real.exp (-y * s)) =
          (m ! : ℝ) - y ^ 2 *
            (y ^ (m - 1) * ∫ s in Ioi (0 : ℝ), s ^ m / (1 + s ^ 2) * Real.exp (-y * s)) := by
        rw [hdecomp, integral_pow_mul_exp_neg m hy, mul_sub,
          mul_div_cancel₀ _ (pow_ne_zero _ hy.ne')]
        have hpow : y ^ (m + 1) = y ^ 2 * y ^ (m - 1) := by
          rw [← pow_add, show 2 + (m - 1) = m + 1 by omega]
        rw [hpow, mul_assoc]
      have h1 := ibp_hCos (m + 1) hy
      have h2 := ibp_hSin m hy
      have hrhs : ((m + 1)! : ℝ) *
          (∫ s in Ioi (0 : ℝ), hSin (m + 2) s * Real.exp (-y * s)) =
          (m ! : ℝ) - y ^ 2 *
            (((m - 1)! : ℝ) * ∫ s in Ioi (0 : ℝ), hSin m s * Real.exp (-y * s)) := by
        have hfac1 : ((m + 1)! : ℝ) = (m ! : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfac2 : (m ! : ℝ) = ((m - 1)! : ℝ) * (m : ℝ) := by
          simp only [m, Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
        rw [hfac1, mul_assoc, h1, mul_sub, mul_one]
        have : (m ! : ℝ) * (y * ∫ s in Ioi (0 : ℝ), hCos (m + 1) s * Real.exp (-y * s)) =
            y * ((m - 1)! : ℝ) *
              ((m : ℝ) * ∫ s in Ioi (0 : ℝ), hCos (m + 1) s * Real.exp (-y * s)) := by
          rw [hfac2]; ring
        rw [this, h2]; ring
      change y ^ (m + 1) * (∫ s in Ioi (0 : ℝ), s ^ (m + 2) / (1 + s ^ 2) * Real.exp (-y * s)) =
        ((m + 1)! : ℝ) * ∫ s in Ioi (0 : ℝ), hSin (m + 2) s * Real.exp (-y * s)
      rw [hlhs, ih, hrhs]

private noncomputable def gKernel (N : ℕ) (x : ℝ) : ℝ :=
  hSin N (x / (N : ℝ))

private noncomputable def gPrim (N : ℕ) (x : ℝ) : ℝ :=
  ((N : ℝ) / ((N : ℝ) - 1)) * (1 - hCos (N - 1) (x / (N : ℝ)))

private noncomputable def fracKernel (N : ℕ) (θ y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..y, (y - x) ^ (-θ) * gKernel N x

private lemma abs_gKernel_le (N : ℕ) (x : ℝ) :
    |gKernel N x| ≤ (1 + (x / (N : ℝ)) ^ 2) ^ (-(N : ℝ) / 2) :=
  abs_hSin_le N (x / (N : ℝ))

private lemma abs_gKernel_le_one (N : ℕ) (x : ℝ) : |gKernel N x| ≤ 1 :=
  abs_hSin_le_one N (x / (N : ℝ))

private lemma hasDerivAt_gPrim {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    HasDerivAt (gPrim N) (gKernel N x) x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hc : HasDerivAt (fun u : ℝ => hCos (N - 1) (u / (N : ℝ)))
      (-((N - 1 : ℕ) : ℝ) * hSin (N - 1 + 1) (x / (N : ℝ)) * ((1 : ℝ) / (N : ℝ))) x := by
    have h1 := hasDerivAt_hCos (N - 1) (x / (N : ℝ))
    have h2 : HasDerivAt (fun u : ℝ => u / (N : ℝ)) ((1 : ℝ) / (N : ℝ)) x := by
      simpa [one_div] using (hasDerivAt_id' x).div_const (N : ℝ)
    exact h1.comp x h2
  refine ((hc.const_sub (1 : ℝ)).const_mul ((N : ℝ) / ((N : ℝ) - 1))).congr_deriv ?_
  unfold gKernel
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  field_simp

private lemma gPrim_zero (N : ℕ) : gPrim N 0 = 0 := by
  simp [gPrim, hCos]

private lemma gPrim_bounds {N : ℕ} (hN : 4 ≤ N) (x : ℝ) :
    0 ≤ gPrim N x ∧ gPrim N x ≤ 3 := by
  have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hrat0 : 0 ≤ (N : ℝ) / ((N : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  have hrat : (N : ℝ) / ((N : ℝ) - 1) ≤ 4 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hc := abs_le.mp (abs_hCos_le_one (N - 1) (x / (N : ℝ)))
  unfold gPrim
  exact ⟨mul_nonneg hrat0 (by linarith), by nlinarith⟩

private lemma gPrim_ge {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    1 - (1 + (x / (N : ℝ)) ^ 2) ^ (-((N : ℝ) - 1) / 2) ≤ gPrim N x := by
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : 1 ≤ (N : ℝ) / ((N : ℝ) - 1) :=
    (one_le_div (by linarith)).mpr (by linarith)
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hc : hCos (N - 1) (x / (N : ℝ)) ≤ (1 + (x / (N : ℝ)) ^ 2) ^ (-((N : ℝ) - 1) / 2) := by
    unfold hCos
    rw [hcast]
    exact mul_le_of_le_one_right (Real.rpow_pos_of_pos (by positivity) _).le (Real.cos_le_one _)
  have hnn : 0 ≤ 1 - hCos (N - 1) (x / (N : ℝ)) := by
    linarith [(abs_le.mp (abs_hCos_le_one (N - 1) (x / (N : ℝ)))).2]
  unfold gPrim
  calc 1 - (1 + (x / (N : ℝ)) ^ 2) ^ (-((N : ℝ) - 1) / 2)
      ≤ 1 - hCos (N - 1) (x / (N : ℝ)) := by linarith
    _ ≤ ((N : ℝ) / ((N : ℝ) - 1)) * (1 - hCos (N - 1) (x / (N : ℝ))) :=
        le_mul_of_one_le_left hnn h1

private lemma intervalIntegrable_rpow_sub {θ y : ℝ} (hθ : θ < 1) (_hy : 0 ≤ y) :
    IntervalIntegrable (fun x : ℝ => (y - x) ^ (-θ)) volume 0 y := by
  have h : IntervalIntegrable (fun w : ℝ => w ^ (-θ)) volume 0 y :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 := h.comp_sub_left y
  simpa using h2.symm

private lemma integral_rpow_sub {θ y : ℝ} (hθ : θ < 1) (_hy : 0 ≤ y) :
    ∫ x in (0 : ℝ)..y, (y - x) ^ (-θ) = y ^ (1 - θ) / (1 - θ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun w : ℝ => w ^ (-θ)) y, sub_self, sub_zero,
    integral_rpow (Or.inl (by linarith))]
  rw [show -θ + 1 = 1 - θ by ring, Real.zero_rpow (by linarith), sub_zero]

private lemma intervalIntegrable_fracKernel (N : ℕ) {θ y : ℝ} (hθ : θ < 1) (hy : 0 ≤ y) :
    IntervalIntegrable (fun x : ℝ => (y - x) ^ (-θ) * gKernel N x) volume 0 y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
  have hdom := (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
    (intervalIntegrable_rpow_sub hθ hy)
  refine hdom.mono' ?_ ?_
  · exact (((continuous_const.sub continuous_id').measurable.pow_const (-θ)).mul
      ((continuous_hSin N).comp (continuous_id'.div_const _)).measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hsub : 0 ≤ y - x := sub_nonneg.mpr hx.2
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hsub _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hsub _) (abs_gKernel_le_one N x)

private lemma abs_fracKernel_le (N : ℕ) {θ y : ℝ} (hθ : θ < 1) (hy : 0 ≤ y) :
    |fracKernel N θ y| ≤ y ^ (1 - θ) / (1 - θ) := by
  unfold fracKernel
  rw [intervalIntegral.integral_of_le hy]
  have hdom := (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
    (intervalIntegrable_rpow_sub hθ hy)
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
    (intervalIntegrable_fracKernel N hθ hy)
  calc |∫ x in Ioc (0 : ℝ) y, (y - x) ^ (-θ) * gKernel N x|
      ≤ ∫ x in Ioc (0 : ℝ) y, ‖(y - x) ^ (-θ) * gKernel N x‖ :=
        Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioc (0 : ℝ) y, (y - x) ^ (-θ) := by
        refine setIntegral_mono_on hint.norm hdom measurableSet_Ioc fun x hx => ?_
        have hsub : 0 ≤ y - x := sub_nonneg.mpr hx.2
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hsub _), Real.norm_eq_abs]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hsub _) (abs_gKernel_le_one N x)
    _ = y ^ (1 - θ) / (1 - θ) := by
        rw [← intervalIntegral.integral_of_le hy, integral_rpow_sub hθ hy]

private lemma continuousOn_fracKernel (N : ℕ) {θ : ℝ} (_hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ContinuousOn (fracKernel N θ) (Ici 0) := by
  have hsub : ∀ y : ℝ, 0 ≤ y →
      fracKernel N θ y = y ^ (1 - θ) * ∫ u in (0 : ℝ)..1, u ^ (-θ) * gKernel N (y * (1 - u)) := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hypos
    · simp [fracKernel, Real.zero_rpow (by linarith : 1 - θ ≠ 0)]
    unfold fracKernel
    have hcv := intervalIntegral.integral_comp_sub_left
      (fun w => w ^ (-θ) * gKernel N (y - w)) y (a := 0) (b := y)
    simp only [sub_sub_cancel, sub_self, sub_zero] at hcv
    rw [hcv]
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun w => w ^ (-θ) * gKernel N (y - w)) hypos.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hmul
    have hmul' : ∫ w in (0 : ℝ)..y, w ^ (-θ) * gKernel N (y - w) =
        y * ∫ u in (0 : ℝ)..1, (y * u) ^ (-θ) * gKernel N (y - y * u) := by
      rw [← inv_mul_eq_iff_eq_mul₀ hypos.ne', ← hmul]
    have hcm : y * ∫ u in (0 : ℝ)..1, (y * u) ^ (-θ) * gKernel N (y - y * u) =
        ∫ u in (0 : ℝ)..1, y * ((y * u) ^ (-θ) * gKernel N (y - y * u)) :=
      (intervalIntegral.integral_const_mul y _).symm
    have hcm2 : y ^ (1 - θ) * ∫ u in (0 : ℝ)..1, u ^ (-θ) * gKernel N (y * (1 - u)) =
        ∫ u in (0 : ℝ)..1, y ^ (1 - θ) * (u ^ (-θ) * gKernel N (y * (1 - u))) :=
      (intervalIntegral.integral_const_mul (y ^ (1 - θ)) _).symm
    rw [hmul', hcm, hcm2]
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu0 : 0 ≤ u := (by simpa using hu : u ∈ Icc (0 : ℝ) 1).1
    rw [Real.mul_rpow hypos.le hu0, show y - y * u = y * (1 - u) by ring]
    have hyp : y * y ^ (-θ) = y ^ (1 - θ) := by
      have h := Real.rpow_add hypos 1 (-θ); rw [Real.rpow_one] at h; rw [← h]; ring_nf
    calc y * ((y ^ (-θ) * u ^ (-θ)) * gKernel N (y * (1 - u)))
        = (y * y ^ (-θ)) * (u ^ (-θ) * gKernel N (y * (1 - u))) := by ring
      _ = y ^ (1 - θ) * (u ^ (-θ) * gKernel N (y * (1 - u))) := by rw [hyp]
  refine ContinuousOn.congr ?_ fun y (hy : 0 ≤ y) => hsub y hy
  refine (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith)).mul ?_
  have hcont_int : Continuous fun y : ℝ =>
      ∫ u in (0 : ℝ)..1, u ^ (-θ) * gKernel N (y * (1 - u)) := by
    refine intervalIntegral.continuous_of_dominated_interval
      (bound := fun u : ℝ => u ^ (-θ)) (fun y => ?_) (fun y => ?_)
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)) ?_
    · refine Measurable.aestronglyMeasurable ((measurable_id.pow_const (-θ)).mul ?_)
      exact ((continuous_hSin N).comp
        ((continuous_const.mul (continuous_const.sub continuous_id')).div_const _)).measurable
    · filter_upwards with u hu
      have hu0 : 0 ≤ u := (by simpa using hu : u ∈ Ioc (0 : ℝ) 1).1.le
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu0 _), Real.norm_eq_abs]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hu0 _) (abs_gKernel_le_one N _)
    · filter_upwards with u _
      exact continuous_const.mul ((continuous_hSin N).comp
        ((continuous_id'.mul continuous_const).div_const _))
  exact hcont_int.continuousOn

private lemma laplace_rat_eq_fracKernel {N : ℕ} (hN : 2 ≤ N) {θ y : ℝ}
    (_hθ0 : 0 < θ) (hθ1 : θ < 1) (hy : 0 < y) :
    y ^ ((N : ℝ) - 2 + θ) * (∫ u in Ioi (0 : ℝ), u ^ N / (1 + u ^ 2) * Real.exp (-y * u)) =
      (((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
        ∫ u in Ioi (0 : ℝ), fracKernel N θ ((N : ℝ) * u) * Real.exp (-y * u) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : y ^ ((N : ℝ) - 2 + θ) = y ^ (θ - 1) * y ^ (N - 1) := by
    rw [← Real.rpow_natCast y (N - 1), ← Real.rpow_add hy,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    congr 1; ring
  rw [hpow, mul_assoc, laplace_rat_eq_hSin N (by omega) hy]
  have hgam : y ^ (θ - 1) =
      (1 / Real.Gamma (1 - θ)) * ∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - θ) (r := y) (by linarith) hy
    have hc : ∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v) =
        (1 / y) ^ (1 - θ) * Real.Gamma (1 - θ) := by
      rw [← h]; refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      rw [show 1 - θ - 1 = -θ by ring, neg_mul]
    rw [hc, one_div y, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, show -(1 - θ) = θ - 1 by ring]
    have hgne : Real.Gamma (1 - θ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp
  rw [hgam]
  have hprod_eq : (∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) *
      (∫ s in Ioi (0 : ℝ), hSin N s * Real.exp (-y * s)) =
      (N : ℝ) ^ (θ - 1) *
        ∫ u in Ioi (0 : ℝ), fracKernel N θ ((N : ℝ) * u) * Real.exp (-y * u) := by
    have hv_int : IntegrableOn (fun v : ℝ => v ^ (-θ) * Real.exp (-y * v)) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg (by linarith) hy
    have hs_int : IntegrableOn (fun s : ℝ => hSin N s * Real.exp (-y * s)) (Ioi 0) :=
      (show IntegrableOn (fun s : ℝ => Real.exp (-y * s)) (Ioi 0) volume from
        by simpa using integrableOn_pow_mul_exp_neg 0 hy).mono'
        ((show Continuous fun s : ℝ => hSin N s * Real.exp (-y * s) from
        (continuous_hSin N).mul
          (continuous_const.mul continuous_id').rexp).aestronglyMeasurable)
        (by filter_upwards with s
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hSin_le_one N s))
    set G : ℝ × ℝ → ℝ := fun p =>
      if 0 < p.2 ∧ p.2 < p.1 then (p.1 - p.2) ^ (-θ) * hSin N p.2 * Real.exp (-y * p.1) else 0
    set Gdom : ℝ × ℝ → ℝ := fun p =>
      if 0 < p.2 ∧ p.2 < p.1 then (p.1 - p.2) ^ (-θ) * Real.exp (-y * p.1) else 0
    have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} :=
      (isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hG_meas : AEStronglyMeasurable G (volume.prod volume) :=
      (Measurable.piecewise hS
        ((((continuous_fst.sub continuous_snd).measurable.pow_const (-θ)).mul
          ((continuous_hSin N).comp continuous_snd).measurable).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable)
        measurable_const).aestronglyMeasurable
    have hGdom_int : Integrable Gdom (volume.prod volume) := by
      have hGd_m : AEStronglyMeasurable Gdom (volume.prod volume) :=
        (Measurable.piecewise hS
          (((continuous_fst.sub continuous_snd).measurable.pow_const (-θ)).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable)
          measurable_const).aestronglyMeasurable
      refine (integrable_prod_iff' hGd_m).mpr ⟨?_, ?_⟩
      · refine Filter.Eventually.of_forall fun s => ?_
        by_cases hs : 0 < s
        · have heq : (fun u : ℝ => Gdom (u, s)) =
              (Ioi s).indicator fun u => (u - s) ^ (-θ) * Real.exp (-y * u) := by
            ext u; simp [Gdom, Set.indicator_apply, hs]
          rw [heq, integrable_indicator_iff measurableSet_Ioi]
          have hsh : IntegrableOn (fun v : ℝ => (v ^ (-θ) * Real.exp (-y * v)) * Real.exp (-y * s))
              (Ioi 0) := hv_int.mul_const _
          have hcomp : (fun u : ℝ => (u - s) ^ (-θ) * Real.exp (-y * u)) =
              fun u => ((u - s) ^ (-θ) * Real.exp (-y * (u - s))) * Real.exp (-y * s) := by
            ext u; rw [mul_assoc, ← Real.exp_add]; ring_nf
          rw [hcomp, IntegrableOn]
          have hpre : (fun u : ℝ => u - s) ⁻¹' Ioi (0 : ℝ) = Ioi s := by
            ext u; simp
          have hmp : Measure.map (fun u : ℝ => u - s) (volume.restrict (Ioi s)) =
              volume.restrict (Ioi 0) := by
            rw [← hpre, ← Measure.restrict_map (measurable_sub_const s) measurableSet_Ioi,
              show (fun u : ℝ => u - s) = fun u : ℝ => u + (-s) by ext u; ring,
              map_add_right_eq_self]
          rw [IntegrableOn, ← hmp] at hsh
          exact hsh.comp_measurable (measurable_sub_const s)
        · have : (fun u : ℝ => Gdom (u, s)) = 0 := by ext u; exact if_neg fun h => hs h.1
          rw [this]; exact integrable_zero _ _ _
      · have hnorm : (fun s : ℝ => ∫ u : ℝ, ‖Gdom (u, s)‖) =
            (Ioi (0 : ℝ)).indicator fun s =>
              (∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) * Real.exp (-y * s) := by
          ext s
          by_cases hs : 0 < s
          · have hsm : s ∈ Ioi (0 : ℝ) := hs
            rw [Set.indicator_of_mem hsm]; simp only [Gdom]
            have heq : (fun u : ℝ => ‖if 0 < s ∧ s < u then
                (u - s) ^ (-θ) * Real.exp (-y * u) else 0‖) = fun u =>
                ((Ioi (0 : ℝ)).indicator (fun v => v ^ (-θ) * Real.exp (-y * v)) (u - s)) *
                  Real.exp (-y * s) := by
              ext u
              by_cases hsu : s < u
              · have hp : 0 < u - s := sub_pos.mpr hsu
                have hpm : u - s ∈ Ioi (0 : ℝ) := hp
                rw [if_pos ⟨hs, hsu⟩, Set.indicator_of_mem hpm,
                  Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.exp_pos _).le),
                  mul_assoc, ← Real.exp_add]
                congr 2; ring
              · have hn : ¬ 0 < u - s := by linarith
                have hnm : u - s ∉ Ioi (0 : ℝ) := hn
                rw [if_neg (fun h => hsu h.2), Set.indicator_of_notMem hnm, norm_zero, zero_mul]
            rw [heq, integral_mul_const, integral_sub_right_eq_self,
              integral_indicator measurableSet_Ioi]
          · have hsm : s ∉ Ioi (0 : ℝ) := hs
            rw [Set.indicator_of_notMem hsm]; simp [Gdom, hs]
        rw [hnorm, integrable_indicator_iff measurableSet_Ioi]
        exact (by simpa using integrableOn_pow_mul_exp_neg 0 hy :
          IntegrableOn (fun s => Real.exp (-y * s)) (Ioi 0)).const_mul _
    have hG_int : Integrable G (volume.prod volume) := hGdom_int.mono' hG_meas (by
      filter_upwards with p
      simp only [G, Gdom]
      split_ifs with hp
      · have hsub : 0 ≤ p.1 - p.2 := (sub_pos.mpr hp.2).le
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hsub _),
          Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (Real.rpow_nonneg hsub _) (abs_hSin_le_one N p.2))
          (Real.exp_pos _).le
      · rw [norm_zero])
    have hswap := integral_integral_swap (f := fun u s => G (u, s)) hG_int
    have h1 : ∫ s : ℝ, ∫ u : ℝ, G (u, s) =
        (∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) *
          (∫ s in Ioi (0 : ℝ), hSin N s * Real.exp (-y * s)) := by
      have dinner : (fun s : ℝ => ∫ u : ℝ, G (u, s)) =
          (Ioi (0 : ℝ)).indicator fun s =>
            (∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) *
              (hSin N s * Real.exp (-y * s)) := by
        ext s
        by_cases hs : 0 < s
        · have hsm : s ∈ Ioi (0 : ℝ) := hs
          rw [Set.indicator_of_mem hsm]
          have heq : (fun u : ℝ => G (u, s)) = fun u =>
              ((Ioi (0 : ℝ)).indicator (fun v => v ^ (-θ) * Real.exp (-y * v)) (u - s)) *
                (hSin N s * Real.exp (-y * s)) := by
            ext u
            by_cases hsu : s < u
            · have hpos : u - s ∈ Ioi (0 : ℝ) := sub_pos.mpr hsu
              rw [Set.indicator_of_mem hpos]; dsimp only [G]; rw [if_pos ⟨hs, hsu⟩]
              have : Real.exp (-y * (u - s)) * Real.exp (-y * s) = Real.exp (-y * u) := by
                rw [← Real.exp_add]; ring_nf
              calc (u - s) ^ (-θ) * hSin N s * Real.exp (-y * u)
                  = (u - s) ^ (-θ) * hSin N s * (Real.exp (-y * (u - s)) * Real.exp (-y * s)) := by
                      rw [this]
                _ = (u - s) ^ (-θ) * Real.exp (-y * (u - s)) * (hSin N s * Real.exp (-y * s)) := by
                      ring
            · have hn : ¬ 0 < u - s := by linarith
              have hnm : u - s ∉ Ioi (0 : ℝ) := hn
              rw [Set.indicator_of_notMem hnm]; simp [G, hsu]
          rw [heq, integral_mul_const, integral_sub_right_eq_self,
            integral_indicator measurableSet_Ioi]
        · have hsm : s ∉ Ioi (0 : ℝ) := hs
          rw [Set.indicator_of_notMem hsm]; simp [G, hs]
      rw [dinner, integral_indicator measurableSet_Ioi, integral_const_mul]
    have h2 : ∫ u : ℝ, ∫ s : ℝ, G (u, s) =
        (N : ℝ) ^ (θ - 1) *
          ∫ u in Ioi (0 : ℝ), fracKernel N θ ((N : ℝ) * u) * Real.exp (-y * u) := by
      have dinner : (fun u : ℝ => ∫ s : ℝ, G (u, s)) =
          (Ioi (0 : ℝ)).indicator fun u =>
            (N : ℝ) ^ (θ - 1) * (fracKernel N θ ((N : ℝ) * u) * Real.exp (-y * u)) := by
        ext u
        by_cases hu : 0 < u
        · have hum : u ∈ Ioi (0 : ℝ) := hu
          rw [Set.indicator_of_mem hum]
          have heq : (fun s : ℝ => G (u, s)) =
              (Ioo (0 : ℝ) u).indicator fun s =>
                ((u - s) ^ (-θ) * hSin N s) * Real.exp (-y * u) := by
            ext s
            by_cases hs : s ∈ Ioo (0 : ℝ) u
            · simp [G, hs.1, hs.2]
            · rw [Set.indicator_of_notMem hs]; exact if_neg hs
          rw [heq, integral_indicator measurableSet_Ioo, integral_mul_const,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le]
          have hsc : ∫ s in (0 : ℝ)..u, (u - s) ^ (-θ) * hSin N s =
              (N : ℝ) ^ (θ - 1) * fracKernel N θ ((N : ℝ) * u) := by
            unfold fracKernel gKernel
            have hm := intervalIntegral.integral_comp_mul_left
              (fun x : ℝ => ((N : ℝ) * u - x) ^ (-θ) * hSin N (x / (N : ℝ)))
              hNpos.ne' (a := 0) (b := u)
            simp only [mul_zero, smul_eq_mul] at hm
            have hcm1 : (N : ℝ)⁻¹ * ∫ x in (0 : ℝ)..((N : ℝ) * u),
                ((N : ℝ) * u - x) ^ (-θ) * hSin N (x / (N : ℝ)) =
                ∫ s in (0 : ℝ)..u, ((N : ℝ) * u - (N : ℝ) * s) ^ (-θ) *
                  hSin N ((N : ℝ) * s / (N : ℝ)) := hm.symm
            have hcm2 : (N : ℝ) ^ (θ - 1) *
                (∫ x in (0 : ℝ)..((N : ℝ) * u),
                  ((N : ℝ) * u - x) ^ (-θ) * hSin N (x / (N : ℝ))) =
                ∫ s in (0 : ℝ)..u, (N : ℝ) ^ (θ - 1) * ((N : ℝ) *
                  (((N : ℝ) * u - (N : ℝ) * s) ^ (-θ) * hSin N ((N : ℝ) * s / (N : ℝ)))) := by
              have hinv : ∫ x in (0 : ℝ)..((N : ℝ) * u),
                  ((N : ℝ) * u - x) ^ (-θ) * hSin N (x / (N : ℝ)) =
                  (N : ℝ) * ∫ s in (0 : ℝ)..u, ((N : ℝ) * u - (N : ℝ) * s) ^ (-θ) *
                    hSin N ((N : ℝ) * s / (N : ℝ)) := by
                rw [← hcm1, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
              rw [hinv, ← intervalIntegral.integral_const_mul,
                ← intervalIntegral.integral_const_mul]
            rw [hcm2]
            refine intervalIntegral.integral_congr fun s hs' => ?_
            have hsu : 0 ≤ u - s := sub_nonneg.mpr (by simpa [hu.le] using hs' : s ∈ Icc 0 u).2
            rw [show (N : ℝ) * u - (N : ℝ) * s = (N : ℝ) * (u - s) by ring,
              Real.mul_rpow hNpos.le hsu, mul_div_cancel_left₀ s hNpos.ne']
            have hNp : (N : ℝ) ^ (θ - 1) * ((N : ℝ) * (N : ℝ) ^ (-θ)) = 1 := by
              have h1 := Real.rpow_add hNpos 1 (-θ)
              rw [Real.rpow_one] at h1
              rw [← h1, ← Real.rpow_add hNpos,
                show θ - 1 + (1 + -θ) = 0 by ring, Real.rpow_zero]
            calc (u - s) ^ (-θ) * hSin N s
                = ((N : ℝ) ^ (θ - 1) * ((N : ℝ) * (N : ℝ) ^ (-θ))) *
                    ((u - s) ^ (-θ) * hSin N s) := by rw [hNp, one_mul]
              _ = (N : ℝ) ^ (θ - 1) * ((N : ℝ) *
                    ((N : ℝ) ^ (-θ) * (u - s) ^ (-θ) * hSin N s)) := by ring
          rw [hsc, mul_assoc]
        · have heq : (fun s : ℝ => G (u, s)) = 0 := by
            ext s; exact if_neg fun h => hu (h.1.trans h.2)
          have hum : u ∉ Ioi (0 : ℝ) := hu
          rw [Set.indicator_of_notMem hum]; simp [heq]
      rw [dinner, integral_indicator measurableSet_Ioi, integral_const_mul]
    rw [← h1, ← hswap, h2]
  calc (1 / Real.Gamma (1 - θ) * ∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) *
        (((N - 1)! : ℝ) * ∫ s in Ioi (0 : ℝ), hSin N s * Real.exp (-y * s))
      = ((N - 1)! : ℝ) / Real.Gamma (1 - θ) *
          ((∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) *
            (∫ s in Ioi (0 : ℝ), hSin N s * Real.exp (-y * s))) := by ring
    _ = ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ) *
          ∫ u in Ioi (0 : ℝ), fracKernel N θ ((N : ℝ) * u) * Real.exp (-y * u) := by
          rw [hprod_eq]; ring

private noncomputable def psiDensity (n m : ℕ) (θ t : ℝ) : ℝ :=
  (2 * ((2 * n + m - 1)! : ℝ) * ((2 * n + m : ℕ) : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
    ∑' j : ℕ, twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
      fracKernel (2 * n + m) θ (((2 * n + m : ℕ) : ℝ) * t / twoPiMul j)

private lemma summable_psiDensity {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {θ t : ℝ}
    (_hθ0 : 0 < θ) (hθ1 : θ < 1) (ht : 0 ≤ t) :
    Summable (fun j : ℕ => twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
      fracKernel (2 * n + m) θ (((2 * n + m : ℕ) : ℝ) * t / twoPiMul j)) := by
  set N : ℕ := 2 * n + m
  have hdom : Summable (fun j : ℕ =>
      (((N : ℝ) * t) ^ (1 - θ) / (1 - θ)) * (1 / twoPiMul j ^ (2 * n + 1))) :=
    (summable_inv_twoPiMul_pow (by omega)).mul_left _
  refine hdom.of_norm_bounded fun j => ?_
  have hc := twoPiMul_pos j
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _), Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left
    (abs_fracKernel_le N hθ1 (div_nonneg (by positivity) hc.le))
    (Real.rpow_nonneg hc.le _)).trans_eq ?_
  rw [Real.div_rpow (by positivity) hc.le, div_eq_mul_inv ((_ : ℝ) ^ (1 - θ)),
    ← Real.rpow_neg hc.le]
  have hcp : twoPiMul j ^ (-(2 * (n : ℝ) + θ)) * twoPiMul j ^ (-(1 - θ)) =
      1 / twoPiMul j ^ (2 * n + 1) := by
    rw [← Real.rpow_add hc, show -(2 * (n : ℝ) + θ) + -(1 - θ) = -((2 * n + 1 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_neg hc.le, Real.rpow_natCast, one_div]
  calc twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
        ((((N : ℝ) * t) ^ (1 - θ) * twoPiMul j ^ (-(1 - θ))) / (1 - θ))
      = (((N : ℝ) * t) ^ (1 - θ) / (1 - θ)) *
          (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) * twoPiMul j ^ (-(1 - θ))) := by ring
    _ = (((N : ℝ) * t) ^ (1 - θ) / (1 - θ)) * (1 / twoPiMul j ^ (2 * n + 1)) := by rw [hcp]

private lemma psiDensity_linear_bound {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → |psiDensity n m θ t| ≤ M * (1 + t) := by
  set N : ℕ := 2 * n + m
  set pref : ℝ := 2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)
  have hpref : 0 ≤ pref := by
    have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hg : 0 < Real.Gamma (1 - θ) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  set S : ℝ := ∑' j : ℕ, 1 / twoPiMul j ^ (2 * n + 1)
  have hS : 0 ≤ S := tsum_nonneg fun j => by have := twoPiMul_pos j; positivity
  refine ⟨pref * ((N : ℝ) ^ (1 - θ) / (1 - θ)) * S, by positivity, fun t ht => ?_⟩
  unfold psiDensity
  rw [abs_mul, abs_of_nonneg hpref]
  have hts : |∑' j : ℕ, twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
      fracKernel N θ ((N : ℝ) * t / twoPiMul j)| ≤
      (((N : ℝ) * t) ^ (1 - θ) / (1 - θ)) * S := by
    calc |∑' j : ℕ, twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
          fracKernel N θ ((N : ℝ) * t / twoPiMul j)|
        ≤ ∑' j : ℕ, ‖twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
            fracKernel N θ ((N : ℝ) * t / twoPiMul j)‖ :=
          norm_tsum_le_tsum_norm (summable_psiDensity hn m hθ0 hθ1 ht.le).norm
      _ ≤ ∑' j : ℕ, (((N : ℝ) * t) ^ (1 - θ) / (1 - θ)) *
            (1 / twoPiMul j ^ (2 * n + 1)) := by
          refine (summable_psiDensity hn m hθ0 hθ1 ht.le).norm.tsum_le_tsum (fun j => ?_)
            ((summable_inv_twoPiMul_pow (by omega)).mul_left _)
          have hc := twoPiMul_pos j
          rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _), Real.norm_eq_abs]
          refine (mul_le_mul_of_nonneg_left
            (abs_fracKernel_le N hθ1 (div_nonneg (by positivity) hc.le))
            (Real.rpow_nonneg hc.le _)).trans_eq ?_
          rw [Real.div_rpow (by positivity) hc.le, div_eq_mul_inv ((_ : ℝ) ^ (1 - θ)),
            ← Real.rpow_neg hc.le]
          have hcp : twoPiMul j ^ (-(2 * (n : ℝ) + θ)) * twoPiMul j ^ (-(1 - θ)) =
              1 / twoPiMul j ^ (2 * n + 1) := by
            rw [← Real.rpow_add hc,
              show -(2 * (n : ℝ) + θ) + -(1 - θ) = -((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_neg hc.le, Real.rpow_natCast, one_div]
          rw [← hcp]; ring
      _ = (((N : ℝ) * t) ^ (1 - θ) / (1 - θ)) * S := tsum_mul_left
  have htpow : t ^ (1 - θ) ≤ 1 + t := by
    by_cases ht1 : t ≤ 1
    · have : t ^ (1 - θ) ≤ 1 := Real.rpow_le_one ht.le ht1 (by linarith)
      linarith
    · push Not at ht1
      have : t ^ (1 - θ) ≤ t := by
        simpa using Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith : 1 - θ ≤ 1)
      linarith
  calc pref * |∑' j : ℕ, twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
        fracKernel N θ ((N : ℝ) * t / twoPiMul j)|
      ≤ pref * ((((N : ℝ) * t) ^ (1 - θ) / (1 - θ)) * S) :=
        mul_le_mul_of_nonneg_left hts hpref
    _ = pref * ((N : ℝ) ^ (1 - θ) / (1 - θ)) * S * t ^ (1 - θ) := by
        rw [Real.mul_rpow (Nat.cast_nonneg N) ht.le]; ring
    _ ≤ pref * ((N : ℝ) ^ (1 - θ) / (1 - θ)) * S * (1 + t) :=
        mul_le_mul_of_nonneg_left htpow (by positivity)

private lemma continuousOn_psiDensity {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ContinuousOn (psiDensity n m θ) (Ioi 0) := by
  intro t₀ (ht₀ : 0 < t₀)
  set R : ℝ := t₀ + 1
  set N : ℕ := 2 * n + m
  have hcball : ContinuousOn (psiDensity n m θ) (Icc 0 R) := by
    unfold psiDensity
    refine continuousOn_const.mul (continuousOn_tsum (fun j => ?_)
      ((summable_inv_twoPiMul_pow (show 2 ≤ 2 * n + 1 by omega)).mul_left
        (((N : ℝ) * R) ^ (1 - θ) / (1 - θ))) ?_)
    · refine continuousOn_const.mul ((continuousOn_fracKernel N hθ0 hθ1).comp
        ((continuousOn_const.mul continuousOn_id).div_const _) fun t ht => ?_)
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg N) ht.1) (twoPiMul_pos j).le
    · intro j t ht
      have hc := twoPiMul_pos j
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _), Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left
        (abs_fracKernel_le N hθ1 (div_nonneg (mul_nonneg (Nat.cast_nonneg N) ht.1) hc.le))
        (Real.rpow_nonneg hc.le _)).trans ?_
      have hle : ((N : ℝ) * t) ^ (1 - θ) ≤ ((N : ℝ) * R) ^ (1 - θ) :=
        Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg N) ht.1)
          (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg N)) (by linarith)
      rw [Real.div_rpow (mul_nonneg (Nat.cast_nonneg N) ht.1) hc.le,
        div_eq_mul_inv ((_ : ℝ) ^ (1 - θ)), ← Real.rpow_neg hc.le]
      have hcp : twoPiMul j ^ (-(2 * (n : ℝ) + θ)) * twoPiMul j ^ (-(1 - θ)) =
          1 / twoPiMul j ^ (2 * n + 1) := by
        rw [← Real.rpow_add hc,
          show -(2 * (n : ℝ) + θ) + -(1 - θ) = -((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg hc.le, Real.rpow_natCast, one_div]
      calc twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
            ((((N : ℝ) * t) ^ (1 - θ) * twoPiMul j ^ (-(1 - θ))) / (1 - θ))
          = (((N : ℝ) * t) ^ (1 - θ) / (1 - θ)) * (1 / twoPiMul j ^ (2 * n + 1)) := by
              rw [← hcp]; ring
        _ ≤ (((N : ℝ) * R) ^ (1 - θ) / (1 - θ)) * (1 / twoPiMul j ^ (2 * n + 1)) := by
              gcongr
  exact (hcball.continuousAt (Icc_mem_nhds ht₀ (by simp [R]))).continuousWithinAt

/-- Master fractional Laplace identity: for `n ≥ 1, m ≥ 0, θ ∈ (0, 1), x > 0`,
`x^{2n + m - 2 + θ} (-1)^m R_n^{(m)}(x) = ∫_0^∞ Ψ_{n,m,θ}(t) e^{-xt} dt`. -/
private lemma rpow_mul_deriv_remainder_eq_laplace {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {θ x : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : 0 < x) :
    x ^ (2 * (n : ℝ) + (m : ℝ) - 2 + θ) * ((-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x) =
      laplace (psiDensity n m θ) x := by
  set N : ℕ := 2 * n + m
  have hN : 2 ≤ N := by omega
  have hNcast : (N : ℝ) = 2 * (n : ℝ) + (m : ℝ) := by simp [N]
  have hterm : ∀ j : ℕ,
      x ^ ((N : ℝ) - 2 + θ) * (∫ t in Ioi (0 : ℝ),
        t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t)) =
      (((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
        ∫ t in Ioi (0 : ℝ), (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
          fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t) := by
    intro j
    set c : ℝ := twoPiMul j
    have hc : 0 < c := twoPiMul_pos j
    have hsub1 : ∫ t in Ioi (0 : ℝ), t ^ N / (c ^ (2 * n) * (t ^ 2 + c ^ 2)) * Real.exp (-x * t) =
        c ^ ((N : ℝ) - 2 * (n : ℝ) - 1) *
          ∫ u in Ioi (0 : ℝ), u ^ N / (1 + u ^ 2) * Real.exp (-(c * x) * u) := by
      have hm := MeasureTheory.integral_comp_mul_left_Ioi
        (fun t : ℝ => t ^ N / (c ^ (2 * n) * (t ^ 2 + c ^ 2)) * Real.exp (-x * t)) 0 hc
      simp only [mul_zero, smul_eq_mul] at hm
      have hm' : ∫ t in Ioi (0 : ℝ), t ^ N / (c ^ (2 * n) * (t ^ 2 + c ^ 2)) * Real.exp (-x * t) =
          ∫ u in Ioi (0 : ℝ), c * ((c * u) ^ N / (c ^ (2 * n) * ((c * u) ^ 2 + c ^ 2)) *
            Real.exp (-x * (c * u))) := by
        rw [integral_const_mul, ← inv_mul_eq_iff_eq_mul₀ hc.ne', ← hm]
      rw [hm', ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have hcp : c * (c ^ N / (c ^ (2 * n) * c ^ 2)) = c ^ ((N : ℝ) - 2 * (n : ℝ) - 1) := by
        have h1 : c ^ N / (c ^ (2 * n) * c ^ 2) = c ^ ((N : ℝ) - (2 * (n : ℝ) + 2)) := by
          rw [← Real.rpow_natCast c N, ← Real.rpow_natCast c (2 * n), ← Real.rpow_natCast c 2,
            ← Real.rpow_add hc, ← Real.rpow_sub hc]; push_cast; rfl
        have h2 := Real.rpow_add hc 1 ((N : ℝ) - (2 * (n : ℝ) + 2))
        rw [Real.rpow_one] at h2
        rw [h1, ← h2]; congr 1; ring
      have hrat : (c * u) ^ N / (c ^ (2 * n) * ((c * u) ^ 2 + c ^ 2)) =
          (c ^ N / (c ^ (2 * n) * c ^ 2)) * (u ^ N / (1 + u ^ 2)) := by
        rw [mul_pow, mul_pow, show c ^ 2 * u ^ 2 + c ^ 2 = c ^ 2 * (u ^ 2 + 1) by ring]
        have hcne : c ≠ 0 := hc.ne'
        have hu : 1 + u ^ 2 ≠ 0 := by positivity
        have hu' : u ^ 2 + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [hrat, show -x * (c * u) = -(c * x) * u by ring, ← mul_assoc, ← mul_assoc, hcp, mul_assoc]
    have hsub2 : ∫ t in Ioi (0 : ℝ),
        (c ^ (-(2 * (n : ℝ) + θ)) * fracKernel N θ ((N : ℝ) * t / c)) * Real.exp (-x * t) =
        c ^ (1 - 2 * (n : ℝ) - θ) *
          ∫ u in Ioi (0 : ℝ), fracKernel N θ ((N : ℝ) * u) * Real.exp (-(c * x) * u) := by
      have hm := MeasureTheory.integral_comp_mul_left_Ioi
        (fun t : ℝ => (c ^ (-(2 * (n : ℝ) + θ)) * fracKernel N θ ((N : ℝ) * t / c)) *
          Real.exp (-x * t)) 0 hc
      simp only [mul_zero, smul_eq_mul] at hm
      have hm' : ∫ t in Ioi (0 : ℝ),
          (c ^ (-(2 * (n : ℝ) + θ)) * fracKernel N θ ((N : ℝ) * t / c)) * Real.exp (-x * t) =
          ∫ u in Ioi (0 : ℝ), c * ((c ^ (-(2 * (n : ℝ) + θ)) *
            fracKernel N θ ((N : ℝ) * (c * u) / c)) * Real.exp (-x * (c * u))) := by
        rw [integral_const_mul, ← inv_mul_eq_iff_eq_mul₀ hc.ne', ← hm]
      rw [hm', ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have h1 : (N : ℝ) * (c * u) / c = (N : ℝ) * u := by
        rw [mul_left_comm, mul_div_cancel_left₀ _ hc.ne']
      have h2 : c * c ^ (-(2 * (n : ℝ) + θ)) = c ^ (1 - 2 * (n : ℝ) - θ) := by
        have h := Real.rpow_add hc 1 (-(2 * (n : ℝ) + θ))
        rw [Real.rpow_one] at h; rw [← h]; congr 1; ring
      rw [h1, show -x * (c * u) = -(c * x) * u by ring, ← mul_assoc, ← mul_assoc, h2, mul_assoc]
    have hcx : x ^ ((N : ℝ) - 2 + θ) * c ^ ((N : ℝ) - 2 * (n : ℝ) - 1) =
        c ^ (1 - 2 * (n : ℝ) - θ) * (c * x) ^ ((N : ℝ) - 2 + θ) := by
      rw [Real.mul_rpow hc.le hx.le, ← mul_assoc, ← Real.rpow_add hc, mul_comm (x ^ _)]
      congr 2; ring
    rw [hsub1, ← mul_assoc, hcx, mul_assoc,
      laplace_rat_eq_fracKernel hN hθ0 hθ1 (mul_pos hc hx), hsub2]
    ring
  rw [deriv_remainder_eq_laplace n m hx, ← hNcast]
  have hlhs_sum : laplace (fun t => t ^ m * binetKernel n t) x =
      2 * ∑' j : ℕ, ∫ t in Ioi (0 : ℝ),
        t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t) := by
    simp only [laplace, binetKernel]
    have heq : ∫ t in Ioi (0 : ℝ),
        t ^ m * (2 * ∑' j : ℕ, t ^ (2 * n) /
          (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2))) * Real.exp (-x * t) =
        2 * ∫ t in Ioi (0 : ℝ), ∑' j : ℕ,
          t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      have hrew : t ^ m * (2 * ∑' j : ℕ,
          t ^ (2 * n) / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2))) * Real.exp (-x * t) =
          2 * ((t ^ m * ∑' j : ℕ,
            t ^ (2 * n) / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2))) *
            Real.exp (-x * t)) := by ring
      rw [hrew, ← tsum_mul_left, ← tsum_mul_right]
      congr 1; refine tsum_congr fun j => ?_
      simp only [N, pow_add]; ring
    rw [heq, MeasureTheory.integral_tsum]
    · intro j
      exact Continuous.aestronglyMeasurable
        (f := fun t : ℝ => t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) *
          Real.exp (-x * t))
        (((continuous_pow N).div (continuous_const.mul ((continuous_pow 2).add continuous_const))
          fun t => ne_of_gt (mul_pos (pow_pos (twoPiMul_pos j) _)
            (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos (twoPiMul_pos j))))).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id')))
    · have hle : ∀ j : ℕ, ∫⁻ t in Ioi (0 : ℝ),
          ‖t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t)‖ₑ ≤
          ENNReal.ofReal (1 / twoPiMul j ^ (2 * n + 2)) *
            ∫⁻ t in Ioi (0 : ℝ), ‖t ^ N * Real.exp (-x * t)‖ₑ := by
        intro j
        rw [← lintegral_const_mul'' _
          ((integrableOn_pow_mul_exp_neg N hx).aestronglyMeasurable.enorm)]
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
        have hc := twoPiMul_pos j
        rw [← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
          one_div_mul_eq_div, pow_add (twoPiMul j) (2 * n) 2]
        calc t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t)
            ≤ t ^ N / (twoPiMul j ^ (2 * n) * twoPiMul j ^ 2) * Real.exp (-x * t) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (pow_nonneg ht.le N)
                (by positivity) (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t])
                  (by positivity))) (Real.exp_pos _).le
          _ = t ^ N * Real.exp (-x * t) / (twoPiMul j ^ (2 * n) * twoPiMul j ^ 2) := by ring
      have hfin : (∫⁻ t in Ioi (0 : ℝ), ‖t ^ N * Real.exp (-x * t)‖ₑ) ≠ ⊤ :=
        (integrableOn_pow_mul_exp_neg N hx).2.ne
      have hts : (∑' j : ℕ, ENNReal.ofReal (1 / twoPiMul j ^ (2 * n + 2))) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun j => by have := twoPiMul_pos j; positivity)
          (summable_inv_twoPiMul_pow (by omega))]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hts hfin)
        ((ENNReal.tsum_le_tsum hle).trans_eq ENNReal.tsum_mul_right)
  have hrhs_sum : laplace (psiDensity n m θ) x =
      (2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
        ∑' j : ℕ, ∫ t in Ioi (0 : ℝ),
          (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
            fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t) := by
    simp only [laplace, psiDensity, N]
    have heq : ∫ t in Ioi (0 : ℝ),
        (2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
          (∑' j : ℕ, twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
            fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t) =
        (2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
          ∫ t in Ioi (0 : ℝ), ∑' j : ℕ,
            (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
              fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [mul_assoc, ← tsum_mul_right]
    change ∫ t in Ioi (0 : ℝ),
        (2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
          (∑' j : ℕ, twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
            fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t) = _
    rw [heq, MeasureTheory.integral_tsum]
    · intro j
      refine ((continuousOn_const.mul ((continuousOn_fracKernel N hθ0 hθ1).comp
        ((continuousOn_const.mul continuousOn_id).div_const _) fun t (ht : 0 < t) =>
          div_nonneg (mul_nonneg (Nat.cast_nonneg N) ht.le) (twoPiMul_pos j).le)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn)
        |>.aestronglyMeasurable measurableSet_Ioi
    · have hint_r : IntegrableOn
          (fun t : ℝ => ((N : ℝ) ^ (1 - θ) / (1 - θ)) * (t ^ (1 - θ) * Real.exp (-x * t)))
          (Ioi 0) := (integrableOn_rpow_mul_exp_neg (by linarith) hx).const_mul _
      have hle : ∀ j : ℕ, ∫⁻ t in Ioi (0 : ℝ),
          ‖(twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
            fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t)‖ₑ ≤
          ENNReal.ofReal (1 / twoPiMul j ^ (2 * n + 1)) *
            ∫⁻ t in Ioi (0 : ℝ),
              ‖((N : ℝ) ^ (1 - θ) / (1 - θ)) * (t ^ (1 - θ) * Real.exp (-x * t))‖ₑ := by
        intro j
        rw [← lintegral_const_mul'' _ hint_r.aestronglyMeasurable.enorm]
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
        have hc := twoPiMul_pos j
        rw [← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _),
          Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le))]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (abs_fracKernel_le N hθ1 (div_nonneg (by positivity) hc.le))
          (Real.rpow_nonneg hc.le _)) (Real.exp_pos _).le).trans_eq ?_
        rw [Real.div_rpow (by positivity) hc.le, Real.mul_rpow (Nat.cast_nonneg N) ht.le,
          div_eq_mul_inv (_ * _), ← Real.rpow_neg hc.le]
        have hcp : twoPiMul j ^ (-(2 * (n : ℝ) + θ)) * twoPiMul j ^ (-(1 - θ)) =
            1 / twoPiMul j ^ (2 * n + 1) := by
          rw [← Real.rpow_add hc,
            show -(2 * (n : ℝ) + θ) + -(1 - θ) = -((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg hc.le, Real.rpow_natCast, one_div]
        calc twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
              (((N : ℝ) ^ (1 - θ) * t ^ (1 - θ) * twoPiMul j ^ (-(1 - θ))) / (1 - θ)) *
              Real.exp (-x * t)
            = (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) * twoPiMul j ^ (-(1 - θ))) *
                ((N : ℝ) ^ (1 - θ) / (1 - θ) * (t ^ (1 - θ) * Real.exp (-x * t))) := by ring
          _ = 1 / twoPiMul j ^ (2 * n + 1) *
                ((N : ℝ) ^ (1 - θ) / (1 - θ) * (t ^ (1 - θ) * Real.exp (-x * t))) := by rw [hcp]
      have hts : (∑' j : ℕ, ENNReal.ofReal (1 / twoPiMul j ^ (2 * n + 1))) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun j => by have := twoPiMul_pos j; positivity)
          (summable_inv_twoPiMul_pow (by omega))]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hts hint_r.2.ne)
        ((ENNReal.tsum_le_tsum hle).trans_eq ENNReal.tsum_mul_right)
  rw [hlhs_sum, hrhs_sum]
  set S₁ : ℝ := ∑' j : ℕ, ∫ t in Ioi (0 : ℝ),
    t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t)
  set S₂ : ℝ := ∑' j : ℕ, ∫ t in Ioi (0 : ℝ),
    (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
      fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t)
  have hS12 : x ^ ((N : ℝ) - 2 + θ) * S₁ =
      (((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) * S₂ := by
    simp only [S₁, S₂, ← tsum_mul_left]
    exact tsum_congr hterm
  calc x ^ ((N : ℝ) - 2 + θ) * (2 * S₁)
      = 2 * (x ^ ((N : ℝ) - 2 + θ) * S₁) := by ring
    _ = 2 * ((((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) * S₂) := by rw [hS12]
    _ = (2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) * S₂ := by ring


/-! ### Section 4: The universal constant `J` and uniform first-order expansion of `F_{N,θ}` -/

private noncomputable def krasniqiIntegrand (w : ℝ) : ℝ :=
  (1 - Real.cos w) / w

private noncomputable def krasniqiJm (k : ℕ) : ℝ :=
  ∫ w in (0 : ℝ)..(2 * (k : ℝ) * Real.pi), krasniqiIntegrand w

private lemma krasniqiJm_one : krasniqiJm 1 = krasniqiJ := by
  simp [krasniqiJm, krasniqiJ, krasniqiIntegrand]

private lemma one_sub_cos_bounds (w : ℝ) :
    w ^ 2 / 2 - w ^ 4 / 24 ≤ 1 - Real.cos w ∧ 1 - Real.cos w ≤ w ^ 2 / 2 := by
  have hup : 1 - Real.cos w ≤ w ^ 2 / 2 := by
    have h1 : 1 - Real.cos w = 2 * Real.sin (w / 2) ^ 2 := by
      have := Real.cos_two_mul (w / 2)
      have hsc := Real.sin_sq_add_cos_sq (w / 2)
      rw [show 2 * (w / 2) = w by ring] at this
      linarith
    have h2 : |Real.sin (w / 2)| ≤ |w / 2| := Real.abs_sin_le_abs
    have h3 : Real.sin (w / 2) ^ 2 ≤ (w / 2) ^ 2 := by
      simpa only [sq_abs] using sq_le_sq.mpr h2
    linarith
  have hlo : ∀ u : ℝ, 0 ≤ u → u ^ 2 / 2 - u ^ 4 / 24 ≤ 1 - Real.cos u := by
    intro u hu
    have hsin : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | htp
      · simp
      have hftc' : ∫ s in (0 : ℝ)..t, (1 - s ^ 2 / 2) ≤ ∫ s in (0 : ℝ)..t, Real.cos s := by
        refine intervalIntegral.integral_mono_on htp.le
          ((continuous_const.sub ((continuous_pow 2).div_const 2)).intervalIntegrable 0 t)
          (Real.continuous_cos.intervalIntegrable 0 t) fun s _ => ?_
        have hs2 : Real.sin (s / 2) ^ 2 ≤ (s / 2) ^ 2 := by
          simpa only [sq_abs] using sq_le_sq.mpr (Real.abs_sin_le_abs (x := s / 2))
        have hc2 := Real.cos_two_mul (s / 2)
        have hsc := Real.sin_sq_add_cos_sq (s / 2)
        rw [show 2 * (s / 2) = s by ring] at hc2
        linarith
      have hl : ∫ s in (0 : ℝ)..t, (1 - s ^ 2 / 2) = t - t ^ 3 / 6 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => s - s ^ 3 / 6)
          (f' := fun s => 1 - s ^ 2 / 2)
          (fun s _ => by
            exact ((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6)).congr_deriv (by ring))
          ((continuous_const.sub ((continuous_pow 2).div_const 2)).intervalIntegrable 0 t)]
        ring
      rw [hl, integral_cos, Real.sin_zero, sub_zero] at hftc'
      exact hftc'
    have hftc : ∫ t in (0 : ℝ)..u, (t - t ^ 3 / 6) ≤ ∫ t in (0 : ℝ)..u, Real.sin t :=
      intervalIntegral.integral_mono_on hu
        ((continuous_id'.sub ((continuous_pow 3).div_const 6)).intervalIntegrable 0 u)
        (Real.continuous_sin.intervalIntegrable 0 u) fun t ht => hsin t ht.1
    have hl : ∫ t in (0 : ℝ)..u, (t - t ^ 3 / 6) = u ^ 2 / 2 - u ^ 4 / 24 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => t ^ 2 / 2 - t ^ 4 / 24)
        (f' := fun t => t - t ^ 3 / 6)
        (fun t _ => by
          exact (((hasDerivAt_pow 2 t).div_const 2).sub
            ((hasDerivAt_pow 4 t).div_const 24)).congr_deriv (by ring))
        ((continuous_id'.sub ((continuous_pow 3).div_const 6)).intervalIntegrable 0 u)]
      ring
    rw [hl, integral_sin, Real.cos_zero] at hftc
    exact hftc
  refine ⟨?_, hup⟩
  by_cases hw : 0 ≤ w
  · exact hlo w hw
  · have := hlo (-w) (by linarith)
    rw [Real.cos_neg] at this
    linarith [show (-w) ^ 2 = w ^ 2 by ring, show (-w) ^ 4 = w ^ 4 by ring]

private lemma continuous_krasniqiIntegrand : Continuous krasniqiIntegrand := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [ContinuousAt, show krasniqiIntegrand 0 = 0 by simp [krasniqiIntegrand]]
    refine squeeze_zero_norm (fun u => ?_)
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).div_const (2 : ℝ))
    by_cases hu : u = 0
    · simp [krasniqiIntegrand, hu]
    · have hnn : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
      have hup := (one_sub_cos_bounds u).2
      simp only [krasniqiIntegrand, norm_div, Real.norm_of_nonneg hnn, Real.norm_eq_abs]
      calc (1 - Real.cos u) / |u| ≤ (u ^ 2 / 2) / |u| :=
            div_le_div_of_nonneg_right hup (abs_nonneg u)
        _ = |u| / 2 := by
            have hane : |u| ≠ 0 := abs_ne_zero.mpr hu
            have hu2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm; rw [hu2]; field_simp
  · exact ((continuousAt_const.sub Real.continuous_cos.continuousAt).div continuousAt_id hw)

private lemma krasniqiIntegrand_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ krasniqiIntegrand w :=
  div_nonneg (by linarith [Real.cos_le_one w]) hw

private lemma krasniqiJ_gt : (79 / 40 : ℝ) < krasniqiJ := by
  have hci : ∀ a b : ℝ, IntervalIntegrable krasniqiIntegrand volume a b :=
    fun a b => continuous_krasniqiIntegrand.intervalIntegrable a b
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsplit : krasniqiJ =
      (∫ w in (0 : ℝ)..Real.pi, krasniqiIntegrand w) +
      (∫ w in Real.pi..(4 * Real.pi / 3), krasniqiIntegrand w) +
      (∫ w in (4 * Real.pi / 3)..(3 * Real.pi / 2), krasniqiIntegrand w) +
      (∫ w in (3 * Real.pi / 2)..(2 * Real.pi), krasniqiIntegrand w) := by
    unfold krasniqiJ
    change ∫ w in (0 : ℝ)..(2 * Real.pi), krasniqiIntegrand w = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hci 0 (3 * Real.pi / 2))
          (hci (3 * Real.pi / 2) (2 * Real.pi)),
      ← intervalIntegral.integral_add_adjacent_intervals (hci 0 (4 * Real.pi / 3))
          (hci (4 * Real.pi / 3) (3 * Real.pi / 2)),
      ← intervalIntegral.integral_add_adjacent_intervals (hci 0 Real.pi)
          (hci Real.pi (4 * Real.pi / 3))]
  have h1 : Real.pi ^ 2 / 4 - Real.pi ^ 4 / 96 ≤
      ∫ w in (0 : ℝ)..Real.pi, krasniqiIntegrand w := by
    have hm : ∫ w in (0 : ℝ)..Real.pi, (w / 2 - w ^ 3 / 24) ≤
        ∫ w in (0 : ℝ)..Real.pi, krasniqiIntegrand w := by
      refine intervalIntegral.integral_mono_on hpi.le
        (((continuous_id'.div_const 2).sub ((continuous_pow 3).div_const 24)).intervalIntegrable
          0 Real.pi) (hci 0 Real.pi) fun w hw => ?_
      rcases eq_or_lt_of_le hw.1 with rfl | hwp
      · simp [krasniqiIntegrand]
      · unfold krasniqiIntegrand
        have := div_le_div_of_nonneg_right (one_sub_cos_bounds w).1 hwp.le
        refine le_trans (le_of_eq ?_) this
        field_simp
    have hv : ∫ w in (0 : ℝ)..Real.pi, (w / 2 - w ^ 3 / 24) =
        Real.pi ^ 2 / 4 - Real.pi ^ 4 / 96 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun w => w ^ 2 / 4 - w ^ 4 / 96)
        (f' := fun w => w / 2 - w ^ 3 / 24)
        (fun w _ => by
          exact (((hasDerivAt_pow 2 w).div_const 4).sub
            ((hasDerivAt_pow 4 w).div_const 96)).congr_deriv (by ring))
        (((continuous_id'.div_const 2).sub ((continuous_pow 3).div_const 24)).intervalIntegrable
          0 Real.pi)]
      ring
    linarith
  have h2 : (3 / 2 : ℝ) * Real.log (4 / 3) ≤
      ∫ w in Real.pi..(4 * Real.pi / 3), krasniqiIntegrand w := by
    have hm : ∫ w in Real.pi..(4 * Real.pi / 3), (3 / 2 : ℝ) * w⁻¹ ≤
        ∫ w in Real.pi..(4 * Real.pi / 3), krasniqiIntegrand w := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuousOn_const.mul (continuousOn_id.inv₀ fun w hw => by
          have hmem : w ∈ Icc Real.pi (4 * Real.pi / 3) := by rwa [uIcc_of_le (by linarith)] at hw
          exact ne_of_gt (lt_of_lt_of_le hpi hmem.1))).intervalIntegrable)
        (hci _ _) fun w hw => ?_
      have hcos : Real.cos w ≤ -1 / 2 := by
        rw [show w = (w - Real.pi) + Real.pi by ring, Real.cos_add_pi]
        have hc : (1 / 2 : ℝ) ≤ Real.cos (w - Real.pi) := by
          rw [← Real.cos_pi_div_three]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hw.1]) (by linarith [hw.2])
            (by linarith [hw.2])
        linarith
      unfold krasniqiIntegrand
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (by linarith [hw.1]))
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hpi (by positivity),
      show (4 * Real.pi / 3) / Real.pi = 4 / 3 by field_simp] at hm
    exact hm
  have h3 : Real.log (9 / 8) ≤
      ∫ w in (4 * Real.pi / 3)..(3 * Real.pi / 2), krasniqiIntegrand w := by
    have hm : ∫ w in (4 * Real.pi / 3)..(3 * Real.pi / 2), w⁻¹ ≤
        ∫ w in (4 * Real.pi / 3)..(3 * Real.pi / 2), krasniqiIntegrand w := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuousOn_id.inv₀ fun w hw => by
          have hmem : w ∈ Icc (4 * Real.pi / 3) (3 * Real.pi / 2) := by
            rwa [uIcc_of_le (by linarith)] at hw
          exact ne_of_gt (show 0 < w by linarith [hmem.1])).intervalIntegrable)
        (hci _ _) fun w hw => ?_
      have hcos : Real.cos w ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hw.1]) (by linarith [hw.2])
      unfold krasniqiIntegrand
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_left (inv_nonneg.mpr (by linarith [hw.1])) (by linarith)
    rw [integral_inv_of_pos (by positivity) (by positivity),
      show (3 * Real.pi / 2) / (4 * Real.pi / 3) = 9 / 8 by field_simp; ring] at hm
    exact hm
  have h4 : 0 ≤ ∫ w in (3 * Real.pi / 2)..(2 * Real.pi), krasniqiIntegrand w :=
    intervalIntegral.integral_nonneg (by linarith) fun w hw =>
      krasniqiIntegrand_nonneg (by linarith [hw.1])
  have hlog_lb : ∀ t : ℝ, 0 ≤ t → t < 1 → t + t ^ 2 / 2 ≤ -Real.log (1 - t) := by
    intro t ht ht1
    have hftc : ∫ u in (0 : ℝ)..t, (1 + u) ≤ ∫ u in (0 : ℝ)..t, (1 - u)⁻¹ := by
      refine intervalIntegral.integral_mono_on ht
        ((continuous_const.add continuous_id').intervalIntegrable 0 t)
        (((continuousOn_const.sub continuousOn_id).inv₀ fun u hu => by
          have hmem : u ∈ Icc 0 t := by rwa [uIcc_of_le ht] at hu
          exact ne_of_gt (show 0 < 1 - u by linarith [hmem.2])).intervalIntegrable) fun u hu => ?_
      rw [← one_div, le_div_iff₀ (by linarith [hu.2])]
      nlinarith [sq_nonneg u]
    have hl : ∫ u in (0 : ℝ)..t, (1 + u) = t + t ^ 2 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => u + u ^ 2 / 2)
        (f' := fun u => 1 + u)
        (fun u _ => ((hasDerivAt_id' u).add
          ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by ring))
        ((continuous_const.add continuous_id').intervalIntegrable 0 t)]
      ring
    have hr : ∫ u in (0 : ℝ)..t, (1 - u)⁻¹ = -Real.log (1 - t) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -Real.log (1 - u))
        (f' := fun u => (1 - u)⁻¹)
        (fun u hu => by
          have hu' : u ∈ Icc 0 t := by rwa [uIcc_of_le ht] at hu
          have hsub : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
            ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
          exact (hsub.log (ne_of_gt (by linarith [hu'.2]))).neg.congr_deriv (by ring))
        (((continuousOn_const.sub continuousOn_id).inv₀ fun u hu => by
          have hmem : u ∈ Icc 0 t := by rwa [uIcc_of_le ht] at hu
          exact ne_of_gt (show 0 < 1 - u by linarith [hmem.2])).intervalIntegrable)]
      simp
    linarith
  have hl43 : (9 / 32 : ℝ) ≤ Real.log (4 / 3) := by
    have h := hlog_lb (1 / 4) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 4 = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg] at h
    linarith
  have hl98 : (19 / 162 : ℝ) ≤ Real.log (9 / 8) := by
    have h := hlog_lb (1 / 9) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 9 = (9 / 8 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg] at h
    linarith
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi4 : Real.pi ^ 4 < (3.15 : ℝ) ^ 4 := by
    have : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg Real.pi]
  nlinarith

private lemma krasniqiJ_pos : 0 < krasniqiJ := by linarith [krasniqiJ_gt]

private lemma limitConst_pos : 0 < limitConst :=
  div_pos (by positivity) krasniqiJ_pos

private lemma limitConst_lt_ten : limitConst < 10 := by
  unfold limitConst
  rw [div_lt_iff₀ krasniqiJ_pos]
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hj := krasniqiJ_gt
  nlinarith

private lemma exp_one_gt : (2.71 : ℝ) < Real.exp 1 := by
  have h := Real.exp_bound (x := 1) (by norm_num) (n := 6) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_one, one_pow] at h
  norm_num at h
  linarith [(abs_le.mp h).1]

private lemma exp_one_lt : Real.exp 1 < (2.73 : ℝ) := by
  have h := Real.exp_bound (x := 1) (by norm_num) (n := 6) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_one, one_pow] at h
  norm_num at h
  linarith [(abs_le.mp h).2]

private lemma krasniqiJm_lt_sq_mul {k : ℕ} (hk : 2 ≤ k) :
    krasniqiJm k < (k : ℝ) ^ 2 * krasniqiJ := by
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  set b : ℝ := 2 * (k : ℝ) * Real.pi
  have hb1 : 1 < b := by simp only [b]; nlinarith
  have hci : ∀ u v : ℝ, IntervalIntegrable krasniqiIntegrand volume u v :=
    fun u v => continuous_krasniqiIntegrand.intervalIntegrable u v
  have hsp : krasniqiJm k = (∫ w in (0 : ℝ)..1, krasniqiIntegrand w) +
      ∫ w in (1 : ℝ)..b, krasniqiIntegrand w :=
    (intervalIntegral.integral_add_adjacent_intervals (hci 0 1) (hci 1 b)).symm
  have h1 : ∫ w in (0 : ℝ)..1, krasniqiIntegrand w ≤ 1 / 4 := by
    refine (intervalIntegral.integral_mono_on zero_le_one (hci 0 1)
      ((continuous_id'.div_const 2).intervalIntegrable 0 1) fun w hw => ?_).trans_eq ?_
    · rcases eq_or_lt_of_le hw.1 with rfl | hwp
      · simp [krasniqiIntegrand]
      · unfold krasniqiIntegrand
        exact (div_le_div_of_nonneg_right (one_sub_cos_bounds w).2 hwp.le).trans_eq (by field_simp)
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w => w ^ 2 / 4)
        (fun w _ => ((hasDerivAt_pow 2 w).div_const 4).congr_deriv (by ring))
        ((continuous_id'.div_const 2).intervalIntegrable 0 1)]
      norm_num
  have h2 : ∫ w in (1 : ℝ)..b, krasniqiIntegrand w ≤ 2 * Real.log b := by
    have h2i : IntervalIntegrable (fun w : ℝ => (2 : ℝ) * w⁻¹) volume 1 b :=
      (continuousOn_const.mul (continuousOn_id.inv₀ fun w hw => by
        have hmem : w ∈ Icc 1 b := by rwa [uIcc_of_le hb1.le] at hw
        exact ne_of_gt (show 0 < w by linarith [hmem.1]))).intervalIntegrable
    refine (intervalIntegral.integral_mono_on hb1.le (hci 1 b) h2i fun w hw => ?_).trans_eq ?_
    · unfold krasniqiIntegrand
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos w])
        (inv_nonneg.mpr (by linarith [hw.1]))
    · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (by linarith),
        div_one]
  have hlogb : Real.log b ≤ 1 + b / 7 := by
    have hlog7 : Real.log 7 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith [exp_one_gt]
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hdiv : Real.log (b / 7) ≤ b / 7 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have hmul : Real.log b = Real.log 7 + Real.log (b / 7) := by
      rw [← Real.log_mul (by norm_num) (by linarith), show (7 : ℝ) * (b / 7) = b by ring]
    linarith
  have hub : krasniqiJm k ≤ 9 / 4 + 4 * b / 14 := by linarith
  have hb_ub : b ≤ 6.3 * (k : ℝ) := by simp only [b]; nlinarith
  have hj := krasniqiJ_gt
  have hsq : (79 / 40 : ℝ) * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * krasniqiJ := by nlinarith
  nlinarith

private noncomputable def termA (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..y, -(x ^ 2 / 2) * Real.sin x

private noncomputable def termB (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..y, Real.log (y - x) * Real.sin x

private lemma continuous_termA : Continuous termA :=
  intervalIntegral.continuous_primitive
    (fun a b => (((continuous_pow 2).div_const 2).neg.mul Real.continuous_sin).intervalIntegrable
      a b) 0

private lemma termA_two_mul_pi (k : ℕ) :
    termA (2 * (k : ℝ) * Real.pi) = 2 * (k : ℝ) ^ 2 * Real.pi ^ 2 := by
  set y : ℝ := 2 * (k : ℝ) * Real.pi
  unfold termA
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => (x ^ 2 / 2 - 1) * Real.cos x - x * Real.sin x)
    (f' := fun x => -(x ^ 2 / 2) * Real.sin x)
    (fun x _ => by
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2 - 1) x x := by
        exact (((hasDerivAt_pow 2 x).div_const 2).sub_const (1 : ℝ)).congr_deriv (by ring)
      have h2 := h1.mul (Real.hasDerivAt_cos x)
      have h3 := (hasDerivAt_id' x).mul (Real.hasDerivAt_sin x)
      exact show HasDerivAt (fun u => (u ^ 2 / 2 - 1) * Real.cos u - u * Real.sin u)
        (-(x ^ 2 / 2) * Real.sin x) x from (h2.sub h3).congr_deriv (by ring))
    ((((continuous_pow 2).div_const 2).neg.mul Real.continuous_sin).intervalIntegrable 0 y)]
  have hc : Real.cos y = 1 := by
    simpa [y, mul_comm, mul_left_comm] using Real.cos_nat_mul_two_pi k
  have hs : Real.sin y = 0 := by
    have := Real.sin_int_mul_pi (2 * (k : ℤ))
    simpa [y, mul_assoc] using this
  rw [hc, hs, Real.cos_zero, Real.sin_zero]
  ring

private lemma abs_log_le_rpow_inv {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    |Real.log w| ≤ 8 * w ^ (-(1 / 8 : ℝ)) := by
  have hnw : Real.log w ≤ 0 := Real.log_nonpos hw0.le hw1
  rw [abs_of_nonpos hnw]
  have h1 : Real.log (w ^ (-(1 / 8 : ℝ))) ≤ w ^ (-(1 / 8 : ℝ)) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hw0 _)).trans (by linarith)
  rw [Real.log_rpow hw0] at h1
  linarith

private lemma integrable_log_sq_dom (R : ℝ) (hR : 1 ≤ R) :
    IntervalIntegrable (fun w : ℝ => (|Real.log w| + Real.log w ^ 2) * (w ^ (-(1 / 4 : ℝ)) + R))
      volume 0 R := by
  have h01 : IntervalIntegrable
      (fun w : ℝ => (|Real.log w| + Real.log w ^ 2) * (w ^ (-(1 / 4 : ℝ)) + R)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hdom : IntegrableOn (fun w : ℝ => (72 * (1 + R)) * w ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)))).const_mul _
    refine hdom.mono' ?_ ?_
    · exact (((Real.measurable_log.norm).add (Real.measurable_log.pow_const 2)).mul
        ((measurable_id.pow_const _).add measurable_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      have hl := abs_log_le_rpow_inv hw.1 hw.2
      have hw8 : 1 ≤ w ^ (-(1 / 8 : ℝ)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw.1 hw.2 (by norm_num)
      have hw4 : 1 ≤ w ^ (-(1 / 4 : ℝ)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw.1 hw.2 (by norm_num)
      have hlsq : Real.log w ^ 2 ≤ 64 * w ^ (-(1 / 4 : ℝ)) := by
        have h1 : |Real.log w| ^ 2 ≤ (8 * w ^ (-(1 / 8 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hl 2
        rw [sq_abs, mul_pow, ← Real.rpow_natCast (w ^ _), ← Real.rpow_mul hw.1.le] at h1
        norm_num at h1; exact h1
      have hlabs : |Real.log w| ≤ 8 * w ^ (-(1 / 4 : ℝ)) :=
        hl.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hw.1 hw.2 (by norm_num)) (by norm_num))
      have hfac2 : w ^ (-(1 / 4 : ℝ)) + R ≤ (1 + R) * w ^ (-(1 / 4 : ℝ)) := by nlinarith
      have hpos1 : 0 ≤ |Real.log w| + Real.log w ^ 2 := by positivity
      have hpos2 : 0 ≤ w ^ (-(1 / 4 : ℝ)) + R := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg hpos1 hpos2)]
      calc (|Real.log w| + Real.log w ^ 2) * (w ^ (-(1 / 4 : ℝ)) + R)
          ≤ (72 * w ^ (-(1 / 4 : ℝ))) * ((1 + R) * w ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul (by linarith) hfac2 hpos2 (by positivity)
        _ = (72 * (1 + R)) * (w ^ (-(1 / 4 : ℝ)) * w ^ (-(1 / 4 : ℝ))) := by ring
        _ = (72 * (1 + R)) * w ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hw.1]; norm_num
  have h1R : IntervalIntegrable
      (fun w : ℝ => (|Real.log w| + Real.log w ^ 2) * (w ^ (-(1 / 4 : ℝ)) + R)) volume 1 R := by
    refine (ContinuousOn.intervalIntegrable ?_)
    have hsub : ∀ w ∈ uIcc 1 R, w ≠ 0 := fun w hw => by
      rw [uIcc_of_le hR] at hw; linarith [hw.1]
    exact (((Real.continuousOn_log.mono hsub).abs.add
      ((Real.continuousOn_log.mono hsub).pow 2)).mul
      ((continuousOn_id.rpow_const fun w hw => Or.inl (hsub w hw)).add continuousOn_const))
  exact h01.trans h1R

private lemma intervalIntegrable_log_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    IntervalIntegrable Real.log volume 0 y := by
  set R : ℝ := max y 1
  have hR : 1 ≤ R := le_max_right y 1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
    ((integrable_log_sq_dom R hR).mono_set (by
      rw [uIcc_of_le hy, uIcc_of_le (by linarith : (0 : ℝ) ≤ R)]
      exact Icc_subset_Icc_right (le_max_left y 1)))).mono'
    Real.measurable_log.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  rw [Real.norm_eq_abs]
  have h1 : 1 ≤ w ^ (-(1 / 4 : ℝ)) + R := by
    have : 0 ≤ w ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hw.1.le _
    linarith
  calc |Real.log w| ≤ |Real.log w| + Real.log w ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ (|Real.log w| + Real.log w ^ 2) * (w ^ (-(1 / 4 : ℝ)) + R) :=
        le_mul_of_one_le_right (by positivity) h1

private lemma intervalIntegrable_log_mul_cont {g : ℝ → ℝ} (hg : Continuous g)
    {y : ℝ} (hy : 0 ≤ y) :
    IntervalIntegrable (fun w : ℝ => Real.log w * g w) volume 0 y := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := y)).exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 ⟨le_rfl, hy⟩)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
  refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
    (intervalIntegrable_log_of_nonneg hy)).norm.mul_const M).mono'
    (Real.measurable_log.mul hg.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM w (Ioc_subset_Icc_self hw)) (norm_nonneg _)

private lemma continuousOn_termB : ContinuousOn termB (Ici 0) := by
  have heq : ∀ y : ℝ, 0 ≤ y → termB y =
      Real.sin y * (∫ w in (0 : ℝ)..y, Real.log w * Real.cos w) -
        Real.cos y * (∫ w in (0 : ℝ)..y, Real.log w * Real.sin w) := by
    intro y hy
    unfold termB
    have hcv := intervalIntegral.integral_comp_sub_left
      (fun w => Real.log w * Real.sin (y - w)) y (a := 0) (b := y)
    simp only [sub_sub_cancel, sub_self, sub_zero] at hcv
    rw [hcv]
    have h1 := (intervalIntegrable_log_mul_cont Real.continuous_cos hy).const_mul (Real.sin y)
    have h2 := (intervalIntegrable_log_mul_cont Real.continuous_sin hy).const_mul (Real.cos y)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun w _ => ?_
    rw [Real.sin_sub]; ring
  refine ContinuousOn.congr ?_ fun y (hy : 0 ≤ y) => heq y hy
  refine (Real.continuous_sin.continuousOn.mul ?_).sub (Real.continuous_cos.continuousOn.mul ?_)
  · intro y₀ (hy₀ : 0 ≤ y₀)
    have hc : ContinuousOn (fun y : ℝ => ∫ w in (0 : ℝ)..y, Real.log w * Real.cos w)
        (Icc 0 (y₀ + 1)) := by
      rw [← uIcc_of_le (by linarith : (0 : ℝ) ≤ y₀ + 1)]
      refine intervalIntegral.continuousOn_primitive_interval ?_
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ y₀ + 1)]
      change Integrable (fun w : ℝ => Real.log w * Real.cos w)
        (volume.restrict (Icc 0 (y₀ + 1)))
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (intervalIntegrable_log_mul_cont Real.continuous_cos (by linarith))
    exact (hc y₀ ⟨hy₀, by linarith⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0)
        (Iio_mem_nhds (show y₀ < y₀ + 1 by linarith))) fun y hy => ⟨hy.1, hy.2.le⟩)
  · intro y₀ (hy₀ : 0 ≤ y₀)
    have hc : ContinuousOn (fun y : ℝ => ∫ w in (0 : ℝ)..y, Real.log w * Real.sin w)
        (Icc 0 (y₀ + 1)) := by
      rw [← uIcc_of_le (by linarith : (0 : ℝ) ≤ y₀ + 1)]
      refine intervalIntegral.continuousOn_primitive_interval ?_
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ y₀ + 1)]
      change Integrable (fun w : ℝ => Real.log w * Real.sin w)
        (volume.restrict (Icc 0 (y₀ + 1)))
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (intervalIntegrable_log_mul_cont Real.continuous_sin (by linarith))
    exact (hc y₀ ⟨hy₀, by linarith⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0)
        (Iio_mem_nhds (show y₀ < y₀ + 1 by linarith))) fun y hy => ⟨hy.1, hy.2.le⟩)

private lemma termB_two_mul_pi {k : ℕ} (hk : 1 ≤ k) :
    termB (2 * (k : ℝ) * Real.pi) = krasniqiJm k := by
  set b : ℝ := 2 * (k : ℝ) * Real.pi
  have hb : 0 < b := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := Real.pi_pos; positivity
  have htb : termB b = -(∫ w in (0 : ℝ)..b, Real.log w * Real.sin w) := by
    unfold termB
    have hcv := intervalIntegral.integral_comp_sub_left
      (fun w => Real.log w * Real.sin (b - w)) b (a := 0) (b := b)
    simp only [sub_sub_cancel, sub_self, sub_zero] at hcv
    rw [hcv, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun w _ => ?_
    have hc : Real.cos b = 1 := by
      simpa [b, mul_comm, mul_left_comm] using Real.cos_nat_mul_two_pi k
    have hs : Real.sin b = 0 := by
      have := Real.sin_int_mul_pi (2 * (k : ℤ))
      simpa [b, mul_assoc] using this
    rw [Real.sin_sub, hs, hc]; ring
  rw [htb]
  have hadd : (∫ w in (0 : ℝ)..b, Real.log w * Real.sin w) + krasniqiJm k = 0 := by
    have hibp : ∀ ε ∈ Ioo (0 : ℝ) b,
        (∫ w in ε..b, Real.log w * Real.sin w) + (∫ w in ε..b, krasniqiIntegrand w) =
          -(1 - Real.cos ε) * Real.log ε := by
      intro ε hε
      have hi1 : IntervalIntegrable (fun w => Real.log w * Real.sin w) volume ε b :=
        ((Real.continuousOn_log.mono fun w hw => by
          rw [uIcc_of_le hε.2.le] at hw
          exact ne_of_gt (lt_of_lt_of_le hε.1 hw.1)).mul
          Real.continuous_sin.continuousOn).intervalIntegrable
      have hi2 : IntervalIntegrable krasniqiIntegrand volume ε b :=
        continuous_krasniqiIntegrand.intervalIntegrable ε b
      rw [← intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun w => (1 - Real.cos w) * Real.log w)
          (fun w hw => by
            rw [uIcc_of_le hε.2.le] at hw
            have hw0 : 0 < w := by linarith [hw.1, hε.1]
            have hd := ((Real.hasDerivAt_cos w).const_sub 1).mul (Real.hasDerivAt_log hw0.ne')
            exact show HasDerivAt (fun z => (1 - Real.cos z) * Real.log z)
              (Real.log w * Real.sin w + krasniqiIntegrand w) w from
              hd.congr_deriv (by simp [krasniqiIntegrand]; ring))
          (hi1.add hi2)]
      have hcb : Real.cos b = 1 := by
        simpa [b, mul_comm, mul_left_comm] using Real.cos_nat_mul_two_pi k
      rw [hcb]; ring
    have hprim_t : ∀ g : ℝ → ℝ, IntervalIntegrable g volume 0 b →
        Tendsto (fun ε : ℝ => ∫ w in ε..b, g w) (𝓝[>] 0) (𝓝 (∫ w in (0 : ℝ)..b, g w)) := by
      intro g hg
      have hgi : IntegrableOn g (uIcc 0 b) := by
        rw [uIcc_of_le hb.le]
        rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp hg)
      have hc0 : Tendsto (fun ε : ℝ => ∫ w in (0 : ℝ)..ε, g w) (𝓝[>] 0) (𝓝 0) := by
        have hc := intervalIntegral.continuousOn_primitive_interval hgi 0
          (by rw [uIcc_of_le hb.le]; exact ⟨le_rfl, hb.le⟩)
        rw [ContinuousWithinAt, intervalIntegral.integral_same] at hc
        refine hc.mono_left (nhdsWithin_le_iff.mpr ?_)
        rw [uIcc_of_le hb.le]
        filter_upwards [Ioo_mem_nhdsGT hb] with ε hε using ⟨hε.1.le, hε.2.le⟩
      have hsub : Tendsto (fun ε : ℝ => (∫ w in (0 : ℝ)..b, g w) - ∫ w in (0 : ℝ)..ε, g w)
          (𝓝[>] 0) (𝓝 ((∫ w in (0 : ℝ)..b, g w) - 0)) := tendsto_const_nhds.sub hc0
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hb] with ε hε
      have h1 : IntervalIntegrable g volume 0 ε := hg.mono_set (by
        rw [uIcc_of_le hε.1.le, uIcc_of_le hb.le]; exact Icc_subset_Icc_right hε.2.le)
      have h2 : IntervalIntegrable g volume ε b := hg.mono_set (by
        rw [uIcc_of_le hε.2.le, uIcc_of_le hb.le]; exact Icc_subset_Icc_left hε.1.le)
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have ht1 := hprim_t _ (intervalIntegrable_log_mul_cont Real.continuous_sin hb.le)
    have ht2 := hprim_t _ (continuous_krasniqiIntegrand.intervalIntegrable 0 b)
    have htr : Tendsto (fun ε : ℝ => -(1 - Real.cos ε) * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun ε => 4 * ε ^ (15 / 8 : ℝ)) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
        have hc := (one_sub_cos_bounds ε).2
        have hnn : 0 ≤ 1 - Real.cos ε := by linarith [Real.cos_le_one ε]
        have hl := abs_log_le_rpow_inv hε.1 hε.2.le
        rw [norm_mul, norm_neg, Real.norm_of_nonneg hnn, Real.norm_eq_abs]
        calc (1 - Real.cos ε) * |Real.log ε|
            ≤ (ε ^ 2 / 2) * (8 * ε ^ (-(1 / 8 : ℝ))) :=
              mul_le_mul hc hl (abs_nonneg _) (by positivity)
          _ = 4 * (ε ^ (2 : ℝ) * ε ^ (-(1 / 8 : ℝ))) := by rw [Real.rpow_two]; ring
          _ = 4 * ε ^ (15 / 8 : ℝ) := by rw [← Real.rpow_add hε.1]; norm_num
      · have h0 : Tendsto (fun ε : ℝ => 4 * ε ^ (15 / 8 : ℝ)) (𝓝 0) (𝓝 0) := by
          simpa [Real.zero_rpow (by norm_num : (15 / 8 : ℝ) ≠ 0)] using
            ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 15 / 8)).const_mul 4).tendsto 0
        exact h0.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ((ht1.add ht2).congr' ?_) htr
    filter_upwards [Ioo_mem_nhdsGT hb] with ε hε using hibp ε hε
  linarith

private lemma exp_sub_one_le (z : ℝ) : |Real.exp z - 1| ≤ |z| * Real.exp |z| := by
  rcases le_or_gt 0 z with hz | hz
  · have h1 : 0 ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
    have h2 : Real.exp z - 1 ≤ z * Real.exp z := by
      have := Real.add_one_le_exp (-z)
      have hm := mul_le_mul_of_nonneg_right this (Real.exp_pos z).le
      rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
      linarith
    rw [abs_of_nonneg h1, abs_of_nonneg hz]
    exact h2
  · have h1 : Real.exp z - 1 ≤ 0 := by linarith [Real.exp_le_one_iff.mpr hz.le]
    have h2 : 1 - Real.exp z ≤ -z := by linarith [Real.add_one_le_exp z]
    rw [abs_of_nonpos h1, abs_of_neg hz]
    calc -(Real.exp z - 1) ≤ -z := by linarith
      _ ≤ (-z) * Real.exp (-z) :=
          le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by linarith))

private lemma exp_sub_one_sub_le (z : ℝ) :
    |Real.exp z - 1 - z| ≤ z ^ 2 * Real.exp |z| := by
  have haux : ∀ t : ℝ, 0 ≤ t → |Real.exp t - 1 - t| ≤ t ^ 2 * Real.exp t ∧
      |Real.exp (-t) - 1 + t| ≤ t ^ 2 := by
    intro t ht
    constructor
    · have hnn : 0 ≤ Real.exp t - 1 - t := by linarith [Real.add_one_le_exp t]
      rw [abs_of_nonneg hnn]
      have hftc : ∫ u in (0 : ℝ)..t, (Real.exp u - 1) ≤
          ∫ u in (0 : ℝ)..t, u * Real.exp t := by
        refine intervalIntegral.integral_mono_on ht
          ((Real.continuous_exp.sub continuous_const).intervalIntegrable 0 t)
          ((continuous_id'.mul continuous_const).intervalIntegrable 0 t) fun u hu => ?_
        have h1 := exp_sub_one_le u
        rw [abs_of_nonneg (by linarith [Real.one_le_exp hu.1]), abs_of_nonneg hu.1] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2) hu.1)
      have hl : ∫ u in (0 : ℝ)..t, (Real.exp u - 1) = Real.exp t - 1 - t := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => Real.exp u - u)
          (fun u _ => (Real.hasDerivAt_exp u).sub (hasDerivAt_id' u))
          ((Real.continuous_exp.sub continuous_const).intervalIntegrable 0 t)]
        simp; ring
      have hr : ∫ u in (0 : ℝ)..t, u * Real.exp t = (t ^ 2 / 2) * Real.exp t := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u => (u ^ 2 / 2) * Real.exp t)
          (f' := fun u => u * Real.exp t)
          (fun u _ => (((hasDerivAt_pow 2 u).div_const 2).mul_const
            (Real.exp t)).congr_deriv (by ring))
          ((continuous_id'.mul continuous_const).intervalIntegrable 0 t)]
        simp
      rw [hl, hr] at hftc
      have : 0 ≤ t ^ 2 * Real.exp t := by positivity
      linarith
    · have hnn : 0 ≤ Real.exp (-t) - 1 + t := by linarith [Real.add_one_le_exp (-t)]
      rw [abs_of_nonneg hnn]
      have hftc : ∫ u in (0 : ℝ)..t, (1 - Real.exp (-u)) ≤ ∫ u in (0 : ℝ)..t, u :=
        intervalIntegral.integral_mono_on ht
          ((continuous_const.sub continuous_neg.rexp).intervalIntegrable 0 t)
          (continuous_id'.intervalIntegrable 0 t) fun u _ => by linarith [Real.add_one_le_exp (-u)]
      have hl : ∫ u in (0 : ℝ)..t, (1 - Real.exp (-u)) = Real.exp (-t) - 1 + t := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => u + Real.exp (-u))
          (f' := fun u => 1 - Real.exp (-u))
          (fun u _ => by
            exact ((hasDerivAt_id' u).add
              (hasDerivAt_neg u).exp).congr_deriv (by ring))
          ((continuous_const.sub continuous_neg.rexp).intervalIntegrable 0 t)]
        simp; ring
      have hr : ∫ u in (0 : ℝ)..t, u = t ^ 2 / 2 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => u ^ 2 / 2)
          (fun u _ => ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring))
          (continuous_id'.intervalIntegrable 0 t)]
        simp
      rw [hl, hr] at hftc
      nlinarith [sq_nonneg t]
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]; exact (haux z hz).1
  · have h := (haux (-z) (by linarith)).2
    rw [neg_neg, show Real.exp z - 1 + -z = Real.exp z - 1 - z by ring] at h
    rw [abs_of_neg hz]
    rw [show (-z) ^ 2 = z ^ 2 by ring] at h
    exact h.trans (le_mul_of_one_le_right (sq_nonneg z) (Real.one_le_exp (by linarith)))

private lemma gKernel_approx {N : ℕ} (hN : 50 ≤ N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 48) :
    |gKernel N x - (1 - x ^ 2 / (2 * (N : ℝ))) * Real.sin x| ≤
      (48 : ℝ) ^ 4 / (N : ℝ) ^ 2 := by
  have hNr : (50 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  set u : ℝ := x / (N : ℝ)
  have hu0 : 0 ≤ u := div_nonneg hx0 hN0.le
  have hu1 : u ≤ 1 := (div_le_one hN0).mpr (by linarith)
  have hatan : 0 ≤ u - Real.arctan u ∧ u - Real.arctan u ≤ u ^ 3 / 3 := by
    have h1 : Real.arctan u ≤ u := by
      have hf : ∫ t in (0 : ℝ)..u, (1 + t ^ 2)⁻¹ ≤ ∫ t in (0 : ℝ)..u, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hu0
          ((((continuous_const.add (continuous_pow 2)).inv₀ fun t : ℝ => ne_of_gt
            (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t))).intervalIntegrable _ _))
          intervalIntegrable_const fun t _ => inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
      have hl : ∫ t in (0 : ℝ)..u, (1 + t ^ 2)⁻¹ = Real.arctan u := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t => (1 + t ^ 2)⁻¹)
          (fun t _ => by simpa only [one_div] using Real.hasDerivAt_arctan t)
          ((((continuous_const.add (continuous_pow 2)).inv₀ fun t : ℝ => ne_of_gt
            (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t))).intervalIntegrable _ _)),
          Real.arctan_zero,
          sub_zero]
      rw [hl, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hf
      exact hf
    have h2 : u - u ^ 3 / 3 ≤ Real.arctan u := by
      have hf : ∫ t in (0 : ℝ)..u, (1 - t ^ 2) ≤ ∫ t in (0 : ℝ)..u, (1 + t ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on hu0
          ((continuous_const.sub (continuous_pow 2)).intervalIntegrable 0 u)
          ((((continuous_const.add (continuous_pow 2)).inv₀ fun t : ℝ => ne_of_gt
            (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t))).intervalIntegrable _ _)) fun t _ => by
            rw [← one_div, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (t ^ 2)]
      have hl : ∫ t in (0 : ℝ)..u, (1 - t ^ 2) = u - u ^ 3 / 3 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t - t ^ 3 / 3)
          (f' := fun t => 1 - t ^ 2)
          (fun t _ => ((hasDerivAt_id' t).sub
              ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv (by ring))
          ((continuous_const.sub (continuous_pow 2)).intervalIntegrable 0 u)]
        ring
      have hr : ∫ t in (0 : ℝ)..u, (1 + t ^ 2)⁻¹ = Real.arctan u := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t => (1 + t ^ 2)⁻¹)
          (fun t _ => by simpa only [one_div] using Real.hasDerivAt_arctan t)
          ((((continuous_const.add (continuous_pow 2)).inv₀ fun t : ℝ => ne_of_gt
            (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t))).intervalIntegrable _ _)),
          Real.arctan_zero,
          sub_zero]
      linarith
    exact ⟨by linarith, by linarith⟩
  have hsin_err : |Real.sin ((N : ℝ) * Real.arctan u) - Real.sin x| ≤
      x ^ 3 / (3 * (N : ℝ) ^ 2) := by
    have hlip := Real.abs_sin_sub_sin_le ((N : ℝ) * Real.arctan u) x
    have hdiff : |(N : ℝ) * Real.arctan u - x| ≤ x ^ 3 / (3 * (N : ℝ) ^ 2) := by
      have heq : x - (N : ℝ) * Real.arctan u = (N : ℝ) * (u - Real.arctan u) := by
        simp only [u]; field_simp
      rw [abs_sub_comm, heq, abs_of_nonneg (mul_nonneg hN0.le hatan.1)]
      calc (N : ℝ) * (u - Real.arctan u) ≤ (N : ℝ) * (u ^ 3 / 3) :=
            mul_le_mul_of_nonneg_left hatan.2 hN0.le
        _ = x ^ 3 / (3 * (N : ℝ) ^ 2) := by simp only [u]; field_simp
    exact hlip.trans hdiff
  have hpow_err : |(1 + u ^ 2) ^ (-(N : ℝ) / 2) - (1 - x ^ 2 / (2 * (N : ℝ)))| ≤
      x ^ 4 / (2 * (N : ℝ) ^ 2) := by
    set z : ℝ := -(N : ℝ) / 2 * Real.log (1 + u ^ 2)
    have hrw : (1 + u ^ 2) ^ (-(N : ℝ) / 2) = Real.exp z := by
      rw [Real.rpow_def_of_pos (by positivity)]; simp [z, mul_comm]
    have hz_nonpos : z ≤ 0 := by
      have : 0 ≤ Real.log (1 + u ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg u])
      simp only [z]; nlinarith
    have hlog_up : Real.log (1 + u ^ 2) ≤ u ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + u ^ 2 by positivity)]
    have hlog_lo : u ^ 2 - u ^ 4 ≤ Real.log (1 + u ^ 2) := by
      have h1 : 1 - (1 + u ^ 2)⁻¹ ≤ Real.log (1 + u ^ 2) := by
        have := Real.log_le_sub_one_of_pos (show 0 < (1 + u ^ 2)⁻¹ by positivity)
        rw [Real.log_inv] at this; linarith
      have h2 : u ^ 2 - u ^ 4 ≤ 1 - (1 + u ^ 2)⁻¹ := by
        rw [le_sub_comm, inv_le_iff_one_le_mul₀ (by positivity)]
        nlinarith [pow_nonneg (sq_nonneg u) 3]
      linarith
    have hz_diff : |z - (-x ^ 2 / (2 * (N : ℝ)))| ≤ x ^ 4 / (2 * (N : ℝ) ^ 3) := by
      have hnu : (N : ℝ) / 2 * u ^ 2 = x ^ 2 / (2 * (N : ℝ)) := by
        simp only [u]; field_simp
      have hnu4 : (N : ℝ) / 2 * u ^ 4 = x ^ 4 / (2 * (N : ℝ) ^ 3) := by
        simp only [u]; field_simp
      have h1 : (N : ℝ) / 2 * (u ^ 2 - u ^ 4) ≤ (N : ℝ) / 2 * Real.log (1 + u ^ 2) :=
        mul_le_mul_of_nonneg_left hlog_lo (by positivity)
      have h2 : (N : ℝ) / 2 * Real.log (1 + u ^ 2) ≤ (N : ℝ) / 2 * u ^ 2 :=
        mul_le_mul_of_nonneg_left hlog_up (by positivity)
      have hz_eq : z = -((N : ℝ) / 2 * Real.log (1 + u ^ 2)) := by simp only [z]; ring
      have hsub_eq : z - (-x ^ 2 / (2 * (N : ℝ))) =
          (N : ℝ) / 2 * u ^ 2 - (N : ℝ) / 2 * Real.log (1 + u ^ 2) := by
        rw [hz_eq, hnu]; ring
      rw [hsub_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hexp_z : |Real.exp z - 1 - z| ≤ x ^ 4 / (4 * (N : ℝ) ^ 2) := by
      have h1 : 0 ≤ Real.exp z - 1 - z := by linarith [Real.add_one_le_exp z]
      have h2 : Real.exp z - 1 - z ≤ z ^ 2 := by
        have hf : ∫ t in (0 : ℝ)..(-z), (1 - Real.exp (-t)) ≤ ∫ t in (0 : ℝ)..(-z), t :=
          intervalIntegral.integral_mono_on (by linarith)
            ((continuous_const.sub
              continuous_neg.rexp).intervalIntegrable 0 (-z))
            (continuous_id'.intervalIntegrable 0 (-z)) fun t _ => by
              linarith [Real.add_one_le_exp (-t)]
        have hl : ∫ t in (0 : ℝ)..(-z), (1 - Real.exp (-t)) = Real.exp z - 1 - z := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t + Real.exp (-t))
            (f' := fun t => 1 - Real.exp (-t))
            (fun t _ => show HasDerivAt (fun v => v + Real.exp (-v)) (1 - Real.exp (-t)) t from
              ((hasDerivAt_id' t).add
                (hasDerivAt_neg t).exp).congr_deriv (by ring))
            ((continuous_const.sub
              continuous_neg.rexp).intervalIntegrable 0 (-z))]
          simp; ring
        have hr : ∫ t in (0 : ℝ)..(-z), t = z ^ 2 / 2 := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t ^ 2 / 2)
            (fun t _ => ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
            (continuous_id'.intervalIntegrable 0 (-z))]
          simp
        linarith
      rw [abs_of_nonneg h1]
      have hzb : -z ≤ x ^ 2 / (2 * (N : ℝ)) := by
        have : (N : ℝ) / 2 * u ^ 2 = x ^ 2 / (2 * (N : ℝ)) := by simp only [u]; field_simp
        simp only [z]; nlinarith
      have hzsq : z ^ 2 ≤ (x ^ 2 / (2 * (N : ℝ))) ^ 2 := by
        have : (-z) ^ 2 ≤ (x ^ 2 / (2 * (N : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hzb 2
        linarith
      calc Real.exp z - 1 - z ≤ z ^ 2 := h2
        _ ≤ x ^ 4 / (4 * (N : ℝ) ^ 2) := by
            refine hzsq.trans_eq ?_; ring
    rw [hrw]
    have htri : |Real.exp z - (1 - x ^ 2 / (2 * (N : ℝ)))| ≤
        |Real.exp z - 1 - z| + |z - (-x ^ 2 / (2 * (N : ℝ)))| := by
      have : Real.exp z - (1 - x ^ 2 / (2 * (N : ℝ))) =
          (Real.exp z - 1 - z) + (z - (-x ^ 2 / (2 * (N : ℝ)))) := by ring
      rw [this]; exact abs_add_le _ _
    have h32 : x ^ 4 / (2 * (N : ℝ) ^ 3) ≤ x ^ 4 / (4 * (N : ℝ) ^ 2) := by
      rcases eq_or_lt_of_le hx0 with rfl | hxp
      · simp
      · refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        rw [show (N : ℝ) ^ 3 = (N : ℝ) * (N : ℝ) ^ 2 by ring]
        nlinarith [sq_pos_of_pos hN0]
    calc |Real.exp z - (1 - x ^ 2 / (2 * (N : ℝ)))|
        ≤ x ^ 4 / (4 * (N : ℝ) ^ 2) + x ^ 4 / (4 * (N : ℝ) ^ 2) :=
          htri.trans (add_le_add hexp_z (hz_diff.trans h32))
      _ = x ^ 4 / (2 * (N : ℝ) ^ 2) := by ring
  unfold gKernel hSin
  have hsplit : (1 + u ^ 2) ^ (-(N : ℝ) / 2) * Real.sin ((N : ℝ) * Real.arctan u) -
      (1 - x ^ 2 / (2 * (N : ℝ))) * Real.sin x =
      (1 + u ^ 2) ^ (-(N : ℝ) / 2) * (Real.sin ((N : ℝ) * Real.arctan u) - Real.sin x) +
        ((1 + u ^ 2) ^ (-(N : ℝ) / 2) - (1 - x ^ 2 / (2 * (N : ℝ)))) * Real.sin x := by ring
  change |(1 + u ^ 2) ^ (-(N : ℝ) / 2) * Real.sin ((N : ℝ) * Real.arctan u) -
      (1 - x ^ 2 / (2 * (N : ℝ))) * Real.sin x| ≤ _
  rw [hsplit]
  have hr1 : |(1 + u ^ 2) ^ (-(N : ℝ) / 2)| ≤ 1 := by
    rw [abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg u]) (by linarith)
  calc |(1 + u ^ 2) ^ (-(N : ℝ) / 2) * (Real.sin ((N : ℝ) * Real.arctan u) - Real.sin x) +
          ((1 + u ^ 2) ^ (-(N : ℝ) / 2) - (1 - x ^ 2 / (2 * (N : ℝ)))) * Real.sin x|
      ≤ |(1 + u ^ 2) ^ (-(N : ℝ) / 2)| * |Real.sin ((N : ℝ) * Real.arctan u) - Real.sin x| +
          |(1 + u ^ 2) ^ (-(N : ℝ) / 2) - (1 - x ^ 2 / (2 * (N : ℝ)))| * |Real.sin x| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 * (x ^ 3 / (3 * (N : ℝ) ^ 2)) + (x ^ 4 / (2 * (N : ℝ) ^ 2)) * 1 :=
        add_le_add (mul_le_mul hr1 hsin_err (abs_nonneg _) zero_le_one)
          (mul_le_mul hpow_err (Real.abs_sin_le_one x) (abs_nonneg _) (by positivity))
    _ ≤ (48 : ℝ) ^ 4 / (N : ℝ) ^ 2 := by
        have hx3 : x ^ 3 ≤ (48 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx1 3
        have hx4 : x ^ 4 ≤ (48 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx1 4
        have : x ^ 3 / (3 * (N : ℝ) ^ 2) + x ^ 4 / (2 * (N : ℝ) ^ 2) =
            (x ^ 3 / 3 + x ^ 4 / 2) / (N : ℝ) ^ 2 := by ring
        rw [one_mul, mul_one, this]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Uniform first-order expansion of `F_{N,θ}(y)` for `N ≥ 50`, `θ ∈ (0, 1/4)`, `y ∈ (0, 48]`. -/
private lemma fracKernel_uniform_approx :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ), 50 ≤ N → ∀ θ : ℝ, 0 < θ → θ < 1 / 4 →
      ∀ y : ℝ, 0 < y → y ≤ 48 →
        |fracKernel N θ y - ((1 - Real.cos y) + termA y / (N : ℝ) - θ * termB y)| ≤
          C₀ * (1 / (N : ℝ) ^ 2 + θ ^ 2) := by
  set D : ℝ → ℝ := fun w => (|Real.log w| + Real.log w ^ 2) * (w ^ (-(1 / 4 : ℝ)) + 48)
  have hD_int : IntervalIntegrable D volume 0 48 := integrable_log_sq_dom 48 (by norm_num)
  set I₀ : ℝ := ∫ w in (0 : ℝ)..48, D w
  have hI₀ : 0 ≤ I₀ :=
    intervalIntegral.integral_nonneg (μ := volume) (by norm_num) fun w hw => by
    rcases eq_or_lt_of_le hw.1 with rfl | hwp
    · simp [D]
    · exact mul_nonneg (by positivity) (by positivity)
  refine ⟨64 * (48 : ℝ) ^ 4 + 1200 * I₀ + 1, by positivity,
    fun N hN θ hθ0 hθ1 y hy0 hy1 => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcos : 1 - Real.cos y = ∫ x in (0 : ℝ)..y, Real.sin x := by
    rw [integral_sin, Real.cos_zero]
  have hi1 := intervalIntegrable_fracKernel N (by linarith : θ < 1) hy0.le
  have hi2 : IntervalIntegrable Real.sin volume 0 y :=
    Real.continuous_sin.intervalIntegrable 0 y
  have hi3 : IntervalIntegrable (fun x : ℝ => (-(x ^ 2 / 2) * Real.sin x) / (N : ℝ))
      volume 0 y :=
    ((((continuous_pow 2).div_const 2).neg.mul Real.continuous_sin).div_const _).intervalIntegrable
      0 y
  have hi4 : IntervalIntegrable (fun x : ℝ => θ * (Real.log (y - x) * Real.sin x)) volume 0 y := by
    have h : IntervalIntegrable (fun w : ℝ => Real.log w * Real.sin (y - w)) volume 0 y :=
      intervalIntegrable_log_mul_cont
        (Real.continuous_sin.comp (continuous_const.sub continuous_id')) hy0.le
    have h2 : IntervalIntegrable (fun x : ℝ => Real.log (y - x) * Real.sin x) volume 0 y := by
      have := h.comp_sub_left y
      simp only [sub_self, sub_zero, sub_sub_cancel] at this
      exact this.symm
    exact h2.const_mul θ
  have hcomb : fracKernel N θ y - ((1 - Real.cos y) + termA y / (N : ℝ) - θ * termB y) =
      ∫ x in (0 : ℝ)..y, ((y - x) ^ (-θ) * gKernel N x - Real.sin x -
        (-(x ^ 2 / 2) * Real.sin x) / (N : ℝ) + θ * (Real.log (y - x) * Real.sin x)) := by
    unfold fracKernel termA termB
    have hA : (∫ x in (0 : ℝ)..y, -(x ^ 2 / 2) * Real.sin x) / (N : ℝ) =
        ∫ x in (0 : ℝ)..y, -(x ^ 2 / 2) * Real.sin x / (N : ℝ) :=
      (intervalIntegral.integral_div (N : ℝ) _).symm
    have hB : θ * (∫ x in (0 : ℝ)..y, Real.log (y - x) * Real.sin x) =
        ∫ x in (0 : ℝ)..y, θ * (Real.log (y - x) * Real.sin x) :=
      (intervalIntegral.integral_const_mul θ _).symm
    rw [hcos, hA, hB, show (∫ x in (0 : ℝ)..y, (y - x) ^ (-θ) * gKernel N x) -
        ((∫ x in (0 : ℝ)..y, Real.sin x) +
          (∫ x in (0 : ℝ)..y, -(x ^ 2 / 2) * Real.sin x / (N : ℝ)) -
          (∫ x in (0 : ℝ)..y, θ * (Real.log (y - x) * Real.sin x))) =
        (∫ x in (0 : ℝ)..y, (y - x) ^ (-θ) * gKernel N x) -
          (∫ x in (0 : ℝ)..y, Real.sin x) -
          (∫ x in (0 : ℝ)..y, -(x ^ 2 / 2) * Real.sin x / (N : ℝ)) +
          (∫ x in (0 : ℝ)..y, θ * (Real.log (y - x) * Real.sin x)) by ring,
      ← intervalIntegral.integral_sub hi1 hi2,
      ← intervalIntegral.integral_sub (hi1.sub hi2) hi3,
      ← intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hi4]
  have hD_y : IntervalIntegrable (fun x : ℝ => D (y - x)) volume 0 y := by
    have h : IntervalIntegrable D volume 0 y := hD_int.mono_set (by
      rw [uIcc_of_le hy0.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 48)]
      exact Icc_subset_Icc_right hy1)
    simpa using (h.comp_sub_left y).symm
  have hD_le : ∫ x in (0 : ℝ)..y, D (y - x) ≤ I₀ := by
    rw [intervalIntegral.integral_comp_sub_left D y, sub_self, sub_zero]
    exact intervalIntegral.integral_mono_interval le_rfl hy0.le hy1
      (by filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with w (hw : w ∈ Ioc 0 48)
          have hw0 : 0 < w := hw.1
          exact mul_nonneg (by positivity) (by positivity)) hD_int
  have hexp_dom : ∀ w : ℝ, 0 < w → w ≤ 48 →
      Real.exp |-θ * Real.log w| ≤ w ^ (-(1 / 4 : ℝ)) + 48 := by
    intro w hw0 hw1
    rcases le_or_gt w 1 with h1 | h1
    · have hl : Real.log w ≤ 0 := Real.log_nonpos hw0.le h1
      have habs : |-θ * Real.log w| = -θ * Real.log w :=
        abs_of_nonneg (by nlinarith)
      rw [habs, mul_comm, ← Real.rpow_def_of_pos hw0]
      have : w ^ (-θ) ≤ w ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hw0 h1 (by linarith)
      linarith
    · have hl : 0 < Real.log w := Real.log_pos h1
      have habs : |-θ * Real.log w| = θ * Real.log w := by
        rw [abs_mul, abs_of_neg (by linarith), abs_of_pos hl, neg_neg]
      rw [habs, mul_comm, ← Real.rpow_def_of_pos hw0]
      have hwθ : w ^ θ ≤ 48 :=
        (Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : θ ≤ 1)).trans
          (by rw [Real.rpow_one]; exact hw1)
      have hpos : 0 ≤ w ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hw0.le _
      linarith
  have hpwise : ∀ x ∈ Ioo (0 : ℝ) y,
      |(y - x) ^ (-θ) * gKernel N x - Real.sin x -
        (-(x ^ 2 / 2) * Real.sin x) / (N : ℝ) + θ * (Real.log (y - x) * Real.sin x)| ≤
      ((48 : ℝ) ^ 4 / (N : ℝ) ^ 2) * (y - x) ^ (-θ) +
        (1152 * (θ / (N : ℝ)) + θ ^ 2) * D (y - x) := by
    intro x hx
    set w : ℝ := y - x
    have hw0 : 0 < w := sub_pos.mpr hx.2
    have hw1 : w ≤ 48 := by linarith [hx.1]
    have hsplit : w ^ (-θ) * gKernel N x - Real.sin x -
        (-(x ^ 2 / 2) * Real.sin x) / (N : ℝ) + θ * (Real.log w * Real.sin x) =
        w ^ (-θ) * (gKernel N x - (1 - x ^ 2 / (2 * (N : ℝ))) * Real.sin x) -
          (w ^ (-θ) - 1) * (x ^ 2 / (2 * (N : ℝ)) * Real.sin x) +
          (w ^ (-θ) - 1 + θ * Real.log w) * Real.sin x := by ring
    rw [hsplit]
    have hb1 : |w ^ (-θ) * (gKernel N x - (1 - x ^ 2 / (2 * (N : ℝ))) * Real.sin x)| ≤
        ((48 : ℝ) ^ 4 / (N : ℝ) ^ 2) * w ^ (-θ) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hw0 _), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (gKernel_approx hN hx.1.le (by linarith [hx.2])) (Real.rpow_nonneg hw0.le _)
    have hwr : w ^ (-θ) = Real.exp (-θ * Real.log w) := by
      rw [Real.rpow_def_of_pos hw0, mul_comm]
    have hb2 : |(w ^ (-θ) - 1) * (x ^ 2 / (2 * (N : ℝ)) * Real.sin x)| ≤
        1152 * (θ / (N : ℝ)) * D w := by
      have he1 : |w ^ (-θ) - 1| ≤ θ * D w := by
        rw [hwr]
        calc |Real.exp (-θ * Real.log w) - 1|
            ≤ |-θ * Real.log w| * Real.exp |-θ * Real.log w| := exp_sub_one_le _
          _ = θ * (|Real.log w| * Real.exp |-θ * Real.log w|) := by
              rw [abs_mul, abs_of_neg (by linarith), neg_neg, mul_assoc]
          _ ≤ θ * D w := by
              refine mul_le_mul_of_nonneg_left ?_ hθ0.le
              exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg _))
                (hexp_dom w hw0 hw1) (Real.exp_pos _).le (by positivity)
      have hx2 : |x ^ 2 / (2 * (N : ℝ)) * Real.sin x| ≤ 1152 / (N : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc x ^ 2 / (2 * (N : ℝ)) * |Real.sin x|
            ≤ x ^ 2 / (2 * (N : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) (by positivity)
          _ ≤ 1152 / (N : ℝ) := by
              rw [mul_one, show x ^ 2 / (2 * (N : ℝ)) = (x ^ 2 / 2) / (N : ℝ) by ring]
              refine div_le_div_of_nonneg_right ?_ hNpos.le
              have : x ≤ 48 := by linarith [hx.2]
              nlinarith [hx.1]
      rw [abs_mul]
      calc |w ^ (-θ) - 1| * |x ^ 2 / (2 * (N : ℝ)) * Real.sin x|
          ≤ (θ * D w) * (1152 / (N : ℝ)) :=
            mul_le_mul he1 hx2 (abs_nonneg _) (mul_nonneg hθ0.le
              (mul_nonneg (by positivity) (by positivity)))
        _ = 1152 * (θ / (N : ℝ)) * D w := by ring
    have hb3 : |(w ^ (-θ) - 1 + θ * Real.log w) * Real.sin x| ≤ θ ^ 2 * D w := by
      have he2 : |w ^ (-θ) - 1 + θ * Real.log w| ≤ θ ^ 2 * D w := by
        rw [hwr, show Real.exp (-θ * Real.log w) - 1 + θ * Real.log w =
          Real.exp (-θ * Real.log w) - 1 - (-θ * Real.log w) by ring]
        calc |Real.exp (-θ * Real.log w) - 1 - (-θ * Real.log w)|
            ≤ (-θ * Real.log w) ^ 2 * Real.exp |-θ * Real.log w| := exp_sub_one_sub_le _
          _ = θ ^ 2 * (Real.log w ^ 2 * Real.exp |-θ * Real.log w|) := by ring
          _ ≤ θ ^ 2 * D w := mul_le_mul_of_nonneg_left
              (mul_le_mul (le_add_of_nonneg_left (abs_nonneg _))
                (hexp_dom w hw0 hw1) (Real.exp_pos _).le (by positivity)) (sq_nonneg θ)
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one x)).trans he2
    have htri : |w ^ (-θ) * (gKernel N x - (1 - x ^ 2 / (2 * (N : ℝ))) * Real.sin x) -
        (w ^ (-θ) - 1) * (x ^ 2 / (2 * (N : ℝ)) * Real.sin x) +
        (w ^ (-θ) - 1 + θ * Real.log w) * Real.sin x| ≤
        |w ^ (-θ) * (gKernel N x - (1 - x ^ 2 / (2 * (N : ℝ))) * Real.sin x)| +
        |(w ^ (-θ) - 1) * (x ^ 2 / (2 * (N : ℝ)) * Real.sin x)| +
        |(w ^ (-θ) - 1 + θ * Real.log w) * Real.sin x| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    linarith
  rw [hcomb, intervalIntegral.integral_of_le hy0.le]
  have hint_lhs := (intervalIntegrable_iff_integrableOn_Ioc_of_le hy0.le).mp
    (((hi1.sub hi2).sub hi3).add hi4)
  have hint_r1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy0.le).mp
    (intervalIntegrable_rpow_sub (by linarith : θ < 1) hy0.le)).const_mul
      ((48 : ℝ) ^ 4 / (N : ℝ) ^ 2)
  have hint_r2 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy0.le).mp hD_y).const_mul
    (1152 * (θ / (N : ℝ)) + θ ^ 2)
  have hint_le : |∫ x in Ioc (0 : ℝ) y, ((y - x) ^ (-θ) * gKernel N x - Real.sin x -
        (-(x ^ 2 / 2) * Real.sin x) / (N : ℝ) + θ * (Real.log (y - x) * Real.sin x))| ≤
      ((48 : ℝ) ^ 4 / (N : ℝ) ^ 2) * (y ^ (1 - θ) / (1 - θ)) +
        (1152 * (θ / (N : ℝ)) + θ ^ 2) * I₀ := by
    calc |∫ x in Ioc (0 : ℝ) y, _|
        ≤ ∫ x in Ioc (0 : ℝ) y, ‖(y - x) ^ (-θ) * gKernel N x - Real.sin x -
            (-(x ^ 2 / 2) * Real.sin x) / (N : ℝ) + θ * (Real.log (y - x) * Real.sin x)‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioc (0 : ℝ) y, (((48 : ℝ) ^ 4 / (N : ℝ) ^ 2) * (y - x) ^ (-θ) +
            (1152 * (θ / (N : ℝ)) + θ ^ 2) * D (y - x)) := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact setIntegral_mono_on (IntegrableOn.mono_set hint_lhs.norm Ioo_subset_Ioc_self)
            (IntegrableOn.mono_set (hint_r1.add hint_r2) Ioo_subset_Ioc_self) measurableSet_Ioo
            fun x hx => by simpa only [Real.norm_eq_abs] using hpwise x hx
      _ = ((48 : ℝ) ^ 4 / (N : ℝ) ^ 2) * (y ^ (1 - θ) / (1 - θ)) +
            (1152 * (θ / (N : ℝ)) + θ ^ 2) * ∫ x in (0 : ℝ)..y, D (y - x) := by
          rw [integral_add hint_r1 hint_r2, integral_const_mul, integral_const_mul,
            ← intervalIntegral.integral_of_le hy0.le, integral_rpow_sub (by linarith) hy0.le,
            ← intervalIntegral.integral_of_le hy0.le]
      _ ≤ ((48 : ℝ) ^ 4 / (N : ℝ) ^ 2) * (y ^ (1 - θ) / (1 - θ)) +
            (1152 * (θ / (N : ℝ)) + θ ^ 2) * I₀ := by gcongr
  have hy_bd : y ^ (1 - θ) / (1 - θ) ≤ 64 := by
    have h1 : y ^ (1 - θ) ≤ 48 := by
      rcases le_or_gt y 1 with h | h
      · exact (Real.rpow_le_one hy0.le h (by linarith)).trans (by norm_num)
      · exact (Real.rpow_le_rpow_of_exponent_le h.le (by linarith : 1 - θ ≤ 1)).trans
          (by rw [Real.rpow_one]; exact hy1)
    rw [div_le_iff₀ (by linarith)]
    linarith
  have ham : θ / (N : ℝ) ≤ (1 / (N : ℝ) ^ 2 + θ ^ 2) / 2 := by
    have hsq : 0 ≤ (1 / (N : ℝ) - θ) ^ 2 := sq_nonneg _
    have hexp : (1 / (N : ℝ) - θ) ^ 2 = 1 / (N : ℝ) ^ 2 - 2 * (θ / (N : ℝ)) + θ ^ 2 := by ring
    linarith
  have h1 : ((48 : ℝ) ^ 4 / (N : ℝ) ^ 2) * (y ^ (1 - θ) / (1 - θ)) ≤
      64 * (48 : ℝ) ^ 4 * (1 / (N : ℝ) ^ 2) := by
    calc ((48 : ℝ) ^ 4 / (N : ℝ) ^ 2) * (y ^ (1 - θ) / (1 - θ))
        ≤ ((48 : ℝ) ^ 4 / (N : ℝ) ^ 2) * 64 :=
          mul_le_mul_of_nonneg_left hy_bd (by positivity)
      _ = 64 * (48 : ℝ) ^ 4 * (1 / (N : ℝ) ^ 2) := by ring
  have h2 : (1152 * (θ / (N : ℝ)) + θ ^ 2) * I₀ ≤
      1200 * I₀ * (1 / (N : ℝ) ^ 2 + θ ^ 2) := by
    have hcoeff : 1152 * (θ / (N : ℝ)) + θ ^ 2 ≤ 1200 * (1 / (N : ℝ) ^ 2 + θ ^ 2) := by
      have : 0 ≤ 1 / (N : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg θ]
    exact (mul_le_mul_of_nonneg_right hcoeff hI₀).trans_eq (by ring)
  have hnn1 : 0 ≤ 1 / (N : ℝ) ^ 2 := by positivity
  have hnn2 : 0 ≤ θ ^ 2 := sq_nonneg θ
  nlinarith

/-! ### Section 5: Four-region global positivity of `F_{N, c/N}` for `0 < c < 2 π^2 / J` -/

private lemma exp_half_le_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (u / 2) ≤ 1 + u := by
  have h := Real.exp_bound (x := u / 2) (by rw [abs_of_nonneg (by linarith)]; linarith)
    (n := 2) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_one, abs_of_nonneg (by linarith : 0 ≤ u / 2)] at h
  norm_num [Nat.factorial] at h
  have hup := (abs_le.mp h).2
  nlinarith

private lemma rpow_one_add_le_exp {u p : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hp : 0 ≤ p) :
    (1 + u) ^ (-p) ≤ Real.exp (-(p * u / 2)) := by
  have h1 : u / 2 ≤ Real.log (1 + u) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (exp_half_le_one_add hu0 hu1)
  rw [Real.rpow_def_of_pos (by positivity)]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma half_le_one_sub_exp {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ 1 - Real.exp (-t) := by
  have hf : ∫ s in (0 : ℝ)..t, (1 - Real.exp (-s)) ≤ ∫ s in (0 : ℝ)..t, s :=
    intervalIntegral.integral_mono_on ht0
      ((continuous_const.sub continuous_neg.rexp).intervalIntegrable 0 t)
      (continuous_id'.intervalIntegrable 0 t) fun s _ => by linarith [Real.add_one_le_exp (-s)]
  have hl : ∫ s in (0 : ℝ)..t, (1 - Real.exp (-s)) = Real.exp (-t) - 1 + t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => s + Real.exp (-s))
      (f' := fun s => 1 - Real.exp (-s))
      (fun s _ => show HasDerivAt (fun v => v + Real.exp (-v)) (1 - Real.exp (-s)) s from
        ((hasDerivAt_id' s).add (hasDerivAt_neg s).exp).congr_deriv (by ring))
      ((continuous_const.sub continuous_neg.rexp).intervalIntegrable 0 t)]
    simp; ring
  have hr : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => s ^ 2 / 2)
      (fun s _ => ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring))
      (continuous_id'.intervalIntegrable 0 t)]
    simp
  rw [hl, hr] at hf
  nlinarith

/-- Region 1 (`0 < y ≤ π`): the integrand of `F_{N,θ}(y)` is pointwise nonnegative. -/
private lemma fracKernel_nonneg_region1 {N : ℕ} (hN : 1 ≤ N) {θ y : ℝ}
    (_hθ1 : θ < 1) (hy0 : 0 < y) (hy1 : y ≤ Real.pi) :
    0 ≤ fracKernel N θ y := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold fracKernel
  refine intervalIntegral.integral_nonneg hy0.le fun x hx => ?_
  have hlt : 0 ≤ y - x := sub_nonneg.mpr hx.2
  refine mul_nonneg (Real.rpow_nonneg hlt _) ?_
  unfold gKernel hSin
  refine mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · exact mul_nonneg hN0.le (Real.arctan_nonneg.mpr (div_nonneg hx.1 hN0.le))
  · have hatan : Real.arctan (x / (N : ℝ)) ≤ x / (N : ℝ) := by
      have hu0 : 0 ≤ x / (N : ℝ) := div_nonneg hx.1 hN0.le
      have hf : ∫ t in (0 : ℝ)..(x / (N : ℝ)), (1 + t ^ 2)⁻¹ ≤
          ∫ t in (0 : ℝ)..(x / (N : ℝ)), (1 : ℝ) :=
        intervalIntegral.integral_mono_on hu0
          ((((continuous_const.add (continuous_pow 2)).inv₀ fun t : ℝ => ne_of_gt
            (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t))).intervalIntegrable _ _))
          intervalIntegrable_const fun t _ => inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t => (1 + t ^ 2)⁻¹)
          (fun t _ => by simpa only [one_div] using Real.hasDerivAt_arctan t)
        ((((continuous_const.add (continuous_pow 2)).inv₀ fun t : ℝ => ne_of_gt
            (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t))).intervalIntegrable _ _)),
        Real.arctan_zero, sub_zero] at hf
      simpa using hf
    calc (N : ℝ) * Real.arctan (x / (N : ℝ)) ≤ (N : ℝ) * (x / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hatan hN0.le
      _ = x := mul_div_cancel₀ x hN0.ne'
      _ ≤ Real.pi := hx.2.trans hy1

/-- Region 2 (`π ≤ y ≤ 48`): positivity via the first-order expansion and `J_k < k^2 J`. -/
private lemma fracKernel_nonneg_region2 {c : ℝ} (hc0 : 0 < c) (hcL : c < limitConst) :
    ∃ N₂ : ℕ, 50 ≤ N₂ ∧ ∀ N : ℕ, N₂ ≤ N → ∀ y ∈ Icc Real.pi 48,
      0 ≤ fracKernel N (c / (N : ℝ)) y := by
  obtain ⟨C₀, hC₀, happrox⟩ := fracKernel_uniform_approx
  set Φ : ℝ → ℝ := fun y => termA y - c * termB y
  have hpi48 : Real.pi ≤ 48 := by linarith [Real.pi_lt_d2]
  have hΦ_cont : ContinuousOn Φ (Icc Real.pi 48) :=
    continuous_termA.continuousOn.sub
      (continuousOn_const.mul (continuousOn_termB.mono fun y hy =>
        show 0 ≤ y by linarith [hy.1, Real.pi_pos]))
  have hΦ_pos_on_Z : ∀ y ∈ Icc Real.pi 48, 1 - Real.cos y = 0 → 0 < Φ y := by
    intro y hy hcos
    have hc1 : Real.cos y = 1 := by linarith
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff y).mp hc1
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk_pos : 1 ≤ k := by
      by_contra h
      have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
      nlinarith [hy.1]
    lift k to ℕ using (by omega)
    have hk1 : 1 ≤ k := by exact_mod_cast hk_pos
    have hyk : y = 2 * (k : ℝ) * Real.pi := by rw [← hk]; push_cast; ring
    rw [hyk]; simp only [Φ, termA_two_mul_pi k, termB_two_mul_pi hk1]
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [krasniqiJm_one, Nat.cast_one, one_pow, mul_one]
      have : limitConst * krasniqiJ = 2 * Real.pi ^ 2 :=
        div_mul_cancel₀ _ krasniqiJ_pos.ne'
      nlinarith [krasniqiJ_pos]
    · have hjk := krasniqiJm_lt_sq_mul (by omega : 2 ≤ k)
      have hjk_nn : 0 ≤ krasniqiJm k := intervalIntegral.integral_nonneg (by positivity)
        fun w hw => krasniqiIntegrand_nonneg hw.1
      have hL : limitConst * krasniqiJ = 2 * Real.pi ^ 2 :=
        div_mul_cancel₀ _ krasniqiJ_pos.ne'
      have h1 : c * krasniqiJm k ≤ limitConst * krasniqiJm k :=
        mul_le_mul_of_nonneg_right hcL.le hjk_nn
      have h2 : limitConst * krasniqiJm k < limitConst * ((k : ℝ) ^ 2 * krasniqiJ) :=
        mul_lt_mul_of_pos_left hjk limitConst_pos
      have h3 : limitConst * ((k : ℝ) ^ 2 * krasniqiJ) = 2 * (k : ℝ) ^ 2 * Real.pi ^ 2 := by
        calc limitConst * ((k : ℝ) ^ 2 * krasniqiJ)
            = (k : ℝ) ^ 2 * (limitConst * krasniqiJ) := by ring
          _ = 2 * (k : ℝ) ^ 2 * Real.pi ^ 2 := by rw [hL]; ring
      linarith
  set Z : Set ℝ := Icc Real.pi 48 ∩ {y | 1 - Real.cos y = 0}
  have hZ_comp : IsCompact Z := isCompact_Icc.inter_right
    (isClosed_eq (continuous_const.sub Real.continuous_cos) continuous_const)
  have hZ_ne : Z.Nonempty := ⟨2 * Real.pi,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_lt_d2]⟩, by simp [Real.cos_two_pi]⟩
  obtain ⟨y₁, hy₁, hy₁_min⟩ := hZ_comp.exists_isMinOn hZ_ne (hΦ_cont.mono inter_subset_left)
  set η₁ : ℝ := Φ y₁ / 2
  have hη₁ : 0 < η₁ := half_pos (hΦ_pos_on_Z y₁ hy₁.1 hy₁.2)
  set K : Set ℝ := {y ∈ Icc Real.pi 48 | Φ y ≤ η₁}
  have hK_comp : IsCompact K :=
    IsCompact.of_isClosed_subset isCompact_Icc
      (hΦ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨MΦ, hMΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ_cont
  have hMΦ0 : 0 ≤ MΦ := (norm_nonneg _).trans (hMΦ Real.pi ⟨le_rfl, hpi48⟩)
  have hη₂_ex : ∃ η₂ : ℝ, 0 < η₂ ∧ ∀ y ∈ K, η₂ ≤ 1 - Real.cos y := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨1, zero_lt_one, fun y hy => by simp [hKe] at hy⟩
    · obtain ⟨y₂, hy₂, hy₂_min⟩ := hK_comp.exists_isMinOn hKne
        (continuous_const.sub Real.continuous_cos).continuousOn
      have hpos : 0 < 1 - Real.cos y₂ := by
        have hnn : 0 ≤ 1 - Real.cos y₂ := by linarith [Real.cos_le_one y₂]
        refine lt_of_le_of_ne hnn fun heq => ?_
        have hmem : y₂ ∈ Z := ⟨hy₂.1, heq.symm⟩
        have hmin : Φ y₁ ≤ Φ y₂ := hy₁_min hmem
        have hle : Φ y₂ ≤ η₁ := hy₂.2
        simp only [η₁] at hle hη₁; linarith
      exact ⟨1 - Real.cos y₂, hpos, fun y hy => hy₂_min hy⟩
  obtain ⟨η₂, hη₂, hK_lb⟩ := hη₂_ex
  set B : ℝ := C₀ * (1 + c ^ 2)
  have hB : 0 < B := by positivity
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt
    (max (max 50 (4 * c + 1)) (max (B / η₁ + 1) (2 * (MΦ + B) / η₂ + 1)))
  have hN₂50 : 50 ≤ N₂ := by
    have : (50 : ℝ) < (N₂ : ℝ) := (le_max_of_le_left (le_max_left _ _)).trans_lt hN₂
    exact_mod_cast this.le
  refine ⟨N₂, hN₂50, fun N hN y hy => ?_⟩
  have hNr : (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ0 : 0 < c / (N : ℝ) := div_pos hc0 hNpos
  have hθ1 : c / (N : ℝ) < 1 / 4 := by
    have : 4 * c + 1 < (N : ℝ) :=
      ((le_max_of_le_left (le_max_right _ _)).trans_lt hN₂).trans_le hNr
    rw [div_lt_div_iff₀ hNpos (by norm_num)]; linarith
  have hap := happrox N (hN₂50.trans hN) (c / (N : ℝ)) hθ0 hθ1 y
    (by linarith [hy.1, Real.pi_pos]) hy.2
  have hflb : (1 - Real.cos y) + Φ y / (N : ℝ) - B / (N : ℝ) ^ 2 ≤
      fracKernel N (c / (N : ℝ)) y := by
    have h1 := (abs_le.mp hap).1
    have h2 : termA y / (N : ℝ) - c / (N : ℝ) * termB y = Φ y / (N : ℝ) := by
      simp only [Φ]; ring
    have h3 : C₀ * (1 / (N : ℝ) ^ 2 + (c / (N : ℝ)) ^ 2) = B / (N : ℝ) ^ 2 := by
      simp only [B, div_pow]; ring
    linarith
  by_cases hΦy : Φ y ≤ η₁
  · have hcos_lb : η₂ ≤ 1 - Real.cos y := hK_lb y ⟨hy, hΦy⟩
    have hΦ_abs : -MΦ ≤ Φ y :=
      neg_le.mp ((neg_le_abs (Φ y)).trans (by rw [← Real.norm_eq_abs]; exact hMΦ y hy))
    have hNbig : 2 * (MΦ + B) < η₂ * (N : ℝ) := by
      have : 2 * (MΦ + B) / η₂ + 1 < (N : ℝ) :=
        ((le_max_of_le_right (le_max_right _ _)).trans_lt hN₂).trans_le hNr
      have hmul := mul_lt_mul_of_pos_left this hη₂
      rw [mul_add, mul_div_cancel₀ _ hη₂.ne'] at hmul
      linarith
    have h1 : MΦ / (N : ℝ) ≤ η₂ / 2 := by
      rw [div_le_div_iff₀ hNpos two_pos]; nlinarith
    have h2 : B / (N : ℝ) ^ 2 ≤ B / (N : ℝ) := by
      rw [sq]; refine div_le_div_of_nonneg_left hB.le hNpos ?_
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      nlinarith
    have h3 : B / (N : ℝ) ≤ η₂ / 2 := by
      rw [div_le_div_iff₀ hNpos two_pos]; nlinarith
    have h4 : -(MΦ / (N : ℝ)) ≤ Φ y / (N : ℝ) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right hΦ_abs hNpos.le
    linarith
  · push Not at hΦy
    have hcos_nn : 0 ≤ 1 - Real.cos y := by linarith [Real.cos_le_one y]
    have hNbig : B < η₁ * (N : ℝ) := by
      have : B / η₁ + 1 < (N : ℝ) :=
        ((le_max_of_le_right (le_max_left _ _)).trans_lt hN₂).trans_le hNr
      have hmul := mul_lt_mul_of_pos_left this hη₁
      rw [mul_add, mul_div_cancel₀ _ hη₁.ne'] at hmul
      linarith
    have h1 : B / (N : ℝ) ^ 2 ≤ η₁ / (N : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hNpos) hNpos]
      calc B * (N : ℝ) ≤ (η₁ * (N : ℝ)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hNbig.le hNpos.le
        _ = η₁ * (N : ℝ) ^ 2 := by ring
    have h2 : η₁ / (N : ℝ) ≤ Φ y / (N : ℝ) := div_le_div_of_nonneg_right hΦy.le hNpos.le
    linarith

/-- Integration-by-parts perturbation bound `|F_{N,θ}(y) - G_N(y)| ≤ θ (3 log y + 2)`. -/
private lemma abs_fracKernel_sub_gPrim_le {N : ℕ} (hN : 4 ≤ N) {θ y : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) (hy : 2 ≤ y) :
    |fracKernel N θ y - gPrim N y| ≤ θ * (3 * Real.log y + 2) := by
  have hg_int : ∀ a b : ℝ, IntervalIntegrable (gKernel N) volume a b :=
    fun a b => ((continuous_hSin N).comp (continuous_id'.div_const _)).intervalIntegrable a b
  have hgp : gPrim N y = ∫ x in (0 : ℝ)..y, gKernel N x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_gPrim (by omega) x) (hg_int 0 y), gPrim_zero, sub_zero]
  have hdiff_eq : fracKernel N θ y - gPrim N y =
      (∫ x in (0 : ℝ)..(y - 1), ((y - x) ^ (-θ) - 1) * gKernel N x) +
      (∫ x in (y - 1)..y, ((y - x) ^ (-θ) - 1) * gKernel N x) := by
    unfold fracKernel
    rw [hgp, ← intervalIntegral.integral_sub
      (intervalIntegrable_fracKernel N (by linarith) (by linarith)) (hg_int 0 y)]
    have heq : (fun x : ℝ => (y - x) ^ (-θ) * gKernel N x - gKernel N x) =
        fun x => ((y - x) ^ (-θ) - 1) * gKernel N x := by ext x; ring
    rw [heq]
    have hi_all : IntervalIntegrable (fun x => ((y - x) ^ (-θ) - 1) * gKernel N x) volume 0 y := by
      rw [← heq]
      exact (intervalIntegrable_fracKernel N (by linarith) (by linarith)).sub (hg_int 0 y)
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hi_all.mono_set (by
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_right (by linarith)))
      (hi_all.mono_set (by
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_left (by linarith)))).symm
  have hibp : ∫ x in (0 : ℝ)..(y - 1), ((y - x) ^ (-θ) - 1) * gKernel N x =
      -(∫ x in (0 : ℝ)..(y - 1), (θ * (y - x) ^ (-θ - 1)) * gPrim N x) := by
    have hu : ∀ x ∈ uIcc (0 : ℝ) (y - 1),
        HasDerivAt (fun t => (y - t) ^ (-θ) - 1) (θ * (y - x) ^ (-θ - 1)) x := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      have hpos : 0 < y - x := by linarith [hx.2]
      have hd := (((hasDerivAt_const x y).sub (hasDerivAt_id' x)).rpow_const
        (p := -θ) (Or.inl hpos.ne')).sub_const (1 : ℝ)
      exact hd.congr_deriv (by simp only [Pi.sub_apply]; ring)
    have hu' : IntervalIntegrable (fun x => θ * (y - x) ^ (-θ - 1)) volume 0 (y - 1) :=
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun x hx => by
        rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ y - 1)] at hx
        exact Or.inl (ne_of_gt (show 0 < y - x by linarith [hx.2])))).intervalIntegrable
    have hv' := hg_int 0 (y - 1)
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
      (fun x _ => hasDerivAt_gPrim (by omega) x) hu' hv']
    simp [gPrim_zero, Real.one_rpow]
  have hb1 : |∫ x in (0 : ℝ)..(y - 1), ((y - x) ^ (-θ) - 1) * gKernel N x| ≤
      3 * θ * Real.log y := by
    rw [hibp, abs_neg]
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..(y - 1), (θ * (y - x) ^ (-θ - 1)) * gPrim N x :=
      intervalIntegral.integral_nonneg (by linarith) fun x hx =>
        mul_nonneg (mul_nonneg hθ0.le (Real.rpow_nonneg (by linarith [hx.2]) _))
          (gPrim_bounds hN x).1
    rw [abs_of_nonneg hnn]
    have hm : ∫ x in (0 : ℝ)..(y - 1), (θ * (y - x) ^ (-θ - 1)) * gPrim N x ≤
        ∫ x in (0 : ℝ)..(y - 1), (3 * θ) * (y - x)⁻¹ := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun x hx => by
          rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ y - 1)] at hx
          exact Or.inl (ne_of_gt (show 0 < y - x by linarith [hx.2])))).mul
          (continuous_iff_continuousAt.mpr fun x =>
            (hasDerivAt_gPrim (by omega) x).continuousAt).continuousOn).intervalIntegrable
        ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ fun x hx => by
          rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ y - 1)] at hx
          exact ne_of_gt (show 0 < y - x by linarith [hx.2]))).intervalIntegrable)
        fun x hx => ?_
      have h1 : 1 ≤ y - x := by linarith [hx.2]
      have hr : (y - x) ^ (-θ - 1) ≤ (y - x)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      calc (θ * (y - x) ^ (-θ - 1)) * gPrim N x
          ≤ (θ * (y - x)⁻¹) * 3 := mul_le_mul (mul_le_mul_of_nonneg_left hr hθ0.le)
              (gPrim_bounds hN x).2 (gPrim_bounds hN x).1 (by positivity)
        _ = (3 * θ) * (y - x)⁻¹ := by ring
    have hv : ∫ x in (0 : ℝ)..(y - 1), (3 * θ) * (y - x)⁻¹ = 3 * θ * Real.log y := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun w : ℝ => w⁻¹) y,
        show y - (y - 1) = 1 by ring, sub_zero,
        integral_inv_of_pos zero_lt_one (by linarith), div_one]
    linarith
  have hb2 : |∫ x in (y - 1)..y, ((y - x) ^ (-θ) - 1) * gKernel N x| ≤ 2 * θ := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun w : ℝ => (w ^ (-θ) - 1) * gKernel N (y - w)) y (a := y - 1) (b := y)
    simp only [sub_sub_cancel, sub_self, show y - (y - 1) = 1 by ring] at hsub
    rw [hsub, intervalIntegral.integral_of_le zero_le_one]
    have hdom : IntegrableOn (fun w : ℝ => w ^ (-θ) - 1) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).sub intervalIntegrable_const))
    have hint : IntegrableOn (fun w : ℝ => (w ^ (-θ) - 1) * gKernel N (y - w)) (Ioc 0 1) :=
      hdom.mono'
        ((((measurable_id.pow_const (-θ)).sub measurable_const).mul
          (((continuous_hSin N).comp
            ((continuous_const.sub continuous_id').div_const _)).measurable))).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
            have h1 : 1 ≤ w ^ (-θ) :=
              Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw.1 hw.2 (by linarith)
            rw [norm_mul, Real.norm_of_nonneg (by linarith), Real.norm_eq_abs]
            exact mul_le_of_le_one_right (by linarith) (abs_gKernel_le_one N _))
    calc |∫ w in Ioc (0 : ℝ) 1, (w ^ (-θ) - 1) * gKernel N (y - w)|
        ≤ ∫ w in Ioc (0 : ℝ) 1, ‖(w ^ (-θ) - 1) * gKernel N (y - w)‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ w in Ioc (0 : ℝ) 1, (w ^ (-θ) - 1) := by
          refine setIntegral_mono_on hint.norm hdom measurableSet_Ioc fun w hw => ?_
          have h1 : 1 ≤ w ^ (-θ) :=
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw.1 hw.2 (by linarith)
          rw [norm_mul, Real.norm_of_nonneg (by linarith), Real.norm_eq_abs]
          exact mul_le_of_le_one_right (by linarith) (abs_gKernel_le_one N _)
      _ = θ / (1 - θ) := by
          rw [← intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_sub
              (intervalIntegral.intervalIntegrable_rpow' (by linarith)) intervalIntegrable_const,
            integral_rpow (Or.inl (by linarith)), intervalIntegral.integral_const]
          simp only [show -θ + 1 = 1 - θ by ring, Real.one_rpow,
            Real.zero_rpow (by linarith : 1 - θ ≠ 0), sub_zero, smul_eq_mul, mul_one]
          have hne : 1 - θ ≠ 0 := by linarith
          field_simp; ring
      _ ≤ 2 * θ := by rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [hdiff_eq]
  exact (abs_add_le _ _).trans (by linarith)

/-- Region 3 (`48 ≤ y ≤ 6 √(N log N)`): `G_N(y)` dominates `θ(3 log y + 2)`. -/
private lemma fracKernel_nonneg_region3 {c : ℝ} (hc0 : 0 < c) (hc10 : c < 10) :
    ∃ N₃ : ℕ, 50 ≤ N₃ ∧ ∀ N : ℕ, N₃ ≤ N →
      ∀ y : ℝ, 48 ≤ y → y ≤ 6 * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
        0 ≤ fracKernel N (c / (N : ℝ)) y := by
  have hlogN : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h
    exact h.comp tendsto_natCast_atTop_atTop
  have hall : ∀ᶠ N : ℕ in atTop, 50 ≤ N ∧ Real.log (N : ℝ) / (N : ℝ) < 1 / 120 :=
    (eventually_ge_atTop 50).and
      (hlogN.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 120 by norm_num)))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hall
  refine ⟨max M 120, (le_max_right M 120).trans' (by norm_num), fun N hN y hy48 hyhi => ?_⟩
  have hMN := hM N ((le_max_left M 120).trans hN)
  have hN80 : (120 : ℝ) ≤ (N : ℝ) := by exact_mod_cast ((le_max_right M 120).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_lt : 120 * Real.log (N : ℝ) < (N : ℝ) := by
    have := (div_lt_iff₀ hNpos).mp hMN.2; linarith
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hyN : y ≤ (N : ℝ) := by
    have hsq : (6 * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))) ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    exact le_of_sq_le_sq (by nlinarith [hy48]) hNpos.le
  set θ : ℝ := c / (N : ℝ)
  have hθ0 : 0 < θ := div_pos hc0 hNpos
  have hθ1 : θ < 1 / 2 := by simp only [θ]; rw [div_lt_iff₀ hNpos]; linarith
  have hN4 : 4 ≤ N := (show 4 ≤ 120 by norm_num).trans ((le_max_right M 120).trans hN)
  have hpert := abs_fracKernel_sub_gPrim_le hN4 hθ0 hθ1 (by linarith : 2 ≤ y)
  have hgp_lb : 1 - Real.exp (-(y ^ 2 / (6 * (N : ℝ)))) ≤ gPrim N y := by
    have h1 := gPrim_ge (by omega : 2 ≤ N) y
    set u : ℝ := (y / (N : ℝ)) ^ 2
    have hu0 : 0 ≤ u := sq_nonneg _
    have hu1 : u ≤ 1 := by
      simp only [u]; rw [div_pow, div_le_one (sq_pos_of_pos hNpos)]
      nlinarith [hy48]
    have hp : 0 ≤ ((N : ℝ) - 1) / 2 := by linarith
    have hr := rpow_one_add_le_exp hu0 hu1 hp
    rw [show -((N : ℝ) - 1) / 2 = -(((N : ℝ) - 1) / 2) by ring] at h1
    have hexp : Real.exp (-((((N : ℝ) - 1) / 2) * u / 2)) ≤
        Real.exp (-(y ^ 2 / (6 * (N : ℝ)))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have hN3 : (N : ℝ) / 3 ≤ ((N : ℝ) - 1) / 2 := by linarith
      calc y ^ 2 / (6 * (N : ℝ)) = ((N : ℝ) / 3) * u / 2 := by simp only [u]; field_simp; ring
        _ ≤ (((N : ℝ) - 1) / 2) * u / 2 := by gcongr
    linarith
  have hlb : gPrim N y - θ * (3 * Real.log y + 2) ≤ fracKernel N θ y := by
    have hp1 := (abs_le.mp hpert).1; linarith
  by_cases ht : y ^ 2 / (6 * (N : ℝ)) ≤ 1
  · have hg1 : y ^ 2 / (12 * (N : ℝ)) ≤ gPrim N y := by
      have hh := half_le_one_sub_exp (by positivity : 0 ≤ y ^ 2 / (6 * (N : ℝ))) ht
      have hdiv : y ^ 2 / (6 * (N : ℝ)) / 2 = y ^ 2 / (12 * (N : ℝ)) := by ring
      linarith
    have hlogy : Real.log y ≤ 3 + y / 48 := by
      have hlog48 : Real.log 48 ≤ 4 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he : (2.7 : ℝ) < Real.exp 1 := by linarith [exp_one_gt]
        have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        have : (48 : ℝ) < (2.7 : ℝ) ^ 4 := by norm_num
        have : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he (by norm_num) (by omega)
        linarith
      have hd : Real.log (y / 48) ≤ y / 48 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have hm : Real.log y = Real.log 48 + Real.log (y / 48) := by
        rw [← Real.log_mul (by norm_num) (by positivity), show (48 : ℝ) * (y / 48) = y by ring]
      linarith
    have herr : θ * (3 * Real.log y + 2) ≤ y ^ 2 / (12 * (N : ℝ)) := by
      have hlog_pos : 0 < 3 * Real.log y + 2 := by
        have : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
        linarith
      calc c / (N : ℝ) * (3 * Real.log y + 2)
          ≤ (10 / (N : ℝ)) * (3 * (3 + y / 48) + 2) :=
            mul_le_mul (div_le_div_of_nonneg_right hc10.le hNpos.le) (by linarith)
              hlog_pos.le (by positivity)
        _ = (110 + 5 / 8 * y) / (N : ℝ) := by ring
        _ ≤ (y ^ 2 / 12) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by nlinarith) hNpos.le
        _ = y ^ 2 / (12 * (N : ℝ)) := by ring
    linarith
  · push Not at ht
    have hg1 : (1 / 2 : ℝ) ≤ gPrim N y := by
      have h1 : Real.exp (-(y ^ 2 / (6 * (N : ℝ)))) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [exp_one_gt]
      linarith
    have hlogy : Real.log y ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) hyN
    have herr : θ * (3 * Real.log y + 2) ≤ 1 / 2 := by
      have hlog_pos : 0 < 3 * Real.log y + 2 := by
        have : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
        linarith
      calc c / (N : ℝ) * (3 * Real.log y + 2)
          ≤ (10 / (N : ℝ)) * (3 * Real.log (N : ℝ) + 2) :=
            mul_le_mul (div_le_div_of_nonneg_right hc10.le hNpos.le) (by linarith)
              hlog_pos.le (by positivity)
        _ = (30 * Real.log (N : ℝ) + 20) / (N : ℝ) := by ring
        _ ≤ 1 / 2 := by
            rw [div_le_iff₀ hNpos]
            linarith
    linarith

/-- Head integral lower bound on `[0, y / 2]` for Region 4 (`y ≥ 6 √(N log N)`). -/
private lemma fracKernel_region4_head {N : ℕ} (hN : 120 ≤ N) {θ y : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 12) (hypos : 0 < y)
    (hlogN : 2 ≤ Real.log (N : ℝ)) (hysq : 36 * (N : ℝ) * Real.log (N : ℝ) ≤ y ^ 2) :
    (1 / 2 : ℝ) * (y / 2) ^ (-θ) ≤
      ∫ x in (0 : ℝ)..(y / 2), (y - x) ^ (-θ) * gKernel N x := by
  have hNr : (120 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hy2 : (0 : ℝ) ≤ y / 2 := by linarith
  have hu : ∀ x ∈ uIcc (0 : ℝ) (y / 2),
      HasDerivAt (fun t => (y - t) ^ (-θ)) (θ * (y - x) ^ (-θ - 1)) x := by
    intro x hx
    rw [uIcc_of_le hy2] at hx
    have hpos : 0 < y - x := by linarith [hx.2]
    have hd := ((hasDerivAt_const x y).sub (hasDerivAt_id' x)).rpow_const
      (p := -θ) (Or.inl hpos.ne')
    exact hd.congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hu' : IntervalIntegrable (fun x => θ * (y - x) ^ (-θ - 1)) volume 0 (y / 2) :=
    (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun x hx => by
      rw [uIcc_of_le hy2] at hx
      exact Or.inl (ne_of_gt (show 0 < y - x by linarith [hx.2])))).intervalIntegrable
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
    (fun x _ => hasDerivAt_gPrim (by omega) x) hu'
    (((continuous_hSin N).comp (continuous_id'.div_const _)).intervalIntegrable 0 (y / 2))]
  simp only [show y - y / 2 = y / 2 by ring, sub_zero, gPrim_zero, mul_zero]
  have hibp_ub : ∫ x in (0 : ℝ)..(y / 2), (θ * (y - x) ^ (-θ - 1)) * gPrim N x ≤
      3 * ((y / 2) ^ (-θ) - y ^ (-θ)) := by
    refine (intervalIntegral.integral_mono_on hy2
      ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun x hx => by
        rw [uIcc_of_le hy2] at hx
        exact Or.inl (ne_of_gt (show 0 < y - x by linarith [hx.2])))).mul
        (continuous_iff_continuousAt.mpr fun x =>
          (hasDerivAt_gPrim (by omega) x).continuousAt).continuousOn).intervalIntegrable
      (hu'.const_mul 3) fun x hx => ?_).trans_eq ?_
    · have hpos : 0 ≤ y - x := by linarith [hx.2]
      rw [mul_comm 3]
      exact mul_le_mul_of_nonneg_left (gPrim_bounds (by omega) x).2
        (mul_nonneg hθ0.le (Real.rpow_nonneg hpos _))
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hu x hx) hu']
      simp [show y - y / 2 = y / 2 by ring]
  have hdiff_rpow : 3 * ((y / 2) ^ (-θ) - y ^ (-θ)) ≤ (1 / 4 : ℝ) * (y / 2) ^ (-θ) := by
    have hyr : y ^ (-θ) = (y / 2) ^ (-θ) * (2 : ℝ) ^ (-θ) := by
      rw [← Real.mul_rpow hy2 zero_le_two, show y / 2 * 2 = y by ring]
    have h2θ : (1 - θ * Real.log 2) ≤ (2 : ℝ) ^ (-θ) := by
      rw [Real.rpow_def_of_pos two_pos]
      linarith [Real.add_one_le_exp (Real.log 2 * (-θ))]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have h1 : 3 * (1 - (2 : ℝ) ^ (-θ)) ≤ 1 / 4 := by nlinarith
    rw [hyr, show 3 * ((y / 2) ^ (-θ) - (y / 2) ^ (-θ) * (2 : ℝ) ^ (-θ)) =
      3 * (1 - (2 : ℝ) ^ (-θ)) * (y / 2) ^ (-θ) by ring]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy2 _)
  have hgp_lb : (3 / 4 : ℝ) ≤ gPrim N (y / 2) := by
    have hg := gPrim_ge (by omega : 2 ≤ N) (y / 2)
    set u : ℝ := (y / 2 / (N : ℝ)) ^ 2
    have hsmall : (1 + u) ^ (-((N : ℝ) - 1) / 2) ≤ 1 / 4 := by
      by_cases hy2N : y ≤ 2 * (N : ℝ)
      · have hu1 : u ≤ 1 := by
          simp only [u, div_div]; rw [div_pow, div_le_one (by positivity)]; nlinarith
        have hr :=
          rpow_one_add_le_exp (sq_nonneg _) hu1 (show 0 ≤ ((N : ℝ) - 1) / 2 by linarith)
        rw [show -((N : ℝ) - 1) / 2 = -(((N : ℝ) - 1) / 2) by ring]
        refine hr.trans ?_
        have hexp : Real.exp (-((((N : ℝ) - 1) / 2) * u / 2)) ≤ Real.exp (-2) := by
          refine Real.exp_le_exp.mpr (neg_le_neg ?_)
          have hN3 : (N : ℝ) / 3 ≤ ((N : ℝ) - 1) / 2 := by linarith
          have h2le : 2 ≤ ((N : ℝ) / 3) * u / 2 := by
            have heq : ((N : ℝ) / 3) * u / 2 = y ^ 2 / (24 * (N : ℝ)) := by
              simp only [u]; field_simp; ring
            rw [heq, le_div_iff₀ (by positivity)]
            nlinarith
          exact h2le.trans (by gcongr)
        refine hexp.trans ?_
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num),
          show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
        have := exp_one_gt; nlinarith
      · push Not at hy2N
        have hu1 : 1 ≤ u := by
          simp only [u, div_div]; rw [div_pow, one_le_div (by positivity)]; nlinarith
        calc (1 + u) ^ (-((N : ℝ) - 1) / 2)
            ≤ (2 : ℝ) ^ (-((N : ℝ) - 1) / 2) :=
              Real.rpow_le_rpow_of_nonpos two_pos (by linarith) (by linarith)
          _ ≤ (2 : ℝ) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_lt_two.le (by linarith)
          _ = 1 / 4 := by norm_num
    linarith
  have hmul := mul_le_mul_of_nonneg_left hgp_lb (Real.rpow_nonneg hy2 (-θ))
  linarith

/-- Tail integral upper bound on `[y / 2, y]` for Region 4 (`y ≥ 6 √(N log N)`). -/
private lemma fracKernel_region4_tail {N : ℕ} (hN : 120 ≤ N)
    (hMN : (N : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ N < 1 / 16)
    {θ y : ℝ} (_hθ0 : 0 < θ) (hθ1 : θ < 1 / 12) (hypos : 0 < y)
    (hlogN : 2 ≤ Real.log (N : ℝ)) (hysq : 36 * (N : ℝ) * Real.log (N : ℝ) ≤ y ^ 2) :
    |∫ x in (y / 2)..y, (y - x) ^ (-θ) * gKernel N x| ≤
      (1 / 4 : ℝ) * (y / 2) ^ (-θ) := by
  have hNr : (120 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hy2le : y / 2 ≤ y := by linarith
  have hθlt1 : θ < 1 := by linarith
  set u : ℝ := (y / 2 / (N : ℝ)) ^ 2
  set B : ℝ := (1 + u) ^ (-(N : ℝ) / 2)
  have hB0 : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  have hsub_set : uIcc (y / 2) y ⊆ uIcc 0 y := by
    rw [uIcc_of_le hy2le, uIcc_of_le hypos.le]
    exact Icc_subset_Icc_left (by linarith)
  have h1 : |∫ x in (y / 2)..y, (y - x) ^ (-θ) * gKernel N x| ≤
      B * ((y / 2) ^ (1 - θ) / (1 - θ)) := by
    rw [intervalIntegral.integral_of_le hy2le]
    have hdom := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy2le).mp
      ((intervalIntegrable_rpow_sub hθlt1 hypos.le).mono_set hsub_set)).const_mul B
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hy2le).mp
      ((intervalIntegrable_fracKernel N hθlt1 hypos.le).mono_set hsub_set)
    calc |∫ x in Ioc (y / 2) y, (y - x) ^ (-θ) * gKernel N x|
        ≤ ∫ x in Ioc (y / 2) y, ‖(y - x) ^ (-θ) * gKernel N x‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioc (y / 2) y, B * (y - x) ^ (-θ) := by
          refine setIntegral_mono_on hint.norm hdom measurableSet_Ioc fun x hx => ?_
          have hpos : 0 ≤ y - x := by linarith [hx.2]
          rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos _),
            Real.norm_eq_abs, mul_comm]
          refine mul_le_mul_of_nonneg_right ((abs_gKernel_le N x).trans ?_)
            (Real.rpow_nonneg hpos _)
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
          have hq : y / 2 / (N : ℝ) ≤ x / (N : ℝ) :=
            div_le_div_of_nonneg_right hx.1.le hNpos.le
          have hq2 : (y / 2 / (N : ℝ)) ^ 2 ≤ (x / (N : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hq 2
          linarith
      _ = B * ((y / 2) ^ (1 - θ) / (1 - θ)) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hy2le,
            intervalIntegral.integral_comp_sub_left (fun w : ℝ => w ^ (-θ)) y,
            sub_self, show y - y / 2 = y / 2 by ring,
            integral_rpow (Or.inl (by linarith)), show -θ + 1 = 1 - θ by ring,
            Real.zero_rpow (by linarith), sub_zero]
  have h2 : (y / 2) ^ (1 - θ) / (1 - θ) ≤ y * (y / 2) ^ (-θ) := by
    have hp : (y / 2) ^ (1 - θ) = (y / 2) * (y / 2) ^ (-θ) := by
      have h := Real.rpow_add (show 0 < y / 2 by linarith) 1 (-θ)
      rw [Real.rpow_one] at h; rw [← h]; ring_nf
    rw [hp, div_le_iff₀ (by linarith)]
    have hnn : 0 ≤ (y / 2) ^ (-θ) := Real.rpow_nonneg (by linarith) _
    have hy1 : y / 2 ≤ y * (1 - θ) := by nlinarith
    calc (y / 2) * (y / 2) ^ (-θ)
        ≤ (y * (1 - θ)) * (y / 2) ^ (-θ) := mul_le_mul_of_nonneg_right hy1 hnn
      _ = y * (y / 2) ^ (-θ) * (1 - θ) := by ring
  have hBy : B * y ≤ 1 / 4 := by
    by_cases hy2N : y ≤ 2 * (N : ℝ)
    · have hu1 : u ≤ 1 := by
        simp only [u, div_div]; rw [div_pow, div_le_one (by positivity)]; nlinarith
      have hr : B ≤ Real.exp (-(y ^ 2 / (16 * (N : ℝ)))) := by
        have hre := rpow_one_add_le_exp (sq_nonneg _) hu1 (show 0 ≤ (N : ℝ) / 2 by linarith)
        have hBeq : B = (1 + u) ^ (-((N : ℝ) / 2)) := by
          dsimp only [B]; congr 1; ring
        rw [hBeq]
        refine hre.trans_eq ?_
        congr 1; field_simp; ring
      have h94 : (9 / 4 : ℝ) * Real.log (N : ℝ) ≤ y ^ 2 / (16 * (N : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have h2log : 2 * Real.log (N : ℝ) ≤ y ^ 2 / (16 * (N : ℝ)) := by linarith
      have hexp : Real.exp (-(y ^ 2 / (16 * (N : ℝ)))) ≤ 1 / (N : ℝ) ^ 2 := by
        calc Real.exp (-(y ^ 2 / (16 * (N : ℝ))))
            ≤ Real.exp (-(2 * Real.log (N : ℝ))) := Real.exp_le_exp.mpr (by linarith)
          _ = (N : ℝ) ^ (-2 : ℝ) := by rw [Real.rpow_def_of_pos hNpos]; ring_nf
          _ = 1 / (N : ℝ) ^ 2 := by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNpos.le,
                Real.rpow_natCast, one_div]
      calc B * y ≤ (1 / (N : ℝ) ^ 2) * (2 * (N : ℝ)) :=
            mul_le_mul (hr.trans hexp) hy2N hypos.le (by positivity)
        _ = 2 / (N : ℝ) := by field_simp
        _ ≤ 1 / 4 := by rw [div_le_iff₀ hNpos]; linarith
    · push Not at hy2N
      have hu1 : 1 ≤ u := by
        simp only [u, div_div]; rw [div_pow, one_le_div (by positivity)]; nlinarith
      have hBsplit : B = (1 + u)⁻¹ * (1 + u) ^ (-((N : ℝ) - 2) / 2) := by
        dsimp only [B]
        rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; congr 1; ring
      have hinv : (1 + u)⁻¹ * y ≤ 2 * (N : ℝ) := by
        have hle : (1 + u)⁻¹ ≤ u⁻¹ := inv_anti₀ (by positivity) (by linarith)
        calc (1 + u)⁻¹ * y ≤ u⁻¹ * y := mul_le_mul_of_nonneg_right hle hypos.le
          _ = 4 * (N : ℝ) ^ 2 / y := by dsimp only [u]; field_simp; ring
          _ ≤ 2 * (N : ℝ) := by rw [div_le_iff₀ hypos]; nlinarith
      have hpow2 : (1 + u) ^ (-((N : ℝ) - 2) / 2) ≤ 2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ N := by
        calc (1 + u) ^ (-((N : ℝ) - 2) / 2)
            ≤ (2 : ℝ) ^ (-((N : ℝ) - 2) / 2) :=
              Real.rpow_le_rpow_of_nonpos two_pos (by linarith) (by linarith)
          _ = 2 * (2 : ℝ) ^ (-(N : ℝ) / 2) := by
              have h := Real.rpow_add two_pos 1 (-(N : ℝ) / 2)
              rw [Real.rpow_one] at h; rw [← h]; congr 1; ring
          _ = 2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ N := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 2; ring
      rw [hBsplit, mul_right_comm]
      calc (1 + u)⁻¹ * y * (1 + u) ^ (-((N : ℝ) - 2) / 2)
          ≤ (2 * (N : ℝ)) * (2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ N) :=
            mul_le_mul hinv hpow2 (Real.rpow_nonneg (by positivity) _) (by positivity)
        _ = 4 * ((N : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ N) := by ring
        _ ≤ 1 / 4 := by linarith
  calc |∫ x in (y / 2)..y, (y - x) ^ (-θ) * gKernel N x|
      ≤ B * (y * (y / 2) ^ (-θ)) := h1.trans (mul_le_mul_of_nonneg_left h2 hB0)
    _ = (B * y) * (y / 2) ^ (-θ) := by ring
    _ ≤ (1 / 4 : ℝ) * (y / 2) ^ (-θ) :=
        mul_le_mul_of_nonneg_right hBy (Real.rpow_nonneg (by linarith) _)

/-- Region 4 (`y ≥ 6 √(N log N)`): split at `y / 2`; IBP on `[0, y/2]` dominates the tail. -/
private lemma fracKernel_nonneg_region4 {c : ℝ} (hc0 : 0 < c) (hc10 : c < 10) :
    ∃ N₄ : ℕ, 50 ≤ N₄ ∧ ∀ N : ℕ, N₄ ≤ N →
      ∀ y : ℝ, 6 * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ y →
        0 ≤ fracKernel N (c / (N : ℝ)) y := by
  have h2pow : Tendsto (fun N : ℕ => (N : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ N) atTop (𝓝 0) := by
    have hr0 : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos two_pos _
    have hr1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    simpa using tendsto_self_mul_const_pow_of_lt_one hr0.le hr1
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h2pow.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num)))
  refine ⟨max M 120, le_max_right M 120 |>.trans' (by norm_num), fun N hN y hy => ?_⟩
  have hMN : (N : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ N < 1 / 16 :=
    hM N ((le_max_left M 120).trans hN)
  have hN120 : 120 ≤ N := (le_max_right M 120).trans hN
  have hNr : (120 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN120
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 2 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos,
      show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    have h1 := exp_one_lt
    have h0 := Real.exp_pos 1
    nlinarith
  have hypos : 0 < y :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))) hy
  have hysq : 36 * (N : ℝ) * Real.log (N : ℝ) ≤ y ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hy 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    linarith
  set θ : ℝ := c / (N : ℝ)
  have hθ0 : 0 < θ := div_pos hc0 hNpos
  have hθ1 : θ < 1 / 12 := by simp only [θ]; rw [div_lt_iff₀ hNpos]; linarith
  have hsplit : fracKernel N θ y =
      (∫ x in (0 : ℝ)..(y / 2), (y - x) ^ (-θ) * gKernel N x) +
      (∫ x in (y / 2)..y, (y - x) ^ (-θ) * gKernel N x) := by
    have hi := intervalIntegrable_fracKernel N (by linarith : θ < 1) hypos.le
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (by
        rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ y / 2), uIcc_of_le hypos.le]
        exact Icc_subset_Icc_right (by linarith)))
      (hi.mono_set (by
        rw [uIcc_of_le (by linarith : y / 2 ≤ y), uIcc_of_le hypos.le]
        exact Icc_subset_Icc_left (by linarith)))).symm
  have hhead := fracKernel_region4_head hN120 hθ0 hθ1 hypos hlogN hysq
  have htail := fracKernel_region4_tail hN120 hMN hθ0 hθ1 hypos hlogN hysq
  rw [hsplit]
  have hrnn : 0 ≤ (y / 2) ^ (-θ) := Real.rpow_nonneg (by linarith) _
  linarith [(abs_le.mp htail).1]

/-- Combined global nonnegativity of `F_{N, c/N}(y)` for all `y > 0` and all `N ≥ N₀(c)`. -/
private lemma fracKernel_eventually_nonneg {c : ℝ} (hc0 : 0 < c) (hcL : c < limitConst) :
    ∃ N₀ : ℕ, 50 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ y : ℝ, 0 < y →
      0 ≤ fracKernel N (c / (N : ℝ)) y := by
  have hc10 : c < 10 := hcL.trans limitConst_lt_ten
  obtain ⟨N₂, hN₂50, h2⟩ := fracKernel_nonneg_region2 hc0 hcL
  obtain ⟨N₃, _, h3⟩ := fracKernel_nonneg_region3 hc0 hc10
  obtain ⟨N₄, _, h4⟩ := fracKernel_nonneg_region4 hc0 hc10
  refine ⟨max (max N₂ N₃) N₄, hN₂50.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun N hN y hy => ?_⟩
  have hN2 : N₂ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN3 : N₃ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN4 : N₄ ≤ N := (le_max_right _ _).trans hN
  by_cases h1 : y ≤ Real.pi
  · have hθ1 : c / (N : ℝ) < 1 := by
      have : (50 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hN₂50.trans hN2)
      rw [div_lt_one (by positivity)]; linarith
    exact fracKernel_nonneg_region1 (by omega) hθ1 hy h1
  · by_cases h48 : y ≤ 48
    · exact h2 N hN2 y ⟨by linarith, h48⟩
    · by_cases hmid : y ≤ 6 * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))
      · exact h3 N hN3 y (by linarith) hmid
      · exact h4 N hN4 y (by linarith)

/-! ### Section 6: Uniform two-sided bounds on `fractionalExcess` and main theorems -/

private lemma tsum_tail_inv_pow_le {n : ℕ} (hn : 1 ≤ n) :
    ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 2) ^ (2 * n + 1) ≤ (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
  have hsum : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2) ^ (2 * n + 1)) := by
    have h0 : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ (2 * n + 1)) :=
      Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * n + 1)
    exact ((summable_nat_add_iff 2).mpr h0).congr fun j => by push_cast; rfl
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add]
  have hshift : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 3) ^ (2 * n + 1)) := by
    exact ((summable_nat_add_iff 1).mpr hsum).congr fun j => by push_cast; ring
  have hterm : ∀ j : ℕ, (1 : ℝ) / ((j : ℝ) + 3) ^ (2 * n + 1) ≤
      (1 / (2 * (n : ℝ))) *
        (1 / ((j : ℝ) + 2) ^ (2 * n) - 1 / ((j : ℝ) + 3) ^ (2 * n)) := by
    intro j
    set a : ℝ := (j : ℝ) + 2
    have ha : 0 < a := by positivity
    have hftc : (a + 1) ^ (-(2 * (n : ℝ) + 1)) ≤
        ∫ u in a..(a + 1), u ^ (-(2 * (n : ℝ) + 1)) := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ a + 1)
        (intervalIntegrable_const (c := (a + 1) ^ (-(2 * (n : ℝ) + 1))))
        ((continuousOn_id.rpow_const fun u hu => by
          rw [uIcc_of_le (by linarith)] at hu
          exact Or.inl (ne_of_gt (lt_of_lt_of_le ha hu.1))).intervalIntegrable)
        fun u hu => Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha hu.1) hu.2
          (show -(2 * (n : ℝ) + 1) ≤ 0 by
            have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
      simpa using hm
    have hv : ∫ u in a..(a + 1), u ^ (-(2 * (n : ℝ) + 1)) =
        (1 / (2 * (n : ℝ))) * (1 / a ^ (2 * n) - 1 / (a + 1) ^ (2 * n)) := by
      have hne : (2 * (n : ℝ)) ≠ 0 := by positivity
      rw [integral_rpow (Or.inr ⟨by
          have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith,
        notMem_uIcc_of_lt ha (by linarith)⟩)]
      have he : -(2 * (n : ℝ) + 1) + 1 = -((2 * n : ℕ) : ℝ) := by push_cast; ring
      rw [he, Real.rpow_neg (by positivity), Real.rpow_neg ha.le,
        Real.rpow_natCast, Real.rpow_natCast]
      have : -((2 * n : ℕ) : ℝ) = -(2 * (n : ℝ)) := by push_cast; ring
      rw [this]; field_simp; ring
    have hl : (a + 1) ^ (-(2 * (n : ℝ) + 1)) = 1 / ((j : ℝ) + 3) ^ (2 * n + 1) := by
      rw [show -(2 * (n : ℝ) + 1) = -((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (by positivity), Real.rpow_natCast, one_div,
        show a + 1 = (j : ℝ) + 3 by simp [a]; ring]
    have ha3 : a + 1 = (j : ℝ) + 3 := by simp only [a]; ring
    rw [hl, hv, ha3] at hftc
    exact hftc
  have htel : ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 3) ^ (2 * n + 1) ≤ 1 / (2 : ℝ) ^ (2 * n + 1) := by
    have hle : ∀ K : ℕ, ∑ j ∈ Finset.range K, (1 : ℝ) / ((j : ℝ) + 3) ^ (2 * n + 1) ≤
        1 / (2 : ℝ) ^ (2 * n + 1) := by
      intro K
      have h1 : ∑ j ∈ Finset.range K, (1 : ℝ) / ((j : ℝ) + 3) ^ (2 * n + 1) ≤
          (1 / (2 * (n : ℝ))) * ∑ j ∈ Finset.range K,
            (1 / ((j : ℝ) + 2) ^ (2 * n) - 1 / ((j : ℝ) + 3) ^ (2 * n)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => hterm j
      have h2 : ∑ j ∈ Finset.range K,
          (1 / ((j : ℝ) + 2) ^ (2 * n) - 1 / ((j : ℝ) + 3) ^ (2 * n)) =
          1 / (2 : ℝ) ^ (2 * n) - 1 / ((K : ℝ) + 2) ^ (2 * n) := by
        have := Finset.sum_range_sub' (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2) ^ (2 * n)) K
        simpa [add_assoc, show (1 : ℝ) + 2 = 3 by norm_num] using this
      rw [h2] at h1
      have hnn : (0 : ℝ) ≤ 1 / ((K : ℝ) + 2) ^ (2 * n) := by positivity
      have hn1 : (2 : ℝ) ≤ 2 * (n : ℝ) := by
        have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc ∑ j ∈ Finset.range K, (1 : ℝ) / ((j : ℝ) + 3) ^ (2 * n + 1)
          ≤ (1 / (2 * (n : ℝ))) * (1 / (2 : ℝ) ^ (2 * n)) :=
            h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        _ ≤ (1 / 2) * (1 / (2 : ℝ) ^ (2 * n)) := by gcongr
        _ = 1 / (2 : ℝ) ^ (2 * n + 1) := by rw [pow_succ]; ring
    exact hshift.tsum_le_of_sum_range_le hle
  have hrew : (∑' j : ℕ, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 2) ^ (2 * n + 1)) =
      ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 3) ^ (2 * n + 1) := by
    congr 1; ext j; push_cast; ring
  have h2pow : 1 / (2 : ℝ) ^ (2 * n + 1) + 1 / (2 : ℝ) ^ (2 * n + 1) =
      (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
    have h1 : 1 / (2 : ℝ) ^ (2 * n + 1) + 1 / (2 : ℝ) ^ (2 * n + 1) =
        1 / (2 : ℝ) ^ (2 * n) := by rw [pow_succ]; field_simp; ring
    rw [h1, one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]; push_cast; rfl
  rw [hrew]
  linarith

/-- Uniform negative-density certificate at `t₀ = 4 π^2 / (2n + m)` for every `c > 2 π^2 / J`,
holding simultaneously for all `m : ℕ` (yielding both the fixed-`m` and uniform-in-`m` limits). -/
private lemma psiDensity_neg_uniform {c : ℝ} (hcL : limitConst < c) :
    ∃ (N₁ : ℕ) (K : ℝ), 1 ≤ N₁ ∧ 0 < K ∧ ∀ n : ℕ, N₁ ≤ n → ∀ m : ℕ,
      let θ : ℝ := max (c / (2 * (n : ℝ) + (m : ℝ))) (K * (2 : ℝ) ^ (-(2 * (n : ℝ))))
      0 < θ ∧ θ < 1 / 4 ∧
        ¬ CompletelyMonotone (fun x => x ^ (2 * (n : ℝ) + (m : ℝ) - 2 + θ) *
          ((-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x)) := by
  obtain ⟨C₀, hC₀, happrox⟩ := fracKernel_uniform_approx
  have hc0 : 0 < c := limitConst_pos.trans hcL
  have hgap : 0 < (c - limitConst) * krasniqiJ :=
    mul_pos (sub_pos.mpr hcL) krasniqiJ_pos
  set K : ℝ := 20 * c / ((c - limitConst) * krasniqiJ)
  have hK : 0 < K := div_pos (by positivity) hgap
  set δ : ℝ := min (1 / 8 : ℝ)
    ((c - limitConst) * krasniqiJ / (2 * c * C₀ * (1 + 1 / c ^ 2)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hgap (by positivity))
  have h2t : Tendsto (fun n : ℕ => K * (2 : ℝ) ^ (-(2 * (n : ℝ)))) atTop (𝓝 0) := by
    have h : (fun n : ℕ => K * (2 : ℝ) ^ (-(2 * (n : ℝ)))) =
        fun n : ℕ => K * (1 / 4 : ℝ) ^ n := by
      ext n
      rw [show -(2 * (n : ℝ)) = (-2 : ℝ) * (n : ℝ) by ring, Real.rpow_mul zero_le_two,
        Real.rpow_natCast]
      norm_num
    rw [h]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)).const_mul K
  have hev : ∀ᶠ n : ℕ in atTop, 50 ≤ n ∧ c / (2 * (n : ℝ)) < δ ∧
      K * (2 : ℝ) ^ (-(2 * (n : ℝ))) < δ :=
    (eventually_ge_atTop 50).and
      (((tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).eventually (gt_mem_nhds hδ)).and
        (h2t.eventually (gt_mem_nhds hδ)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  refine ⟨max N₁ 50, K, (le_max_right N₁ 50).trans' (by omega), hK, fun n hn m => ?_⟩
  obtain ⟨hn50, hcδ, hKδ⟩ := hN₁ n ((le_max_left N₁ 50).trans hn)
  set N : ℕ := 2 * n + m
  have hNcast : (N : ℝ) = 2 * (n : ℝ) + (m : ℝ) := by simp [N]
  have hNpos : (0 : ℝ) < (N : ℝ) := by rw [hNcast]; positivity
  set θ : ℝ := max (c / (2 * (n : ℝ) + (m : ℝ))) (K * (2 : ℝ) ^ (-(2 * (n : ℝ))))
  have hθ0 : 0 < θ := lt_of_lt_of_le (div_pos hc0 (by linarith)) (le_max_left _ _)
  have hθδ : θ < δ := max_lt
    ((div_le_div_of_nonneg_left hc0.le (by positivity)
      (le_add_of_nonneg_right (Nat.cast_nonneg m))).trans_lt hcδ)
    hKδ
  have hθ14 : θ < 1 / 4 := hθδ.trans (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  refine ⟨hθ0, hθ14, ?_⟩
  have hF_neg : fracKernel N θ (2 * Real.pi) ≤ -10 * (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
    have hap := (abs_le.mp (happrox N (by omega) θ hθ0 hθ14 (2 * Real.pi)
      (by positivity) (by linarith [Real.pi_lt_d2]))).2
    have hcos : 1 - Real.cos (2 * Real.pi) = 0 := by simp [Real.cos_two_pi]
    have hA : termA (2 * Real.pi) = 2 * Real.pi ^ 2 := by
      simpa using termA_two_mul_pi 1
    have hB : termB (2 * Real.pi) = krasniqiJ := by
      simpa [krasniqiJm_one] using termB_two_mul_pi (k := 1) le_rfl
    rw [hcos, zero_add, hA, hB] at hap
    have hLJ : 2 * Real.pi ^ 2 = limitConst * krasniqiJ :=
      (div_mul_cancel₀ _ krasniqiJ_pos.ne').symm
    have hcN : c / (N : ℝ) ≤ θ := by rw [hNcast]; exact le_max_left _ _
    have h1N : 1 / (N : ℝ) ≤ θ / c := by
      rw [div_le_div_iff₀ hNpos hc0, one_mul]
      exact (div_le_iff₀ hNpos).mp hcN
    have h1N2 : 1 / (N : ℝ) ^ 2 ≤ θ ^ 2 / c ^ 2 := by
      simpa [div_pow] using pow_le_pow_left₀ (by positivity) h1N 2
    have hmain : 2 * Real.pi ^ 2 / (N : ℝ) - θ * krasniqiJ ≤
        -((c - limitConst) * krasniqiJ / c) * θ := by
      rw [hLJ, mul_div_right_comm]
      have : limitConst / (N : ℝ) ≤ limitConst * (θ / c) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left h1N limitConst_pos.le
      have h1 := mul_le_mul_of_nonneg_right this krasniqiJ_pos.le
      have heq : limitConst * (θ / c) * krasniqiJ - θ * krasniqiJ =
          -((c - limitConst) * krasniqiJ / c) * θ := by field_simp; ring
      linarith
    have herr : C₀ * (1 / (N : ℝ) ^ 2 + θ ^ 2) ≤
        ((c - limitConst) * krasniqiJ / (2 * c)) * θ := by
      have hδ2 : θ ≤ (c - limitConst) * krasniqiJ / (2 * c * C₀ * (1 + 1 / c ^ 2)) :=
        hθδ.le.trans (min_le_right _ _)
      calc C₀ * (1 / (N : ℝ) ^ 2 + θ ^ 2)
          ≤ C₀ * (θ ^ 2 / c ^ 2 + θ ^ 2) := by gcongr
        _ = (C₀ * (1 + 1 / c ^ 2) * θ) * θ := by ring
        _ ≤ ((c - limitConst) * krasniqiJ / (2 * c)) * θ := by
            refine mul_le_mul_of_nonneg_right ?_ hθ0.le
            have hpos : 0 < C₀ * (1 + 1 / c ^ 2) := by positivity
            calc C₀ * (1 + 1 / c ^ 2) * θ
                ≤ C₀ * (1 + 1 / c ^ 2) *
                    ((c - limitConst) * krasniqiJ / (2 * c * C₀ * (1 + 1 / c ^ 2))) :=
                  mul_le_mul_of_nonneg_left hδ2 hpos.le
              _ = (c - limitConst) * krasniqiJ / (2 * c) := by
                  have hne1 : C₀ ≠ 0 := hC₀.ne'
                  have hne2 : 1 + 1 / c ^ 2 ≠ 0 := by positivity
                  have hne3 : c ≠ 0 := hc0.ne'
                  field_simp
    have hKθ : K * (2 : ℝ) ^ (-(2 * (n : ℝ))) ≤ θ := le_max_right _ _
    have hhalf : ((c - limitConst) * krasniqiJ / (2 * c)) * θ ≥
        10 * (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
      calc ((c - limitConst) * krasniqiJ / (2 * c)) * θ
          ≥ ((c - limitConst) * krasniqiJ / (2 * c)) * (K * (2 : ℝ) ^ (-(2 * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left hKθ (div_nonneg hgap.le (by positivity))
        _ = 10 * (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
            simp only [K]
            have hne1 : c - limitConst ≠ 0 := (sub_pos.mpr hcL).ne'
            have hne2 : krasniqiJ ≠ 0 := krasniqiJ_pos.ne'
            have hne3 : c ≠ 0 := hc0.ne'
            field_simp; ring
    have hcomb : -((c - limitConst) * krasniqiJ / c) * θ +
        ((c - limitConst) * krasniqiJ / (2 * c)) * θ =
        -(((c - limitConst) * krasniqiJ / (2 * c)) * θ) := by ring
    linarith
  set t₀ : ℝ := 4 * Real.pi ^ 2 / (N : ℝ)
  have ht₀ : 0 < t₀ := by positivity
  have hpsi_neg : psiDensity n m θ t₀ < 0 := by
    unfold psiDensity
    have hpref : 0 < 2 * ((2 * n + m - 1)! : ℝ) * ((2 * n + m : ℕ) : ℝ) ^ (θ - 1) /
        Real.Gamma (1 - θ) := by
      have hg : 0 < Real.Gamma (1 - θ) := Real.Gamma_pos_of_pos (by linarith)
      exact div_pos (mul_pos (mul_pos two_pos (by positivity))
        (Real.rpow_pos_of_pos hNpos _)) hg
    refine mul_neg_of_pos_of_neg hpref ?_
    have hs := summable_psiDensity (by omega : 1 ≤ n) m hθ0 (by linarith) ht₀.le
    rw [hs.tsum_eq_zero_add]
    have harg : ∀ j : ℕ, (N : ℝ) * t₀ / twoPiMul j = 2 * Real.pi / ((j : ℝ) + 1) := by
      intro j
      simp only [t₀, twoPiMul]
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hj : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    change twoPiMul 0 ^ (-(2 * (n : ℝ) + θ)) * fracKernel N θ ((N : ℝ) * t₀ / twoPiMul 0) +
      ∑' j : ℕ, twoPiMul (j + 1) ^ (-(2 * (n : ℝ) + θ)) *
        fracKernel N θ ((N : ℝ) * t₀ / twoPiMul (j + 1)) < 0
    have h0arg : (N : ℝ) * t₀ / twoPiMul 0 = 2 * Real.pi := by
      rw [harg 0]; simp
    have hc0_eq : twoPiMul 0 = 2 * Real.pi := by simp [twoPiMul]
    have htail_bd : |∑' j : ℕ, twoPiMul (j + 1) ^ (-(2 * (n : ℝ) + θ)) *
        fracKernel N θ ((N : ℝ) * t₀ / twoPiMul (j + 1))| ≤
        (2 * Real.pi) ^ (-(2 * (n : ℝ) + θ)) * (9 * (2 : ℝ) ^ (-(2 * (n : ℝ)))) := by
      have hst : Summable (fun j : ℕ => twoPiMul (j + 1) ^ (-(2 * (n : ℝ) + θ)) *
          fracKernel N θ ((N : ℝ) * t₀ / twoPiMul (j + 1))) := (summable_nat_add_iff 1).mpr hs
      have hdom : Summable (fun j : ℕ => (2 * Real.pi) ^ (-(2 * (n : ℝ) + θ)) *
          (9 * (1 / ((j : ℝ) + 2) ^ (2 * n + 1)))) := by
        have h0 : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ (2 * n + 1)) :=
          Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * n + 1)
        have h2s : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2) ^ (2 * n + 1)) :=
          ((summable_nat_add_iff 2).mpr h0).congr fun j => by push_cast; rfl
        exact (h2s.mul_left 9).mul_left _
      calc |∑' j : ℕ, _|
          ≤ ∑' j : ℕ, ‖twoPiMul (j + 1) ^ (-(2 * (n : ℝ) + θ)) *
              fracKernel N θ ((N : ℝ) * t₀ / twoPiMul (j + 1))‖ :=
            norm_tsum_le_tsum_norm hst.norm
        _ ≤ ∑' j : ℕ, (2 * Real.pi) ^ (-(2 * (n : ℝ) + θ)) *
              (9 * (1 / ((j : ℝ) + 2) ^ (2 * n + 1))) := by
            refine hst.norm.tsum_le_tsum (fun j => ?_) hdom
            have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
            have hcj : twoPiMul (j + 1) = (2 * Real.pi) * ((j : ℝ) + 2) := by
              simp only [twoPiMul]; push_cast; ring
            have ha : (N : ℝ) * t₀ / twoPiMul (j + 1) = 2 * Real.pi / ((j : ℝ) + 2) := by
              rw [harg (j + 1)]; push_cast; ring
            rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (twoPiMul_pos _).le _),
              Real.norm_eq_abs, ha, hcj, Real.mul_rpow (by positivity) hj2.le, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
            refine (mul_le_mul_of_nonneg_left
              (abs_fracKernel_le N (by linarith) (by positivity))
              (Real.rpow_nonneg hj2.le _)).trans ?_
            rw [Real.div_rpow (by positivity) hj2.le, div_eq_mul_inv ((2 * Real.pi) ^ _),
              ← Real.rpow_neg hj2.le]
            have hjp : ((j : ℝ) + 2) ^ (-(2 * (n : ℝ) + θ)) * ((j : ℝ) + 2) ^ (-(1 - θ)) =
                1 / ((j : ℝ) + 2) ^ (2 * n + 1) := by
              rw [← Real.rpow_add hj2,
                show -(2 * (n : ℝ) + θ) + -(1 - θ) = -((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_neg hj2.le, Real.rpow_natCast, one_div]
            have h9 : (2 * Real.pi) ^ (1 - θ) / (1 - θ) ≤ 9 := by
              have h1 : (2 * Real.pi) ^ (1 - θ) ≤ 2 * Real.pi := by
                simpa using Real.rpow_le_rpow_of_exponent_le
                  (by linarith [Real.pi_gt_d2] : 1 ≤ 2 * Real.pi) (by linarith : 1 - θ ≤ 1)
              rw [div_le_iff₀ (by linarith)]
              linarith [Real.pi_lt_d2]
            calc ((j : ℝ) + 2) ^ (-(2 * (n : ℝ) + θ)) *
                  (((2 * Real.pi) ^ (1 - θ) * ((j : ℝ) + 2) ^ (-(1 - θ))) / (1 - θ))
                = ((2 * Real.pi) ^ (1 - θ) / (1 - θ)) * (1 / ((j : ℝ) + 2) ^ (2 * n + 1)) := by
                    rw [← hjp]; ring
              _ ≤ 9 * (1 / ((j : ℝ) + 2) ^ (2 * n + 1)) :=
                  mul_le_mul_of_nonneg_right h9 (by positivity)
        _ = (2 * Real.pi) ^ (-(2 * (n : ℝ) + θ)) *
              (9 * ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 2) ^ (2 * n + 1)) := by
            rw [tsum_mul_left, tsum_mul_left]
        _ ≤ (2 * Real.pi) ^ (-(2 * (n : ℝ) + θ)) * (9 * (2 : ℝ) ^ (-(2 * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (tsum_tail_inv_pow_le (by omega)) (by norm_num))
              (Real.rpow_nonneg (by positivity) _)
    rw [h0arg, hc0_eq]
    have hfac : 0 < (2 * Real.pi) ^ (-(2 * (n : ℝ) + θ)) := Real.rpow_pos_of_pos (by positivity) _
    have h0le := mul_le_mul_of_nonneg_left hF_neg hfac.le
    have h2pos : 0 < (2 : ℝ) ^ (-(2 * (n : ℝ))) := Real.rpow_pos_of_pos two_pos _
    have htle := (abs_le.mp htail_bd).2
    nlinarith
  obtain ⟨M, hM0, hMlin⟩ := psiDensity_linear_bound (by omega : 1 ≤ n) m hθ0 (by linarith)
  exact not_completelyMonotone_of_neg_density
    (continuousOn_psiDensity (by omega) m hθ0 (by linarith)) hM0 hMlin
    (fun x hx => rpow_mul_deriv_remainder_eq_laplace (show 1 ≤ n by omega) m hθ0
      (by linarith) hx)
    ht₀ hpsi_neg

/-- Master uniform two-sided asymptotic sandwich for `fractionalExcess n m`, holding
simultaneously for all derivative orders `m : ℕ`. -/
private lemma fractionalExcess_uniform_bounds {c₁ c₂ : ℝ}
    (hc₁0 : 0 < c₁) (hc₁L : c₁ < limitConst) (hc₂L : limitConst < c₂) :
    ∃ (N_all : ℕ) (K : ℝ), 2 ≤ N_all ∧ 0 < K ∧ ∀ n : ℕ, N_all ≤ n → ∀ m : ℕ,
      c₁ / (2 * (n : ℝ) + (m : ℝ)) ≤ fractionalExcess n m ∧
        fractionalExcess n m ≤
          max (c₂ / (2 * (n : ℝ) + (m : ℝ))) (K * (2 : ℝ) ^ (-(2 * (n : ℝ)))) := by
  obtain ⟨N₀, hN₀50, hpos⟩ := fracKernel_eventually_nonneg hc₁0 hc₁L
  obtain ⟨N₁, K, _, hK, hneg⟩ := psiDensity_neg_uniform hc₂L
  refine ⟨max N₀ N₁, K, by omega, hK, fun n hn m => ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ n := (le_max_right _ _).trans hn
  set N : ℕ := 2 * n + m
  have hNcast : (N : ℝ) = 2 * (n : ℝ) + (m : ℝ) := by simp [N]
  have hNN0 : N₀ ≤ N := by omega
  have hNge : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 100 ≤ N by omega)
  obtain ⟨hθu0, hθu14, hnot_cm⟩ := hneg n hn1 m
  set θu : ℝ := max (c₂ / (2 * (n : ℝ) + (m : ℝ))) (K * (2 : ℝ) ^ (-(2 * (n : ℝ))))
  have hf0 := completelyMonotone_deriv_remainder n m
  have hub : fractionalExcess n m ≤ θu := by
    unfold fractionalExcess
    have hle := degreeCM_le_of_not_cm hf0
      (show 0 ≤ 2 * (n : ℝ) + (m : ℝ) - 2 + θu by linarith [hNcast]) hnot_cm
    linarith
  set θl : ℝ := c₁ / (N : ℝ)
  have hθl0 : 0 < θl := div_pos hc₁0 (by linarith)
  have hθl1 : θl < 1 := by
    simp only [θl]; rw [div_lt_one (by linarith)]
    linarith [hc₁L.trans limitConst_lt_ten]
  have hcm_l : CompletelyMonotone (fun x => x ^ (2 * (n : ℝ) + (m : ℝ) - 2 + θl) *
      ((-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x)) := by
    obtain ⟨M, hM0, hMlin⟩ := psiDensity_linear_bound (by omega : 1 ≤ n) m hθl0 hθl1
    have hlb : LaplaceBound (psiDensity n m θl) :=
      laplaceBound_of_le_pow
        ((continuousOn_psiDensity (by omega) m hθl0 hθl1).aestronglyMeasurable measurableSet_Ioi)
        (p := 1) hM0 fun t ht => by simpa using hMlin t ht
    refine completelyMonotone_of_eqOn_laplace hlb (fun t ht => ?_)
      (fun x hx => rpow_mul_deriv_remainder_eq_laplace (by omega) m hθl0 hθl1 hx)
    unfold psiDensity
    have hpref : 0 ≤ 2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θl - 1) / Real.Gamma (1 - θl) :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity))
        (Real.rpow_nonneg (by linarith) _)) (Real.Gamma_pos_of_pos (by linarith)).le
    exact mul_nonneg hpref (tsum_nonneg fun j => mul_nonneg
      (Real.rpow_nonneg (twoPiMul_pos j).le _)
      (hpos N hNN0 _ (div_pos (mul_pos (by linarith) ht) (twoPiMul_pos j))))
  have hlb_ex : c₁ / (2 * (n : ℝ) + (m : ℝ)) ≤ fractionalExcess n m := by
    unfold fractionalExcess
    have hge := degreeCM_ge_of_cm hf0
      (show 0 ≤ 2 * (n : ℝ) + (m : ℝ) - 2 + θl by linarith [hNcast]) hcm_l hnot_cm
    simp only [θl, hNcast] at hge
    linarith
  exact ⟨hlb_ex, hub⟩

/-- **Exact universal limit of the scaled fractional Stirling remainder degree**
(resolving Valmir Krasniqi, `arXiv:2610.33699v1`, Section 6, second open question, together
with the explicit identification of the limit): for every fixed derivative order `m : ℕ`,
`lim_{n → ∞} (2n - 1) δ_{n,m} = 2 π^2 / J`, independent of `m`, where
`J = ∫_0^{2π} (1 - cos w) / w dw`. -/
theorem arxiv_2610_33699 (m : ℕ) :
    Tendsto (fun n : ℕ => (2 * (n : ℝ) - 1) * fractionalExcess n m)
      atTop (𝓝 limitConst) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (ε / 2) (limitConst / 2)
  have hη : 0 < η := lt_min (half_pos hε) (half_pos limitConst_pos)
  set c₁ : ℝ := limitConst - η
  set c₂ : ℝ := limitConst + η
  obtain ⟨N_all, K, hN2, hK, hbd⟩ := fractionalExcess_uniform_bounds (c₁ := c₁) (c₂ := c₂)
    (show 0 < c₁ by dsimp only [c₁]; have := min_le_right (ε / 2) (limitConst / 2); linarith)
    (by dsimp only [c₁]; linarith) (by dsimp only [c₂]; linarith)
  have hrat : Tendsto (fun n : ℕ => (2 * (n : ℝ) - 1) / (2 * (n : ℝ) + (m : ℝ)))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (2 - 1 / (n : ℝ)) / (2 + (m : ℝ) / (n : ℝ)))
        atTop (𝓝 ((2 - 0) / (2 + 0))) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
        (by norm_num)
    rw [sub_zero, add_zero, div_self two_ne_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hlo_t : Tendsto (fun n : ℕ => c₁ * ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + (m : ℝ))))
      atTop (𝓝 c₁) := by simpa using hrat.const_mul c₁
  have hhi1_t : Tendsto (fun n : ℕ => c₂ * ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + (m : ℝ))))
      atTop (𝓝 c₂) := by simpa using hrat.const_mul c₂
  have hhi2_t : Tendsto (fun n : ℕ => (2 * (n : ℝ) - 1) * (K * (2 : ℝ) ^ (-(2 * (n : ℝ)))))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ => 2 * K * ((n : ℝ) * (1 / 4 : ℝ) ^ n)) atTop (𝓝 0) := by
      simpa using (tendsto_self_mul_const_pow_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (2 * K)
    refine squeeze_zero' ?_ ?_ hsub
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact mul_nonneg (by linarith) (mul_nonneg hK.le (Real.rpow_nonneg zero_le_two _))
    · filter_upwards [eventually_ge_atTop 1] with n _
      have h4 : (2 : ℝ) ^ (-(2 * (n : ℝ))) = (1 / 4 : ℝ) ^ n := by
        rw [show -(2 * (n : ℝ)) = (-2 : ℝ) * (n : ℝ) by ring, Real.rpow_mul zero_le_two,
          Real.rpow_natCast]; norm_num
      rw [h4]
      have : 0 ≤ K * (1 / 4 : ℝ) ^ n := by positivity
      nlinarith
  have hηε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hev := (eventually_ge_atTop N_all).and
    ((hlo_t.eventually (lt_mem_nhds (show limitConst - ε < c₁ by simp [c₁]; linarith))).and
      ((hhi1_t.eventually (gt_mem_nhds (show c₂ < limitConst + ε by simp [c₂]; linarith))).and
        (hhi2_t.eventually (gt_mem_nhds (show 0 < limitConst + ε by linarith [limitConst_pos])))))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨hnN, hlo, hhi1, hhi2⟩ := hM n hn
  obtain ⟨hl, hu⟩ := hbd n hnN m
  have h2n1 : 0 < 2 * (n : ℝ) - 1 := by
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hN2.trans hnN)
    linarith
  have hge : limitConst - ε < (2 * (n : ℝ) - 1) * fractionalExcess n m :=
    hlo.trans_le ((by ring : c₁ * ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + (m : ℝ))) =
      (2 * (n : ℝ) - 1) * (c₁ / (2 * (n : ℝ) + (m : ℝ)))) ▸
      mul_le_mul_of_nonneg_left hl h2n1.le)
  have hle : (2 * (n : ℝ) - 1) * fractionalExcess n m < limitConst + ε := by
    refine (mul_le_mul_of_nonneg_left hu h2n1.le).trans_lt ?_
    rw [mul_max_of_nonneg _ _ h2n1.le]
    refine max_lt ?_ hhi2
    rwa [show (2 * (n : ℝ) - 1) * (c₂ / (2 * (n : ℝ) + (m : ℝ))) =
      c₂ * ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + (m : ℝ))) by ring]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Sharp uniform asymptotic constant across all derivative orders `m ≥ 0`**
(resolving Valmir Krasniqi, `arXiv:2610.33699v1`, Section 6, third open question):
`lim_{n → ∞} (2n - 1) sup_{m ≥ 0} δ_{n,m} = 2 π^2 / J`. -/
theorem arxiv_2610_33699_uniform :
    Tendsto (fun n : ℕ => (2 * (n : ℝ) - 1) * ⨆ m : ℕ, fractionalExcess n m)
      atTop (𝓝 limitConst) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (ε / 2) (limitConst / 2)
  have hη : 0 < η := lt_min (half_pos hε) (half_pos limitConst_pos)
  set c₁ : ℝ := limitConst - η
  set c₂ : ℝ := limitConst + η
  have hc₂0 : 0 < c₂ := by simp [c₂]; linarith [limitConst_pos]
  obtain ⟨N_all, K, hN2, hK, hbd⟩ := fractionalExcess_uniform_bounds (c₁ := c₁) (c₂ := c₂)
    (show 0 < c₁ by dsimp only [c₁]; have := min_le_right (ε / 2) (limitConst / 2); linarith)
    (by dsimp only [c₁]; linarith) (by dsimp only [c₂]; linarith)
  have hrat : Tendsto (fun n : ℕ => (2 * (n : ℝ) - 1) / (2 * (n : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 - 1 / (2 * (n : ℝ))) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hlo_t : Tendsto (fun n : ℕ => c₁ * ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))))
      atTop (𝓝 c₁) := by simpa using hrat.const_mul c₁
  have hhi1_t : Tendsto (fun n : ℕ => c₂ * ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))))
      atTop (𝓝 c₂) := by simpa using hrat.const_mul c₂
  have hhi2_t : Tendsto (fun n : ℕ => (2 * (n : ℝ) - 1) * (K * (2 : ℝ) ^ (-(2 * (n : ℝ)))))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ => 2 * K * ((n : ℝ) * (1 / 4 : ℝ) ^ n)) atTop (𝓝 0) := by
      simpa using (tendsto_self_mul_const_pow_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (2 * K)
    refine squeeze_zero' ?_ ?_ hsub
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact mul_nonneg (by linarith) (mul_nonneg hK.le (Real.rpow_nonneg zero_le_two _))
    · filter_upwards [eventually_ge_atTop 1] with n _
      have h4 : (2 : ℝ) ^ (-(2 * (n : ℝ))) = (1 / 4 : ℝ) ^ n := by
        rw [show -(2 * (n : ℝ)) = (-2 : ℝ) * (n : ℝ) by ring, Real.rpow_mul zero_le_two,
          Real.rpow_natCast]; norm_num
      rw [h4]
      have : 0 ≤ K * (1 / 4 : ℝ) ^ n := by positivity
      nlinarith
  have hηε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hev := (eventually_ge_atTop N_all).and
    ((hlo_t.eventually (lt_mem_nhds (show limitConst - ε < c₁ by simp [c₁]; linarith))).and
      ((hhi1_t.eventually (gt_mem_nhds (show c₂ < limitConst + ε by simp [c₂]; linarith))).and
        (hhi2_t.eventually (gt_mem_nhds (show 0 < limitConst + ε by linarith [limitConst_pos])))))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨hnN, hlo, hhi1, hhi2⟩ := hM n hn
  have hn_pos : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hN2.trans hnN)
  have h2n1 : 0 < 2 * (n : ℝ) - 1 := by linarith
  set U : ℝ := max (c₂ / (2 * (n : ℝ))) (K * (2 : ℝ) ^ (-(2 * (n : ℝ))))
  have hU : ∀ m : ℕ, fractionalExcess n m ≤ U := fun m =>
    (hbd n hnN m).2.trans (max_le_max_right _
      (div_le_div_of_nonneg_left hc₂0.le (by linarith)
        (le_add_of_nonneg_right (Nat.cast_nonneg m))))
  have hsup_le : (⨆ m : ℕ, fractionalExcess n m) ≤ U := ciSup_le hU
  have hsup_ge : c₁ / (2 * (n : ℝ)) ≤ ⨆ m : ℕ, fractionalExcess n m := by
    have h0 : c₁ / (2 * (n : ℝ)) ≤ fractionalExcess n 0 := by simpa using (hbd n hnN 0).1
    exact h0.trans (le_ciSup ⟨U, by rintro _ ⟨m, rfl⟩; exact hU m⟩ 0)
  have hge : limitConst - ε < (2 * (n : ℝ) - 1) * ⨆ m : ℕ, fractionalExcess n m :=
    hlo.trans_le ((by ring : c₁ * ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) =
      (2 * (n : ℝ) - 1) * (c₁ / (2 * (n : ℝ)))) ▸
      mul_le_mul_of_nonneg_left hsup_ge h2n1.le)
  have hle : (2 * (n : ℝ) - 1) * (⨆ m : ℕ, fractionalExcess n m) < limitConst + ε := by
    refine (mul_le_mul_of_nonneg_left hsup_le h2n1.le).trans_lt ?_
    simp only [U, mul_max_of_nonneg _ _ h2n1.le]
    refine max_lt ?_ hhi2
    rwa [show (2 * (n : ℝ) - 1) * (c₂ / (2 * (n : ℝ))) =
      c₂ * ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) by ring]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end Arxiv261033699

/-- Affirmative resolution of the second open question in Section 6 of Valmir Krasniqi,
`arXiv:2610.33699v1` (2026): for every `m : ℕ`, `(2n - 1) * fractionalExcess n m` converges as
`n → ∞` (to the universal `m`-independent limit `2 * π ^ 2 / ∫ w in 0..2π, (1 - cos w) / w`). -/
theorem oma_root_main_arxiv_2610_33699 : type_of% @OMA.S_arxiv_2610_33699.main :=
  fun m => ⟨Arxiv261033699.limitConst, Arxiv261033699.arxiv_2610_33699 m⟩

-- ===== body B: proofs/arxiv-2610.33699.R1.H1.lean (vendored verbatim) =====

namespace StirlingFractionalThreshold

open Filter Set MeasureTheory OMA.S_arxiv_2610_33699
open scoped ContDiff Nat Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b56f7b7c224a079c0d7aa4a41e2985628bc5e8bb/proofs/arxiv-2610.33699.lean#L49-L256 (via LTS Wiki)
/-! ### Section 1: Parametric Laplace transforms, CM closure, and Post-Widder concentration -/

private noncomputable def laplace (phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), phi t * Real.exp (-x * t)

private noncomputable def laplacePow (phi : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (-t) ^ k * phi t * Real.exp (-x * t)

private def LaplaceBound (phi : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable phi (volume.restrict (Ioi (0 : ℝ))) ∧
    ∀ (k : ℕ) (a : ℝ), 0 < a →
      IntegrableOn (fun t : ℝ => t ^ k * ‖phi t‖ * Real.exp (-a * t)) (Ioi 0)

private lemma integral_pow_mul_exp_neg (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-a * t) = (k ! : ℝ) / a ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := a) (by positivity) ha
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-a * t) =
      ∫ t in Ioi (0 : ℝ), t ^ ((k : ℝ) + 1 - 1) * Real.exp (-(a * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [add_sub_cancel_right, Real.rpow_natCast (x := t), neg_mul]
  rw [hcongr, h, Real.Gamma_nat_eq_factorial, one_div, Real.inv_rpow ha.le,
    show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast, inv_mul_eq_div]

private lemma integrableOn_pow_mul_exp_neg (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-a * t)) (Ioi 0) := by
  by_contra h
  have h0 : ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-a * t) = 0 := integral_undef h
  rw [integral_pow_mul_exp_neg k ha] at h0
  have hpos : (0 : ℝ) < (k ! : ℝ) / a ^ (k + 1) := by positivity
  exact hpos.ne' h0

private lemma integrableOn_rpow_mul_exp_neg {s a : ℝ} (hs : -1 < s) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-a * t)) (Ioi 0) := by
  by_contra h
  have h0 : ∫ t in Ioi (0 : ℝ), t ^ s * Real.exp (-a * t) = 0 := integral_undef h
  have heq : ∫ t in Ioi (0 : ℝ), t ^ s * Real.exp (-a * t) =
      (1 / a) ^ (s + 1) * Real.Gamma (s + 1) := by
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) ha]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [add_sub_cancel_right, neg_mul]
  rw [heq] at h0
  have hpos : 0 < (1 / a) ^ (s + 1) * Real.Gamma (s + 1) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith))
  exact hpos.ne' h0

private lemma laplaceBound_of_le_pow {phi : ℝ → ℝ}
    (hm : AEStronglyMeasurable phi (volume.restrict (Ioi (0 : ℝ))))
    {C : ℝ} {p : ℕ} (_hC : 0 ≤ C) (hb : ∀ t : ℝ, 0 < t → |phi t| ≤ C * (1 + t ^ p)) :
    LaplaceBound phi := by
  refine ⟨hm, fun k a ha => ?_⟩
  have hdom : IntegrableOn
      (fun t : ℝ => C * (t ^ k * Real.exp (-a * t)) + C * (t ^ (k + p) * Real.exp (-a * t)))
      (Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg k ha).const_mul C).add
      ((integrableOn_pow_mul_exp_neg (k + p) ha).const_mul C)
  refine hdom.mono' ?_ ?_
  · exact (((measurable_id.pow_const k).aestronglyMeasurable.mul hm.norm).mul
      ((measurable_id.const_mul (-a)).exp.aestronglyMeasurable))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hnn : 0 ≤ t ^ k * ‖phi t‖ * Real.exp (-a * t) := by positivity
    rw [Real.norm_of_nonneg hnn, Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left (hb t ht0) (show 0 ≤ t ^ k from by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-a * t)).le
    calc t ^ k * |phi t| * Real.exp (-a * t)
        ≤ t ^ k * (C * (1 + t ^ p)) * Real.exp (-a * t) := h2
      _ = C * (t ^ k * Real.exp (-a * t)) + C * (t ^ (k + p) * Real.exp (-a * t)) := by
          rw [pow_add]; ring

private lemma integrableOn_laplacePow {phi : ℝ → ℝ} (hphi : LaplaceBound phi) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => (-t) ^ k * phi t * Real.exp (-x * t)) (Ioi 0) := by
  refine (hphi.2 k x hx).mono' ?_ ?_
  · exact (((measurable_id.neg.pow_const k).aestronglyMeasurable.mul hphi.1).mul
      ((measurable_id.const_mul (-x)).exp.aestronglyMeasurable))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma hasDerivAt_laplacePow {phi : ℝ → ℝ} (hphi : LaplaceBound phi) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (laplacePow phi k) (laplacePow phi (k + 1) x) x := by
  have hx2 : 0 < x / 2 := half_pos hx
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun y t => (-t) ^ k * phi t * Real.exp (-y * t))
    (F' := fun y t => (-t) ^ (k + 1) * phi t * Real.exp (-y * t))
    (x₀ := x) (s := Ioi (x / 2))
    (bound := fun t => t ^ (k + 1) * ‖phi t‖ * Real.exp (-(x / 2) * t))
    (Ioi_mem_nhds (by linarith)) ?_ (integrableOn_laplacePow hphi k hx)
    (integrableOn_laplacePow hphi (k + 1) hx).aestronglyMeasurable ?_ (hphi.2 (k + 1) _ hx2) ?_).2
  · exact Filter.Eventually.of_forall fun y =>
      (((measurable_id.neg.pow_const k).aestronglyMeasurable.mul hphi.1).mul
        ((measurable_id.const_mul (-y)).exp.aestronglyMeasurable))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) y (hy : x / 2 < y)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ y _
    have hd : HasDerivAt (fun z : ℝ => Real.exp (-z * t)) ((-t) * Real.exp (-y * t)) y :=
      (((hasDerivAt_neg y).mul_const t).exp).congr_deriv (by ring)
    refine (hd.const_mul ((-t) ^ k * phi t)).congr_deriv ?_
    rw [pow_succ]; ring

private lemma contDiffOn_laplacePow {phi : ℝ → ℝ} (hphi : LaplaceBound phi) :
    ∀ (n k : ℕ), ContDiffOn ℝ n (laplacePow phi k) (Ioi 0)
  | 0, k => contDiffOn_zero.mpr fun x (hx : 0 < x) =>
      (hasDerivAt_laplacePow hphi k hx).continuousAt.continuousWithinAt
  | n + 1, k => by
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x (hx : 0 < x) =>
        (hasDerivAt_laplacePow hphi k hx).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, ?_⟩
      exact (contDiffOn_laplacePow hphi n (k + 1)).congr fun x (hx : 0 < x) =>
        (hasDerivAt_laplacePow hphi k hx).deriv

private lemma contDiffOn_laplace {phi : ℝ → ℝ} (hphi : LaplaceBound phi) :
    ContDiffOn ℝ ∞ (laplace phi) (Ioi 0) := by
  have heq : laplace phi = laplacePow phi 0 := by ext x; simp [laplace, laplacePow]
  rw [heq, contDiffOn_infty]
  exact fun n => contDiffOn_laplacePow hphi n 0

private lemma iteratedDeriv_laplacePow {phi : ℝ → ℝ} (hphi : LaplaceBound phi) :
    ∀ (j k : ℕ) {x : ℝ}, 0 < x → iteratedDeriv j (laplacePow phi k) x = laplacePow phi (k + j) x
  | 0, k, _, _ => by simp
  | j + 1, k, x, hx => by
      rw [iteratedDeriv_succ']
      have hev : deriv (laplacePow phi k) =ᶠ[𝓝 x] laplacePow phi (k + 1) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy using (hasDerivAt_laplacePow hphi k hy).deriv
      rw [hev.iteratedDeriv_eq, iteratedDeriv_laplacePow hphi j (k + 1) hx, add_right_comm,
        add_assoc]

private lemma neg_one_pow_iteratedDeriv_laplace {phi : ℝ → ℝ} (hphi : LaplaceBound phi) (j : ℕ)
    {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ j * iteratedDeriv j (laplace phi) x =
      ∫ t in Ioi (0 : ℝ), t ^ j * phi t * Real.exp (-x * t) := by
  have heq : laplace phi = laplacePow phi 0 := by ext y; simp [laplace, laplacePow]
  rw [heq, iteratedDeriv_laplacePow hphi j 0 hx, zero_add, laplacePow, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have : (-1 : ℝ) ^ j * (-t) ^ j = t ^ j := by rw [← mul_pow]; ring_nf
  rw [← mul_assoc, ← mul_assoc, this]

private lemma completelyMonotone_of_eqOn_laplace {f phi : ℝ → ℝ} (hphi : LaplaceBound phi)
    (hnn : ∀ t : ℝ, 0 < t → 0 ≤ phi t) (heq : EqOn f (laplace phi) (Ioi 0)) :
    CompletelyMonotone f := by
  refine ⟨(contDiffOn_laplace hphi).congr heq, fun j x hx => ?_⟩
  have hev : f =ᶠ[𝓝 x] laplace phi := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using heq hy
  rw [hev.iteratedDeriv_eq, neg_one_pow_iteratedDeriv_laplace hphi j hx]
  refine setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => ?_
  exact mul_nonneg (mul_nonneg (pow_nonneg ht.le j) (hnn t ht)) (Real.exp_pos _).le

private lemma completelyMonotone_rpow_neg {α : ℝ} (hα : 0 < α) :
    CompletelyMonotone (fun x : ℝ => x ^ (-α)) := by
  refine ⟨contDiffOn_id.rpow_const_of_ne fun x (hx : 0 < x) => hx.ne', fun j => ?_⟩
  suffices h : ∀ (β : ℝ), 0 < β → ∀ x : ℝ, 0 < x →
      iteratedDeriv j (fun y : ℝ => y ^ (-β)) x =
        (-1 : ℝ) ^ j * (∏ i ∈ Finset.range j, (β + (i : ℝ))) * x ^ (-β - (j : ℝ)) by
    intro x hx
    rw [h α hα x hx, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    exact mul_nonneg (Finset.prod_nonneg fun i _ => by positivity) (Real.rpow_pos_of_pos hx _).le
  induction j with
  | zero => intro β _ x _; simp
  | succ j ih =>
      intro β hβ x hx
      rw [iteratedDeriv_succ']
      have hev : deriv (fun y : ℝ => y ^ (-β)) =ᶠ[𝓝 x] fun y : ℝ => (-β) * y ^ (-(β + 1)) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        simpa [neg_add_rev, sub_eq_add_neg, add_comm] using (Real.hasDerivAt_rpow_const
          (p := -β) (Or.inl hy.ne')).deriv
      rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field, ih (β + 1) (by linarith) x hx,
        Finset.prod_range_succ']
      push_cast
      have hsub : -(β + 1) - (j : ℝ) = -β - ((j : ℝ) + 1) := by ring
      have hprod : ∏ k ∈ Finset.range j, (β + 1 + (k : ℝ)) =
          ∏ k ∈ Finset.range j, (β + ((k : ℝ) + 1)) :=
        Finset.prod_congr rfl fun k _ => by ring
      rw [hsub, hprod, pow_succ]
      ring

private lemma completelyMonotone_mul {f g : ℝ → ℝ}
    (hf : CompletelyMonotone f) (hg : CompletelyMonotone g) :
    CompletelyMonotone (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun j x hx => ?_⟩
  have hfx : ContDiffAt ℝ j f x :=
    (hf.1.contDiffAt (Ioi_mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hgx : ContDiffAt ℝ j g x :=
    (hg.1.contDiffAt (Ioi_mem_nhds hx)).of_le (by exact_mod_cast le_top)
  rw [show (fun x => f x * g x) = f * g from rfl, iteratedDeriv_mul hfx hgx, Finset.mul_sum]
  refine Finset.sum_nonneg fun i hi => ?_
  have hij : i ≤ j := Finset.mem_range_succ_iff.mp hi
  have hsign : (-1 : ℝ) ^ j = (-1 : ℝ) ^ i * (-1 : ℝ) ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_of_le hij]
  have hrew : (-1 : ℝ) ^ j * ((j.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (j - i) g x) =
      (j.choose i : ℝ) * ((-1 : ℝ) ^ i * iteratedDeriv i f x) *
        ((-1 : ℝ) ^ (j - i) * iteratedDeriv (j - i) g x) := by
    rw [hsign]; ring
  rw [hrew]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf.2 i x hx)) (hg.2 (j - i) x hx)

private lemma completelyMonotone_congr {f g : ℝ → ℝ} (h : EqOn f g (Ioi 0))
    (hf : CompletelyMonotone f) : CompletelyMonotone g := by
  refine ⟨hf.1.congr h.symm, fun j x hx => ?_⟩
  have hev : g =ᶠ[𝓝 x] f := by filter_upwards [Ioi_mem_nhds hx] with y hy using (h hy).symm
  rw [hev.iteratedDeriv_eq]
  exact hf.2 j x hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b56f7b7c224a079c0d7aa4a41e2985628bc5e8bb/proofs/arxiv-2610.33699.lean#L284-L1688 (via LTS Wiki)
private lemma integrable_laplace_moment {g : ℝ → ℝ} (hg : LaplaceBound g)
    (k : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => t ^ k * g t * Real.exp (-x * t)) (Ioi 0) := by
  refine IntegrableOn.congr_fun ((integrableOn_laplacePow hg k hx).const_mul ((-1 : ℝ) ^ k))
    (fun t _ => ?_) measurableSet_Ioi
  have hsign : (-1 : ℝ) ^ k * (-t) ^ k = t ^ k := by rw [← mul_pow]; ring_nf
  rw [← mul_assoc, ← mul_assoc, hsign]

/-- Gamma moments of a density that is negative at the center are eventually negative. -/
private lemma eventually_negative_laplace_moment {Ψ : ℝ → ℝ}
    (hcont : ContinuousOn Ψ (Ioi 0)) {M : ℝ} (hM : 0 ≤ M)
    (hlin : ∀ t : ℝ, 0 < t → |Ψ t| ≤ M * (1 + t))
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hneg : Ψ t₀ < 0) :
    ∀ᶠ k : ℕ in atTop,
      (∫ t in Ioi (0 : ℝ), t ^ k * Ψ t * Real.exp (-((k : ℝ) / t₀) * t)) < 0 := by
  have hΨ : LaplaceBound Ψ :=
    laplaceBound_of_le_pow (hcont.aestronglyMeasurable measurableSet_Ioi) (p := 1) hM fun t ht => by
      simpa using hlin t ht
  set η : ℝ := -Ψ t₀ / 2
  have hη : 0 < η := by simp only [η]; linarith
  have hnhds : Ψ ⁻¹' Iio (-η) ∈ 𝓝 t₀ :=
    (hcont.continuousAt (Ioi_mem_nhds ht₀)).preimage_mem_nhds
      (Iio_mem_nhds (by simp only [η]; linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  set K : ℝ := (M + η) / δ ^ 2
  have hK : 0 ≤ K := by positivity
  have hpwise : ∀ t : ℝ, 0 < t → Ψ t ≤ -η + K * (t - t₀) ^ 2 * (1 + t) := by
    intro t ht
    by_cases hd : |t - t₀| < δ
    · have ht' : Ψ t < -η := hball (by simpa [Real.dist_eq] using hd)
      have hterm : 0 ≤ K * (t - t₀) ^ 2 * (1 + t) := by positivity
      linarith
    · push Not at hd
      have hsq : δ ^ 2 ≤ (t - t₀) ^ 2 := by
        rw [← sq_abs (t - t₀)]
        exact pow_le_pow_left₀ hδ.le hd 2
      have h1 : 1 ≤ (t - t₀) ^ 2 / δ ^ 2 := (one_le_div (sq_pos_of_pos hδ)).mpr hsq
      have h2 : M + η ≤ K * (t - t₀) ^ 2 := by
        have : K * (t - t₀) ^ 2 = (M + η) * ((t - t₀) ^ 2 / δ ^ 2) := by simp [K]; ring
        rw [this]
        exact le_mul_of_one_le_right (by positivity) h1
      have h3 : (M + η) * (1 + t) ≤ K * (t - t₀) ^ 2 * (1 + t) :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      have h4 : Ψ t ≤ M * (1 + t) := (le_abs_self _).trans (hlin t ht)
      nlinarith
  have hrat : ∀ c : ℕ, Tendsto (fun k : ℕ => ((k : ℝ) + (c : ℝ)) / (k : ℝ)) atTop (𝓝 1) := by
    intro c
    have h1 : Tendsto (fun k : ℕ => 1 + (c : ℝ) / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hμ1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / (k : ℝ) * t₀) atTop (𝓝 t₀) := by
    simpa using (hrat 1).mul_const t₀
  have hμ2 : Tendsto (fun k : ℕ =>
      (((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2) atTop (𝓝 (t₀ ^ 2)) := by
    simpa using ((hrat 1).mul (hrat 2)).mul_const (t₀ ^ 2)
  have hμ3 : Tendsto (fun k : ℕ =>
      (((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) *
        (((k : ℝ) + 3) / (k : ℝ)) * t₀ ^ 3) atTop (𝓝 (t₀ ^ 3)) := by
    simpa using (((hrat 1).mul (hrat 2)).mul (hrat 3)).mul_const (t₀ ^ 3)
  have herr : Tendsto (fun k : ℕ =>
      -η + K * ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2 -
        2 * t₀ * (((k : ℝ) + 1) / (k : ℝ) * t₀) + t₀ ^ 2 +
        ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) *
          (((k : ℝ) + 3) / (k : ℝ)) * t₀ ^ 3 -
          2 * t₀ * ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2) +
          t₀ ^ 2 * (((k : ℝ) + 1) / (k : ℝ) * t₀)))) atTop (𝓝 (-η)) := by
    have hlim : -η + K * ((t₀ ^ 2 - 2 * t₀ * t₀ + t₀ ^ 2) +
        (t₀ ^ 3 - 2 * t₀ * t₀ ^ 2 + t₀ ^ 2 * t₀)) = -η := by ring
    nth_rw 2 [← hlim]
    exact (tendsto_const_nhds (x := -η)).add ((tendsto_const_nhds (x := K)).mul
      (((hμ2.sub (hμ1.const_mul (2 * t₀))).add (tendsto_const_nhds (x := t₀ ^ 2))).add
        ((hμ3.sub (hμ2.const_mul (2 * t₀))).add (hμ1.const_mul (t₀ ^ 2)))))
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    herr.eventually (gt_mem_nhds (show -η < 0 by linarith))] with k hk1 hklt
  set x : ℝ := (k : ℝ) / t₀
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 < x := div_pos hk0 ht₀
  have hint := fun r : ℕ => integrableOn_pow_mul_exp_neg r hx
  set g : ℝ → ℝ := fun t =>
    (-η + K * t₀ ^ 2) * (t ^ k * Real.exp (-x * t)) +
    (K * (t₀ ^ 2 - 2 * t₀)) * (t ^ (k + 1) * Real.exp (-x * t)) +
    (K * (1 - 2 * t₀)) * (t ^ (k + 2) * Real.exp (-x * t)) +
    K * (t ^ (k + 3) * Real.exp (-x * t))
  have hg_int : IntegrableOn g (Ioi 0) :=
    ((((hint k).const_mul _).add ((hint (k + 1)).const_mul _)).add
      ((hint (k + 2)).const_mul _)).add ((hint (k + 3)).const_mul _)
  have hΨ_int := integrable_laplace_moment hΨ k hx
  have hle : ∫ t in Ioi (0 : ℝ), t ^ k * Ψ t * Real.exp (-x * t) ≤ ∫ t in Ioi (0 : ℝ), g t := by
    refine setIntegral_mono_on hΨ_int hg_int measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have h1 := mul_le_mul_of_nonneg_left (hpwise t ht) (pow_nonneg ht.le k)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x * t)).le
    refine h2.trans_eq ?_
    simp only [g, pow_add, pow_one]
    ring
  have hg_val : ∫ t in Ioi (0 : ℝ), g t = ((k ! : ℝ) / x ^ (k + 1)) *
      (-η + K * ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2 -
        2 * t₀ * (((k : ℝ) + 1) / (k : ℝ) * t₀) + t₀ ^ 2 +
        ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) *
          (((k : ℝ) + 3) / (k : ℝ)) * t₀ ^ 3 -
          2 * t₀ * ((((k : ℝ) + 1) / (k : ℝ)) * (((k : ℝ) + 2) / (k : ℝ)) * t₀ ^ 2) +
          t₀ ^ 2 * (((k : ℝ) + 1) / (k : ℝ) * t₀)))) := by
    have hsplit : ∫ t in Ioi (0 : ℝ), g t =
        (-η + K * t₀ ^ 2) * (∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-x * t)) +
        (K * (t₀ ^ 2 - 2 * t₀)) * (∫ t in Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-x * t)) +
        (K * (1 - 2 * t₀)) * (∫ t in Ioi (0 : ℝ), t ^ (k + 2) * Real.exp (-x * t)) +
        K * (∫ t in Ioi (0 : ℝ), t ^ (k + 3) * Real.exp (-x * t)) := by
      have hi0 := (hint k).const_mul (-η + K * t₀ ^ 2)
      have hi1 := (hint (k + 1)).const_mul (K * (t₀ ^ 2 - 2 * t₀))
      have hi2 := (hint (k + 2)).const_mul (K * (1 - 2 * t₀))
      have hi3 := (hint (k + 3)).const_mul K
      calc ∫ t in Ioi (0 : ℝ), g t
          = (∫ t in Ioi (0 : ℝ),
              ((-η + K * t₀ ^ 2) * (t ^ k * Real.exp (-x * t)) +
                (K * (t₀ ^ 2 - 2 * t₀)) * (t ^ (k + 1) * Real.exp (-x * t)) +
                (K * (1 - 2 * t₀)) * (t ^ (k + 2) * Real.exp (-x * t)))) +
              ∫ t in Ioi (0 : ℝ), K * (t ^ (k + 3) * Real.exp (-x * t)) :=
            integral_add ((hi0.add hi1).add hi2) hi3
        _ = (∫ t in Ioi (0 : ℝ),
              ((-η + K * t₀ ^ 2) * (t ^ k * Real.exp (-x * t)) +
                (K * (t₀ ^ 2 - 2 * t₀)) * (t ^ (k + 1) * Real.exp (-x * t)))) +
              (∫ t in Ioi (0 : ℝ), (K * (1 - 2 * t₀)) * (t ^ (k + 2) * Real.exp (-x * t))) +
              ∫ t in Ioi (0 : ℝ), K * (t ^ (k + 3) * Real.exp (-x * t)) := by
            exact congr_arg (· + ∫ t in Ioi (0 : ℝ), K * (t ^ (k + 3) * Real.exp (-x * t)))
              (integral_add (hi0.add hi1) hi2)
        _ = _ := by
            rw [integral_add hi0 hi1, integral_const_mul, integral_const_mul,
              integral_const_mul, integral_const_mul]
    rw [hsplit, integral_pow_mul_exp_neg k hx, integral_pow_mul_exp_neg (k + 1) hx,
      integral_pow_mul_exp_neg (k + 2) hx, integral_pow_mul_exp_neg (k + 3) hx]
    have hf1 : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf2 : ((k + 2)! : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hf3 : ((k + 3)! : ℝ) = ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [hf1, hf2, hf3]
    have hxne : x ≠ 0 := hx.ne'
    have hkne : (k : ℝ) ≠ 0 := hk0.ne'
    have ht0ne : t₀ ≠ 0 := ht₀.ne'
    have hxt : 1 / x = t₀ / (k : ℝ) := by simp [x]
    simp only [pow_succ _ (k + 1), pow_succ _ (k + 2), pow_succ _ (k + 3)]
    have hx1 : (k ! : ℝ) / x ^ (k + 1) ≠ 0 := by positivity
    rw [show x ^ (k + 1) * x * x * x = x ^ (k + 1) * x ^ 3 by ring,
      show x ^ (k + 1) * x * x = x ^ (k + 1) * x ^ 2 by ring]
    simp only [x]
    field_simp
    ring
  have hpos : (0 : ℝ) < (k ! : ℝ) / x ^ (k + 1) := by positivity
  refine hle.trans_lt ?_
  rw [hg_val]
  exact mul_neg_of_pos_of_neg hpos hklt


private noncomputable def normalizedMoment (g : ℝ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) / t) ^ (k + 1) / (k ! : ℝ) *
    ∫ u in Ioi (0 : ℝ), u ^ k * g u * Real.exp (-((k : ℝ) / t) * u)

private lemma eventually_normalizedMoment_lt {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioi 0)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u > 0, |g u| ≤ M * (1 + u))
    {t c : ℝ} (ht : 0 < t) (hc : g t < c) :
    ∀ᶠ k : ℕ in atTop, normalizedMoment g t k < c := by
  have hL := laplaceBound_of_le_pow (hg.aestronglyMeasurable measurableSet_Ioi) (p := 1) hM
    (fun u hu => by simpa using hbound u hu)
  have hg' : ContinuousOn (fun u => g u - c) (Ioi 0) := hg.sub continuousOn_const
  have hM' : 0 ≤ M + |c| := add_nonneg hM (abs_nonneg c)
  have hbound' : ∀ u > 0, |g u - c| ≤ (M + |c|) * (1 + u) := by
    intro u hu
    calc |g u - c| ≤ |g u| + |c| := abs_sub _ _
      _ ≤ M * (1 + u) + |c| := add_le_add (hbound u hu) le_rfl
      _ ≤ _ := by nlinarith [mul_nonneg hu.le (abs_nonneg c)]
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_negative_laplace_moment
    hg' hM' hbound' ht (sub_neg.mpr hc)] with k hk hneg
  set x : ℝ := (k : ℝ) / t
  have hx : 0 < x := div_pos (Nat.cast_pos.mpr (by omega)) ht
  have heq : (∫ u in Ioi (0 : ℝ), u ^ k * (g u - c) * Real.exp (-x * u)) =
      (∫ u in Ioi (0 : ℝ), u ^ k * g u * Real.exp (-x * u)) -
        c * ((k ! : ℝ) / x ^ (k + 1)) := by
    rw [← integral_pow_mul_exp_neg k hx, ← integral_const_mul,
      ← integral_sub (integrable_laplace_moment hL k hx)
        ((integrableOn_pow_mul_exp_neg k hx).const_mul c)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    ring
  change (∫ u in Ioi (0 : ℝ), u ^ k * (g u - c) * Real.exp (-x * u)) < 0 at hneg
  rw [heq, sub_neg] at hneg
  unfold normalizedMoment
  change x ^ (k + 1) / (k ! : ℝ) * _ < c
  refine (mul_lt_mul_of_pos_left hneg (by positivity : 0 < x ^ (k + 1) / (k ! : ℝ))).trans_eq ?_
  field_simp

private lemma normalizedMoment_neg (g : ℝ → ℝ) (t : ℝ) (k : ℕ) :
    normalizedMoment (fun u => -g u) t k = -normalizedMoment g t k := by
  unfold normalizedMoment
  simp only [mul_neg, neg_mul, integral_neg]

/-- Post-Widder inversion on the positive axis, also valid for densities of linear growth. -/
private lemma postWidder {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioi 0)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u > 0, |g u| ≤ M * (1 + u)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k : ℕ => (((-1 : ℝ) ^ k) / (k ! : ℝ)) * ((k : ℝ) / t) ^ (k + 1) *
      iteratedDeriv k (laplace g) ((k : ℝ) / t)) atTop (𝓝 (g t)) := by
  have hL := laplaceBound_of_le_pow (hg.aestronglyMeasurable measurableSet_Ioi) (p := 1) hM
    (fun u hu => by simpa using hbound u hu)
  have hnorm : Tendsto (normalizedMoment g t) atTop (𝓝 (g t)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hup := eventually_normalizedMoment_lt hg hM hbound ht (lt_add_of_pos_right (g t) hε)
    have hdown := eventually_normalizedMoment_lt (g := fun u => -g u) hg.neg hM
      (fun u hu => by simpa using hbound u hu) ht (lt_add_of_pos_right (-g t) hε)
    filter_upwards [hup, hdown] with k hk hk'
    rw [normalizedMoment_neg] at hk'
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine hnorm.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hx : 0 < (k : ℝ) / t := div_pos (Nat.cast_pos.mpr (by omega)) ht
  rw [normalizedMoment, ← neg_one_pow_iteratedDeriv_laplace hL k hx]
  ring

private lemma not_cm_at_negative_density {f Ψ : ℝ → ℝ}
    (hcont : ContinuousOn Ψ (Ioi 0)) {M : ℝ} (hM : 0 ≤ M)
    (hlin : ∀ t : ℝ, 0 < t → |Ψ t| ≤ M * (1 + t))
    (heq : EqOn f (laplace Ψ) (Ioi 0)) {t₀ : ℝ} (ht₀ : 0 < t₀) (hneg : Ψ t₀ < 0) :
    ¬ CompletelyMonotone f := by
  intro hcm
  have hl := postWidder hcont hM hlin ht₀
  apply (not_le_of_gt hneg) (ge_of_tendsto hl ?_)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  set x : ℝ := (k : ℝ) / t₀
  have hx : 0 < x := div_pos (Nat.cast_pos.mpr (by omega)) ht₀
  have hev : f =ᶠ[𝓝 x] laplace Ψ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using heq hy
  change 0 ≤ (((-1 : ℝ) ^ k) / (k ! : ℝ)) * x ^ (k + 1) * iteratedDeriv k (laplace Ψ) x
  rw [← hev.iteratedDeriv_eq]
  calc
    0 ≤ (x ^ (k + 1) / (k ! : ℝ)) * ((-1 : ℝ) ^ k * iteratedDeriv k f x) :=
      mul_nonneg (by positivity) (hcm.2 k x hx)
    _ = _ := by ring

/-! ### Section 2: Binet's second log-Gamma integral and Stirling remainder representation -/

private noncomputable def twoPiMul (j : ℕ) : ℝ :=
  2 * Real.pi * ((j : ℝ) + 1)

private lemma twoPiMul_pos (j : ℕ) : 0 < twoPiMul j := by
  unfold twoPiMul; positivity

private lemma two_pi_le_twoPiMul (j : ℕ) : 2 * Real.pi ≤ twoPiMul j := by
  unfold twoPiMul
  have : (1 : ℝ) ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
  nlinarith [Real.pi_pos]

private noncomputable def binetKernel (n : ℕ) (t : ℝ) : ℝ :=
  2 * ∑' j : ℕ, t ^ (2 * n) / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2))

private lemma summable_inv_twoPiMul_pow {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun j : ℕ => 1 / twoPiMul j ^ p) := by
  have hs : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ p) := by
    have h0 : Summable (fun j : ℕ => 1 / (j : ℝ) ^ p) :=
      Real.summable_one_div_nat_pow.mpr (by omega : 1 < p)
    exact ((summable_nat_add_iff 1).mpr h0).congr fun j => by push_cast; rfl
  refine (hs.mul_left (1 / (2 * Real.pi) ^ p)).congr fun j => ?_
  unfold twoPiMul; field_simp; rw [mul_pow]

private lemma summable_binetKernel (n : ℕ) (t : ℝ) :
    Summable (fun j : ℕ => t ^ (2 * n) / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2))) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    ((summable_inv_twoPiMul_pow (show 2 ≤ 2 * n + 2 by omega)).mul_left (t ^ (2 * n)))
  · have : 0 ≤ t ^ (2 * n) := Even.pow_nonneg (even_two_mul n) t
    have hc := twoPiMul_pos j
    positivity
  · have ht : 0 ≤ t ^ (2 * n) := Even.pow_nonneg (even_two_mul n) t
    have hc := twoPiMul_pos j
    rw [mul_one_div, pow_add]
    exact div_le_div_of_nonneg_left ht (by positivity)
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) (by positivity))

private lemma binetKernel_nonneg (n : ℕ) (t : ℝ) : 0 ≤ binetKernel n t := by
  unfold binetKernel
  refine mul_nonneg zero_le_two (tsum_nonneg fun j => ?_)
  have ht : 0 ≤ t ^ (2 * n) := Even.pow_nonneg (even_two_mul n) t
  have hc := twoPiMul_pos j
  positivity

private lemma binetKernel_le (n : ℕ) (t : ℝ) :
    binetKernel n t ≤ (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * n + 2)) * t ^ (2 * n) := by
  unfold binetKernel
  rw [mul_assoc, ← tsum_mul_right]
  refine mul_le_mul_of_nonneg_left
    ((summable_binetKernel n t).tsum_le_tsum (fun j => ?_)
      ((summable_inv_twoPiMul_pow (by omega)).mul_right _)) zero_le_two
  have ht : 0 ≤ t ^ (2 * n) := Even.pow_nonneg (even_two_mul n) t
  have hc := twoPiMul_pos j
  rw [one_div_mul_eq_div, pow_add]
  exact div_le_div_of_nonneg_left ht (by positivity)
    (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) (by positivity))

private lemma continuous_binetKernel (n : ℕ) : Continuous (binetKernel n) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set R : ℝ := |t₀| + 1
  have hR : 0 < R := by positivity
  have hcont : ContinuousOn (binetKernel n) (Metric.closedBall 0 R) := by
    unfold binetKernel
    refine continuousOn_const.mul (continuousOn_tsum (fun j => ?_)
      ((summable_inv_twoPiMul_pow (show 2 ≤ 2 * n + 2 by omega)).mul_left (R ^ (2 * n))) ?_)
    · refine (continuousOn_pow (2 * n)).div ?_ fun t _ => ?_
      · exact continuousOn_const.mul ((continuousOn_pow 2).add continuousOn_const)
      · have hc := twoPiMul_pos j
        positivity
    · intro j t ht
      have htabs : |t| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using ht
      have hc := twoPiMul_pos j
      have hnn : 0 ≤ t ^ (2 * n) := Even.pow_nonneg (even_two_mul n) t
      have hpow : t ^ (2 * n) ≤ R ^ (2 * n) :=
        calc t ^ (2 * n) = |t ^ (2 * n)| := (abs_of_nonneg hnn).symm
          _ = |t| ^ (2 * n) := abs_pow t (2 * n)
          _ ≤ R ^ (2 * n) := pow_le_pow_left₀ (abs_nonneg t) htabs (2 * n)
      rw [Real.norm_of_nonneg (by positivity), mul_one_div, pow_add]
      refine div_le_div₀ (by positivity) hpow (by positivity)
        (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) (by positivity))
  exact hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem
    (by simp [Metric.mem_ball, R]))

private lemma laplaceBound_mul_binetKernel (n m : ℕ) :
    LaplaceBound (fun t : ℝ => t ^ m * binetKernel n t) := by
  set C : ℝ := 2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * n + 2)
  have hC : 0 ≤ C := mul_nonneg zero_le_two (tsum_nonneg fun j => by
    have := twoPiMul_pos j; positivity)
  refine laplaceBound_of_le_pow (p := 2 * n + m)
    (((continuous_pow m).mul (continuous_binetKernel n)).aestronglyMeasurable) hC
    fun t (ht : 0 < t) => ?_
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg ht.le m) (binetKernel_nonneg n t))]
  calc t ^ m * binetKernel n t
      ≤ t ^ m * (C * t ^ (2 * n)) :=
        mul_le_mul_of_nonneg_left (binetKernel_le n t) (pow_nonneg ht.le m)
    _ = C * t ^ (2 * n + m) := by rw [pow_add]; ring
    _ ≤ C * (1 + t ^ (2 * n + m)) := by linarith

private lemma laplaceBound_binetKernel (n : ℕ) : LaplaceBound (binetKernel n) := by
  simpa using laplaceBound_mul_binetKernel n 0

private lemma hasSum_inv_twoPiMul_pow {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun j : ℕ => 2 / twoPiMul j ^ (2 * k))
      ((-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) := by
  have hz : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ (2 * k))
      ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat hk)
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega : 2 * k ≠ 0),
      div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h0
    exact h0
  have hval : 2 / (2 * Real.pi) ^ (2 * k) *
      ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) =
      (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) := by
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (2 * k - 1) = (2 : ℝ) ^ (2 * k) := by
      cases k with
      | zero => contradiction
      | succ r =>
          have : 2 * (r + 1) - 1 + 1 = 2 * (r + 1) := by omega
          rw [← pow_succ', this]
    have hpi : Real.pi ^ (2 * k) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
    have h2p : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
    rw [mul_pow]
    calc 2 / (2 ^ (2 * k) * Real.pi ^ (2 * k)) *
          ((-1 : ℝ) ^ (k + 1) * 2 ^ (2 * k - 1) * Real.pi ^ (2 * k) *
            (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ))
        = (2 * 2 ^ (2 * k - 1)) * Real.pi ^ (2 * k) * (-1 : ℝ) ^ (k + 1) *
            (bernoulli (2 * k) : ℝ) /
            ((2 ^ (2 * k) * Real.pi ^ (2 * k)) * ((2 * k)! : ℝ)) := by ring
      _ = (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) := by
          rw [h2]; field_simp
  rw [← hval]
  refine (hz.mul_left (2 / (2 * Real.pi) ^ (2 * k))).congr_fun fun j => ?_
  unfold twoPiMul; field_simp; rw [← mul_pow]

private lemma hasSum_cos_div_twoPiMul_sq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ => Real.cos (twoPiMul j * u) / twoPiMul j ^ 2)
      ((u ^ 2 - u + 1 / 6) / 4) := by
  have hc := (hasSum_nat_add_iff' 1).mpr (hasSum_one_div_nat_pow_mul_cos one_ne_zero hu)
  simp only [Nat.mul_one, Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one] at hc
  have hpoly : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval u =
      u ^ 2 - u + 1 / 6 := by
    rw [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [Nat.choose, bernoulli_one, bernoulli_two]
    ring
  rw [hpoly] at hc
  have hval : 1 / (2 * Real.pi) ^ 2 *
      ((-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ 2 / 2 / ((2 * 1)! : ℝ) *
        (u ^ 2 - u + 1 / 6)) = (u ^ 2 - u + 1 / 6) / 4 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    norm_num [Nat.factorial]
    field_simp
    ring
  rw [← hval]
  refine (hc.mul_left (1 / (2 * Real.pi) ^ 2)).congr_fun fun j => ?_
  unfold twoPiMul; field_simp

private lemma binetKernel_zero_identity {t : ℝ} (ht : 0 < t) :
    t ^ 2 * (1 - Real.exp (-t)) * binetKernel 0 t =
      t / 2 * (1 + Real.exp (-t)) - (1 - Real.exp (-t)) := by
  have hterm : ∀ j : ℕ,
      ∫ u in (0 : ℝ)..1, (Real.cos (twoPiMul j * u) / twoPiMul j ^ 2) *
          (t * Real.exp (-t * u)) =
        (1 - Real.exp (-t)) * (1 / twoPiMul j ^ 2 - 1 / (t ^ 2 + twoPiMul j ^ 2)) := by
    intro j
    set c : ℝ := twoPiMul j
    have hc : 0 < c := twoPiMul_pos j
    have hpos : 0 < t ^ 2 + c ^ 2 := by positivity
    set F : ℝ → ℝ := fun u =>
      t / (c ^ 2 * (t ^ 2 + c ^ 2)) *
        (Real.exp (-t * u) * (-t * Real.cos (c * u) + c * Real.sin (c * u)))
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F ((Real.cos (c * u) / c ^ 2) * (t * Real.exp (-t * u))) u := by
      intro u _
      have he : HasDerivAt (fun v : ℝ => Real.exp (-t * v)) (-t * Real.exp (-t * u)) u :=
        (((hasDerivAt_id' u).const_mul (-t)).exp).congr_deriv (by ring)
      have hc1 : HasDerivAt (fun v : ℝ => c * v) c u := by
        simpa using (hasDerivAt_id' u).const_mul c
      have hcs : HasDerivAt (fun v : ℝ => -t * Real.cos (c * v) + c * Real.sin (c * v))
          ((-t) * (-Real.sin (c * u) * c) + c * (Real.cos (c * u) * c)) u :=
        (hc1.cos.const_mul (-t)).add (hc1.sin.const_mul c)
      refine ((he.mul hcs).const_mul (t / (c ^ 2 * (t ^ 2 + c ^ 2)))).congr_deriv ?_
      have hne : t ^ 2 + c ^ 2 ≠ 0 := hpos.ne'
      have hcne : c ≠ 0 := hc.ne'
      field_simp
      ring
    have hint : IntervalIntegrable
        (fun u : ℝ => (Real.cos (c * u) / c ^ 2) * (t * Real.exp (-t * u))) volume 0 1 :=
      ((((Real.continuous_cos.comp (continuous_const.mul continuous_id')).div_const _).mul
        (continuous_const.mul (continuous_const.mul continuous_id').rexp))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hcos : Real.cos (c * 1) = 1 := by
      rw [mul_one]; simp only [c, twoPiMul]
      have : 2 * Real.pi * ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.cos_nat_mul_two_pi]
    have hsin : Real.sin (c * 1) = 0 := by
      rw [mul_one]; simp only [c, twoPiMul]
      have : 2 * Real.pi * ((j : ℝ) + 1) = ((2 * (j + 1) : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [this, Real.sin_int_mul_pi]
    simp only [F]
    rw [hcos, hsin]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, Real.exp_zero, mul_one]
    have hne : t ^ 2 + c ^ 2 ≠ 0 := hpos.ne'
    have hcne : c ≠ 0 := hc.ne'
    field_simp
    ring
  have hlhs : ∫ u in (0 : ℝ)..1, ((u ^ 2 - u + 1 / 6) / 4) * (t * Real.exp (-t * u)) =
      (1 - Real.exp (-t)) / 24 - (1 + Real.exp (-t)) / (4 * t) +
        (1 - Real.exp (-t)) / (2 * t ^ 2) := by
    set H : ℝ → ℝ := fun u => Real.exp (-t * u) *
      (-(u ^ 2 - u + 1 / 6) / 4 - (2 * u - 1) / (4 * t) - 1 / (2 * t ^ 2))
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt H (((u ^ 2 - u + 1 / 6) / 4) * (t * Real.exp (-t * u))) u := by
      intro u _
      have he : HasDerivAt (fun v : ℝ => Real.exp (-t * v)) (-t * Real.exp (-t * u)) u :=
        (((hasDerivAt_id' u).const_mul (-t)).exp).congr_deriv (by ring)
      have hp : HasDerivAt
          (fun v : ℝ => -(v ^ 2 - v + 1 / 6) / 4 - (2 * v - 1) / (4 * t) - 1 / (2 * t ^ 2))
          (-(2 * u - 1) / 4 - 2 / (4 * t)) u := by
        have h1 : HasDerivAt (fun v : ℝ => v ^ 2 - v + 1 / 6) (2 * u - 1) u := by
          simpa using (((hasDerivAt_pow 2 u).sub (hasDerivAt_id' u)).add_const (1 / 6 : ℝ))
        have h2 : HasDerivAt (fun v : ℝ => 2 * v - 1) 2 u := by
          simpa using ((hasDerivAt_id' u).const_mul 2).sub_const (1 : ℝ)
        simpa using ((h1.neg.div_const 4).sub (h2.div_const (4 * t))).sub_const (1 / (2 * t ^ 2))
      refine (he.mul hp).congr_deriv ?_
      have htne : t ≠ 0 := ht.ne'
      field_simp
      ring
    have hint : IntervalIntegrable
        (fun u : ℝ => ((u ^ 2 - u + 1 / 6) / 4) * (t * Real.exp (-t * u))) volume 0 1 := by
      exact (((((continuous_pow 2).sub continuous_id').add continuous_const).div_const 4).mul
        (continuous_const.mul (continuous_const.mul continuous_id').rexp)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [H, mul_one, mul_zero, Real.exp_zero]
    have htne : t ≠ 0 := ht.ne'
    field_simp
    ring
  have hsum_int : HasSum (fun j : ℕ =>
      ∫ u in (0 : ℝ)..1, (Real.cos (twoPiMul j * u) / twoPiMul j ^ 2) *
        (t * Real.exp (-t * u)))
      (∫ u in (0 : ℝ)..1, ((u ^ 2 - u + 1 / 6) / 4) * (t * Real.exp (-t * u))) := by
    have hbound_sum : Summable (fun j : ℕ => t / twoPiMul j ^ 2) :=
      ((summable_inv_twoPiMul_pow (show 2 ≤ 2 from le_rfl)).mul_left t).congr fun j => by ring
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun j _ => t / twoPiMul j ^ 2) (fun j => ?_) (fun j => ?_)
      (Filter.Eventually.of_forall fun _ _ => hbound_sum)
      intervalIntegrable_const ?_
    · exact (((Real.continuous_cos.comp (continuous_const.mul continuous_id')).div_const _).mul
        (continuous_const.mul (continuous_const.mul continuous_id').rexp)).aestronglyMeasurable
    · filter_upwards with u hu
      have hu' : u ∈ Ioc (0 : ℝ) 1 := by simpa using hu
      have hc := twoPiMul_pos j
      have hexp : Real.exp (-t * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu'.1])
      rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (by positivity)]
      calc |Real.cos (twoPiMul j * u)| / twoPiMul j ^ 2 * (t * Real.exp (-t * u))
          ≤ 1 / twoPiMul j ^ 2 * (t * 1) := by
            gcongr
            exact Real.abs_cos_le_one _
        _ = t / twoPiMul j ^ 2 := by ring
    · filter_upwards with u hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa using hu)
      exact (hasSum_cos_div_twoPiMul_sq hu').mul_right (t * Real.exp (-t * u))
  have hz1 : HasSum (fun j : ℕ => 1 / twoPiMul j ^ 2) (1 / 24 : ℝ) := by
    have h := (hasSum_inv_twoPiMul_pow one_ne_zero).div_const 2
    have hv : (-1 : ℝ) ^ (1 + 1) * (bernoulli (2 * 1) : ℝ) / ((2 * 1)! : ℝ) / 2 = 1 / 24 := by
      norm_num [bernoulli_two, Nat.factorial]
    rw [hv] at h
    exact h.congr_fun fun j => by ring
  have hb0 : HasSum (fun j : ℕ => 1 / (t ^ 2 + twoPiMul j ^ 2)) (binetKernel 0 t / 2) := by
    have h := (summable_binetKernel 0 t).hasSum
    simp only [mul_zero, pow_zero, one_mul] at h
    have hv : binetKernel 0 t / 2 = ∑' j : ℕ, 1 / (t ^ 2 + twoPiMul j ^ 2) := by
      unfold binetKernel; simp
    rw [hv]; exact h
  have hrhs : HasSum (fun j : ℕ =>
      (1 - Real.exp (-t)) * (1 / twoPiMul j ^ 2 - 1 / (t ^ 2 + twoPiMul j ^ 2)))
      ((1 - Real.exp (-t)) * (1 / 24 - binetKernel 0 t / 2)) :=
    (hz1.sub hb0).mul_left (1 - Real.exp (-t))
  have heq : (1 - Real.exp (-t)) / 24 - (1 + Real.exp (-t)) / (4 * t) +
      (1 - Real.exp (-t)) / (2 * t ^ 2) =
      (1 - Real.exp (-t)) * (1 / 24 - binetKernel 0 t / 2) := by
    rw [← hlhs]
    exact hsum_int.unique (hrhs.congr_fun fun j => hterm j)
  have htne : t ≠ 0 := ht.ne'
  have h1 : (1 - Real.exp (-t)) * (binetKernel 0 t / 2) =
      (1 + Real.exp (-t)) / (4 * t) - (1 - Real.exp (-t)) / (2 * t ^ 2) := by linarith
  have h2 := congr_arg (fun z : ℝ => 2 * t ^ 2 * z) h1
  field_simp at h2 ⊢
  linarith

private lemma eq_zero_of_hasDerivAt_zero_tendsto {g : ℝ → ℝ}
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt g 0 x) (ht : Tendsto g atTop (𝓝 0)) :
    ∀ x : ℝ, 0 < x → g x = 0 := by
  intro x hx
  have hconst : ∀ y : ℝ, 0 < y → g y = g x := fun y hy =>
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun z (hz : 0 < z) => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z (hz : 0 < z) => by
        rw [(hd z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (isOpen_Ioi.uniqueDiffWithinAt hz)]
        ext; simp)
      hy hx
  have hev : g =ᶠ[atTop] fun _ => g x := by
    filter_upwards [eventually_gt_atTop 0] with y hy using hconst y hy
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) ht

private lemma laplace_binetKernel_zero_le {x : ℝ} (hx : 0 < x) :
    laplace (binetKernel 0) x ≤ (2 * ∑' j : ℕ, 1 / twoPiMul j ^ 2) / x := by
  set C : ℝ := 2 * ∑' j : ℕ, 1 / twoPiMul j ^ 2
  have h1 : ∫ t in Ioi (0 : ℝ), binetKernel 0 t * Real.exp (-x * t) ≤
      ∫ t in Ioi (0 : ℝ), C * (t ^ 0 * Real.exp (-x * t)) := by
    refine setIntegral_mono_on
      ((integrableOn_laplacePow (laplaceBound_binetKernel 0) 0 hx).congr_fun
        (fun t _ => by simp) measurableSet_Ioi)
      ((integrableOn_pow_mul_exp_neg 0 hx).const_mul C) measurableSet_Ioi fun t _ => ?_
    simp only [pow_zero, one_mul]
    have hb := binetKernel_le 0 t
    simp only [mul_zero, pow_zero, mul_one] at hb
    exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  rw [integral_const_mul, integral_pow_mul_exp_neg 0 hx] at h1
  simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, mul_one_div] at h1
  exact h1

private lemma laplace_binetKernel_zero_diff {x : ℝ} (hx : 0 < x) :
    laplace (binetKernel 0) x - laplace (binetKernel 0) (x + 1) =
      (x + 1 / 2) * Real.log (1 + 1 / x) - 1 := by
  have hb0 := laplaceBound_binetKernel 0
  set B : ℝ → ℝ := laplace (binetKernel 0)
  set B1 : ℝ → ℝ := laplacePow (binetKernel 0) 1
  set B2 : ℝ → ℝ := laplacePow (binetKernel 0) 2
  have hB : B = laplacePow (binetKernel 0) 0 := by ext y; simp [B, laplace, laplacePow]
  set R : ℝ → ℝ := fun y => (y + 1 / 2) * Real.log (1 + 1 / y) - 1
  set R1 : ℝ → ℝ := fun y => Real.log (1 + 1 / y) - (2 * y + 1) / (2 * y * (y + 1))
  set R2 : ℝ → ℝ := fun y => 1 / (2 * y ^ 2 * (y + 1) ^ 2)
  have hR_d : ∀ y : ℝ, 0 < y → HasDerivAt R (R1 y) y := by
    intro y hy
    have h1y : 0 < 1 + 1 / y := by positivity
    have hlog : HasDerivAt (fun z : ℝ => Real.log (1 + 1 / z))
        ((-1 / y ^ 2) / (1 + 1 / y)) y := by
      have hi : HasDerivAt (fun z : ℝ => 1 + 1 / z) (-1 / y ^ 2) y :=
        (((hasDerivAt_inv hy.ne').const_add (1 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z => by simp [one_div])).congr_deriv (by ring)
      exact hi.log h1y.ne'
    have hlin : HasDerivAt (fun z : ℝ => z + 1 / 2) 1 y := by
      simpa using (hasDerivAt_id' y).add_const (1 / 2 : ℝ)
    refine ((hlin.mul hlog).sub_const (1 : ℝ)).congr_deriv ?_
    simp only [R1]
    have hyne : y ≠ 0 := hy.ne'
    have hy1 : y + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hR1_d : ∀ y : ℝ, 0 < y → HasDerivAt R1 (R2 y) y := by
    intro y hy
    have h1y : 0 < 1 + 1 / y := by positivity
    have hlog : HasDerivAt (fun z : ℝ => Real.log (1 + 1 / z))
        ((-1 / y ^ 2) / (1 + 1 / y)) y := by
      have hi : HasDerivAt (fun z : ℝ => 1 + 1 / z) (-1 / y ^ 2) y :=
        (((hasDerivAt_inv hy.ne').const_add (1 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z => by simp [one_div])).congr_deriv (by ring)
      exact hi.log h1y.ne'
    have hfrac : HasDerivAt (fun z : ℝ => 1 / (2 * z) + 1 / (2 * (z + 1)))
        (-1 / (2 * y ^ 2) - 1 / (2 * (y + 1) ^ 2)) y := by
      have h1 : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) * z⁻¹) ((1 / 2 : ℝ) * (-(y ^ 2)⁻¹)) y :=
        (hasDerivAt_inv hy.ne').const_mul (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) * (z + 1)⁻¹)
          ((1 / 2 : ℝ) * (-((y + 1) ^ 2)⁻¹)) y := by
        have h2a : HasDerivAt (fun z : ℝ => z + 1) 1 y := (hasDerivAt_id' y).add_const 1
        exact ((h2a.inv (by positivity)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      refine (h1.add h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => by simp only [Pi.add_apply]; field_simp)
        |>.congr_deriv ?_
      have hyne : y ≠ 0 := hy.ne'
      have hy1 : y + 1 ≠ 0 := by positivity
      field_simp; ring
    have heqR1 : R1 =ᶠ[𝓝 y] fun z => Real.log (1 + 1 / z) - (1 / (2 * z) + 1 / (2 * (z + 1))) := by
      filter_upwards [Ioi_mem_nhds hy] with z (hz : 0 < z)
      simp only [R1]
      have hzne : z ≠ 0 := hz.ne'
      have hz1 : z + 1 ≠ 0 := by positivity
      field_simp; ring
    refine (hlog.sub hfrac).congr_of_eventuallyEq heqR1 |>.congr_deriv ?_
    simp only [R2]
    have hyne : y ≠ 0 := hy.ne'
    have hy1 : y + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hB2_eq : ∀ y : ℝ, 0 < y → B2 y - B2 (y + 1) = R2 y := by
    intro y hy
    have hy1 : 0 < y + 1 := by linarith
    simp only [B2, laplacePow]
    rw [← integral_sub (integrableOn_laplacePow hb0 2 hy) (integrableOn_laplacePow hb0 2 hy1)]
    have hcongr : ∫ t in Ioi (0 : ℝ),
        ((-t) ^ 2 * binetKernel 0 t * Real.exp (-y * t) -
          (-t) ^ 2 * binetKernel 0 t * Real.exp (-(y + 1) * t)) =
        ∫ t in Ioi (0 : ℝ),
          ((1 / 2 : ℝ) * (t ^ 1 * Real.exp (-y * t)) +
            (1 / 2 : ℝ) * (t ^ 1 * Real.exp (-(y + 1) * t)) -
            (t ^ 0 * Real.exp (-y * t) - t ^ 0 * Real.exp (-(y + 1) * t))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      have hexp : Real.exp (-(y + 1) * t) = Real.exp (-t) * Real.exp (-y * t) := by
        rw [← Real.exp_add]; ring_nf
      have hlhs : (-t) ^ 2 * binetKernel 0 t * Real.exp (-y * t) -
          (-t) ^ 2 * binetKernel 0 t * Real.exp (-(y + 1) * t) =
          (t ^ 2 * (1 - Real.exp (-t)) * binetKernel 0 t) * Real.exp (-y * t) := by
        rw [hexp]; ring
      rw [hlhs, binetKernel_zero_identity ht, hexp]
      ring
    rw [hcongr]
    have hi10 := integrableOn_pow_mul_exp_neg 1 hy
    have hi11 := integrableOn_pow_mul_exp_neg 1 hy1
    have hi00 := integrableOn_pow_mul_exp_neg 0 hy
    have hi01 := integrableOn_pow_mul_exp_neg 0 hy1
    have hsub_i : ∫ t in Ioi (0 : ℝ),
        ((1 / 2 : ℝ) * (t ^ 1 * Real.exp (-y * t)) +
          (1 / 2 : ℝ) * (t ^ 1 * Real.exp (-(y + 1) * t)) -
          (t ^ 0 * Real.exp (-y * t) - t ^ 0 * Real.exp (-(y + 1) * t))) =
        (1 / 2 : ℝ) * (∫ t in Ioi (0 : ℝ), t ^ 1 * Real.exp (-y * t)) +
        (1 / 2 : ℝ) * (∫ t in Ioi (0 : ℝ), t ^ 1 * Real.exp (-(y + 1) * t)) -
        ((∫ t in Ioi (0 : ℝ), t ^ 0 * Real.exp (-y * t)) -
          (∫ t in Ioi (0 : ℝ), t ^ 0 * Real.exp (-(y + 1) * t))) := by
      have h1 := integral_sub ((hi10.const_mul (1 / 2 : ℝ)).add (hi11.const_mul (1 / 2 : ℝ)))
        (hi00.sub hi01)
      have h2 := integral_add (hi10.const_mul (1 / 2 : ℝ)) (hi11.const_mul (1 / 2 : ℝ))
      have h3 := integral_sub hi00 hi01
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
      rw [h1, h2, h3, integral_const_mul, integral_const_mul]
    rw [hsub_i, integral_pow_mul_exp_neg 1 hy, integral_pow_mul_exp_neg 1 hy1,
      integral_pow_mul_exp_neg 0 hy, integral_pow_mul_exp_neg 0 hy1]
    simp only [R2, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
    have hyne : y ≠ 0 := hy.ne'
    have hy1ne : y + 1 ≠ 0 := hy1.ne'
    field_simp
    ring
  set C0 : ℝ := 2 * ∑' j : ℕ, 1 / twoPiMul j ^ 2
  have hB1_t : Tendsto B1 atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y => C0 / y ^ 2) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with y (hy : 0 < y)
      calc ‖B1 y‖
          ≤ ∫ t in Ioi (0 : ℝ), ‖(-t) ^ 1 * binetKernel 0 t * Real.exp (-y * t)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (0 : ℝ), C0 * (t ^ 1 * Real.exp (-y * t)) := by
            refine setIntegral_mono_on (integrableOn_laplacePow hb0 1 hy).norm
              ((integrableOn_pow_mul_exp_neg 1 hy).const_mul C0) measurableSet_Ioi
              fun t (ht : 0 < t) => ?_
            rw [norm_mul, norm_mul, pow_one, norm_neg, Real.norm_of_nonneg ht.le,
              Real.norm_of_nonneg (binetKernel_nonneg 0 t),
              Real.norm_of_nonneg (Real.exp_pos _).le]
            have hle := binetKernel_le 0 t
            simp only [mul_zero, pow_zero, mul_one] at hle
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle ht.le) (Real.exp_pos (-y * t)).le
            linarith
        _ = C0 / y ^ 2 := by
            rw [integral_const_mul, integral_pow_mul_exp_neg 1 hy]
            simp [Nat.factorial]; ring
    · simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : 2 ≠ 0))
  have hB_t : Tendsto B atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun y : ℝ => C0 / y) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop 0] with y _
      exact setIntegral_nonneg measurableSet_Ioi fun t _ =>
        mul_nonneg (binetKernel_nonneg 0 t) (Real.exp_pos _).le
    · filter_upwards [eventually_gt_atTop 0] with y hy using laplace_binetKernel_zero_le hy
  have hlog_t : Tendsto (fun y : ℝ => Real.log (1 + 1 / y)) atTop (𝓝 0) := by
    rw [← Real.log_one]
    refine (Real.continuousAt_log one_ne_zero).tendsto.comp ?_
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
  have hR1_t : Tendsto R1 atTop (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => (1 / 2 : ℝ) * y⁻¹ + (1 / 2 : ℝ) * (y + 1)⁻¹)
        atTop (𝓝 0) := by
      have ha : Tendsto (fun y : ℝ => (1 / 2 : ℝ) * y⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul (1 / 2 : ℝ)
      have hb : Tendsto (fun y : ℝ => (1 / 2 : ℝ) * (y + 1)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))
          |>.const_mul (1 / 2 : ℝ)
      simpa using ha.add hb
    have h12 : Tendsto (fun y : ℝ => Real.log (1 + 1 / y) -
        ((1 / 2 : ℝ) * y⁻¹ + (1 / 2 : ℝ) * (y + 1)⁻¹)) atTop (𝓝 0) := by
      simpa using hlog_t.sub h2
    refine h12.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y (hy : 0 < y)
    simp only [R1]
    have hyne : y ≠ 0 := hy.ne'
    have hy1 : y + 1 ≠ 0 := by positivity
    field_simp; ring
  have hR_t : Tendsto R atTop (𝓝 0) := by
    have hsub : Tendsto (fun y : ℝ => y * Real.log (1 + 1 / y) - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun y => 1 / y) ?_
        (tendsto_const_nhds.div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop 1] with y (hy : 1 < y)
      have hy0 : 0 < y := by linarith
      have hu : 0 < 1 / y := by positivity
      have hup : Real.log (1 + 1 / y) ≤ 1 / y := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / y by positivity)]
      have hlo : 1 / y - (1 / y) ^ 2 ≤ Real.log (1 + 1 / y) := by
        have h1 : 1 - 1 / (1 + 1 / y) ≤ Real.log (1 + 1 / y) := by
          have := Real.log_le_sub_one_of_pos (show 0 < (1 + 1 / y)⁻¹ by positivity)
          rw [Real.log_inv] at this; simp only [one_div] at this ⊢; linarith
        have h2 : 1 / y - (1 / y) ^ 2 ≤ 1 - 1 / (1 + 1 / y) := by
          have : 1 - 1 / (1 + 1 / y) - (1 / y - (1 / y) ^ 2) = 1 / (y ^ 2 * (y + 1)) := by
            field_simp; ring
          have hpos : 0 ≤ 1 / (y ^ 2 * (y + 1)) := by positivity
          linarith
        linarith
      rw [Real.norm_eq_abs, abs_le]
      have hm1 := mul_le_mul_of_nonneg_left hup hy0.le
      have hm2 := mul_le_mul_of_nonneg_left hlo hy0.le
      have hc1 : y * (1 / y) = 1 := mul_one_div_cancel hy0.ne'
      have hc2 : y * (1 / y - (1 / y) ^ 2) = 1 - 1 / y := by field_simp
      rw [hc1] at hm1; rw [hc2] at hm2
      constructor <;> linarith
    have hsum : Tendsto (fun y : ℝ => (y * Real.log (1 + 1 / y) - 1) +
        (1 / 2 : ℝ) * Real.log (1 + 1 / y)) atTop (𝓝 0) := by
      simpa using hsub.add (hlog_t.const_mul (1 / 2 : ℝ))
    exact hsum.congr fun y => by simp only [R]; ring
  have hd1_zero : ∀ y : ℝ, 0 < y → B1 y - B1 (y + 1) - R1 y = 0 := by
    refine eq_zero_of_hasDerivAt_zero_tendsto (fun y hy => ?_) ?_
    · have hsh : HasDerivAt (fun z : ℝ => B1 (z + 1)) (B2 (y + 1)) y :=
        (hasDerivAt_laplacePow hb0 1 (show 0 < y + 1 by linarith)).comp_add_const y 1
      exact (((hasDerivAt_laplacePow hb0 1 hy).sub hsh).sub (hR1_d y hy)).congr_deriv
        (by linarith [hB2_eq y hy])
    · simpa using (hB1_t.sub (hB1_t.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))).sub hR1_t
  have hd0_zero : ∀ y : ℝ, 0 < y → B y - B (y + 1) - R y = 0 := by
    refine eq_zero_of_hasDerivAt_zero_tendsto (fun y hy => ?_) ?_
    · have h0 : HasDerivAt B (B1 y) y := by rw [hB]; exact hasDerivAt_laplacePow hb0 0 hy
      have hsh : HasDerivAt (fun z : ℝ => B (z + 1)) (B1 (y + 1)) y := by
        have h1 : HasDerivAt B (B1 (y + 1)) (y + 1) := by
          rw [hB]; exact hasDerivAt_laplacePow hb0 0 (by linarith)
        exact h1.comp_add_const y 1
      exact ((h0.sub hsh).sub (hR_d y hy)).congr_deriv (by linarith [hd1_zero y hy])
    · simpa using (hB_t.sub (hB_t.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))).sub hR_t
  have h0x := hd0_zero x hx; simp only [B, R] at h0x; linarith

/-- Binet's second log-Gamma formula (`n = 0`), proved via the Bohr-Mollerup characterization
and Stirling's asymptotic formula. -/
private lemma remainder_zero_eq_laplace {x : ℝ} (hx : 0 < x) :
    remainder 0 x = laplace (binetKernel 0) x := by
  set B : ℝ → ℝ := laplace (binetKernel 0)
  have hb0 := laplaceBound_binetKernel 0
  have hB : B = laplacePow (binetKernel 0) 0 := by ext y; simp [B, laplace, laplacePow]
  set g : ℝ → ℝ := fun y =>
    (y - 1 / 2) * Real.log y - y + (1 / 2) * Real.log (2 * Real.pi) + B y
  set f : ℝ → ℝ := fun y => Real.exp (g y)
  have hfeq : ∀ {y : ℝ}, 0 < y → f (y + 1) = y * f y := by
    intro y hy
    have hdiff := laplace_binetKernel_zero_diff hy
    have hlog : Real.log (1 + 1 / y) = Real.log (y + 1) - Real.log y := by
      have : 1 + 1 / y = (y + 1) / y := by field_simp
      rw [this, Real.log_div (by positivity) hy.ne']
    rw [hlog] at hdiff
    have hgeq : g (y + 1) = Real.log y + g y := by simp only [g, B] at hdiff ⊢; linarith
    simp only [f, hgeq, Real.exp_add, Real.exp_log hy]
  have hf_conv : ConvexOn ℝ (Ioi 0) (Real.log ∘ f) := by
    have hlg : EqOn (Real.log ∘ f) g (Ioi 0) := fun y _ => Real.log_exp (g y)
    refine (convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0) ?_
      (f' := fun y => Real.log y - 1 / (2 * y) + laplacePow (binetKernel 0) 1 y)
      (f'' := fun y => 1 / y + 1 / (2 * y ^ 2) + laplacePow (binetKernel 0) 2 y)
      ?_ ?_ ?_).congr hlg.symm
    · intro y (hy : 0 < y)
      have hc1 : ContinuousAt (fun z : ℝ =>
          (z - 1 / 2) * Real.log z - z + (1 / 2) * Real.log (2 * Real.pi)) y :=
        ((((continuousAt_id.sub continuousAt_const).mul (Real.continuousAt_log hy.ne')).sub
          continuousAt_id).add continuousAt_const)
      rw [show g = fun z => ((z - 1 / 2) * Real.log z - z + (1 / 2) * Real.log (2 * Real.pi)) +
        laplacePow (binetKernel 0) 0 z by ext z; simp [g, hB]]
      exact (hc1.add (hasDerivAt_laplacePow hb0 0 hy).continuousAt).continuousWithinAt
    · intro y hy
      rw [interior_Ioi] at hy
      have hy0 : 0 < y := hy
      have h1 : HasDerivAt (fun z : ℝ => (z - 1 / 2) * Real.log z)
          (1 * Real.log y + (y - 1 / 2) * y⁻¹) y :=
        ((hasDerivAt_id' y).sub_const (1 / 2 : ℝ)).mul (Real.hasDerivAt_log hy0.ne')
      have hd := (((h1.sub (hasDerivAt_id' y)).add_const
        ((1 / 2 : ℝ) * Real.log (2 * Real.pi))).add (hasDerivAt_laplacePow hb0 0 hy0))
      refine (hd.congr_of_eventuallyEq ?_ |>.congr_deriv ?_).hasDerivWithinAt
      · exact Filter.Eventually.of_forall fun z => by simp [g, hB]
      · have hyne : y ≠ 0 := hy0.ne'
        field_simp; ring
    · intro y hy
      rw [interior_Ioi] at hy
      have hy0 : 0 < y := hy
      have h1 := Real.hasDerivAt_log hy0.ne'
      have h2 : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) * z⁻¹) ((1 / 2 : ℝ) * (-(y ^ 2)⁻¹)) y :=
        (hasDerivAt_inv hy0.ne').const_mul (1 / 2 : ℝ)
      have hd := (h1.sub h2).add (hasDerivAt_laplacePow hb0 1 hy0)
      refine (hd.congr_of_eventuallyEq ?_ |>.congr_deriv ?_).hasDerivWithinAt
      · exact Filter.Eventually.of_forall fun z => by simp only [Pi.add_apply, Pi.sub_apply]; ring
      · have hyne : y ≠ 0 := hy0.ne'
        field_simp; ring
    · intro y hy
      rw [interior_Ioi] at hy
      have hy0 : 0 < y := hy
      have hB2 : 0 ≤ laplacePow (binetKernel 0) 2 y :=
        setIntegral_nonneg measurableSet_Ioi fun t _ =>
          mul_nonneg (mul_nonneg (sq_nonneg _) (binetKernel_nonneg 0 t)) (Real.exp_pos _).le
      have hrat : 0 ≤ 1 / y + 1 / (2 * y ^ 2) := by positivity
      linarith
  have hfact : ∀ k : ℕ, f ((k : ℝ) + 1) = (k ! : ℝ) * f 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have h1 : f (((k : ℝ) + 1) + 1) = ((k : ℝ) + 1) * f ((k : ℝ) + 1) :=
          hfeq (by positivity)
        push_cast [Nat.factorial_succ] at ih ⊢
        rw [show (k : ℝ) + 1 + 1 = ((k : ℝ) + 1) + 1 from rfl, h1, ih]; ring
  have hf1 : f 1 = 1 := by
    have hlogf1 : ∀ k : ℕ, 1 ≤ k →
        g 1 = Real.log (Real.sqrt Real.pi) - Real.log (Stirling.stirlingSeq k) + B (k : ℝ) := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hfk := congr_arg Real.log (hfact m)
      simp only [f, Real.log_exp] at hfk
      rw [Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (Real.exp_pos _).ne',
        Real.log_exp] at hfk
      have hfk2 : ((m + 1 : ℕ) : ℝ) * f ((m : ℝ) + 1) = ((m + 1)! : ℝ) * f 1 := by
        rw [hfact m, Nat.factorial_succ]; push_cast; ring
      have hst : Real.log (Stirling.stirlingSeq (m + 1)) =
          Real.log ((m + 1)! : ℝ) - (1 / 2) * Real.log (2 * ((m : ℝ) + 1)) -
            ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) - 1) := by
        unfold Stirling.stirlingSeq
        have hn : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        have hpos1 : (0 : ℝ) < ((m + 1)! : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) := by positivity
        have hpos3 : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
        rw [Real.log_div hpos1.ne' (mul_pos hpos2 hpos3).ne',
          Real.log_mul hpos2.ne' hpos3.ne', Real.log_sqrt (by positivity),
          Real.log_pow, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp, hn]
        ring
      have hlogpi : (1 / 2 : ℝ) * Real.log (2 * Real.pi) =
          (1 / 2) * Real.log 2 + Real.log (Real.sqrt Real.pi) := by
        rw [Real.log_mul two_ne_zero Real.pi_pos.ne', Real.log_sqrt Real.pi_pos.le]; ring
      have hlog2m : (1 / 2 : ℝ) * Real.log (2 * ((m : ℝ) + 1)) =
          (1 / 2) * Real.log 2 + (1 / 2) * Real.log ((m : ℝ) + 1) := by
        rw [Real.log_mul two_ne_zero hm1.ne']; ring
      have hfac_succ : Real.log ((m + 1)! : ℝ) =
          Real.log ((m : ℝ) + 1) + Real.log (m ! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul,
          Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
        push_cast; ring
      have hn : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hn, hst, hfac_succ, hlog2m]
      simp only [g, B, Real.log_one, mul_zero, zero_sub] at hfk ⊢
      linarith
    have hst_lim : Tendsto (fun k : ℕ =>
        Real.log (Real.sqrt Real.pi) - Real.log (Stirling.stirlingSeq k) + B (k : ℝ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq k)) atTop
          (𝓝 (Real.log (Real.sqrt Real.pi))) :=
        (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
          Stirling.tendsto_stirlingSeq_sqrt_pi
      have h2 : Tendsto (fun k : ℕ => B (k : ℝ)) atTop (𝓝 0) := by
        set C0 : ℝ := 2 * ∑' j : ℕ, 1 / twoPiMul j ^ 2
        refine squeeze_zero' ?_ ?_
          (show Tendsto (fun k : ℕ => C0 / (k : ℝ)) atTop (𝓝 0) from
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        · filter_upwards [eventually_ge_atTop 1] with k _
          exact setIntegral_nonneg measurableSet_Ioi fun t _ =>
            mul_nonneg (binetKernel_nonneg 0 t) (Real.exp_pos _).le
        · filter_upwards [eventually_ge_atTop 1] with k hk
          exact laplace_binetKernel_zero_le (Nat.cast_pos.mpr (by omega))
      simpa using ((tendsto_const_nhds (x := Real.log (Real.sqrt Real.pi))).sub h1).add h2
    have hg1 : g 1 = 0 := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hst_lim
      filter_upwards [eventually_ge_atTop 1] with k hk using hlogf1 k hk
    simp [f, hg1]
  have heq := Real.eq_Gamma_of_log_convex hf_conv hfeq
    (fun {_} _ => Real.exp_pos _) hf1 hx
  have hlog := congr_arg Real.log heq
  simp only [f, Real.log_exp, g] at hlog
  simp only [remainder, pow_zero, one_mul, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
    Finset.sum_empty, sub_zero]
  linarith

/-- Truncated Binet-Stirling integral representation for all `n : ℕ` and `x > 0`. -/
private lemma remainder_eq_laplace (n : ℕ) {x : ℝ} (hx : 0 < x) :
    remainder n x = laplace (binetKernel n) x := by
  induction n with
  | zero => exact remainder_zero_eq_laplace hx
  | succ n ih =>
      have hrec : remainder (n + 1) x =
          -(remainder n x - (-1 : ℝ) ^ n * (bernoulli (2 * (n + 1)) : ℝ) /
            (2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) * x ^ (2 * (n + 1) - 1))) := by
        unfold remainder
        rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), pow_succ]
        ring
      rw [hrec, ih]
      have hker : ∀ t : ℝ, binetKernel n t + binetKernel (n + 1) t =
          (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1))) * t ^ (2 * n) := by
        intro t
        unfold binetKernel
        have hts : (∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1))) * t ^ (2 * n) =
            ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1)) * t ^ (2 * n) := tsum_mul_right.symm
        rw [← mul_add, ← (summable_binetKernel n t).tsum_add (summable_binetKernel (n + 1) t),
          mul_assoc, hts]
        congr 1; exact tsum_congr fun j => by
          have hc : 0 < twoPiMul j := twoPiMul_pos j
          have hpos : t ^ 2 + twoPiMul j ^ 2 ≠ 0 := by positivity
          have hcne : twoPiMul j ≠ 0 := hc.ne'
          rw [show 2 * (n + 1) = 2 * n + 2 from rfl, pow_add, pow_add]
          field_simp; ring
      have hadd : laplace (binetKernel n) x + laplace (binetKernel (n + 1)) x =
          (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1))) *
            ((2 * n)! : ℝ) / x ^ (2 * n + 1) := by
        simp only [laplace]
        have hi1 : IntegrableOn (fun t => binetKernel n t * Real.exp (-x * t)) (Ioi 0) := by
          simpa using integrableOn_laplacePow (laplaceBound_binetKernel n) 0 hx
        have hi2 : IntegrableOn (fun t => binetKernel (n + 1) t * Real.exp (-x * t)) (Ioi 0) := by
          simpa using integrableOn_laplacePow (laplaceBound_binetKernel (n + 1)) 0 hx
        rw [← integral_add hi1 hi2]
        have hc : ∫ t in Ioi (0 : ℝ),
            (binetKernel n t * Real.exp (-x * t) + binetKernel (n + 1) t * Real.exp (-x * t)) =
            ∫ t in Ioi (0 : ℝ), (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1))) *
              (t ^ (2 * n) * Real.exp (-x * t)) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ => by
            rw [← add_mul, hker t, mul_assoc]
        rw [hc, integral_const_mul, integral_pow_mul_exp_neg (2 * n) hx, mul_div_assoc]
      have hzeta : 2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1)) =
          (-1 : ℝ) ^ n * (bernoulli (2 * (n + 1)) : ℝ) / ((2 * (n + 1))! : ℝ) := by
        have h := (hasSum_inv_twoPiMul_pow (Nat.succ_ne_zero n)).tsum_eq
        have h1 : 2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1)) =
            ∑' j : ℕ, 2 / twoPiMul j ^ (2 * (n + 1)) := by
          rw [← tsum_mul_left]; exact tsum_congr fun j => by ring
        have h2 : (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ n := by rw [pow_succ, pow_succ]; ring
        rw [h1, h, h2]
      have hfac : ((2 * (n + 1))! : ℝ) =
          2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) * ((2 * n)! : ℝ) := by
        rw [show 2 * (n + 1) = 2 * n + 2 from rfl, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hterm : (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * (n + 1))) *
          ((2 * n)! : ℝ) / x ^ (2 * n + 1) =
          (-1 : ℝ) ^ n * (bernoulli (2 * (n + 1)) : ℝ) /
            (2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) *
              x ^ (2 * (n + 1) - 1)) := by
        rw [hzeta, hfac, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
        have hfne : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h1ne : (2 * ((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        have h2ne : (2 * ((n + 1 : ℕ) : ℝ) - 1) ≠ 0 := by
          have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          linarith
        have hxne : x ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hx.ne'
        field_simp
      linarith

private lemma deriv_remainder_eq_laplace (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x =
      laplace (fun t => t ^ m * binetKernel n t) x := by
  have hev : remainder n =ᶠ[𝓝 x] laplace (binetKernel n) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using remainder_eq_laplace n hy
  rw [hev.iteratedDeriv_eq, neg_one_pow_iteratedDeriv_laplace (laplaceBound_binetKernel n) m hx]
  rfl

/-! ### Section 3: Exact Riemann-Liouville fractional Laplace kernel via Fubini -/

private noncomputable def hSin (k : ℕ) (s : ℝ) : ℝ :=
  (1 + s ^ 2) ^ (-(k : ℝ) / 2) * Real.sin ((k : ℝ) * Real.arctan s)

private noncomputable def hCos (k : ℕ) (s : ℝ) : ℝ :=
  (1 + s ^ 2) ^ (-(k : ℝ) / 2) * Real.cos ((k : ℝ) * Real.arctan s)

private lemma abs_hSin_le (k : ℕ) (s : ℝ) : |hSin k s| ≤ (1 + s ^ 2) ^ (-(k : ℝ) / 2) := by
  have hp : 0 < (1 + s ^ 2) ^ (-(k : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  unfold hSin
  rw [abs_mul, abs_of_pos hp]
  exact mul_le_of_le_one_right hp.le (Real.abs_sin_le_one _)

private lemma abs_hSin_le_one (k : ℕ) (s : ℝ) : |hSin k s| ≤ 1 :=
  (abs_hSin_le k s).trans <| Real.rpow_le_one_of_one_le_of_nonpos
    (by nlinarith [sq_nonneg s]) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)

private lemma abs_hCos_le_one (k : ℕ) (s : ℝ) : |hCos k s| ≤ 1 := by
  have hp : 0 < (1 + s ^ 2) ^ (-(k : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  unfold hCos
  rw [abs_mul, abs_of_pos hp]
  exact (mul_le_of_le_one_right hp.le (Real.abs_cos_le_one _)).trans <|
    Real.rpow_le_one_of_one_le_of_nonpos
      (by nlinarith [sq_nonneg s]) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)

private lemma hasDerivAt_hCos (k : ℕ) (s : ℝ) :
    HasDerivAt (hCos k) (-(k : ℝ) * hSin (k + 1) s) s := by
  have h1s : 0 < 1 + s ^ 2 := by positivity
  have hr : HasDerivAt (fun u : ℝ => (1 + u ^ 2) ^ (-(k : ℝ) / 2))
      ((1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * ((-(k : ℝ) / 2) * (2 * s))) s := by
    have hq : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add (1 : ℝ)
    exact (hq.rpow_const (Or.inl h1s.ne')).congr_deriv (by ring)
  have hc : HasDerivAt (fun u : ℝ => Real.cos ((k : ℝ) * Real.arctan u))
      (-Real.sin ((k : ℝ) * Real.arctan s) * ((k : ℝ) * (1 + s ^ 2)⁻¹)) s := by
    simpa [one_div] using ((Real.hasDerivAt_arctan s).const_mul (k : ℝ)).cos
  refine (hr.mul hc).congr_deriv ?_
  unfold hSin
  push_cast
  have hsin_add : Real.sin (((k : ℝ) + 1) * Real.arctan s) =
      Real.sin ((k : ℝ) * Real.arctan s) * Real.cos (Real.arctan s) +
        Real.cos ((k : ℝ) * Real.arctan s) * Real.sin (Real.arctan s) := by
    rw [add_mul, one_mul, Real.sin_add]
  rw [hsin_add, Real.cos_arctan, Real.sin_arctan, Real.sqrt_eq_rpow]
  have hp1 : (1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ)) =
      (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) := by
    rw [one_div, ← Real.rpow_neg h1s.le, ← Real.rpow_add h1s]; congr 1; ring
  have hp2 : (1 + s ^ 2) ^ (-(k : ℝ) / 2) * (1 + s ^ 2)⁻¹ =
      (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1s]; ring_nf
  have hrew : -(k : ℝ) * ((1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) *
      (Real.sin ((k : ℝ) * Real.arctan s) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ)) +
        Real.cos ((k : ℝ) * Real.arctan s) * (s / (1 + s ^ 2) ^ (1 / 2 : ℝ)))) =
      -(k : ℝ) * ((1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ))) *
        (Real.sin ((k : ℝ) * Real.arctan s) + s * Real.cos ((k : ℝ) * Real.arctan s)) := by ring
  have hrew2 : (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * (-(k : ℝ) / 2 * (2 * s)) *
        Real.cos ((k : ℝ) * Real.arctan s) +
      (1 + s ^ 2) ^ (-(k : ℝ) / 2) *
        (-Real.sin ((k : ℝ) * Real.arctan s) * ((k : ℝ) * (1 + s ^ 2)⁻¹)) =
      -(k : ℝ) * (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * s * Real.cos ((k : ℝ) * Real.arctan s) -
        (k : ℝ) * ((1 + s ^ 2) ^ (-(k : ℝ) / 2) * (1 + s ^ 2)⁻¹) *
          Real.sin ((k : ℝ) * Real.arctan s) := by ring
  rw [hrew, hp1, hrew2, hp2]
  ring

private lemma hasDerivAt_hSin (k : ℕ) (s : ℝ) :
    HasDerivAt (hSin k) ((k : ℝ) * hCos (k + 1) s) s := by
  have h1s : 0 < 1 + s ^ 2 := by positivity
  have hr : HasDerivAt (fun u : ℝ => (1 + u ^ 2) ^ (-(k : ℝ) / 2))
      ((1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * ((-(k : ℝ) / 2) * (2 * s))) s := by
    have hq : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add (1 : ℝ)
    exact (hq.rpow_const (Or.inl h1s.ne')).congr_deriv (by ring)
  have hs : HasDerivAt (fun u : ℝ => Real.sin ((k : ℝ) * Real.arctan u))
      (Real.cos ((k : ℝ) * Real.arctan s) * ((k : ℝ) * (1 + s ^ 2)⁻¹)) s := by
    simpa [one_div] using ((Real.hasDerivAt_arctan s).const_mul (k : ℝ)).sin
  refine (hr.mul hs).congr_deriv ?_
  unfold hCos
  push_cast
  have hcos_add : Real.cos (((k : ℝ) + 1) * Real.arctan s) =
      Real.cos ((k : ℝ) * Real.arctan s) * Real.cos (Real.arctan s) -
        Real.sin ((k : ℝ) * Real.arctan s) * Real.sin (Real.arctan s) := by
    rw [add_mul, one_mul, Real.cos_add]
  rw [hcos_add, Real.cos_arctan, Real.sin_arctan, Real.sqrt_eq_rpow]
  have hp1 : (1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ)) =
      (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) := by
    rw [one_div, ← Real.rpow_neg h1s.le, ← Real.rpow_add h1s]; congr 1; ring
  have hp2 : (1 + s ^ 2) ^ (-(k : ℝ) / 2) * (1 + s ^ 2)⁻¹ =
      (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1s]; ring_nf
  have hrew : (k : ℝ) * ((1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) *
      (Real.cos ((k : ℝ) * Real.arctan s) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ)) -
        Real.sin ((k : ℝ) * Real.arctan s) * (s / (1 + s ^ 2) ^ (1 / 2 : ℝ)))) =
      (k : ℝ) * ((1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) * (1 / (1 + s ^ 2) ^ (1 / 2 : ℝ))) *
        (Real.cos ((k : ℝ) * Real.arctan s) - s * Real.sin ((k : ℝ) * Real.arctan s)) := by ring
  have hrew2 : (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * (-(k : ℝ) / 2 * (2 * s)) *
        Real.sin ((k : ℝ) * Real.arctan s) +
      (1 + s ^ 2) ^ (-(k : ℝ) / 2) *
        (Real.cos ((k : ℝ) * Real.arctan s) * ((k : ℝ) * (1 + s ^ 2)⁻¹)) =
      -(k : ℝ) * (1 + s ^ 2) ^ (-(k : ℝ) / 2 - 1) * s * Real.sin ((k : ℝ) * Real.arctan s) +
        (k : ℝ) * ((1 + s ^ 2) ^ (-(k : ℝ) / 2) * (1 + s ^ 2)⁻¹) *
          Real.cos ((k : ℝ) * Real.arctan s) := by ring
  rw [hrew, hp1, hrew2, hp2]
  ring

private lemma continuous_hSin (k : ℕ) : Continuous (hSin k) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_hSin k s).continuousAt

private lemma continuous_hCos (k : ℕ) : Continuous (hCos k) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_hCos k s).continuousAt

private lemma ibp_hCos (k : ℕ) {y : ℝ} (hy : 0 < y) :
    (k : ℝ) * ∫ s in Ioi (0 : ℝ), hSin (k + 1) s * Real.exp (-y * s) =
      1 - y * ∫ s in Ioi (0 : ℝ), hCos k s * Real.exp (-y * s) := by
  have hint1 : IntegrableOn (fun s : ℝ => hSin (k + 1) s * Real.exp (-y * s)) (Ioi 0) :=
    (show IntegrableOn (fun s : ℝ => Real.exp (-y * s)) (Ioi 0) volume from
      by simpa using integrableOn_pow_mul_exp_neg 0 hy).mono'
      ((show Continuous fun s : ℝ => hSin (k + 1) s * Real.exp (-y * s) from
        (continuous_hSin (k + 1)).mul
          (continuous_const.mul continuous_id').rexp).aestronglyMeasurable)
      (by filter_upwards with s
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hSin_le_one _ s))
  have hint2 : IntegrableOn (fun s : ℝ => hCos k s * Real.exp (-y * s)) (Ioi 0) :=
    (show IntegrableOn (fun s : ℝ => Real.exp (-y * s)) (Ioi 0) volume from
      by simpa using integrableOn_pow_mul_exp_neg 0 hy).mono'
      ((show Continuous fun s : ℝ => hCos k s * Real.exp (-y * s) from
        (continuous_hCos k).mul
          (continuous_const.mul continuous_id').rexp).aestronglyMeasurable)
      (by filter_upwards with s
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hCos_le_one _ s))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun s => hCos k s * Real.exp (-y * s))
    (f' := fun s => (-(k : ℝ) * hSin (k + 1) s - y * hCos k s) * Real.exp (-y * s))
    (fun s _ => by
      exact ((hasDerivAt_hCos k s).mul
        (show HasDerivAt (fun u => Real.exp (-y * u)) (-y * Real.exp (-y * s)) s from
          ((hasDerivAt_id' s).const_mul (-y)).exp.congr_deriv (by ring))).congr_deriv (by ring))
    (MeasureTheory.IntegrableOn.congr_fun ((hint1.const_mul (-(k : ℝ))).sub (hint2.const_mul y))
      (fun s _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi)
    (squeeze_zero_norm (fun s => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hCos_le_one k s))
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hy))))
  have hf0 : hCos k 0 * Real.exp (-y * 0) = 1 := by simp [hCos]
  rw [hf0] at hftc
  have hsplit : ∫ s in Ioi (0 : ℝ),
      (-(k : ℝ) * hSin (k + 1) s - y * hCos k s) * Real.exp (-y * s) =
      -(k : ℝ) * (∫ s in Ioi (0 : ℝ), hSin (k + 1) s * Real.exp (-y * s)) -
        y * (∫ s in Ioi (0 : ℝ), hCos k s * Real.exp (-y * s)) := by
    have heq : (fun s : ℝ => (-(k : ℝ) * hSin (k + 1) s - y * hCos k s) * Real.exp (-y * s)) =
        fun s => -(k : ℝ) * (hSin (k + 1) s * Real.exp (-y * s)) -
          y * (hCos k s * Real.exp (-y * s)) := by ext s; ring
    rw [heq, integral_sub (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsplit] at hftc
  linarith

private lemma ibp_hSin (k : ℕ) {y : ℝ} (hy : 0 < y) :
    (k : ℝ) * ∫ s in Ioi (0 : ℝ), hCos (k + 1) s * Real.exp (-y * s) =
      y * ∫ s in Ioi (0 : ℝ), hSin k s * Real.exp (-y * s) := by
  have hint1 : IntegrableOn (fun s : ℝ => hCos (k + 1) s * Real.exp (-y * s)) (Ioi 0) :=
    (show IntegrableOn (fun s : ℝ => Real.exp (-y * s)) (Ioi 0) volume from
      by simpa using integrableOn_pow_mul_exp_neg 0 hy).mono'
      ((show Continuous fun s : ℝ => hCos (k + 1) s * Real.exp (-y * s) from
        (continuous_hCos (k + 1)).mul
          (continuous_const.mul continuous_id').rexp).aestronglyMeasurable)
      (by filter_upwards with s
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hCos_le_one _ s))
  have hint2 : IntegrableOn (fun s : ℝ => hSin k s * Real.exp (-y * s)) (Ioi 0) :=
    (show IntegrableOn (fun s : ℝ => Real.exp (-y * s)) (Ioi 0) volume from
      by simpa using integrableOn_pow_mul_exp_neg 0 hy).mono'
      ((show Continuous fun s : ℝ => hSin k s * Real.exp (-y * s) from
        (continuous_hSin k).mul
          (continuous_const.mul continuous_id').rexp).aestronglyMeasurable)
      (by filter_upwards with s
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hSin_le_one _ s))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun s => hSin k s * Real.exp (-y * s))
    (f' := fun s => ((k : ℝ) * hCos (k + 1) s - y * hSin k s) * Real.exp (-y * s))
    (fun s _ => by
      exact ((hasDerivAt_hSin k s).mul
        (show HasDerivAt (fun u => Real.exp (-y * u)) (-y * Real.exp (-y * s)) s from
          ((hasDerivAt_id' s).const_mul (-y)).exp.congr_deriv (by ring))).congr_deriv (by ring))
    (MeasureTheory.IntegrableOn.congr_fun ((hint1.const_mul (k : ℝ)).sub (hint2.const_mul y))
      (fun s _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi)
    (squeeze_zero_norm (fun s => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hSin_le_one k s))
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hy))))
  have hf0 : hSin k 0 * Real.exp (-y * 0) = 0 := by simp [hSin]
  rw [hf0] at hftc
  have hsplit : ∫ s in Ioi (0 : ℝ),
      ((k : ℝ) * hCos (k + 1) s - y * hSin k s) * Real.exp (-y * s) =
      (k : ℝ) * (∫ s in Ioi (0 : ℝ), hCos (k + 1) s * Real.exp (-y * s)) -
        y * (∫ s in Ioi (0 : ℝ), hSin k s * Real.exp (-y * s)) := by
    have heq : (fun s : ℝ => ((k : ℝ) * hCos (k + 1) s - y * hSin k s) * Real.exp (-y * s)) =
        fun s => (k : ℝ) * (hCos (k + 1) s * Real.exp (-y * s)) -
          y * (hSin k s * Real.exp (-y * s)) := by ext s; ring
    rw [heq, integral_sub (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsplit] at hftc
  linarith

private lemma laplace_rat_eq_hSin :
    ∀ (N : ℕ), 1 ≤ N → ∀ {y : ℝ}, 0 < y →
      y ^ (N - 1) * (∫ s in Ioi (0 : ℝ), s ^ N / (1 + s ^ 2) * Real.exp (-y * s)) =
        ((N - 1)! : ℝ) * ∫ s in Ioi (0 : ℝ), hSin N s * Real.exp (-y * s)
  | 0, h, _, _ => by omega
  | 1, _, y, _ => by
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      have h1s : 0 < 1 + s ^ 2 := by positivity
      simp only [hSin, Nat.cast_one, one_mul, Real.sin_arctan, Real.sqrt_eq_rpow, pow_one]
      have hrew : (1 + s ^ 2) ^ (-(1 : ℝ) / 2) * (s / (1 + s ^ 2) ^ (1 / 2 : ℝ)) =
          s * ((1 + s ^ 2) ^ (-(1 : ℝ) / 2) * ((1 + s ^ 2) ^ (1 / 2 : ℝ))⁻¹) := by ring
      rw [hrew, ← Real.rpow_neg h1s.le, ← Real.rpow_add h1s]
      norm_num
      rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  | 2, _, y, hy => by
      have hibp := ibp_hCos 1 hy
      simp only [Nat.cast_one, one_mul, show 2 - 1 = 1 from rfl, pow_one, Nat.factorial_one]
        at hibp ⊢
      have hc1 : ∀ s : ℝ, hCos 1 s = 1 / (1 + s ^ 2) := fun s => by
        have h1s : 0 < 1 + s ^ 2 := by positivity
        simp only [hCos, Nat.cast_one, one_mul, Real.cos_arctan, Real.sqrt_eq_rpow, one_div,
          ← Real.rpow_neg h1s.le, ← Real.rpow_add h1s]
        norm_num
        rw [Real.rpow_neg_one]
      have hint0 := integrableOn_pow_mul_exp_neg 0 hy
      have hintc : IntegrableOn (fun s : ℝ => 1 / (1 + s ^ 2) * Real.exp (-y * s)) (Ioi 0) :=
        hint0.mono'
          (((continuous_const.div (continuous_const.add (continuous_pow 2))
            fun s : ℝ => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg s))).mul
            (Real.continuous_exp.comp
              (continuous_const.mul continuous_id'))).aestronglyMeasurable)
          (by filter_upwards with s
              simp only [pow_zero, one_mul, norm_mul,
                Real.norm_of_nonneg (Real.exp_pos _).le]
              refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
              rw [Real.norm_of_nonneg (by positivity)]
              exact div_le_one_of_le₀ (by nlinarith [sq_nonneg s]) (by positivity))
      have hdecomp : ∫ s in Ioi (0 : ℝ), s ^ 2 / (1 + s ^ 2) * Real.exp (-y * s) =
          (∫ s in Ioi (0 : ℝ), s ^ 0 * Real.exp (-y * s)) -
            ∫ s in Ioi (0 : ℝ), 1 / (1 + s ^ 2) * Real.exp (-y * s) := by
        rw [← integral_sub hint0 hintc]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        have : 1 + s ^ 2 ≠ 0 := by positivity
        field_simp; ring
      rw [hdecomp, integral_pow_mul_exp_neg 0 hy, hibp]
      simp_rw [hc1]
      have hyne : y ≠ 0 := hy.ne'
      simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
      field_simp
  | N + 3, _, y, hy => by
      have ih := laplace_rat_eq_hSin (N + 1) (by omega) hy
      set m : ℕ := N + 1
      have hm1 : 1 ≤ m := by omega
      have hintm := integrableOn_pow_mul_exp_neg m hy
      have hintr : IntegrableOn (fun s : ℝ => s ^ m / (1 + s ^ 2) * Real.exp (-y * s)) (Ioi 0) :=
        hintm.mono'
          ((((continuous_pow m).div (continuous_const.add (continuous_pow 2))
            fun s : ℝ => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg s))).mul
            (Real.continuous_exp.comp
              (continuous_const.mul continuous_id'))).aestronglyMeasurable)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
              rw [norm_mul, norm_div, Real.norm_of_nonneg (pow_nonneg hs.le m),
                Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
              gcongr
              exact div_le_self (pow_nonneg hs.le m) (by nlinarith [sq_nonneg s]))
      have hdecomp : ∫ s in Ioi (0 : ℝ), s ^ (m + 2) / (1 + s ^ 2) * Real.exp (-y * s) =
          (∫ s in Ioi (0 : ℝ), s ^ m * Real.exp (-y * s)) -
            ∫ s in Ioi (0 : ℝ), s ^ m / (1 + s ^ 2) * Real.exp (-y * s) := by
        rw [← integral_sub hintm hintr]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        have : 1 + s ^ 2 ≠ 0 := by positivity
        rw [pow_add]; field_simp; ring
      have hlhs : y ^ (m + 1) *
          (∫ s in Ioi (0 : ℝ), s ^ (m + 2) / (1 + s ^ 2) * Real.exp (-y * s)) =
          (m ! : ℝ) - y ^ 2 *
            (y ^ (m - 1) * ∫ s in Ioi (0 : ℝ), s ^ m / (1 + s ^ 2) * Real.exp (-y * s)) := by
        rw [hdecomp, integral_pow_mul_exp_neg m hy, mul_sub,
          mul_div_cancel₀ _ (pow_ne_zero _ hy.ne')]
        have hpow : y ^ (m + 1) = y ^ 2 * y ^ (m - 1) := by
          rw [← pow_add, show 2 + (m - 1) = m + 1 by omega]
        rw [hpow, mul_assoc]
      have h1 := ibp_hCos (m + 1) hy
      have h2 := ibp_hSin m hy
      have hrhs : ((m + 1)! : ℝ) *
          (∫ s in Ioi (0 : ℝ), hSin (m + 2) s * Real.exp (-y * s)) =
          (m ! : ℝ) - y ^ 2 *
            (((m - 1)! : ℝ) * ∫ s in Ioi (0 : ℝ), hSin m s * Real.exp (-y * s)) := by
        have hfac1 : ((m + 1)! : ℝ) = (m ! : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfac2 : (m ! : ℝ) = ((m - 1)! : ℝ) * (m : ℝ) := by
          simp only [m, Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
        rw [hfac1, mul_assoc, h1, mul_sub, mul_one]
        have : (m ! : ℝ) * (y * ∫ s in Ioi (0 : ℝ), hCos (m + 1) s * Real.exp (-y * s)) =
            y * ((m - 1)! : ℝ) *
              ((m : ℝ) * ∫ s in Ioi (0 : ℝ), hCos (m + 1) s * Real.exp (-y * s)) := by
          rw [hfac2]; ring
        rw [this, h2]; ring
      change y ^ (m + 1) * (∫ s in Ioi (0 : ℝ), s ^ (m + 2) / (1 + s ^ 2) * Real.exp (-y * s)) =
        ((m + 1)! : ℝ) * ∫ s in Ioi (0 : ℝ), hSin (m + 2) s * Real.exp (-y * s)
      rw [hlhs, ih, hrhs]

private noncomputable def gKernel (N : ℕ) (x : ℝ) : ℝ :=
  hSin N (x / (N : ℝ))

private noncomputable def gPrim (N : ℕ) (x : ℝ) : ℝ :=
  ((N : ℝ) / ((N : ℝ) - 1)) * (1 - hCos (N - 1) (x / (N : ℝ)))

private noncomputable def fracKernel (N : ℕ) (θ y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..y, (y - x) ^ (-θ) * gKernel N x

private lemma abs_gKernel_le (N : ℕ) (x : ℝ) :
    |gKernel N x| ≤ (1 + (x / (N : ℝ)) ^ 2) ^ (-(N : ℝ) / 2) :=
  abs_hSin_le N (x / (N : ℝ))

private lemma abs_gKernel_le_one (N : ℕ) (x : ℝ) : |gKernel N x| ≤ 1 :=
  abs_hSin_le_one N (x / (N : ℝ))

private lemma hasDerivAt_gPrim {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    HasDerivAt (gPrim N) (gKernel N x) x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hc : HasDerivAt (fun u : ℝ => hCos (N - 1) (u / (N : ℝ)))
      (-((N - 1 : ℕ) : ℝ) * hSin (N - 1 + 1) (x / (N : ℝ)) * ((1 : ℝ) / (N : ℝ))) x := by
    have h1 := hasDerivAt_hCos (N - 1) (x / (N : ℝ))
    have h2 : HasDerivAt (fun u : ℝ => u / (N : ℝ)) ((1 : ℝ) / (N : ℝ)) x := by
      simpa [one_div] using (hasDerivAt_id' x).div_const (N : ℝ)
    exact h1.comp x h2
  refine ((hc.const_sub (1 : ℝ)).const_mul ((N : ℝ) / ((N : ℝ) - 1))).congr_deriv ?_
  unfold gKernel
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  field_simp

private lemma gPrim_zero (N : ℕ) : gPrim N 0 = 0 := by
  simp [gPrim, hCos]

private lemma gPrim_bounds {N : ℕ} (hN : 4 ≤ N) (x : ℝ) :
    0 ≤ gPrim N x ∧ gPrim N x ≤ 3 := by
  have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hrat0 : 0 ≤ (N : ℝ) / ((N : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  have hrat : (N : ℝ) / ((N : ℝ) - 1) ≤ 4 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hc := abs_le.mp (abs_hCos_le_one (N - 1) (x / (N : ℝ)))
  unfold gPrim
  exact ⟨mul_nonneg hrat0 (by linarith), by nlinarith⟩

private lemma gPrim_ge {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    1 - (1 + (x / (N : ℝ)) ^ 2) ^ (-((N : ℝ) - 1) / 2) ≤ gPrim N x := by
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : 1 ≤ (N : ℝ) / ((N : ℝ) - 1) :=
    (one_le_div (by linarith)).mpr (by linarith)
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hc : hCos (N - 1) (x / (N : ℝ)) ≤ (1 + (x / (N : ℝ)) ^ 2) ^ (-((N : ℝ) - 1) / 2) := by
    unfold hCos
    rw [hcast]
    exact mul_le_of_le_one_right (Real.rpow_pos_of_pos (by positivity) _).le (Real.cos_le_one _)
  have hnn : 0 ≤ 1 - hCos (N - 1) (x / (N : ℝ)) := by
    linarith [(abs_le.mp (abs_hCos_le_one (N - 1) (x / (N : ℝ)))).2]
  unfold gPrim
  calc 1 - (1 + (x / (N : ℝ)) ^ 2) ^ (-((N : ℝ) - 1) / 2)
      ≤ 1 - hCos (N - 1) (x / (N : ℝ)) := by linarith
    _ ≤ ((N : ℝ) / ((N : ℝ) - 1)) * (1 - hCos (N - 1) (x / (N : ℝ))) :=
        le_mul_of_one_le_left hnn h1

private lemma intervalIntegrable_rpow_sub {θ y : ℝ} (hθ : θ < 1) (_hy : 0 ≤ y) :
    IntervalIntegrable (fun x : ℝ => (y - x) ^ (-θ)) volume 0 y := by
  have h : IntervalIntegrable (fun w : ℝ => w ^ (-θ)) volume 0 y :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 := h.comp_sub_left y
  simpa using h2.symm

private lemma integral_rpow_sub {θ y : ℝ} (hθ : θ < 1) (_hy : 0 ≤ y) :
    ∫ x in (0 : ℝ)..y, (y - x) ^ (-θ) = y ^ (1 - θ) / (1 - θ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun w : ℝ => w ^ (-θ)) y, sub_self, sub_zero,
    integral_rpow (Or.inl (by linarith))]
  rw [show -θ + 1 = 1 - θ by ring, Real.zero_rpow (by linarith), sub_zero]

private lemma intervalIntegrable_fracKernel (N : ℕ) {θ y : ℝ} (hθ : θ < 1) (hy : 0 ≤ y) :
    IntervalIntegrable (fun x : ℝ => (y - x) ^ (-θ) * gKernel N x) volume 0 y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
  have hdom := (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
    (intervalIntegrable_rpow_sub hθ hy)
  refine hdom.mono' ?_ ?_
  · exact (((continuous_const.sub continuous_id').measurable.pow_const (-θ)).mul
      ((continuous_hSin N).comp (continuous_id'.div_const _)).measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hsub : 0 ≤ y - x := sub_nonneg.mpr hx.2
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hsub _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hsub _) (abs_gKernel_le_one N x)

private lemma abs_fracKernel_le (N : ℕ) {θ y : ℝ} (hθ : θ < 1) (hy : 0 ≤ y) :
    |fracKernel N θ y| ≤ y ^ (1 - θ) / (1 - θ) := by
  unfold fracKernel
  rw [intervalIntegral.integral_of_le hy]
  have hdom := (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
    (intervalIntegrable_rpow_sub hθ hy)
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
    (intervalIntegrable_fracKernel N hθ hy)
  calc |∫ x in Ioc (0 : ℝ) y, (y - x) ^ (-θ) * gKernel N x|
      ≤ ∫ x in Ioc (0 : ℝ) y, ‖(y - x) ^ (-θ) * gKernel N x‖ :=
        Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioc (0 : ℝ) y, (y - x) ^ (-θ) := by
        refine setIntegral_mono_on hint.norm hdom measurableSet_Ioc fun x hx => ?_
        have hsub : 0 ≤ y - x := sub_nonneg.mpr hx.2
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hsub _), Real.norm_eq_abs]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hsub _) (abs_gKernel_le_one N x)
    _ = y ^ (1 - θ) / (1 - θ) := by
        rw [← intervalIntegral.integral_of_le hy, integral_rpow_sub hθ hy]

private lemma continuousOn_fracKernel (N : ℕ) {θ : ℝ} (_hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ContinuousOn (fracKernel N θ) (Ici 0) := by
  have hsub : ∀ y : ℝ, 0 ≤ y →
      fracKernel N θ y = y ^ (1 - θ) * ∫ u in (0 : ℝ)..1, u ^ (-θ) * gKernel N (y * (1 - u)) := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hypos
    · simp [fracKernel, Real.zero_rpow (by linarith : 1 - θ ≠ 0)]
    unfold fracKernel
    have hcv := intervalIntegral.integral_comp_sub_left
      (fun w => w ^ (-θ) * gKernel N (y - w)) y (a := 0) (b := y)
    simp only [sub_sub_cancel, sub_self, sub_zero] at hcv
    rw [hcv]
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun w => w ^ (-θ) * gKernel N (y - w)) hypos.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hmul
    have hmul' : ∫ w in (0 : ℝ)..y, w ^ (-θ) * gKernel N (y - w) =
        y * ∫ u in (0 : ℝ)..1, (y * u) ^ (-θ) * gKernel N (y - y * u) := by
      rw [← inv_mul_eq_iff_eq_mul₀ hypos.ne', ← hmul]
    have hcm : y * ∫ u in (0 : ℝ)..1, (y * u) ^ (-θ) * gKernel N (y - y * u) =
        ∫ u in (0 : ℝ)..1, y * ((y * u) ^ (-θ) * gKernel N (y - y * u)) :=
      (intervalIntegral.integral_const_mul y _).symm
    have hcm2 : y ^ (1 - θ) * ∫ u in (0 : ℝ)..1, u ^ (-θ) * gKernel N (y * (1 - u)) =
        ∫ u in (0 : ℝ)..1, y ^ (1 - θ) * (u ^ (-θ) * gKernel N (y * (1 - u))) :=
      (intervalIntegral.integral_const_mul (y ^ (1 - θ)) _).symm
    rw [hmul', hcm, hcm2]
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu0 : 0 ≤ u := (by simpa using hu : u ∈ Icc (0 : ℝ) 1).1
    rw [Real.mul_rpow hypos.le hu0, show y - y * u = y * (1 - u) by ring]
    have hyp : y * y ^ (-θ) = y ^ (1 - θ) := by
      have h := Real.rpow_add hypos 1 (-θ); rw [Real.rpow_one] at h; rw [← h]; ring_nf
    calc y * ((y ^ (-θ) * u ^ (-θ)) * gKernel N (y * (1 - u)))
        = (y * y ^ (-θ)) * (u ^ (-θ) * gKernel N (y * (1 - u))) := by ring
      _ = y ^ (1 - θ) * (u ^ (-θ) * gKernel N (y * (1 - u))) := by rw [hyp]
  refine ContinuousOn.congr ?_ fun y (hy : 0 ≤ y) => hsub y hy
  refine (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith)).mul ?_
  have hcont_int : Continuous fun y : ℝ =>
      ∫ u in (0 : ℝ)..1, u ^ (-θ) * gKernel N (y * (1 - u)) := by
    refine intervalIntegral.continuous_of_dominated_interval
      (bound := fun u : ℝ => u ^ (-θ)) (fun y => ?_) (fun y => ?_)
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)) ?_
    · refine Measurable.aestronglyMeasurable ((measurable_id.pow_const (-θ)).mul ?_)
      exact ((continuous_hSin N).comp
        ((continuous_const.mul (continuous_const.sub continuous_id')).div_const _)).measurable
    · filter_upwards with u hu
      have hu0 : 0 ≤ u := (by simpa using hu : u ∈ Ioc (0 : ℝ) 1).1.le
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu0 _), Real.norm_eq_abs]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hu0 _) (abs_gKernel_le_one N _)
    · filter_upwards with u _
      exact continuous_const.mul ((continuous_hSin N).comp
        ((continuous_id'.mul continuous_const).div_const _))
  exact hcont_int.continuousOn

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b56f7b7c224a079c0d7aa4a41e2985628bc5e8bb/proofs/arxiv-2610.33699.lean#L1862-L1899 (via LTS Wiki)
private lemma scaled_fracKernel {N : ℕ} (hNpos : (0 : ℝ) < (N : ℝ))
    {θ u : ℝ} (hu : 0 < u) :
    ∫ s in (0 : ℝ)..u, (u - s) ^ (-θ) * hSin N s =
    (N : ℝ) ^ (θ - 1) * fracKernel N θ ((N : ℝ) * u) := by
  unfold fracKernel gKernel
  have hm := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ => ((N : ℝ) * u - x) ^ (-θ) * hSin N (x / (N : ℝ)))
    hNpos.ne' (a := 0) (b := u)
  simp only [mul_zero, smul_eq_mul] at hm
  have hcm1 : (N : ℝ)⁻¹ * ∫ x in (0 : ℝ)..((N : ℝ) * u),
      ((N : ℝ) * u - x) ^ (-θ) * hSin N (x / (N : ℝ)) =
      ∫ s in (0 : ℝ)..u, ((N : ℝ) * u - (N : ℝ) * s) ^ (-θ) *
        hSin N ((N : ℝ) * s / (N : ℝ)) := hm.symm
  have hcm2 : (N : ℝ) ^ (θ - 1) *
      (∫ x in (0 : ℝ)..((N : ℝ) * u),
        ((N : ℝ) * u - x) ^ (-θ) * hSin N (x / (N : ℝ))) =
      ∫ s in (0 : ℝ)..u, (N : ℝ) ^ (θ - 1) * ((N : ℝ) *
        (((N : ℝ) * u - (N : ℝ) * s) ^ (-θ) * hSin N ((N : ℝ) * s / (N : ℝ)))) := by
    have hinv : ∫ x in (0 : ℝ)..((N : ℝ) * u),
        ((N : ℝ) * u - x) ^ (-θ) * hSin N (x / (N : ℝ)) =
        (N : ℝ) * ∫ s in (0 : ℝ)..u, ((N : ℝ) * u - (N : ℝ) * s) ^ (-θ) *
          hSin N ((N : ℝ) * s / (N : ℝ)) := by
      rw [← hcm1, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
    rw [hinv, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
  rw [hcm2]
  refine intervalIntegral.integral_congr fun s hs' => ?_
  have hsu : 0 ≤ u - s := sub_nonneg.mpr (by simpa [hu.le] using hs' : s ∈ Icc 0 u).2
  rw [show (N : ℝ) * u - (N : ℝ) * s = (N : ℝ) * (u - s) by ring,
    Real.mul_rpow hNpos.le hsu, mul_div_cancel_left₀ s hNpos.ne']
  have hNp : (N : ℝ) ^ (θ - 1) * ((N : ℝ) * (N : ℝ) ^ (-θ)) = 1 := by
    have h1 := Real.rpow_add hNpos 1 (-θ)
    rw [Real.rpow_one] at h1
    rw [← h1, ← Real.rpow_add hNpos,
      show θ - 1 + (1 + -θ) = 0 by ring, Real.rpow_zero]
  calc (u - s) ^ (-θ) * hSin N s
      = ((N : ℝ) ^ (θ - 1) * ((N : ℝ) * (N : ℝ) ^ (-θ))) *
          ((u - s) ^ (-θ) * hSin N s) := by rw [hNp, one_mul]
    _ = (N : ℝ) ^ (θ - 1) * ((N : ℝ) *
          ((N : ℝ) ^ (-θ) * (u - s) ^ (-θ) * hSin N s)) := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b56f7b7c224a079c0d7aa4a41e2985628bc5e8bb/proofs/arxiv-2610.33699.lean#L1689-L2259 (via LTS Wiki)
private lemma laplace_rat_eq_fracKernel {N : ℕ} (hN : 2 ≤ N) {θ y : ℝ}
    (_hθ0 : 0 < θ) (hθ1 : θ < 1) (hy : 0 < y) :
    y ^ ((N : ℝ) - 2 + θ) * (∫ u in Ioi (0 : ℝ), u ^ N / (1 + u ^ 2) * Real.exp (-y * u)) =
      (((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
        ∫ u in Ioi (0 : ℝ), fracKernel N θ ((N : ℝ) * u) * Real.exp (-y * u) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : y ^ ((N : ℝ) - 2 + θ) = y ^ (θ - 1) * y ^ (N - 1) := by
    rw [← Real.rpow_natCast y (N - 1), ← Real.rpow_add hy,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    congr 1; ring
  rw [hpow, mul_assoc, laplace_rat_eq_hSin N (by omega) hy]
  have hgam : y ^ (θ - 1) =
      (1 / Real.Gamma (1 - θ)) * ∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - θ) (r := y) (by linarith) hy
    have hc : ∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v) =
        (1 / y) ^ (1 - θ) * Real.Gamma (1 - θ) := by
      rw [← h]; refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      rw [show 1 - θ - 1 = -θ by ring, neg_mul]
    rw [hc, one_div y, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, show -(1 - θ) = θ - 1 by ring]
    have hgne : Real.Gamma (1 - θ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp
  rw [hgam]
  have hprod_eq : (∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) *
      (∫ s in Ioi (0 : ℝ), hSin N s * Real.exp (-y * s)) =
      (N : ℝ) ^ (θ - 1) *
        ∫ u in Ioi (0 : ℝ), fracKernel N θ ((N : ℝ) * u) * Real.exp (-y * u) := by
    have hv_int : IntegrableOn (fun v : ℝ => v ^ (-θ) * Real.exp (-y * v)) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg (by linarith) hy
    have hs_int : IntegrableOn (fun s : ℝ => hSin N s * Real.exp (-y * s)) (Ioi 0) :=
      (show IntegrableOn (fun s : ℝ => Real.exp (-y * s)) (Ioi 0) volume from
        by simpa using integrableOn_pow_mul_exp_neg 0 hy).mono'
        ((show Continuous fun s : ℝ => hSin N s * Real.exp (-y * s) from
        (continuous_hSin N).mul
          (continuous_const.mul continuous_id').rexp).aestronglyMeasurable)
        (by filter_upwards with s
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_hSin_le_one N s))
    set G : ℝ × ℝ → ℝ := fun p =>
      if 0 < p.2 ∧ p.2 < p.1 then (p.1 - p.2) ^ (-θ) * hSin N p.2 * Real.exp (-y * p.1) else 0
    set Gdom : ℝ × ℝ → ℝ := fun p =>
      if 0 < p.2 ∧ p.2 < p.1 then (p.1 - p.2) ^ (-θ) * Real.exp (-y * p.1) else 0
    have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} :=
      (isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hG_meas : AEStronglyMeasurable G (volume.prod volume) :=
      (Measurable.piecewise hS
        ((((continuous_fst.sub continuous_snd).measurable.pow_const (-θ)).mul
          ((continuous_hSin N).comp continuous_snd).measurable).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable)
        measurable_const).aestronglyMeasurable
    have hGdom_int : Integrable Gdom (volume.prod volume) := by
      have hGd_m : AEStronglyMeasurable Gdom (volume.prod volume) :=
        (Measurable.piecewise hS
          (((continuous_fst.sub continuous_snd).measurable.pow_const (-θ)).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable)
          measurable_const).aestronglyMeasurable
      refine (integrable_prod_iff' hGd_m).mpr ⟨?_, ?_⟩
      · refine Filter.Eventually.of_forall fun s => ?_
        by_cases hs : 0 < s
        · have heq : (fun u : ℝ => Gdom (u, s)) =
              (Ioi s).indicator fun u => (u - s) ^ (-θ) * Real.exp (-y * u) := by
            ext u; simp [Gdom, Set.indicator_apply, hs]
          rw [heq, integrable_indicator_iff measurableSet_Ioi]
          have hsh : IntegrableOn (fun v : ℝ => (v ^ (-θ) * Real.exp (-y * v)) * Real.exp (-y * s))
              (Ioi 0) := hv_int.mul_const _
          have hcomp : (fun u : ℝ => (u - s) ^ (-θ) * Real.exp (-y * u)) =
              fun u => ((u - s) ^ (-θ) * Real.exp (-y * (u - s))) * Real.exp (-y * s) := by
            ext u; rw [mul_assoc, ← Real.exp_add]; ring_nf
          rw [hcomp, IntegrableOn]
          have hpre : (fun u : ℝ => u - s) ⁻¹' Ioi (0 : ℝ) = Ioi s := by
            ext u; simp
          have hmp : Measure.map (fun u : ℝ => u - s) (volume.restrict (Ioi s)) =
              volume.restrict (Ioi 0) := by
            rw [← hpre, ← Measure.restrict_map (measurable_sub_const s) measurableSet_Ioi,
              show (fun u : ℝ => u - s) = fun u : ℝ => u + (-s) by ext u; ring,
              map_add_right_eq_self]
          rw [IntegrableOn, ← hmp] at hsh
          exact hsh.comp_measurable (measurable_sub_const s)
        · have : (fun u : ℝ => Gdom (u, s)) = 0 := by ext u; exact if_neg fun h => hs h.1
          rw [this]; exact integrable_zero _ _ _
      · have hnorm : (fun s : ℝ => ∫ u : ℝ, ‖Gdom (u, s)‖) =
            (Ioi (0 : ℝ)).indicator fun s =>
              (∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) * Real.exp (-y * s) := by
          ext s
          by_cases hs : 0 < s
          · have hsm : s ∈ Ioi (0 : ℝ) := hs
            rw [Set.indicator_of_mem hsm]; simp only [Gdom]
            have heq : (fun u : ℝ => ‖if 0 < s ∧ s < u then
                (u - s) ^ (-θ) * Real.exp (-y * u) else 0‖) = fun u =>
                ((Ioi (0 : ℝ)).indicator (fun v => v ^ (-θ) * Real.exp (-y * v)) (u - s)) *
                  Real.exp (-y * s) := by
              ext u
              by_cases hsu : s < u
              · have hp : 0 < u - s := sub_pos.mpr hsu
                have hpm : u - s ∈ Ioi (0 : ℝ) := hp
                rw [if_pos ⟨hs, hsu⟩, Set.indicator_of_mem hpm,
                  Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.exp_pos _).le),
                  mul_assoc, ← Real.exp_add]
                congr 2; ring
              · have hn : ¬ 0 < u - s := by linarith
                have hnm : u - s ∉ Ioi (0 : ℝ) := hn
                rw [if_neg (fun h => hsu h.2), Set.indicator_of_notMem hnm, norm_zero, zero_mul]
            rw [heq, integral_mul_const, integral_sub_right_eq_self,
              integral_indicator measurableSet_Ioi]
          · have hsm : s ∉ Ioi (0 : ℝ) := hs
            rw [Set.indicator_of_notMem hsm]; simp [Gdom, hs]
        rw [hnorm, integrable_indicator_iff measurableSet_Ioi]
        exact (by simpa using integrableOn_pow_mul_exp_neg 0 hy :
          IntegrableOn (fun s => Real.exp (-y * s)) (Ioi 0)).const_mul _
    have hG_int : Integrable G (volume.prod volume) := hGdom_int.mono' hG_meas (by
      filter_upwards with p
      simp only [G, Gdom]
      split_ifs with hp
      · have hsub : 0 ≤ p.1 - p.2 := (sub_pos.mpr hp.2).le
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hsub _),
          Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (Real.rpow_nonneg hsub _) (abs_hSin_le_one N p.2))
          (Real.exp_pos _).le
      · rw [norm_zero])
    have hswap := integral_integral_swap (f := fun u s => G (u, s)) hG_int
    have h1 : ∫ s : ℝ, ∫ u : ℝ, G (u, s) =
        (∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) *
          (∫ s in Ioi (0 : ℝ), hSin N s * Real.exp (-y * s)) := by
      have dinner : (fun s : ℝ => ∫ u : ℝ, G (u, s)) =
          (Ioi (0 : ℝ)).indicator fun s =>
            (∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) *
              (hSin N s * Real.exp (-y * s)) := by
        ext s
        by_cases hs : 0 < s
        · have hsm : s ∈ Ioi (0 : ℝ) := hs
          rw [Set.indicator_of_mem hsm]
          have heq : (fun u : ℝ => G (u, s)) = fun u =>
              ((Ioi (0 : ℝ)).indicator (fun v => v ^ (-θ) * Real.exp (-y * v)) (u - s)) *
                (hSin N s * Real.exp (-y * s)) := by
            ext u
            by_cases hsu : s < u
            · have hpos : u - s ∈ Ioi (0 : ℝ) := sub_pos.mpr hsu
              rw [Set.indicator_of_mem hpos]; dsimp only [G]; rw [if_pos ⟨hs, hsu⟩]
              have : Real.exp (-y * (u - s)) * Real.exp (-y * s) = Real.exp (-y * u) := by
                rw [← Real.exp_add]; ring_nf
              calc (u - s) ^ (-θ) * hSin N s * Real.exp (-y * u)
                  = (u - s) ^ (-θ) * hSin N s * (Real.exp (-y * (u - s)) * Real.exp (-y * s)) := by
                      rw [this]
                _ = (u - s) ^ (-θ) * Real.exp (-y * (u - s)) * (hSin N s * Real.exp (-y * s)) := by
                      ring
            · have hn : ¬ 0 < u - s := by linarith
              have hnm : u - s ∉ Ioi (0 : ℝ) := hn
              rw [Set.indicator_of_notMem hnm]; simp [G, hsu]
          rw [heq, integral_mul_const, integral_sub_right_eq_self,
            integral_indicator measurableSet_Ioi]
        · have hsm : s ∉ Ioi (0 : ℝ) := hs
          rw [Set.indicator_of_notMem hsm]; simp [G, hs]
      rw [dinner, integral_indicator measurableSet_Ioi, integral_const_mul]
    have h2 : ∫ u : ℝ, ∫ s : ℝ, G (u, s) =
        (N : ℝ) ^ (θ - 1) *
          ∫ u in Ioi (0 : ℝ), fracKernel N θ ((N : ℝ) * u) * Real.exp (-y * u) := by
      have dinner : (fun u : ℝ => ∫ s : ℝ, G (u, s)) =
          (Ioi (0 : ℝ)).indicator fun u =>
            (N : ℝ) ^ (θ - 1) * (fracKernel N θ ((N : ℝ) * u) * Real.exp (-y * u)) := by
        ext u
        by_cases hu : 0 < u
        · have hum : u ∈ Ioi (0 : ℝ) := hu
          rw [Set.indicator_of_mem hum]
          have heq : (fun s : ℝ => G (u, s)) =
              (Ioo (0 : ℝ) u).indicator fun s =>
                ((u - s) ^ (-θ) * hSin N s) * Real.exp (-y * u) := by
            ext s
            by_cases hs : s ∈ Ioo (0 : ℝ) u
            · simp [G, hs.1, hs.2]
            · rw [Set.indicator_of_notMem hs]; exact if_neg hs
          rw [heq, integral_indicator measurableSet_Ioo, integral_mul_const,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le]
          rw [scaled_fracKernel hNpos hu, mul_assoc]
        · have heq : (fun s : ℝ => G (u, s)) = 0 := by
            ext s; exact if_neg fun h => hu (h.1.trans h.2)
          have hum : u ∉ Ioi (0 : ℝ) := hu
          rw [Set.indicator_of_notMem hum]; simp [heq]
      rw [dinner, integral_indicator measurableSet_Ioi, integral_const_mul]
    rw [← h1, ← hswap, h2]
  calc (1 / Real.Gamma (1 - θ) * ∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) *
        (((N - 1)! : ℝ) * ∫ s in Ioi (0 : ℝ), hSin N s * Real.exp (-y * s))
      = ((N - 1)! : ℝ) / Real.Gamma (1 - θ) *
          ((∫ v in Ioi (0 : ℝ), v ^ (-θ) * Real.exp (-y * v)) *
            (∫ s in Ioi (0 : ℝ), hSin N s * Real.exp (-y * s))) := by ring
    _ = ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ) *
          ∫ u in Ioi (0 : ℝ), fracKernel N θ ((N : ℝ) * u) * Real.exp (-y * u) := by
          rw [hprod_eq]; ring

private noncomputable def psiDensity (n m : ℕ) (θ t : ℝ) : ℝ :=
  (2 * ((2 * n + m - 1)! : ℝ) * ((2 * n + m : ℕ) : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
    ∑' j : ℕ, twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
      fracKernel (2 * n + m) θ (((2 * n + m : ℕ) : ℝ) * t / twoPiMul j)

private lemma summable_psiDensity {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {θ t : ℝ}
    (_hθ0 : 0 < θ) (hθ1 : θ < 1) (ht : 0 ≤ t) :
    Summable (fun j : ℕ => twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
      fracKernel (2 * n + m) θ (((2 * n + m : ℕ) : ℝ) * t / twoPiMul j)) := by
  set N : ℕ := 2 * n + m
  have hdom : Summable (fun j : ℕ =>
      (((N : ℝ) * t) ^ (1 - θ) / (1 - θ)) * (1 / twoPiMul j ^ (2 * n + 1))) :=
    (summable_inv_twoPiMul_pow (by omega)).mul_left _
  refine hdom.of_norm_bounded fun j => ?_
  have hc := twoPiMul_pos j
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _), Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left
    (abs_fracKernel_le N hθ1 (div_nonneg (by positivity) hc.le))
    (Real.rpow_nonneg hc.le _)).trans_eq ?_
  rw [Real.div_rpow (by positivity) hc.le, div_eq_mul_inv ((_ : ℝ) ^ (1 - θ)),
    ← Real.rpow_neg hc.le]
  have hcp : twoPiMul j ^ (-(2 * (n : ℝ) + θ)) * twoPiMul j ^ (-(1 - θ)) =
      1 / twoPiMul j ^ (2 * n + 1) := by
    rw [← Real.rpow_add hc, show -(2 * (n : ℝ) + θ) + -(1 - θ) = -((2 * n + 1 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_neg hc.le, Real.rpow_natCast, one_div]
  calc twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
        ((((N : ℝ) * t) ^ (1 - θ) * twoPiMul j ^ (-(1 - θ))) / (1 - θ))
      = (((N : ℝ) * t) ^ (1 - θ) / (1 - θ)) *
          (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) * twoPiMul j ^ (-(1 - θ))) := by ring
    _ = (((N : ℝ) * t) ^ (1 - θ) / (1 - θ)) * (1 / twoPiMul j ^ (2 * n + 1)) := by rw [hcp]

private lemma continuousOn_psiDensity {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ContinuousOn (psiDensity n m θ) (Ioi 0) := by
  intro t₀ (ht₀ : 0 < t₀)
  set R : ℝ := t₀ + 1
  set N : ℕ := 2 * n + m
  have hcball : ContinuousOn (psiDensity n m θ) (Icc 0 R) := by
    unfold psiDensity
    refine continuousOn_const.mul (continuousOn_tsum (fun j => ?_)
      ((summable_inv_twoPiMul_pow (show 2 ≤ 2 * n + 1 by omega)).mul_left
        (((N : ℝ) * R) ^ (1 - θ) / (1 - θ))) ?_)
    · refine continuousOn_const.mul ((continuousOn_fracKernel N hθ0 hθ1).comp
        ((continuousOn_const.mul continuousOn_id).div_const _) fun t ht => ?_)
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg N) ht.1) (twoPiMul_pos j).le
    · intro j t ht
      have hc := twoPiMul_pos j
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _), Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left
        (abs_fracKernel_le N hθ1 (div_nonneg (mul_nonneg (Nat.cast_nonneg N) ht.1) hc.le))
        (Real.rpow_nonneg hc.le _)).trans ?_
      have hle : ((N : ℝ) * t) ^ (1 - θ) ≤ ((N : ℝ) * R) ^ (1 - θ) :=
        Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg N) ht.1)
          (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg N)) (by linarith)
      rw [Real.div_rpow (mul_nonneg (Nat.cast_nonneg N) ht.1) hc.le,
        div_eq_mul_inv ((_ : ℝ) ^ (1 - θ)), ← Real.rpow_neg hc.le]
      have hcp : twoPiMul j ^ (-(2 * (n : ℝ) + θ)) * twoPiMul j ^ (-(1 - θ)) =
          1 / twoPiMul j ^ (2 * n + 1) := by
        rw [← Real.rpow_add hc,
          show -(2 * (n : ℝ) + θ) + -(1 - θ) = -((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg hc.le, Real.rpow_natCast, one_div]
      calc twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
            ((((N : ℝ) * t) ^ (1 - θ) * twoPiMul j ^ (-(1 - θ))) / (1 - θ))
          = (((N : ℝ) * t) ^ (1 - θ) / (1 - θ)) * (1 / twoPiMul j ^ (2 * n + 1)) := by
              rw [← hcp]; ring
        _ ≤ (((N : ℝ) * R) ^ (1 - θ) / (1 - θ)) * (1 / twoPiMul j ^ (2 * n + 1)) := by
              gcongr
  exact (hcball.continuousAt (Icc_mem_nhds ht₀ (by simp [R]))).continuousWithinAt

/-- Master fractional Laplace identity: for `n ≥ 1, m ≥ 0, θ ∈ (0, 1), x > 0`,
`x^{2n + m - 2 + θ} (-1)^m R_n^{(m)}(x) = ∫_0^∞ Ψ_{n,m,θ}(t) e^{-xt} dt`. -/
private lemma rpow_mul_deriv_remainder_eq_laplace {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {θ x : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : 0 < x) :
    x ^ (2 * (n : ℝ) + (m : ℝ) - 2 + θ) * ((-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x) =
      laplace (psiDensity n m θ) x := by
  set N : ℕ := 2 * n + m
  have hN : 2 ≤ N := by omega
  have hNcast : (N : ℝ) = 2 * (n : ℝ) + (m : ℝ) := by simp [N]
  have hterm : ∀ j : ℕ,
      x ^ ((N : ℝ) - 2 + θ) * (∫ t in Ioi (0 : ℝ),
        t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t)) =
      (((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
        ∫ t in Ioi (0 : ℝ), (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
          fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t) := by
    intro j
    set c : ℝ := twoPiMul j
    have hc : 0 < c := twoPiMul_pos j
    have hsub1 : ∫ t in Ioi (0 : ℝ), t ^ N / (c ^ (2 * n) * (t ^ 2 + c ^ 2)) * Real.exp (-x * t) =
        c ^ ((N : ℝ) - 2 * (n : ℝ) - 1) *
          ∫ u in Ioi (0 : ℝ), u ^ N / (1 + u ^ 2) * Real.exp (-(c * x) * u) := by
      have hm := MeasureTheory.integral_comp_mul_left_Ioi
        (fun t : ℝ => t ^ N / (c ^ (2 * n) * (t ^ 2 + c ^ 2)) * Real.exp (-x * t)) 0 hc
      simp only [mul_zero, smul_eq_mul] at hm
      have hm' : ∫ t in Ioi (0 : ℝ), t ^ N / (c ^ (2 * n) * (t ^ 2 + c ^ 2)) * Real.exp (-x * t) =
          ∫ u in Ioi (0 : ℝ), c * ((c * u) ^ N / (c ^ (2 * n) * ((c * u) ^ 2 + c ^ 2)) *
            Real.exp (-x * (c * u))) := by
        rw [integral_const_mul, ← inv_mul_eq_iff_eq_mul₀ hc.ne', ← hm]
      rw [hm', ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have hcp : c * (c ^ N / (c ^ (2 * n) * c ^ 2)) = c ^ ((N : ℝ) - 2 * (n : ℝ) - 1) := by
        have h1 : c ^ N / (c ^ (2 * n) * c ^ 2) = c ^ ((N : ℝ) - (2 * (n : ℝ) + 2)) := by
          rw [← Real.rpow_natCast c N, ← Real.rpow_natCast c (2 * n), ← Real.rpow_natCast c 2,
            ← Real.rpow_add hc, ← Real.rpow_sub hc]; push_cast; rfl
        have h2 := Real.rpow_add hc 1 ((N : ℝ) - (2 * (n : ℝ) + 2))
        rw [Real.rpow_one] at h2
        rw [h1, ← h2]; congr 1; ring
      have hrat : (c * u) ^ N / (c ^ (2 * n) * ((c * u) ^ 2 + c ^ 2)) =
          (c ^ N / (c ^ (2 * n) * c ^ 2)) * (u ^ N / (1 + u ^ 2)) := by
        rw [mul_pow, mul_pow, show c ^ 2 * u ^ 2 + c ^ 2 = c ^ 2 * (u ^ 2 + 1) by ring]
        have hcne : c ≠ 0 := hc.ne'
        have hu : 1 + u ^ 2 ≠ 0 := by positivity
        have hu' : u ^ 2 + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [hrat, show -x * (c * u) = -(c * x) * u by ring, ← mul_assoc, ← mul_assoc, hcp, mul_assoc]
    have hsub2 : ∫ t in Ioi (0 : ℝ),
        (c ^ (-(2 * (n : ℝ) + θ)) * fracKernel N θ ((N : ℝ) * t / c)) * Real.exp (-x * t) =
        c ^ (1 - 2 * (n : ℝ) - θ) *
          ∫ u in Ioi (0 : ℝ), fracKernel N θ ((N : ℝ) * u) * Real.exp (-(c * x) * u) := by
      have hm := MeasureTheory.integral_comp_mul_left_Ioi
        (fun t : ℝ => (c ^ (-(2 * (n : ℝ) + θ)) * fracKernel N θ ((N : ℝ) * t / c)) *
          Real.exp (-x * t)) 0 hc
      simp only [mul_zero, smul_eq_mul] at hm
      have hm' : ∫ t in Ioi (0 : ℝ),
          (c ^ (-(2 * (n : ℝ) + θ)) * fracKernel N θ ((N : ℝ) * t / c)) * Real.exp (-x * t) =
          ∫ u in Ioi (0 : ℝ), c * ((c ^ (-(2 * (n : ℝ) + θ)) *
            fracKernel N θ ((N : ℝ) * (c * u) / c)) * Real.exp (-x * (c * u))) := by
        rw [integral_const_mul, ← inv_mul_eq_iff_eq_mul₀ hc.ne', ← hm]
      rw [hm', ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have h1 : (N : ℝ) * (c * u) / c = (N : ℝ) * u := by
        rw [mul_left_comm, mul_div_cancel_left₀ _ hc.ne']
      have h2 : c * c ^ (-(2 * (n : ℝ) + θ)) = c ^ (1 - 2 * (n : ℝ) - θ) := by
        have h := Real.rpow_add hc 1 (-(2 * (n : ℝ) + θ))
        rw [Real.rpow_one] at h; rw [← h]; congr 1; ring
      rw [h1, show -x * (c * u) = -(c * x) * u by ring, ← mul_assoc, ← mul_assoc, h2, mul_assoc]
    have hcx : x ^ ((N : ℝ) - 2 + θ) * c ^ ((N : ℝ) - 2 * (n : ℝ) - 1) =
        c ^ (1 - 2 * (n : ℝ) - θ) * (c * x) ^ ((N : ℝ) - 2 + θ) := by
      rw [Real.mul_rpow hc.le hx.le, ← mul_assoc, ← Real.rpow_add hc, mul_comm (x ^ _)]
      congr 2; ring
    rw [hsub1, ← mul_assoc, hcx, mul_assoc,
      laplace_rat_eq_fracKernel hN hθ0 hθ1 (mul_pos hc hx), hsub2]
    ring
  rw [deriv_remainder_eq_laplace n m hx, ← hNcast]
  have hlhs_sum : laplace (fun t => t ^ m * binetKernel n t) x =
      2 * ∑' j : ℕ, ∫ t in Ioi (0 : ℝ),
        t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t) := by
    simp only [laplace, binetKernel]
    have heq : ∫ t in Ioi (0 : ℝ),
        t ^ m * (2 * ∑' j : ℕ, t ^ (2 * n) /
          (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2))) * Real.exp (-x * t) =
        2 * ∫ t in Ioi (0 : ℝ), ∑' j : ℕ,
          t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      have hrew : t ^ m * (2 * ∑' j : ℕ,
          t ^ (2 * n) / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2))) * Real.exp (-x * t) =
          2 * ((t ^ m * ∑' j : ℕ,
            t ^ (2 * n) / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2))) *
            Real.exp (-x * t)) := by ring
      rw [hrew, ← tsum_mul_left, ← tsum_mul_right]
      congr 1; refine tsum_congr fun j => ?_
      simp only [N, pow_add]; ring
    rw [heq, MeasureTheory.integral_tsum]
    · intro j
      exact Continuous.aestronglyMeasurable
        (f := fun t : ℝ => t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) *
          Real.exp (-x * t))
        (((continuous_pow N).div (continuous_const.mul ((continuous_pow 2).add continuous_const))
          fun t => ne_of_gt (mul_pos (pow_pos (twoPiMul_pos j) _)
            (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos (twoPiMul_pos j))))).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id')))
    · have hle : ∀ j : ℕ, ∫⁻ t in Ioi (0 : ℝ),
          ‖t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t)‖ₑ ≤
          ENNReal.ofReal (1 / twoPiMul j ^ (2 * n + 2)) *
            ∫⁻ t in Ioi (0 : ℝ), ‖t ^ N * Real.exp (-x * t)‖ₑ := by
        intro j
        rw [← lintegral_const_mul'' _
          ((integrableOn_pow_mul_exp_neg N hx).aestronglyMeasurable.enorm)]
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
        have hc := twoPiMul_pos j
        rw [← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
          one_div_mul_eq_div, pow_add (twoPiMul j) (2 * n) 2]
        calc t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t)
            ≤ t ^ N / (twoPiMul j ^ (2 * n) * twoPiMul j ^ 2) * Real.exp (-x * t) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (pow_nonneg ht.le N)
                (by positivity) (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t])
                  (by positivity))) (Real.exp_pos _).le
          _ = t ^ N * Real.exp (-x * t) / (twoPiMul j ^ (2 * n) * twoPiMul j ^ 2) := by ring
      have hfin : (∫⁻ t in Ioi (0 : ℝ), ‖t ^ N * Real.exp (-x * t)‖ₑ) ≠ ⊤ :=
        (integrableOn_pow_mul_exp_neg N hx).2.ne
      have hts : (∑' j : ℕ, ENNReal.ofReal (1 / twoPiMul j ^ (2 * n + 2))) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun j => by have := twoPiMul_pos j; positivity)
          (summable_inv_twoPiMul_pow (by omega))]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hts hfin)
        ((ENNReal.tsum_le_tsum hle).trans_eq ENNReal.tsum_mul_right)
  have hrhs_sum : laplace (psiDensity n m θ) x =
      (2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
        ∑' j : ℕ, ∫ t in Ioi (0 : ℝ),
          (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
            fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t) := by
    simp only [laplace, psiDensity, N]
    have heq : ∫ t in Ioi (0 : ℝ),
        (2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
          (∑' j : ℕ, twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
            fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t) =
        (2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
          ∫ t in Ioi (0 : ℝ), ∑' j : ℕ,
            (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
              fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [mul_assoc, ← tsum_mul_right]
    change ∫ t in Ioi (0 : ℝ),
        (2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) *
          (∑' j : ℕ, twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
            fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t) = _
    rw [heq, MeasureTheory.integral_tsum]
    · intro j
      refine ((continuousOn_const.mul ((continuousOn_fracKernel N hθ0 hθ1).comp
        ((continuousOn_const.mul continuousOn_id).div_const _) fun t (ht : 0 < t) =>
          div_nonneg (mul_nonneg (Nat.cast_nonneg N) ht.le) (twoPiMul_pos j).le)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn)
        |>.aestronglyMeasurable measurableSet_Ioi
    · have hint_r : IntegrableOn
          (fun t : ℝ => ((N : ℝ) ^ (1 - θ) / (1 - θ)) * (t ^ (1 - θ) * Real.exp (-x * t)))
          (Ioi 0) := (integrableOn_rpow_mul_exp_neg (by linarith) hx).const_mul _
      have hle : ∀ j : ℕ, ∫⁻ t in Ioi (0 : ℝ),
          ‖(twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
            fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t)‖ₑ ≤
          ENNReal.ofReal (1 / twoPiMul j ^ (2 * n + 1)) *
            ∫⁻ t in Ioi (0 : ℝ),
              ‖((N : ℝ) ^ (1 - θ) / (1 - θ)) * (t ^ (1 - θ) * Real.exp (-x * t))‖ₑ := by
        intro j
        rw [← lintegral_const_mul'' _ hint_r.aestronglyMeasurable.enorm]
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
        have hc := twoPiMul_pos j
        rw [← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _),
          Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le))]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (abs_fracKernel_le N hθ1 (div_nonneg (by positivity) hc.le))
          (Real.rpow_nonneg hc.le _)) (Real.exp_pos _).le).trans_eq ?_
        rw [Real.div_rpow (by positivity) hc.le, Real.mul_rpow (Nat.cast_nonneg N) ht.le,
          div_eq_mul_inv (_ * _), ← Real.rpow_neg hc.le]
        have hcp : twoPiMul j ^ (-(2 * (n : ℝ) + θ)) * twoPiMul j ^ (-(1 - θ)) =
            1 / twoPiMul j ^ (2 * n + 1) := by
          rw [← Real.rpow_add hc,
            show -(2 * (n : ℝ) + θ) + -(1 - θ) = -((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg hc.le, Real.rpow_natCast, one_div]
        calc twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
              (((N : ℝ) ^ (1 - θ) * t ^ (1 - θ) * twoPiMul j ^ (-(1 - θ))) / (1 - θ)) *
              Real.exp (-x * t)
            = (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) * twoPiMul j ^ (-(1 - θ))) *
                ((N : ℝ) ^ (1 - θ) / (1 - θ) * (t ^ (1 - θ) * Real.exp (-x * t))) := by ring
          _ = 1 / twoPiMul j ^ (2 * n + 1) *
                ((N : ℝ) ^ (1 - θ) / (1 - θ) * (t ^ (1 - θ) * Real.exp (-x * t))) := by rw [hcp]
      have hts : (∑' j : ℕ, ENNReal.ofReal (1 / twoPiMul j ^ (2 * n + 1))) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun j => by have := twoPiMul_pos j; positivity)
          (summable_inv_twoPiMul_pow (by omega))]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hts hint_r.2.ne)
        ((ENNReal.tsum_le_tsum hle).trans_eq ENNReal.tsum_mul_right)
  rw [hlhs_sum, hrhs_sum]
  set S₁ : ℝ := ∑' j : ℕ, ∫ t in Ioi (0 : ℝ),
    t ^ N / (twoPiMul j ^ (2 * n) * (t ^ 2 + twoPiMul j ^ 2)) * Real.exp (-x * t)
  set S₂ : ℝ := ∑' j : ℕ, ∫ t in Ioi (0 : ℝ),
    (twoPiMul j ^ (-(2 * (n : ℝ) + θ)) *
      fracKernel N θ ((N : ℝ) * t / twoPiMul j)) * Real.exp (-x * t)
  have hS12 : x ^ ((N : ℝ) - 2 + θ) * S₁ =
      (((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) * S₂ := by
    simp only [S₁, S₂, ← tsum_mul_left]
    exact tsum_congr hterm
  calc x ^ ((N : ℝ) - 2 + θ) * (2 * S₁)
      = 2 * (x ^ ((N : ℝ) - 2 + θ) * S₁) := by ring
    _ = 2 * ((((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) * S₂) := by rw [hS12]
    _ = (2 * ((N - 1)! : ℝ) * (N : ℝ) ^ (θ - 1) / Real.Gamma (1 - θ)) * S₂ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b56f7b7c224a079c0d7aa4a41e2985628bc5e8bb/proofs/arxiv-2610.33699.lean#L3324-L3353 (via LTS Wiki)
/-- Region 1 (`0 < y ≤ π`): the integrand of `F_{N,θ}(y)` is pointwise nonnegative. -/
private lemma fracKernel_nonneg_region1 {N : ℕ} (hN : 1 ≤ N) {θ y : ℝ}
    (_hθ1 : θ < 1) (hy0 : 0 < y) (hy1 : y ≤ Real.pi) :
    0 ≤ fracKernel N θ y := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold fracKernel
  refine intervalIntegral.integral_nonneg hy0.le fun x hx => ?_
  have hlt : 0 ≤ y - x := sub_nonneg.mpr hx.2
  refine mul_nonneg (Real.rpow_nonneg hlt _) ?_
  unfold gKernel hSin
  refine mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · exact mul_nonneg hN0.le (Real.arctan_nonneg.mpr (div_nonneg hx.1 hN0.le))
  · have hatan : Real.arctan (x / (N : ℝ)) ≤ x / (N : ℝ) := by
      have hu0 : 0 ≤ x / (N : ℝ) := div_nonneg hx.1 hN0.le
      have hf : ∫ t in (0 : ℝ)..(x / (N : ℝ)), (1 + t ^ 2)⁻¹ ≤
          ∫ t in (0 : ℝ)..(x / (N : ℝ)), (1 : ℝ) :=
        intervalIntegral.integral_mono_on hu0
          ((((continuous_const.add (continuous_pow 2)).inv₀ fun t : ℝ => ne_of_gt
            (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t))).intervalIntegrable _ _))
          intervalIntegrable_const fun t _ => inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t => (1 + t ^ 2)⁻¹)
          (fun t _ => by simpa only [one_div] using Real.hasDerivAt_arctan t)
        ((((continuous_const.add (continuous_pow 2)).inv₀ fun t : ℝ => ne_of_gt
            (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t))).intervalIntegrable _ _)),
        Real.arctan_zero, sub_zero] at hf
      simpa using hf
    calc (N : ℝ) * Real.arctan (x / (N : ℝ)) ≤ (N : ℝ) * (x / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hatan hN0.le
      _ = x := mul_div_cancel₀ x hN0.ne'
      _ ≤ Real.pi := hx.2.trans hy1

/-- The normalized fractional weight differs from 1 by an integrable error. -/
private lemma rpow_weight_bound {w θ : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    0 ≤ w ^ (-θ) - 1 ∧ w ^ (-θ) - 1 ≤ 2 * θ * ((1 - w) * w ^ (-(1 / 2 : ℝ))) := by
  constructor
  · exact sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1 (by linarith))
  have he : Real.exp ((2 * θ) * (Real.log w * (-(1 / 2 : ℝ)))) ≤
      2 * θ * Real.exp (Real.log w * (-(1 / 2 : ℝ))) + (1 - 2 * θ) := by
    have := convexOn_exp.2
      (show Real.log w * (-(1 / 2 : ℝ)) ∈ (univ : Set ℝ) from trivial)
      (show (0 : ℝ) ∈ (univ : Set ℝ) from trivial)
      (show 0 ≤ 2 * θ by linarith) (show 0 ≤ 1 - 2 * θ by linarith)
      (show 2 * θ + (1 - 2 * θ) = 1 by ring)
    simpa only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] using this
  rw [show 2 * θ * (Real.log w * (-(1 / 2 : ℝ))) = Real.log w * (-θ) by ring,
    ← Real.rpow_def_of_pos hw, ← Real.rpow_def_of_pos hw] at he
  have hwprod : w * w ^ (-(1 / 2 : ℝ)) = w ^ (1 / 2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one w]
    rw [← Real.rpow_add hw]
    norm_num
  have hr : w ^ (-(1 / 2 : ℝ)) - 1 ≤ (1 - w) * w ^ (-(1 / 2 : ℝ)) := by
    rw [sub_mul, one_mul, hwprod]
    exact sub_le_sub_left (Real.rpow_le_one hw.le hw1 (by norm_num)) _
  linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * θ by linarith)]

private lemma mul_abs_gKernel_le {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    x * |gKernel N x| ≤ (N : ℝ) := by
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := by linarith
  set z : ℝ := x / (N : ℝ)
  have h := (abs_gKernel_le N x).trans (show (1 + z ^ 2) ^ (-(N : ℝ) / 2) ≤
      (1 + z ^ 2)⁻¹ by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg z]) (by linarith))
  refine (mul_le_mul_of_nonneg_left h hx).trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have hxz : x = (N : ℝ) * z := by dsimp only [z]; field_simp
  rw [hxz]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (z - 1)]) hNp.le

private lemma fracKernel_normalized_error_of_weight {N : ℕ} (hN : 2 ≤ N) {y θ β B : ℝ}
    (hy : 0 < y) (hθlt : θ < 1) (hβ : β < 1) (hB : 0 ≤ B)
    (hweight : ∀ w : ℝ, 0 < w → w ≤ 1 →
      0 ≤ w ^ (-θ) - 1 ∧ w ^ (-θ) - 1 ≤ B * ((1 - w) * w ^ (-β))) :
    |y ^ θ * fracKernel N θ y - gPrim N y| ≤ B * (N : ℝ) / (1 - β) := by
  have hg : IntervalIntegrable (gKernel N) volume 0 y :=
    ((continuous_hSin N).comp (continuous_id'.div_const (N : ℝ))).intervalIntegrable 0 y
  have hprim : gPrim N y = ∫ x in (0 : ℝ)..y, gKernel N x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_gPrim hN x) hg, gPrim_zero, sub_zero]
  have heq : y ^ θ * fracKernel N θ y - gPrim N y =
      ∫ x in (0 : ℝ)..y, (y ^ θ * (y - x) ^ (-θ) - 1) * gKernel N x := by
    rw [hprim, fracKernel, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((intervalIntegrable_fracKernel N hθlt hy.le).const_mul _) hg]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  set C : ℝ := B * (N : ℝ) / y * y ^ β
  rw [heq, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x in (0 : ℝ)..y, C * (y - x) ^ (-β) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hy.le ?_
        ((intervalIntegrable_rpow_sub (θ := β) hβ hy.le).const_mul C)
      filter_upwards [volume.ae_ne y] with x hxy hx
      have hx0 : 0 ≤ x := hx.1.le
      have hxy' : x < y := lt_of_le_of_ne hx.2 hxy
      have hw0 : 0 < (y - x) / y := div_pos (sub_pos.mpr hxy') hy
      have hw1 : (y - x) / y ≤ 1 := (div_le_one hy).2 (by linarith)
      have heqw (b : ℝ) : ((y - x) / y) ^ (-b) =
          y ^ b * (y - x) ^ (-b) := by
        rw [Real.div_rpow (by linarith) hy.le, Real.rpow_neg hy.le, div_inv_eq_mul, mul_comm]
      obtain ⟨hw_nonneg, hw_le⟩ := hweight _ hw0 hw1
      rw [heqw] at hw_nonneg
      rw [heqw θ, heqw β, show 1 - (y - x) / y = x / y by field_simp; ring] at hw_le
      rw [norm_mul, Real.norm_of_nonneg hw_nonneg, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right hw_le (abs_nonneg _)).trans ?_
      calc
        B * (x / y * (y ^ β * (y - x) ^ (-β))) * |gKernel N x| =
            (B / y * y ^ β * (y - x) ^ (-β)) *
              (x * |gKernel N x|) := by ring
        _ ≤ (B / y * y ^ β * (y - x) ^ (-β)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left (mul_abs_gKernel_le hN hx0) (by positivity)
        _ = C * (y - x) ^ (-β) := by unfold C; ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow_sub hβ hy.le]
      unfold C
      calc
        _ = (B * (N : ℝ) / y / (1 - β)) * (y ^ β * y ^ (1 - β)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hy, show β + (1 - β) = 1 by ring, Real.rpow_one]
          field_simp

private lemma fracKernel_normalized_error {N : ℕ} (hN : 2 ≤ N) {y θ : ℝ}
    (hy : 0 < y) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    |y ^ θ * fracKernel N θ y - gPrim N y| ≤ 4 * θ * (N : ℝ) := by
  refine (fracKernel_normalized_error_of_weight hN hy (by linarith)
    (β := 1 / 2) (B := 2 * θ) (by norm_num) (by linarith)
    (fun _ hw hw1 => rpow_weight_bound hw hw1 hθ hθ1)).trans_eq ?_
  ring

private lemma abs_fracKernel_le_global {N : ℕ} (hN : 4 ≤ N) {θ y : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hy : 0 < y) :
    |fracKernel N θ y| ≤ 3 + (N : ℝ) / (1 - θ) := by
  by_cases hy1 : y ≤ 1
  · refine (abs_fracKernel_le N hθ1 hy.le).trans ?_
    have hp := Real.rpow_le_one hy.le hy1 (show 0 ≤ 1 - θ by linarith)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hdiv := div_le_div_of_nonneg_right (hp.trans hN1) (by linarith : 0 ≤ 1 - θ)
    linarith
  have hwt : ∀ w : ℝ, 0 < w → w ≤ 1 →
      0 ≤ w ^ (-θ) - 1 ∧ w ^ (-θ) - 1 ≤ 1 * ((1 - w) * w ^ (-θ)) := by
    intro w hw hw1
    constructor
    · exact sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1 (by linarith))
    have hwθ : w ≤ w ^ θ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hw hw1 hθ1.le
    have hprod : w ^ θ * w ^ (-θ) = 1 := by rw [← Real.rpow_add hw, add_neg_cancel, Real.rpow_zero]
    rw [one_mul, sub_mul, one_mul, ← hprod]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hwθ (Real.rpow_nonneg hw.le _)) _
  have herr := fracKernel_normalized_error_of_weight (by omega : 2 ≤ N) hy hθ1 hθ1 zero_le_one hwt
  have hG := gPrim_bounds hN y
  have habs := abs_add_le (y ^ θ * fracKernel N θ y - gPrim N y) (gPrim N y)
  rw [sub_add_cancel, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy.le _), abs_of_nonneg hG.1] at habs
  have hle := le_mul_of_one_le_left (abs_nonneg (fracKernel N θ y))
    (Real.one_le_rpow (le_of_not_ge hy1) hθ)
  simp only [one_mul] at herr
  linarith

private lemma exists_fracKernel_nonneg {N : ℕ} (hN : 4 ≤ N) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, 0 < y → 0 ≤ fracKernel N θ y := by
  have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := by linarith
  set c : ℝ := 1 - (1 + (Real.pi / (N : ℝ)) ^ 2) ^ (-((N : ℝ) - 1) / 2)
  have hc : 0 < c := by
    apply sub_pos.mpr
    exact Real.rpow_lt_one_of_one_lt_of_neg (by nlinarith [sq_pos_of_pos (div_pos Real.pi_pos hNp)])
      (by linarith)
  have hc1 : c ≤ 1 := sub_le_self _ (Real.rpow_nonneg (by positivity) _)
  set θ := c / (8 * (N : ℝ))
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 2 := (div_le_iff₀ (by positivity : 0 < 8 * (N : ℝ))).2 (by linarith)
  refine ⟨θ, ⟨hθ, by linarith⟩, fun y hy => ?_⟩
  by_cases hyπ : y ≤ Real.pi
  · exact fracKernel_nonneg_region1 (by omega) (by linarith) hy hyπ
  have hcprim : c ≤ gPrim N y := by
    refine le_trans ?_ (gPrim_ge (by omega) y)
    apply sub_le_sub_left
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · gcongr
      · exact (not_le.mp hyπ).le
    · linarith
  have herr := fracKernel_normalized_error (by omega : 2 ≤ N) hy hθ.le hθ1
  have hθα : 4 * θ * (N : ℝ) = c / 2 := by
    dsimp only [θ]
    field_simp
    ring
  have hpos : 0 ≤ y ^ θ * fracKernel N θ y := by
    rw [hθα] at herr
    linarith [(abs_le.mp herr).1]
  exact nonneg_of_mul_nonneg_right hpos (Real.rpow_pos_of_pos hy _)

private noncomputable def caputo (p : ℕ) (α s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, (s - u) ^ (-α) *
    ((1 + u ^ 2) ^ (-((p : ℝ) + 1) / 2) * Real.sin (((p : ℝ) + 1) * Real.arctan u))

private noncomputable def density (n m : ℕ) (α t : ℝ) : ℝ :=
  ∑' k : ℕ, twoPiMul k ^ (-(2 * (n : ℝ)) - α) * caputo (2 * n + m - 1) α (t / twoPiMul k)

private lemma caputo_eq_scaled {N : ℕ} (hN : 1 ≤ N) {α s : ℝ} (hs : 0 < s) :
    caputo (N - 1) α s = (N : ℝ) ^ (α - 1) * fracKernel N α ((N : ℝ) * s) := by
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  simpa only [caputo, hSin, Nat.cast_sub hN, Nat.cast_one, sub_add_cancel] using
    (scaled_fracKernel hN0 (θ := α) hs)

private lemma psiDensity_eq_density {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {α t : ℝ} (ht : 0 < t) :
    psiDensity n m α t =
      (2 * ((2 * n + m - 1)! : ℝ) / Real.Gamma (1 - α)) * density n m α t := by
  unfold psiDensity density
  set N : ℕ := 2 * n + m
  calc
    _ = (2 * ((N - 1)! : ℝ) / Real.Gamma (1 - α)) *
        ((N : ℝ) ^ (α - 1) * ∑' j : ℕ, twoPiMul j ^ (-(2 * (n : ℝ) + α)) *
          fracKernel N α ((N : ℝ) * t / twoPiMul j)) := by ring
    _ = _ := by
      congr 1
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      have ha := twoPiMul_pos k
      rw [caputo_eq_scaled (by omega : 1 ≤ N) (div_pos ht ha), ← mul_div_assoc,
        show -(2 * (n : ℝ)) - α = -(2 * (n : ℝ) + α) by ring]
      ring

private lemma density_bounded {n : ℕ} (hn : 2 ≤ n) (m : ℕ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t > 0, |density n m α t| ≤ M := by
  set N : ℕ := 2 * n + m
  have hN : 4 ≤ N := by omega
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set C : ℝ := (N : ℝ) ^ (α - 1) * (3 + (N : ℝ) / (1 - α))
  have hC : 0 ≤ C := by
    have := sub_pos.mpr hα.2
    positivity
  have hdom : Summable (fun k : ℕ => (1 / twoPiMul k ^ (2 * n)) * C) :=
    (summable_inv_twoPiMul_pow (show 2 ≤ 2 * n by omega)).mul_right _
  refine ⟨∑' k, (1 / twoPiMul k ^ (2 * n)) * C,
    tsum_nonneg fun k => by have := twoPiMul_pos k; positivity, fun t ht => ?_⟩
  unfold density
  have hnrm : ∀ k : ℕ, ‖twoPiMul k ^ (-(2 * (n : ℝ)) - α) *
      caputo (N - 1) α (t / twoPiMul k)‖ ≤ (1 / twoPiMul k ^ (2 * n)) * C := by
    intro k
    have ha := twoPiMul_pos k
    have hsa := div_pos ht ha
    have ha1 : 1 ≤ twoPiMul k := (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi).trans
      (two_pi_le_twoPiMul k)
    have hw : twoPiMul k ^ (-(2 * (n : ℝ)) - α) ≤ 1 / twoPiMul k ^ (2 * n) := by
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg ha.le]
      apply Real.rpow_le_rpow_of_exponent_le ha1
      push_cast
      linarith [hα.1]
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _), Real.norm_eq_abs,
      caputo_eq_scaled (by omega : 1 ≤ N) hsa, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hNr.le _)]
    exact mul_le_mul hw (mul_le_mul_of_nonneg_left
      (abs_fracKernel_le_global hN hα.1.le hα.2 (mul_pos hNr hsa))
      (Real.rpow_nonneg hNr.le _)) (by positivity) (by positivity)
  have hs := hdom.of_norm_bounded hnrm
  exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum hnrm hdom)

private lemma continuousOn_density {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) : ContinuousOn (density n m α) (Ioi 0) := by
  let C : ℝ := 2 * ((2 * n + m - 1)! : ℝ) / Real.Gamma (1 - α)
  have hC : 0 < C := div_pos (by positivity) (Real.Gamma_pos_of_pos (sub_pos.mpr hα.2))
  refine ((continuousOn_psiDensity hn m hα.1 hα.2).const_mul C⁻¹).congr ?_
  intro t (ht : 0 < t)
  change density n m α t = C⁻¹ * psiDensity n m α t
  rw [psiDensity_eq_density hn m ht, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]

private lemma cm_iff_density {n : ℕ} (hn : 2 ≤ n) (m : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    CompletelyMonotone (fun x => x ^ (2 * (n : ℝ) + (m : ℝ) - 2 + α) *
      ((-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x)) ↔
      ∀ t : ℝ, 0 < t → 0 ≤ density n m α t := by
  have hC : 0 < 2 * ((2 * n + m - 1)! : ℝ) / Real.Gamma (1 - α) :=
    div_pos (by positivity) (Real.Gamma_pos_of_pos (sub_pos.mpr hα.2))
  have hn1 : 1 ≤ n := by omega
  have hΨ_eq := fun t ht => psiDensity_eq_density hn1 m (t := t) ht (α := α)
  have hcont := ((continuousOn_density hn1 m hα).const_mul _).congr (fun _ ht => hΨ_eq _ ht)
  obtain ⟨M, hM, hbound⟩ := density_bounded hn m hα
  let C : ℝ := 2 * ((2 * n + m - 1)! : ℝ) / Real.Gamma (1 - α)
  have hCM : 0 ≤ C * M := mul_nonneg hC.le hM
  have hlin : ∀ t > 0, |psiDensity n m α t| ≤ (C * M) * (1 + t) := by
    intro t ht
    rw [hΨ_eq t ht, abs_mul, abs_of_pos hC]
    exact (mul_le_mul_of_nonneg_left (hbound t ht) hC.le).trans
      (le_mul_of_one_le_right hCM (by linarith))
  have heq := fun x hx => rpow_mul_deriv_remainder_eq_laplace hn1 m hα.1 hα.2 (x := x) hx
  constructor
  · intro hcm t ht
    by_contra! hneg
    apply not_cm_at_negative_density hcont hCM hlin (fun _ hx => heq _ hx) ht _ hcm
    rw [psiDensity_eq_density hn1 m ht]
    exact mul_neg_of_pos_of_neg hC hneg
  · intro hnn
    have hlb := laplaceBound_of_le_pow
      (hcont.aestronglyMeasurable measurableSet_Ioi) (p := 1) hCM
      (fun t ht => by simpa using hlin t ht)
    refine completelyMonotone_of_eqOn_laplace hlb (fun t ht => ?_) (fun _ hx => heq _ hx)
    rw [psiDensity_eq_density hn1 m ht]
    exact mul_nonneg hC.le (hnn t ht)

private lemma fixed_density_nonempty {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t → 0 ≤ density n m α t := by
  set N : ℕ := 2 * n + m
  obtain ⟨α, hα, hnonneg⟩ := exists_fracKernel_nonneg (N := N) (by omega)
  refine ⟨α, hα, fun t ht => tsum_nonneg fun k => ?_⟩
  have hp := twoPiMul_pos k
  have hs := div_pos ht hp
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [caputo_eq_scaled (by omega : 1 ≤ N) hs]
  exact mul_nonneg (Real.rpow_nonneg hp.le _) (mul_nonneg (Real.rpow_nonneg hN.le _)
    (hnonneg _ (mul_pos hN hs)))

private lemma binetKernel_pos (n : ℕ) {t : ℝ} (ht : 0 < t) : 0 < binetKernel n t := by
  unfold binetKernel
  refine mul_pos zero_lt_two ((summable_binetKernel n t).tsum_pos (fun k => ?_) 0 ?_)
  · have ha := twoPiMul_pos k
    positivity
  · have ha := twoPiMul_pos 0
    positivity

private lemma binetKernel_le_pow {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    binetKernel n t ≤ (2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * n)) * t ^ (2 * n - 2) := by
  unfold binetKernel
  rw [mul_assoc, ← tsum_mul_right]
  refine mul_le_mul_of_nonneg_left ((summable_binetKernel n t).tsum_le_tsum (fun j => ?_)
    ((summable_inv_twoPiMul_pow (by omega)).mul_right _)) zero_le_two
  have ha := twoPiMul_pos j
  rw [one_div_mul_eq_div, mul_comm (twoPiMul j ^ (2 * n)), ← div_div,
    div_le_div_iff_of_pos_right (by positivity),
    div_le_iff₀ (by positivity)]
  calc
    t ^ (2 * n) = t ^ (2 * n - 2) * t ^ 2 := by
      rw [← pow_add, show 2 * n - 2 + 2 = 2 * n by omega]
    _ ≤ t ^ (2 * n - 2) * (t ^ 2 + twoPiMul j ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (pow_nonneg ht.le _)

private lemma remainder_deriv_pos (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x := by
  rw [deriv_remainder_eq_laplace n m hx, laplace]
  have hp : ∀ t ∈ Ioi (0 : ℝ), 0 < t ^ m * binetKernel n t * Real.exp (-x * t) :=
    fun t ht => mul_pos (mul_pos (pow_pos ht _) (binetKernel_pos n ht)) (Real.exp_pos _)
  apply (integral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_laplacePow
    (laplaceBound_mul_binetKernel n m) 0 hx |>.congr (by simp))).2
  · have hvol : (volume.restrict (Ioi (0 : ℝ))) (Ioi 0) = ⊤ := by
      rw [Measure.restrict_apply measurableSet_Ioi, inter_self, Real.volume_Ioi]
    exact lt_of_lt_of_le (show 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi 0) by
      rw [hvol]; exact ENNReal.zero_lt_top) (measure_mono (fun t ht => ne_of_gt (hp t ht)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hp t ht).le

private lemma completelyMonotone_antitone {f : ℝ → ℝ} (hf : CompletelyMonotone f) :
    AntitoneOn f (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _) hf.1.continuousOn
  · rw [isOpen_Ioi.interior_eq]
    exact hf.1.differentiableOn (by simp)
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    have h := hf.2 1 x hx
    simpa using h

private lemma exponent_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {ρ : ℝ}
    (hcm : CompletelyMonotone (fun x => x ^ ρ * ((-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x))) :
    ρ ≤ 2 * (n : ℝ) + (m : ℝ) - 1 := by
  set q : ℕ := 2 * n - 2 + m
  have hq : ((q + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + (m : ℝ) - 1 := by
    dsimp only [q]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast
    ring
  by_contra! hρ
  let f : ℝ → ℝ := fun x => x ^ ρ * ((-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x)
  let C : ℝ := 2 * ∑' j : ℕ, 1 / twoPiMul j ^ (2 * n)
  have hbound : ∀ x > 0, f x ≤ (C * (q ! : ℝ)) * x ^ (ρ - ((q + 1 : ℕ) : ℝ)) := by
    intro x hx
    have hi : laplace (fun t => t ^ m * binetKernel n t) x ≤
        ∫ t in Ioi (0 : ℝ), C * (t ^ q * Real.exp (-x * t)) := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi ?_
      · simpa only [laplacePow, pow_zero, one_mul] using
          integrableOn_laplacePow (laplaceBound_mul_binetKernel n m) 0 hx
      · exact (integrableOn_pow_mul_exp_neg q hx).const_mul C
      · intro t (ht : 0 < t)
        calc
          t ^ m * binetKernel n t * Real.exp (-x * t) ≤
              t ^ m * (C * t ^ (2 * n - 2)) * Real.exp (-x * t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (binetKernel_le_pow hn ht)
              (pow_nonneg ht.le _)) (Real.exp_pos _).le
          _ = _ := by dsimp only [q]; rw [pow_add]; ring
    rw [integral_const_mul, integral_pow_mul_exp_neg q hx] at hi
    dsimp only [f]
    rw [deriv_remainder_eq_laplace n m hx]
    refine (mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hx.le _)).trans_eq ?_
    rw [Real.rpow_sub hx, Real.rpow_natCast]
    ring
  have hlim : Tendsto (fun x : ℝ => (C * (q ! : ℝ)) * x ^ (ρ - ((q + 1 : ℕ) : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ (ρ - ((q + 1 : ℕ) : ℝ))) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
    have h : ContinuousAt (fun x : ℝ => (C * (q ! : ℝ)) * x ^ (ρ - ((q + 1 : ℕ) : ℝ))) 0 :=
      (continuousAt_const (y := C * (q ! : ℝ))).mul hcont
    have he : ρ - ((q + 1 : ℕ) : ℝ) ≠ 0 := by linarith
    have hT := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Real.zero_rpow he, mul_zero] using hT
  have hle : f 1 ≤ 0 := by
    apply ge_of_tendsto hlim
    have hnear : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hnear] with x hx
    have hant : AntitoneOn f (Ioi 0) := completelyMonotone_antitone hcm
    exact (hant hx.1 (Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)) hx.2.le).trans (hbound x hx.1)
  exact (not_le_of_gt (mul_pos (Real.rpow_pos_of_pos zero_lt_one _) (remainder_deriv_pos n m zero_lt_one))) hle

private lemma completelyMonotone_exponent_down {f : ℝ → ℝ} {r s : ℝ} (hrs : r < s)
    (hcm : CompletelyMonotone (fun x => x ^ s * f x)) :
    CompletelyMonotone (fun x => x ^ r * f x) := by
  refine completelyMonotone_congr (fun x (hx : 0 < x) => ?_)
    (completelyMonotone_mul (completelyMonotone_rpow_neg (sub_pos.mpr hrs)) hcm)
  rw [← mul_assoc, ← Real.rpow_add hx, show -(s - r) + s = r by ring]

private theorem threshold_eq (n m : ℕ) (hn : 2 ≤ n) :
    fractionalExcess n m =
      sSup {α ∈ Ioo (0 : ℝ) 1 | ∀ t : ℝ, 0 < t → 0 ≤ density n m α t} := by
  let d : ℝ := 2 * (n : ℝ) + (m : ℝ) - 2
  let f : ℝ → ℝ := fun x => (-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x
  let A : Set ℝ := {ρ | 0 ≤ ρ ∧ CompletelyMonotone (fun x => x ^ ρ * f x)}
  let B : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | ∀ t : ℝ, 0 < t → 0 ≤ density n m α t}
  change sSup A - d = sSup B
  have hd : 0 ≤ d := by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [d]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hiff {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
      d + α ∈ A ↔ α ∈ B := by
    exact ⟨fun h => ⟨hα, (cm_iff_density (by omega) m hα).1 h.2⟩,
      fun h => ⟨add_nonneg hd hα.1.le, (cm_iff_density (by omega) m hα).2 h.2⟩⟩
  obtain ⟨α₀, hα₀, hα₀sign⟩ := fixed_density_nonempty hn m
  have hB : B.Nonempty := ⟨α₀, hα₀, hα₀sign⟩
  have hB_bdd : BddAbove B := ⟨1, fun _ h => h.1.2.le⟩
  have hA : A.Nonempty := ⟨d + α₀, (hiff hα₀).2 ⟨hα₀, hα₀sign⟩⟩
  have hA_le : ∀ ρ ∈ A, ρ ≤ d + 1 := by
    intro ρ hρ
    have := exponent_le (by omega : 1 ≤ n) m hρ.2
    dsimp only [d]
    linarith
  have hA_bdd : BddAbove A := ⟨d + 1, hA_le⟩
  apply le_antisymm
  · rw [sub_le_iff_le_add']
    apply csSup_le hA
    intro ρ hρ
    by_contra! hbad
    have hαsup : 0 < sSup B := hα₀.1.trans_le (le_csSup hB_bdd ⟨hα₀, hα₀sign⟩)
    have hρ_le := hA_le ρ hρ
    let α := (sSup B + (ρ - d)) / 2
    have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
    have hαA : d + α ∈ A := ⟨add_nonneg hd hα.1.le,
      completelyMonotone_exponent_down (by dsimp [α]; linarith : d + α < ρ) hρ.2⟩
    have := le_csSup hB_bdd ((hiff hα).1 hαA)
    dsimp [α] at this
    linarith
  · apply csSup_le hB
    intro α hα
    have := le_csSup hA_bdd ((hiff hα.1).2 hα)
    linarith

end StirlingFractionalThreshold

theorem oma_step_arxiv_2610_33699_R1_H1 : OMA.R_arxiv_2610_33699_R1.H1 :=
  StirlingFractionalThreshold.threshold_eq

/-- The scaled thresholds converge (the root's limit, transported along the accepted step H1:
`fractionalExcess n m = threshold n m` for `n ≥ 2`), hence they form a Cauchy sequence. -/
theorem OMA.solution : OMA.R_arxiv_2610_33699_R1.H2 := by
  intro m
  obtain ⟨L, hL⟩ := oma_root_main_arxiv_2610_33699 m
  refine Filter.Tendsto.cauchySeq (hL.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
  rw [oma_step_arxiv_2610_33699_R1_H1 n m hn]
