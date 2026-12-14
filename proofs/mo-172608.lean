import OMAStatements.S_mo_172608

/-!
MathOverflow 172608, https://mathoverflow.net/questions/172608.
The post had no answers or comments when checked.

The proof uses a De Giorgi iteration. Testing with the cube of a positive
truncation gives a flux identity. Divergence freedom moves the drift onto
the cutoff. A translation estimate controls the size of transition layers.
At the boundary only strictly positive levels are used, so all the fluxes
vanish near the boundary without any regularity assumption there beyond
continuous zero data. The argument works in every positive dimension.
-/

open MeasureTheory Set Metric
open scoped ContDiff
noncomputable section
namespace Drift
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma segment (v : E → ℝ) (hv : ContDiff ℝ 1 v) (x h : E) :
    |v (x+h) - v x| ≤ ‖h‖ * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ v (x + t • h)‖ := by
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => v (x + s • h))
      (fderiv ℝ v (x + t • h) h) t := by
    simpa [Function.comp_def] using! ((hv.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id' t).smul_const h).const_add x))
  have c : Continuous (fun t : ℝ => fderiv ℝ v (x + t • h)) :=
    (hv.continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous fun t : ℝ => x + t • h)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ => d t)
    ((c.clm_apply continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one] at eq
  simp only [one_smul, zero_smul, add_zero] at eq
  rw [← eq, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply setIntegral_mono_on (c.clm_apply continuous_const |>.norm |>.integrableOn_Icc
    |>.mono_set Ioc_subset_Icc_self) ((continuous_const.mul c.norm).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) measurableSet_Ioc
  intro t _
  rw [mul_comm]
  exact ContinuousLinearMap.le_opNorm _ _

variable (μ : Measure E) [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma shift_le {s t : Set E} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : E)
    (hst : ∀ x ∈ s, x + h ∈ t) {g : E → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hi : IntegrableOn g t μ) :
    ∫ x in s, g (x+h) ∂μ ≤ ∫ x in t, g x ∂μ := by
  rw [← integral_indicator ht, ← integral_add_right_eq_self (μ := μ) (t.indicator g) h]
  have aux := (hi.integrable_indicator ht).comp_add_right h
  have e : EqOn (fun x => g (x+h)) (fun x => t.indicator g (x+h)) s :=
    fun x hx => (indicator_of_mem (hst x hx) _).symm
  have hnn : 0 ≤ᵐ[μ] (fun x => t.indicator g (x+h)) :=
    Filter.Eventually.of_forall fun x => indicator_nonneg (fun y _ => hg y) _
  rw [setIntegral_congr_fun hs e]
  exact setIntegral_le_integral aux hnn

lemma translate (v : E → ℝ) (hv : ContDiff ℝ 1 v) (z h : E) (r R : ℝ)
    (hr : r + ‖h‖ ≤ R) :
    ∫ x in closedBall z r, |v (x+h) - v x| ∂μ ≤
      ‖h‖ * ∫ x in closedBall z R, ‖fderiv ℝ v x‖ ∂μ := by
  let g := fun x => ‖fderiv ℝ v x‖
  have cg : Continuous g := (hv.continuous_fderiv one_ne_zero).norm
  let G := fun x : E => fun t : ℝ => g (x + t • h)
  have gi : Integrable (Function.uncurry G)
      ((μ.restrict (closedBall z r)).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (ContinuousOn.integrableOn_compact
      ((isCompact_closedBall z r).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))
      (show Continuous (Function.uncurry G) by unfold G Function.uncurry; fun_prop).continuousOn
      ).mono_set (fun _ hx => ⟨hx.1, hx.2.1.le, hx.2.2⟩)
  calc
    _ ≤ ∫ x in closedBall z r, ‖h‖ * (∫ t in Ioc (0:ℝ) 1, G x t) ∂μ := by
      apply setIntegral_mono_on _ (gi.integral_prod_left.const_mul _) measurableSet_closedBall
      · exact fun x _ => segment v hv x h
      · exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
          (by have := hv.continuous; fun_prop)
    _ = ‖h‖ * ∫ t in Ioc (0:ℝ) 1, (∫ x in closedBall z r, G x t ∂μ) := by
      rw [integral_const_mul, integral_integral_swap gi]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      suffices H : ∫ t in Ioc (0:ℝ) 1, (∫ x in closedBall z r, G x t ∂μ) ≤
          ∫ _t in Ioc (0:ℝ) 1, (∫ x in closedBall z R, g x ∂μ) by
        simpa [setIntegral_const, Measure.real, g] using H
      apply setIntegral_mono_on gi.integral_prod_right (integrableOn_const
        (by simp)) measurableSet_Ioc
      intro t ht
      apply shift_le μ measurableSet_closedBall measurableSet_closedBall (t • h) _ (fun x => norm_nonneg _)
        (cg.continuousOn.integrableOn_compact (isCompact_closedBall z R))
      intro x hx
      rw [mem_closedBall, dist_eq_norm, add_sub_right_comm]
      rw [mem_closedBall, dist_eq_norm] at hx
      refine (norm_add_le _ _).trans ((add_le_add hx ?_).trans hr)
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
/-- A level set estimate obtained by averaging the translation inequality. -/
lemma separation (v : E → ℝ) (hv : ContDiff ℝ 1 v) (z : E) (r t R δ ρ : ℝ)
    (hr : r + t ≤ R) (hd : 0 ≤ δ) {H : Set E} (hm : MeasurableSet H)
    (hH : H ⊆ closedBall z r)
    (hl : ∀ x ∈ H, ∃ L : Set E, MeasurableSet L ∧ L ⊆ closedBall 0 t ∧
      ρ ≤ μ.real L ∧ ∀ h ∈ L, δ ≤ |v (x+h) - v x|) :
    μ.real H * (ρ * δ) ≤ μ.real (closedBall (0:E) t) *
      (t * ∫ x in closedBall z R, ‖fderiv ℝ v x‖ ∂μ) := by
  let G := fun x h : E => |v (x+h) - v x|
  have vc := hv.continuous
  have gi : Integrable (Function.uncurry G)
      ((μ.restrict (closedBall z r)).prod (μ.restrict (closedBall 0 t))) := by
    rw [Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact
      ((isCompact_closedBall z r).prod (isCompact_closedBall 0 t))
      (by unfold Function.uncurry G; fun_prop)
  have fin {s : Set E} {a : E} {b : ℝ} (hs : s ⊆ closedBall a b) : μ s ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hs) (isCompact_closedBall _ _).measure_lt_top)
  calc
    _ ≤ ∫ x in H, (∫ h in closedBall (0:E) t, G x h ∂μ) ∂μ := by
      refine setIntegral_ge_of_const_le hm (fin hH) ?_ (IntegrableOn.mono_set gi.integral_prod_left
        (show H ⊆ closedBall z r from hH))
      · intro x hx
        obtain ⟨L,hL,hsub,hρ,hg⟩ := hl x hx
        have gi' : IntegrableOn (G x) (closedBall 0 t) μ :=
          ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by unfold G; fun_prop)
        refine (mul_le_mul_of_nonneg_right hρ hd).trans ?_
        exact (setIntegral_ge_of_const_le hL (fin hsub) hg (gi'.mono_set hsub)).trans
          (setIntegral_mono_set gi' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (Filter.Eventually.of_forall hsub))
    _ ≤ ∫ x in closedBall z r, (∫ h in closedBall (0:E) t, G x h ∂μ) ∂μ :=
      setIntegral_mono_set gi.integral_prod_left
        (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
        (Filter.Eventually.of_forall hH)
    _ = ∫ h in closedBall (0:E) t, (∫ x in closedBall z r, G x h ∂μ) ∂μ :=
      integral_integral_swap gi
    _ ≤ _ := by
      rw [← smul_eq_mul, ← setIntegral_const]
      apply setIntegral_mono_on gi.integral_prod_right
        (integrableOn_const (fin (Subset.refl _))) measurableSet_closedBall
      intro h hh
      rw [mem_closedBall, dist_zero_right] at hh
      exact (translate μ v hv z h r R (by linarith)).trans
        (mul_le_mul_of_nonneg_right hh (integral_nonneg fun _ => norm_nonneg _))

omit [FiniteDimensional ℝ E] in
lemma derivative_integrable {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (w : E) :
    Integrable (fun x => fderiv ℝ g x w) μ := by
  apply ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
  exact (hc.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] ℝ => A w) rfl

lemma integral_derivative {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (w : E) :
    ∫ x, fderiv ℝ g x w ∂μ = 0 := by
  have i := derivative_integrable μ hg hc w
  have j := hg.continuous.integrable_of_hasCompactSupport (μ := μ) hc
  have e := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
    (f := fun _ : E => (1:ℝ)) (g := g) (v := w)
    (by simp) (by simpa using i) (by simpa using j)
    (fun _ _ => differentiableAt_const _) (fun _ _ => hg.differentiable one_ne_zero _)
  simpa using e

open OMA.S_mo_172608
variable {N : ℕ}
abbrev e (i : Fin N) : Space N := EuclideanSpace.single i 1
def D (u : Space N → ℝ) (i : Fin N) (x : Space N) : ℝ := fderiv ℝ u x (e i)

lemma expand (L : Space N →L[ℝ] ℝ) (v : Space N) :
    ∑ i, L (e i) * v i = L v := by
  have h := congrArg (fun w => L w) ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr v)
  simpa [map_sum, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
    smul_eq_mul, mul_comm, e] using h

def flux (u : Space N → ℝ) (a : Space N → Space N)
    (η : Space N → ℝ) (g G : ℝ → ℝ) (i : Fin N) (x : Space N) : ℝ :=
  η x ^ 2 * (g (u x) * D u i x - G (u x) * a x i)

lemma dmul {x : Space N} (i : Fin N) {v w : Space N → ℝ}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    D (fun y => v y * w y) i x = D v i x * w x + v x * D w i x := by
  unfold D
  change fderiv ℝ (v * w) x (e i) = _
  rw [(hv.hasFDerivAt.mul hw.hasFDerivAt).fderiv]
  simp [mul_comm, add_comm]

lemma dcomp {x : Space N} (i : Fin N) {v : Space N → ℝ} {g : ℝ → ℝ} {d : ℝ}
    (hv : DifferentiableAt ℝ v x) (hg : HasDerivAt g d (v x)) :
    D (fun y => g (v y)) i x = d * D v i x := by
  unfold D
  change fderiv ℝ (g ∘ v) x (e i) = _
  rw [(hg.comp_hasFDerivAt x hv.hasFDerivAt).fderiv]
  simp


lemma dsub {x : Space N} (i : Fin N) {v w : Space N → ℝ}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    D (fun y => v y - w y) i x = D v i x - D w i x := by
  exact congrArg (fun L : Space N →L[ℝ] ℝ => L (e i))
    (hv.hasFDerivAt.sub hw.hasFDerivAt).fderiv

variable {x : Space N} {u η : Space N → ℝ} {a : Space N → Space N}
  {g G : ℝ → ℝ} {q f : ℝ}

lemma flux_component (i : Fin N) (hu : DifferentiableAt ℝ u x)
    (hdu : DifferentiableAt ℝ (D u i) x)
    (ha : DifferentiableAt ℝ (fun y => a y i) x)
    (he : DifferentiableAt ℝ η x)
    (hg : HasDerivAt g q (u x)) (hG : HasDerivAt G (g (u x)) (u x)) :
    D (flux u a η g G i) i x =
      2 * η x * g (u x) * (D η i x * D u i x) -
      2 * η x * G (u x) * (D η i x * a x i) +
      η x ^ 2 * (q * (D u i x)^2 + g (u x) * D (D u i) i x -
        (g (u x) * (D u i x * a x i) + G (u x) * D (fun y => a y i) i x)) := by
  have dg : DifferentiableAt ℝ (fun y => g (u y)) x :=
    hg.differentiableAt.comp x hu
  have dG : DifferentiableAt ℝ (fun y => G (u y)) x :=
    hG.differentiableAt.comp x hu
  have dp : DifferentiableAt ℝ (fun y => η y * η y) x := he.mul he
  unfold flux
  simp only [pow_two]
  have dv : DifferentiableAt ℝ (fun y => g (u y) * D u i y) x := dg.mul hdu
  have dw : DifferentiableAt ℝ (fun y => G (u y) * a y i) x := dG.mul ha
  have ds : DifferentiableAt ℝ (fun y => g (u y) * D u i y - G (u y) * a y i) x := dv.sub dw
  rw [dmul i dp ds, dmul i he he,
    dsub i dv dw, dmul i dg hdu, dmul i dG ha,
    dcomp i hu hg, dcomp i hu hG]
  ring

lemma flux_identity (hu : DifferentiableAt ℝ u x)
    (hdu : ∀ i, DifferentiableAt ℝ (D u i) x)
    (ha : ∀ i, DifferentiableAt ℝ (fun y => a y i) x)
    (he : DifferentiableAt ℝ η x)
    (hg : HasDerivAt g q (u x)) (hG : HasDerivAt G (g (u x)) (u x))
    (hdiv : divField a x = 0) (hpde : -lap u x + fderiv ℝ u x (a x) = f) :
    ∑ i, D (flux u a η g G i) i x =
      2 * η x * g (u x) * (∑ i, D η i x * D u i x) -
      2 * η x * G (u x) * fderiv ℝ η x (a x) +
      η x ^ 2 * (q * (∑ i, (D u i x)^2) - g (u x) * f) := by
  have h1 : ∑ i, D u i x * a x i = fderiv ℝ u x (a x) := expand _ _
  have h2 : ∑ i, D η i x * a x i = fderiv ℝ η x (a x) := expand _ _
  change (∑ i, D (fun y => a y i) i x) = 0 at hdiv
  change -(∑ i, D (D u i) i x) + _ = f at hpde
  simp only [fun i => flux_component i hu (hdu i) (ha i) he hg hG,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2, hdiv, ← hpde]
  ring


lemma flux_regular (i : Fin N) (hu : ContDiffAt ℝ ∞ u x)
    (ha : ContDiffAt ℝ ∞ a x) (he : ContDiffAt ℝ 1 η x)
    (hg : ContDiff ℝ 1 g) (hG : ContDiff ℝ 1 G) :
    ContDiffAt ℝ 1 (flux u a η g G i) x := by
  have du : ContDiffAt ℝ 1 (D u i) x :=
    (hu.fderiv_right (m := 1) (by norm_num; exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).clm_apply contDiffAt_const
  have da : ContDiffAt ℝ 1 (fun y => a y i) x :=
    (EuclideanSpace.proj i : Space N →L[ℝ] ℝ).contDiff.contDiffAt.comp x
      (ha.of_le (by simp))
  have h1 : ContDiffAt ℝ 1 u x := hu.of_le (by simp)
  exact (he.pow 2).mul (((hg.contDiffAt.comp x h1).mul du).sub
    ((hG.contDiffAt.comp x h1).mul da))

lemma integral_flux (he : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hg : ContDiff ℝ 1 g) (hG : ContDiff ℝ 1 G)
    (hlocal : ∀ x ∈ tsupport η, (ContDiffAt ℝ ∞ u x ∧ ContDiffAt ℝ ∞ a x) ∨
       (∀ᶠ y in nhds x, g (u y) = 0 ∧ G (u y) = 0)) :
    Integrable (fun x => ∑ i, D (flux u a η g G i) i x) ∧
    (∫ x, ∑ i, D (flux u a η g G i) i x) = 0 := by
  have reg (i : Fin N) : ContDiff ℝ 1 (flux u a η g G i) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport η
    · rcases hlocal x hx with h|h
      · exact flux_regular i h.1 h.2 he.contDiffAt hg hG
      · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        filter_upwards [h] with y hy
        simp [flux, hy.1, hy.2]
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [flux, hy]
  have cp (i : Fin N) : HasCompactSupport (flux u a η g G i) := by
    apply HasCompactSupport.intro hc
    intro y hy
    simp [flux, image_eq_zero_of_notMem_tsupport hy]
  unfold D
  constructor
  · exact integrable_finsetSum _ fun i _ => derivative_integrable volume (reg i) (cp i) (e i)
  rw [integral_finsetSum _ (fun i _ => derivative_integrable volume (reg i) (cp i) (e i))]
  exact Finset.sum_eq_zero fun i _ => integral_derivative volume (reg i) (cp i) (e i)


def pp (n : ℕ) (s : ℝ) := (max s 0)^n

lemma pp_deriv (n : ℕ) (hn : 0 < n) (s : ℝ) :
    HasDerivAt (pp (n+1)) (((n:ℝ)+1) * pp n s) s := by
  rcases lt_trichotomy s 0 with h|h|h
  · have h0 : ((n:ℝ)+1) * pp n s = 0 := by simp [pp, max_eq_right h.le, hn.ne']
    rw [h0]
    apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [pp, max_eq_right (le_of_lt ht)]
  · subst s
    have h0 : ((n:ℝ)+1) * pp n 0 = 0 := by simp [pp, hn.ne']
    rw [h0, hasDerivAt_iff_tendsto_slope_zero]
    apply squeeze_zero_norm' (a := fun x : ℝ => |x|^n)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : t ≠ 0 := ht
      simp only [pp, max_self, zero_pow (Nat.succ_ne_zero _), sub_zero, zero_add,
        smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs]
      rcases le_total t 0 with ht'|ht'
      · simp [max_eq_right ht', pow_nonneg]
      · rw [max_eq_left ht', abs_pow, pow_succ, ← mul_assoc, mul_comm _ |t|,
          ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hne), one_mul]
    · simpa [hn.ne'] using!
        (((continuous_abs.pow n).continuousAt (x := (0:ℝ))).continuousWithinAt
          (s := {0}ᶜ)).tendsto
  · have d := (hasDerivAt_id' s).pow (n+1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one] at d
    rw [show pp n s = s^n from by simp [pp, max_eq_left h.le]]
    apply d.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    simp [pp, max_eq_left (le_of_lt ht)]

lemma pp_smooth (n : ℕ) (hn : 0 < n) : ContDiff ℝ 1 (pp (n+1)) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (pp_deriv n hn s).differentiableAt, ?_⟩
  rw [show deriv (pp (n+1)) = fun s => ((n:ℝ)+1) * pp n s from
    funext fun s => (pp_deriv n hn s).deriv]
  unfold pp
  fun_prop


def extZero (u : Space N → ℝ) := (closedBall (0 : Space N) 1).indicator u

lemma zero_cont (hc : ContinuousOn u (closedBall 0 1))
    (hb : ∀ x ∈ sphere (0 : Space N) 1, u x = 0) : Continuous (extZero u) := by
  apply continuous_indicator
  · exact fun y hy => hb y (frontier_closedBall_subset_sphere hy)
  · simpa [isClosed_closedBall.closure_eq] using hc

def testG (k t : ℝ) := pp 3 (t-k)
def primG (k t : ℝ) := pp 4 (t-k) / 4

lemma testG_smooth (k : ℝ) : ContDiff ℝ 1 (testG k) :=
  (pp_smooth 2 (by decide)).comp (contDiff_id.sub contDiff_const)

lemma primG_smooth (k : ℝ) : ContDiff ℝ 1 (primG k) :=
  ((pp_smooth 3 (by decide)).comp (contDiff_id.sub contDiff_const)).div_const _

lemma testG_deriv (k t : ℝ) : HasDerivAt (testG k) (3 * pp 2 (t-k)) t := by
  have h := (pp_deriv 2 (by decide) (t-k)).comp t ((hasDerivAt_id' t).sub_const k)
  norm_num [Function.comp_def] at h
  exact h

lemma primG_deriv (k t : ℝ) : HasDerivAt (primG k) (testG k t) t := by
  have h := ((pp_deriv 3 (by decide) (t-k)).comp t
    ((hasDerivAt_id' t).sub_const k)).div_const 4
  norm_num [Function.comp_def] at h
  exact h

lemma boundary_flux {k : ℝ} (hk : 0 < k)
    (hu : ContDiffOn ℝ ∞ u (ball 0 1))
    (hc : ContinuousOn u (closedBall 0 1))
    (hb : ∀ x ∈ sphere (0 : Space N) 1, u x = 0)
    (ha : ContDiffOn ℝ ∞ a (ball 0 1))
    (he : ContDiff ℝ 1 η) (hη : HasCompactSupport η) :
    Integrable (fun x => ∑ i, D (flux (extZero u) a η (testG k) (primG k) i) i x) ∧
    (∫ x, ∑ i, D (flux (extZero u) a η (testG k) (primG k) i) i x) = 0 := by
  apply integral_flux he hη (testG_smooth k) (primG_smooth k)
  intro y _
  by_cases hy : y ∈ ball (0:Space N) 1
  · left
    have hn := isOpen_ball.mem_nhds hy
    refine ⟨(hu.contDiffAt hn).congr_of_eventuallyEq ?_, ha.contDiffAt hn⟩
    filter_upwards [hn] with z hz using indicator_of_mem (ball_subset_closedBall hz) _
  · right
    have hz : extZero u y = 0 := by
      by_cases h : y ∈ closedBall (0:Space N) 1
      · rw [extZero, indicator_of_mem h]
        exact hb y (le_antisymm (mem_closedBall.mp h) (not_lt.mp (mt mem_ball.mpr hy)))
      · exact indicator_of_notMem h _
    have hl : extZero u y < k := hz.symm ▸ hk
    filter_upwards [(zero_cont hc hb).continuousAt.eventually (gt_mem_nhds hl)] with z h
    simp [testG, primG, pp, max_eq_right (sub_nonpos.mpr (le_of_lt h))]


lemma cross_bound (p q : Fin N → ℝ) (t w : ℝ) :
    -(t^2*w^2 * ∑ i, (p i)^2) - w^4 * (∑ i, (q i)^2) ≤
    2*t*w^3 * (∑ i, q i * p i) := by
  simp only [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (t*w*p i + w^2*q i)]

lemma cutoff_bound (L : ℝ) (hl : ‖fderiv ℝ η x‖ ≤ L) :
    ∑ i, (D η i x)^2 ≤ N * L^2 := by
  calc
    _ ≤ ∑ _i : Fin N, L^2 := by
      apply Finset.sum_le_sum
      intro i _
      have he : ‖e i‖ = 1 := by simp [e]
      have hb : |D η i x| ≤ L := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ η x).le_opNorm (e i)).trans (by rwa [he, mul_one])
      exact sq_le_sq.mpr (hb.trans (le_abs_self _))
    _ = _ := by simp


lemma point_energy {k L H : ℝ} (hu : DifferentiableAt ℝ u x)
    (hdu : ∀ i, DifferentiableAt ℝ (D u i) x)
    (ha : ∀ i, DifferentiableAt ℝ (fun y => a y i) x)
    (he : DifferentiableAt ℝ η x)
    (hdiv : divField a x = 0) (hpde : -lap u x + fderiv ℝ u x (a x) = f)
    (hb : |η x| ≤ 1) (hl : ‖fderiv ℝ η x‖ ≤ L) (hf : |f| ≤ H) :
    let w := max (u x - k) 0
    2 * η x ^ 2 * w^2 * (∑ i, (D u i x)^2) ≤
      (∑ i, D (flux u a η (testG k) (primG k) i) i x) +
      w^4 * (N * L^2 + L * ‖a x‖ / 2) + H * w^3 := by
  intro w
  rw [flux_identity hu hdu ha he (testG_deriv k (u x)) (primG_deriv k (u x)) hdiv hpde]
  have hw : 0 ≤ w := le_max_right _ _
  have c := cross_bound (fun i => D u i x) (fun i => D η i x) (η x) w
  have b := mul_le_mul_of_nonneg_left (cutoff_bound L hl) (pow_nonneg hw 4)
  have hL := (norm_nonneg _).trans hl
  have hH := (abs_nonneg _).trans hf
  have b1 : η x * fderiv ℝ η x (a x) ≤ L * ‖a x‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, ← Real.norm_eq_abs (fderiv ℝ η x (a x))]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans
      (((fderiv ℝ η x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)))
  have b2 : η x ^ 2 * f ≤ H := by
    have hsq := sq_le_sq.mpr (hb.trans (le_abs_self _))
    rw [one_pow] at hsq
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hf) (sq_nonneg _)).trans
      (mul_le_of_le_one_left hH hsq)
  change _ ≤ 2 * η x * w^3 * _ - 2 * η x * (w^4 / 4) * _ +
    η x ^ 2 * (3 * w^2 * _ - w^3 * f) + _ + _
  linarith only [c,b,mul_le_mul_of_nonneg_left b1 (pow_nonneg hw 4),
    mul_le_mul_of_nonneg_left b2 (pow_nonneg hw 3)]


/-- Geometric decay for the small-superlevel iteration after raising the
estimate to the power 2N. Only the range below the barrier is needed. -/
lemma superlevel_iteration (Y : ℕ → ℝ) (p : ℕ) (hp : 0 < p)
    (ε B K : ℝ) (hε : 0 < ε) (hB : 1 < B) (hK : 0 ≤ K)
    (hsmall : K * ε * B^p ≤ 1) (hy : ∀ j, 0 ≤ Y j) (hy0 : Y 0 ≤ ε)
    (step : ∀ j, Y j * B^j ≤ ε →
      (Y (j+1))^p ≤ K * B^j * (Y j)^(p+1)) :
    (∀ j, Y j * B^j ≤ ε) ∧ Filter.Tendsto Y Filter.atTop (nhds 0) := by
  have hb : 0 < B := by linarith
  have bound (j : ℕ) : Y j * B^j ≤ ε := by
    induction j with
    | zero => simpa using hy0
    | succ j ih =>
      apply le_of_pow_le_pow_left₀ hp.ne' hε.le
      rw [mul_pow]
      calc
        _ ≤ K * B^j * (Y j)^(p+1) * (B^(j+1))^p :=
          mul_le_mul_of_nonneg_right (step j ih) (by positivity)
        _ = K * (Y j * B^j) * B^p * (Y j * B^j)^p := by
          rw [pow_succ B j, pow_succ (Y j) p, mul_pow, mul_pow]
          ring
        _ ≤ 1 * ε^p := by
          have ha : 0 ≤ Y j * B^j := mul_nonneg (hy j) (by positivity)
          exact mul_le_mul ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ih hK) (by positivity)).trans hsmall)
            (pow_le_pow_left₀ ha ih _) (by positivity) zero_le_one
        _ = _ := one_mul _
  refine ⟨bound, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun j : ℕ => ε / B^j) ?_ hy ?_⟩
  · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hB)
  · exact fun j => (le_div_iff₀ (by positivity)).mpr (bound j)

lemma layer_count (Y V : ℕ → ℝ) (J : ℕ) (K W : ℝ)
    (hK : 0 ≤ K) (hy : ∀ i, 0 ≤ Y i) (hm : Antitone Y)
    (hs : ∑ i ∈ Finset.range J, V i ≤ W)
    (hl : ∀ i < J, (Y (i+1))^2 ≤ K * V i) :
    J * (Y J)^2 ≤ K * W := by
  calc
    _ = ∑ _i ∈ Finset.range J, (Y J)^2 := by simp
    _ ≤ ∑ i ∈ Finset.range J, K * V i := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_range.mp hi
      exact (pow_le_pow_left₀ (hy J) (hm (show i + 1 ≤ J from h)) 2).trans (hl i h)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hs hK


/-- Pass from the scale recurrence to a pointwise Hölder estimate. -/
lemma discrete_decay (W : ℕ → ℝ) (b q p A C : ℝ)
    (hb : 0 < b) (hb1 : b < 1) (hq : 0 ≤ q) (hbp : b ≤ p)
    (ha : 0 ≤ A) (hac : q*C + A ≤ p*C)
    (h0 : W 0 ≤ C)
    (step : ∀ j, W (j+1) ≤ q * W j + A * (b^(j+1))^2) :
    ∀ j, W j ≤ C * p^j := by
  intro j
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have hp := hb.trans_le hbp
    have h1 : (b^(j+1))^2 ≤ p^j := by
      rw [← pow_mul]
      exact (pow_le_pow_of_le_one hb.le hb1.le (show j ≤ (j+1)*2 by omega)).trans
        (pow_le_pow_left₀ hb.le hbp _)
    calc
      _ ≤ q * W j + A * (b^(j+1))^2 := step j
      _ ≤ q * (C*p^j) + A * p^j :=
        add_le_add (mul_le_mul_of_nonneg_left ih hq) (mul_le_mul_of_nonneg_left h1 ha)
      _ = (q*C + A)*p^j := by ring
      _ ≤ (p*C)*p^j := mul_le_mul_of_nonneg_right hac (by positivity)
      _ = _ := by ring

lemma power_bound {b p C d r : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hbp : b ≤ p) (hp1 : p < 1) (hc : 0 ≤ C)
    (hd : 0 < d) (hd1 : d ≤ 1)
    (h : ∀ j : ℕ, d ≤ b^j → r ≤ C * p^j) :
    0 < Real.logb b p ∧ Real.logb b p ≤ 1 ∧ r ≤ C / p * d ^ Real.logb b p := by
  have hp := hb.trans_le hbp
  have he := Real.rpow_logb hb hb1.ne hp
  have ha := Real.logb_pos_of_base_lt_one hb hb1 hp hp1
  refine ⟨ha, ?_, ?_⟩
  · by_contra! ht
    have lt := Real.rpow_lt_rpow_of_exponent_gt hb hb1 ht
    rw [he, Real.rpow_one] at lt
    exact lt.not_ge hbp
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near_of_lt_one hd hd1 hb hb1
  apply (h j hj').trans
  have hr := Real.rpow_le_rpow (by positivity) hj.le ha.le
  rw [← Real.rpow_natCast_mul hb.le, mul_comm, Real.rpow_mul_natCast hb.le, he] at hr
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (div_nonneg hc hp.le))
  rw [pow_succ]
  exact le_of_eq (by field_simp)


def oscLe (v : E → ℝ) (z : E) (r K : ℝ) : Prop :=
  ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, |v x - v y| ≤ K

def contracts (v : E → ℝ) (q A : ℝ) : Prop :=
  ∀ (z : E) (r K : ℝ), 0 < r → 0 ≤ K → oscLe v z (32*r) K →
    oscLe v z r (q*K + A*r^2)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma decay_from_contracts {v : E → ℝ} {q A p C : ℝ} (h : contracts v q A)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hp : 1/32 ≤ p) (hac : q*C + A ≤ p*C)
    (hinit : ∀ x y, |v x - v y| ≤ C) (z : E) (j : ℕ) :
    oscLe v z ((1/32:ℝ)^j) (C*p^j) := by
  have hp0 : 0 < p := by linarith
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, mul_one]
    exact fun x _ y _ => hinit x y
  | succ j ih =>
    have big : 32 * (1/32:ℝ)^(j+1) = (1/32:ℝ)^j := by rw [pow_succ]; ring
    have hstep := h z ((1/32:ℝ)^(j+1)) (C*p^j) (by positivity) (by positivity)
      (big.symm ▸ ih)
    intro x hx y hy
    refine (hstep x hx y hy).trans ?_
    have h1 : ((1/32:ℝ)^(j+1))^2 ≤ p^j := by
      rw [← pow_mul]
      exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num)
        (show j ≤ (j+1)*2 by omega)).trans (pow_le_pow_left₀ (by norm_num) hp _)
    rw [pow_succ p]
    linarith only [mul_le_mul_of_nonneg_left h1 ha,
      mul_le_mul_of_nonneg_right hac (show 0 ≤ p^j by positivity)]

lemma global_osc {q A : ℝ} (h : contracts (extZero u) q A)
    (hq1 : q < 1)
    (hc : ContinuousOn u (closedBall 0 1))
    (hb : ∀ y ∈ sphere (0 : Space N) 1, u y = 0)
    (z : Space N) (hz : z ∈ sphere (0:Space N) 1) :
    ∀ x y, |extZero u x - extZero u y| ≤ A/(1-q) := by
  let S := closedBall (0:Space N) 1
  have ne : S.Nonempty := ⟨z,sphere_subset_closedBall hz⟩
  obtain ⟨l,hl,hmin⟩ := (isCompact_closedBall _ _).exists_isMinOn ne (zero_cont hc hb).continuousOn
  obtain ⟨r,hr,hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn ne (zero_cont hc hb).continuousOn
  have hz0 : extZero u z = 0 := by
    rw [extZero, indicator_of_mem (sphere_subset_closedBall hz), hb z hz]
  have bounds (x : Space N) : extZero u l ≤ extZero u x ∧ extZero u x ≤ extZero u r := by
    by_cases hx : x ∈ S
    · exact ⟨hmin hx, hmax hx⟩
    · rw [show extZero u x = 0 from indicator_of_notMem hx _, ← hz0]
      exact ⟨hmin (sphere_subset_closedBall hz), hmax (sphere_subset_closedBall hz)⟩
  let W := extZero u r - extZero u l
  have hw : 0 ≤ W := sub_nonneg.mpr (bounds r).1
  have bound (x y : Space N) : |extZero u x - extZero u y| ≤ W := by
    apply abs_sub_le_iff.mpr
    exact ⟨sub_le_sub (bounds x).2 (bounds y).1, sub_le_sub (bounds y).2 (bounds x).1⟩
  have h1 := h 0 1 W zero_lt_one hw (fun x _ y _ => bound x y) r hr l hl
  change |W| ≤ _ at h1
  rw [abs_of_nonneg hw] at h1
  intro x y
  exact (bound x y).trans ((le_div_iff₀ (by linarith : 0 < 1-q)).mpr (by linarith))


lemma holder_of_contraction (hcon : ∀ n : ℕ, 0 < n → ∀ M F : ℝ, 0 ≤ M → 0 ≤ F →
    ∃ q A : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 ≤ A ∧
    ∀ m : ℕ, 1 ≤ m → ∀ v a f, Data (N := n) m M F v a f →
      contracts (extZero v) q A) : Estimate := by
  intro n hn M F hM hF
  obtain ⟨q,A,hq,hq1,ha,h⟩ := hcon n hn M F hM hF
  let p := (1+q)/2
  let C := 2*(A/(1-q))
  have hp : 1/32 ≤ p := by unfold p; linarith
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by unfold p; linarith
  have hq' : 0 < 1-q := by linarith
  have hA := div_nonneg ha hq'.le
  have hc : 0 ≤ C := by unfold C; positivity
  have hac : q*C+A ≤ p*C := by
    unfold p C
    apply le_of_eq
    field_simp
    ring
  have hcp : C ≤ C/p := (le_div_iff₀ hp0).mpr (mul_le_of_le_one_right hc hp1.le)
  let α := Real.logb (1/32) p
  have hal : 0 < α := Real.logb_pos_of_base_lt_one (by norm_num) (by norm_num) hp0 hp1
  have hal1 : α ≤ 1 := by
    by_contra! ht
    have lt := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/32)
      (by norm_num) ht
    unfold α at lt
    rw [Real.rpow_logb (by norm_num) (by norm_num) hp0, Real.rpow_one] at lt
    exact lt.not_ge hp
  refine ⟨α,C/p,hal,hal1,hc.trans hcp,?_⟩
  intro m hm v a f hv
  let z : Space n := e (⟨0,hn⟩ : Fin n)
  have hz : z ∈ sphere (0:Space n) 1 := by simp [z,e]
  have hcont := h m hm v a f hv
  have bound (x y : Space n) : |extZero v x - extZero v y| ≤ C :=
    (global_osc hcont hq1 hv.2.1 hv.2.2.1 z hz x y).trans (by unfold C; linarith)
  constructor
  · intro x hx
    have b := (bound x z).trans hcp
    rw [extZero, indicator_of_mem hx, indicator_of_mem (sphere_subset_closedBall hz),
      hv.2.2.1 z hz, sub_zero] at b
    exact b
  intro x hx y hy
  have hxy : |extZero v x - extZero v y| = |v x - v y| := by
    rw [extZero, indicator_of_mem hx, indicator_of_mem hy]
  rw [← hxy]
  rcases eq_or_ne x y with he|he
  · subst y
    rw [sub_self, abs_zero]
    positivity
  have hd := dist_pos.mpr he
  by_cases hd1 : dist x y ≤ 1
  · refine (power_bound (by norm_num : (0:ℝ) < 1/32) (by norm_num) hp hp1 hc hd hd1
      (r := |extZero v x - extZero v y|) ?_).2.2
    intro j hj
    exact decay_from_contracts hcont ha hc hp hac bound x j x
      (mem_closedBall_self (by positivity)) y (mem_closedBall.mpr (by rwa [dist_comm]))
  · exact (bound x y).trans (hcp.trans (le_mul_of_one_le_right (hc.trans hcp)
      (Real.one_le_rpow (le_of_not_ge hd1) hal.le)))


def active (v η : Space N → ℝ) (k : ℝ) := tsupport η ∩ {y | k ≤ v y}

lemma compact_active (hv : Continuous u) (he : HasCompactSupport η) (k : ℝ) :
    IsCompact (active u η k) :=
  IsCompact.inter_right he (isClosed_le continuous_const hv)

lemma flux_off (hv : Continuous u) (k : ℝ) (hx : x ∉ active u η k) :
    (∑ i, D (flux u a η (testG k) (primG k) i) i x) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have eq : flux u a η (testG k) (primG k) i =ᶠ[nhds x] (0 : Space N → ℝ) := by
    by_cases h : x ∈ tsupport η
    · have lt : u x < k := not_le.mp fun h' => hx ⟨h,h'⟩
      filter_upwards [hv.continuousAt.eventually (gt_mem_nhds lt)] with y hy
      simp [flux, testG, primG, pp, max_eq_right (sub_nonpos.mpr (le_of_lt hy))]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
      simp [flux,hy]
  rw [D, eq.fderiv_eq]
  simp

lemma flux_on_active (hv : Continuous u) (k : ℝ)
    (he : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hs : ∀ y ∈ active u η k, ContDiffAt ℝ ∞ u y ∧ ContDiffAt ℝ ∞ a y) :
    Integrable (fun x => ∑ i, D (flux u a η (testG k) (primG k) i) i x) ∧
    (∫ x in active u η k, ∑ i, D (flux u a η (testG k) (primG k) i) i x) = 0 := by
  have hlocal : ∀ y ∈ tsupport η, (ContDiffAt ℝ ∞ u y ∧ ContDiffAt ℝ ∞ a y) ∨
       (∀ᶠ z in nhds y, testG k (u z) = 0 ∧ primG k (u z) = 0) := by
    intro y hy
    by_cases h : k ≤ u y
    · exact Or.inl (hs y ⟨hy,h⟩)
    right
    filter_upwards [hv.continuousAt.eventually (gt_mem_nhds (not_le.mp h))] with z hz
    simp [testG, primG, pp, max_eq_right (sub_nonpos.mpr (le_of_lt hz))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => flux_off hv k hy)]
  exact integral_flux he hc (testG_smooth k) (primG_smooth k) hlocal


def density (u η : Space N → ℝ) (k : ℝ) (y : Space N) :=
  2 * η y ^ 2 * (max (u y-k) 0)^2 * (∑ i, (D u i y)^2)

lemma regular_D (i : Fin N) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ 1 (D u i) x :=
  (hu.fderiv_right (m := 1) (by norm_num; exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).clm_apply contDiffAt_const

lemma density_continuous {k : ℝ} (hv : Continuous u) (he : ContDiff ℝ 1 η)
    (hs : ∀ y ∈ active u η k, ContDiffAt ℝ ∞ u y) :
    ContinuousOn (density u η k) (active u η k) := by
  have hd (i : Fin N) : ContinuousOn (D u i) (active u η k) :=
    fun y hy => (regular_D i (hs y hy)).continuousAt.continuousWithinAt
  have ce := he.continuous
  unfold density
  fun_prop

lemma integrated_energy {k L H d : ℝ} (hv : Continuous u)
    (he : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hs : ∀ y ∈ active u η k, ContDiffAt ℝ ∞ u y ∧ ContDiffAt ℝ ∞ a y)
    (hd : 0 ≤ d) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hp : ∀ y ∈ active u η k, divField a y = 0 ∧
      |-lap u y + fderiv ℝ u y (a y)| ≤ H ∧ |η y| ≤ 1 ∧
      ‖fderiv ℝ η y‖ ≤ L ∧ u y ≤ k+d) :
    ∫ y in active u η k, density u η k y ≤
      volume.real (active u η k) * (d^4 * (N * L^2) + H * d^3) +
      (d^4 * L / 2) * (∫ y in active u η k, ‖a y‖) := by
  let S := active u η k
  let J := fun y => ∑ i, D (flux u a η (testG k) (primG k) i) i y
  let B := d^4 * (N * L^2) + H * d^3
  let c := d^4 * L / 2
  have hS := compact_active hv hc k
  have hi : Integrable (fun y => ‖a y‖) (volume.restrict S) :=
    ContinuousOn.integrableOn_compact hS
      (fun y hy => (hs y hy).2.continuousAt.norm.continuousWithinAt)
  have hB : Integrable (fun _ : Space N => B) (volume.restrict S) :=
    integrableOn_const hS.measure_lt_top.ne
  obtain ⟨hJ,hzero⟩ := flux_on_active hv k he hc hs
  have ib : Integrable (fun y => B + c * ‖a y‖) (volume.restrict S) := hB.add (hi.const_mul c)
  change Integrable J at hJ
  calc
    _ ≤ ∫ y in S, J y + (B + c * ‖a y‖) := by
      apply setIntegral_mono_on
        ((density_continuous hv he (fun y hy => (hs y hy).1)).integrableOn_compact hS)
        (hJ.integrableOn.add ib) hS.measurableSet
      intro y hy
      obtain ⟨hdiv,hf,hη,hl,hw⟩ := hp y hy
      obtain ⟨hu,ha⟩ := hs y hy
      have hai (i : Fin N) : DifferentiableAt ℝ (fun y => a y i) y :=
        (EuclideanSpace.proj i : Space N →L[ℝ] ℝ).differentiableAt.comp y
          (ha.differentiableAt (by simp))
      have ep := point_energy (k := k) (hu.differentiableAt (by simp))
        (fun i => (regular_D i hu).differentiableAt one_ne_zero) hai
        (he.differentiable one_ne_zero y) hdiv rfl hη hl hf
      refine ep.trans ?_
      have hwd : max (u y-k) 0 ≤ d := max_le (by linarith) hd
      have hw0 : 0 ≤ max (u y-k) 0 := le_max_right _ _
      have b4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 hwd 4)
        (show 0 ≤ N * L^2 + L * ‖a y‖ / 2 by positivity)
      have b3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hwd 3) hH
      simp only [Pi.add_apply, B, c]
      linarith only [b4,b3]
    _ = _ := by
      rw [integral_add hJ.integrableOn ib, integral_add hB (hi.const_mul c),
        integral_const_mul, setIntegral_const]
      change (∫ y in active u η k, ∑ i, D (flux u a η (testG k) (primG k) i) i y) + _ = _
      rw [hzero, zero_add]
      rfl


/- A form of Cauchy-Schwarz that also covers a null layer. -/
omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma layer_square {S : Set E} (hs : IsCompact S) (v : E → ℝ)
    (hv : ContinuousOn v S) :
    (∫ y in S, v y ∂μ)^2 ≤ μ.real S * (∫ y in S, (v y)^2 ∂μ) := by
  let m := μ.real S
  let A := ∫ y in S, v y ∂μ
  let Q := ∫ y in S, (v y)^2 ∂μ
  have hm : 0 ≤ m := measureReal_nonneg
  have iv : Integrable v (μ.restrict S) := hv.integrableOn_compact hs
  have iq : Integrable (fun y => v y ^ 2) (μ.restrict S) :=
    (hv.pow 2).integrableOn_compact hs
  have ic : Integrable (fun _ : E => A ^ 2) (μ.restrict S) :=
    integrableOn_const hs.measure_lt_top.ne
  rcases hm.eq_or_lt with h|h
  · have hh : μ S = 0 := (ENNReal.toReal_eq_zero_iff _).mp h.symm |>.resolve_right hs.measure_lt_top.ne
    simp [hh, Measure.real]
  have hq : 0 ≤ ∫ y in S, m^2 * (v y)^2 - (2*m*A) * v y + A^2 ∂μ := by
    apply integral_nonneg
    intro y
    change 0 ≤ m^2 * (v y)^2 - (2*m*A) * v y + A^2
    nlinarith [sq_nonneg (m*v y-A)]
  have idiff : Integrable (fun y => m^2 * (v y)^2 - (2*m*A) * v y) (μ.restrict S) :=
    (iq.const_mul _).sub (iv.const_mul _)
  rw [integral_add idiff ic, integral_sub (iq.const_mul _) (iv.const_mul _),
    integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul] at hq
  change 0 ≤ m^2 * Q - 2*m*A*A + m * A^2 at hq
  change A^2 ≤ m*Q
  apply le_of_mul_le_mul_left _ h
  linarith only [hq]


lemma drift_cost {S : Set (Space N)} (hs : IsCompact S) (ha : ContinuousOn a S)
    (hn : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    t^(N-1) * (∫ x in S, ‖a x‖) ≤ volume.real S * t^N + ∫ x in S, ‖a x‖^N := by
  have hi : IntegrableOn (fun x => ‖a x‖) S := ha.norm.integrableOn_compact hs
  have hi' : IntegrableOn (fun x => ‖a x‖^N) S := (ha.norm.pow N).integrableOn_compact hs
  have hc : IntegrableOn (fun _ : Space N => t^N) S :=
    integrableOn_const hs.measure_lt_top.ne
  rw [← integral_const_mul, ← smul_eq_mul, ← setIntegral_const, ← integral_add hc hi']
  apply setIntegral_mono_on (Integrable.const_mul hi _) (Integrable.add hc hi') hs.measurableSet
  intro y _
  change t^(N-1) * ‖a y‖ ≤ t^N + ‖a y‖^N
  have eq (w : ℝ) : w^(N-1) * w = w^N := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rcases le_total ‖a y‖ t with h|h
  · exact (mul_le_mul_of_nonneg_left h (pow_nonneg ht _)).trans
      ((eq t).le.trans (le_add_of_nonneg_right (by positivity)))
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h _) (norm_nonneg _)).trans
      ((eq _).le.trans (le_add_of_nonneg_left (by positivity)))

lemma drift_cont (ha : ContDiffOn ℝ ∞ a (ball 0 1))
    (hs : tsupport a ⊆ ball 0 1) : Continuous a := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases h : y ∈ tsupport a
  · exact (ha.contDiffAt (isOpen_ball.mem_nhds (hs h))).continuousAt
  exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp h).symm

lemma drift_global {m : ℕ} {M F : ℝ} {f : Space N → ℝ} (hm : 1 ≤ m)
    (hd : Data m M F u a f) {S : Set (Space N)} (hs : IsCompact S)
    (hn : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    t^(N-1) * (∫ x in S, ‖a x‖) ≤ volume.real S * t^N + M := by
  obtain ⟨_,_,_,ha,_,hsupp,hM,_⟩ := hd
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hb : tsupport a ⊆ ball 0 1 :=
    hsupp.trans (ball_subset_ball (one_div_le_one_div_of_le zero_lt_one hm' |>.trans
      (by norm_num)))
  have ca := drift_cont ha hb
  have hi : IntegrableOn (fun y => ‖a y‖ ^ N) (ball 0 1) :=
    ((ca.norm.pow N).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have hz (y : Space N) (hy : y ∉ ball (0:Space N) 1) : ‖a y‖^N = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hb y) hy), norm_zero, zero_pow hn.ne']
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz] at hM
  have hi' : Integrable (fun y => ‖a y‖^N) := by
    have h := hi.integrable_indicator measurableSet_ball
    have eq : (ball (0:Space N) 1).indicator (fun y => ‖a y‖ ^ N) = (fun y => ‖a y‖ ^ N) := by
      funext y
      by_cases hy : y ∈ ball (0:Space N) 1
      · exact indicator_of_mem hy _
      · rw [indicator_of_notMem hy, hz y hy]
    rwa [eq] at h
  exact (drift_cost hs ca.continuousOn hn ht).trans
    (add_le_add le_rfl ((setIntegral_le_integral hi'
      (Filter.Eventually.of_forall fun y => pow_nonneg (norm_nonneg _) _)).trans hM.le))


lemma lap_congr {v : Space N → ℝ} (h : v =ᶠ[nhds x] u) : lap v x = lap u x := by
  unfold lap
  apply Finset.sum_congr rfl
  intro i _
  have hd : D v i =ᶠ[nhds x] D u i := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    rw [D, D, hy.fderiv_eq]
  exact congrArg (fun L : Space N →L[ℝ] ℝ => L (e i)) hd.fderiv_eq

/-- The equation gives a continuous representative of the forcing in the
open ball. Thus an essential bound suffices for the pointwise estimates. -/
lemma forcing_bound {F : ℝ} {f : Space N → ℝ}
    (hu : ContDiffOn ℝ ∞ u (ball 0 1)) (ha : ContDiffOn ℝ ∞ a (ball 0 1))
    (hpde : ∀ y ∈ ball (0 : Space N) 1, -lap u y + fderiv ℝ u y (a y) = f y)
    (hf : ∀ᵐ y ∂volume.restrict (ball (0 : Space N) 1), |f y| ≤ F)
    (y : Space N) (hy : y ∈ ball (0 : Space N) 1) : |f y| ≤ F := by
  have hn := isOpen_ball.mem_nhds hy
  have hd (i : Fin N) : ContDiffAt ℝ 1 (D u i) y := regular_D i (hu.contDiffAt hn)
  have c (i : Fin N) : ContinuousAt (D (D u i) i) y :=
    ((hd i).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  have csum (s : Finset (Fin N)) :
      ContinuousAt (fun w => ∑ i ∈ s, D (D u i) i w) y := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousAt_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (c i).add ih
  have cl : ContinuousAt (lap u) y := csum Finset.univ
  have cu := ((hu.contDiffAt hn).fderiv_right (m := 0) (by simp)).continuousAt
  have cf : ContinuousAt f y := (cl.neg.add (cu.clm_apply (ha.contDiffAt hn).continuousAt)).congr
    (Filter.eventuallyEq_of_mem hn hpde)
  by_contra! h
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hn (cf.abs.eventually (lt_mem_nhds h)))
  have hzero : volume (ball y r) = 0 := by
    apply measure_mono_null _ (ae_iff.mp ((ae_restrict_iff' measurableSet_ball).mp hf))
    intro w hw
    exact fun hh => (show F < |f w| from (hsub hw).2).not_ge (hh (hsub hw).1)
  exact (measure_ball_pos volume y hr).ne' hzero

lemma caccioppoli {m : ℕ} {M F : ℝ} {f : Space N → ℝ}
    (hd : Data m M F u a f) {k L d : ℝ}
    (he : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hk : 0 < k ∨ tsupport η ⊆ ball 0 1)
    (hd0 : 0 ≤ d) (hL : 0 ≤ L) (hF : 0 ≤ F)
    (hp : ∀ y ∈ tsupport η, |η y| ≤ 1 ∧ ‖fderiv ℝ η y‖ ≤ L ∧ extZero u y ≤ k+d) :
    ∫ y in active (extZero u) η k, density (extZero u) η k y ≤
      volume.real (active (extZero u) η k) * (d^4 * (N * L^2) + F * d^3) +
      (d^4 * L / 2) * (∫ y in active (extZero u) η k, ‖a y‖) := by
  obtain ⟨hu,hu',hb,ha,hdiv,_,_,hpde,hf⟩ := hd
  have inside (y : Space N) (hy : y ∈ active (extZero u) η k) : y ∈ ball (0:Space N) 1 := by
    rcases hk with hk|hk
    · by_contra ho
      have hz : extZero u y = 0 := by
        by_cases h : y ∈ closedBall (0:Space N) 1
        · rw [extZero, indicator_of_mem h]
          exact hb y (le_antisymm (mem_closedBall.mp h) (not_lt.mp (mt mem_ball.mpr ho)))
        · exact indicator_of_notMem h _
      exact hk.not_ge (le_trans hy.2 hz.le)
    exact hk hy.1
  have eq (y : Space N) (hy : y ∈ ball (0:Space N) 1) :
      extZero u =ᶠ[nhds y] u := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact indicator_of_mem (ball_subset_closedBall hz) _
  apply integrated_energy (zero_cont hu' hb) he hc _ hd0 hL hF
  · intro y hy
    have h := inside y hy
    refine ⟨hdiv y h, ?_, hp y hy.1⟩
    rw [lap_congr (eq y h), (eq y h).fderiv_eq, hpde y h]
    exact forcing_bound hu ha hpde hf y h
  · intro y hy
    have h := inside y hy
    have hn := isOpen_ball.mem_nhds h
    exact ⟨(hu.contDiffAt hn).congr_of_eventuallyEq (eq y h), ha.contDiffAt hn⟩


lemma norm_sq_gradient (L : Space N →L[ℝ] ℝ) :
    ‖L‖ ^ 2 ≤ ∑ i, (L (e i))^2 := by
  have hn : 0 ≤ ∑ i, (L (e i))^2 := by positivity
  rw [← Real.le_sqrt (norm_nonneg _) hn]
  apply L.opNorm_le_bound (Real.sqrt_nonneg _)
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hn, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← expand L v]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma transition_bound : ∃ B : ℝ, 0 < B ∧ ∀ s, |deriv Real.smoothTransition s| ≤ B := by
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc.continuous_deriv le_rfl).continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s => ?_⟩
  by_cases h : s ∈ Icc (0:ℝ) 1
  · rw [← Real.norm_eq_abs]
    exact (hC s h).trans (le_max_left _ _)
  suffices hh : deriv Real.smoothTransition s = 0 by
    rw [hh, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)
  rcases not_and_or.mp h with hl|hl
  · have he : Real.smoothTransition =ᶠ[nhds s] (fun _ => (0:ℝ)) := by
      filter_upwards [gt_mem_nhds (not_le.mp hl)] with x hx
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
    rw [he.deriv_eq, deriv_const']
  · have he : Real.smoothTransition =ᶠ[nhds s] (fun _ => (1:ℝ)) := by
      filter_upwards [lt_mem_nhds (not_le.mp hl)] with x hx
      exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
    rw [he.deriv_eq, deriv_const']

def rampArg (k l s : ℝ) := (pp 2 (s-k) - l^2/4) * (2/l^2)
def ramp (k l : ℝ) := Real.smoothTransition ∘ rampArg k l

lemma ramp_smooth (k l : ℝ) : ContDiff ℝ 1 (ramp k l) := by
  have h : ContDiff ℝ 1 (fun s : ℝ => pp 2 (s-k)) :=
    (pp_smooth 1 (by decide)).comp (contDiff_id.sub contDiff_const)
  exact (Real.smoothTransition.contDiff (n := 1)).comp
    ((h.sub contDiff_const).mul contDiff_const)

lemma ramp_low {s k l : ℝ} (hl : 0 < l) (hs : s ≤ k + l/2) : ramp k l s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h : max (s-k) 0 ≤ l/2 := max_le (by linarith) (by positivity)
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (by unfold pp; nlinarith [pow_le_pow_left₀ (le_max_right _ _) h 2]))
    (by positivity)

lemma ramp_high {s k l : ℝ} (hl : 0 < l) (hs : k+l ≤ s) : ramp k l s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h : l ≤ max (s-k) 0 := le_trans (by linarith) (le_max_left _ _)
  rw [rampArg, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  unfold pp
  nlinarith [pow_le_pow_left₀ hl.le h 2]


lemma ramp_deriv {B : ℝ} (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B)
    (k l s : ℝ) : |deriv (ramp k l) s| ≤ (4*B/l^2) * max (s-k) 0 := by
  have ht : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  have h : HasDerivAt (rampArg k l) (2 * max (s-k) 0 * (2/l^2)) s := by
    have h0 := (((pp_deriv 1 (by decide) (s-k)).comp s
      ((hasDerivAt_id' s).sub_const k)).sub_const (l^2/4)).mul_const (2/l^2)
    norm_num [Function.comp_def, pp] at h0
    exact h0
  have hc := ((ht.differentiable one_ne_zero _).hasDerivAt.comp s h).deriv
  rw [ramp, hc, abs_mul, abs_of_nonneg (show 0 ≤ 2 * max (s-k) 0 * (2/l^2) by positivity)]
  exact (mul_le_mul_of_nonneg_right (hB _) (by positivity)).trans (le_of_eq (by ring))

lemma ramp_density {B : ℝ} (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B)
    (k l : ℝ) (hu : DifferentiableAt ℝ u x) (he : η x = 1) :
    ‖fderiv ℝ (ramp k l ∘ u) x‖^2 ≤ (4*B/l^2)^2 * density u η k x := by
  rw [(((ramp_smooth k l).differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x
    hu.hasFDerivAt).fderiv, norm_smul, Real.norm_eq_abs, mul_pow, density, he, one_pow]
  have b := ramp_deriv hB k l (u x)
  have hq := pow_le_pow_left₀ (abs_nonneg _) b 2
  have hh := mul_le_mul hq (norm_sq_gradient (fderiv ℝ u x)) (sq_nonneg _) (sq_nonneg _)
  apply hh.trans
  unfold D
  rw [mul_pow]
  nlinarith only [mul_nonneg (sq_nonneg (4*B/l^2)) (mul_nonneg
    (sq_nonneg (max (u x-k) 0)) (show 0 ≤ ∑ i, (fderiv ℝ u x (e i))^2 by positivity))]

lemma ramp_vanish {k l : ℝ} (hl : 0 < l) (hv : Continuous u)
    (h : u x ∉ Icc (k+l/2) (k+l)) : fderiv ℝ (ramp k l ∘ u) x = 0 := by
  rcases not_and_or.mp h with h|h
  · have eq : ramp k l ∘ u =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
      filter_upwards [hv.continuousAt.eventually (gt_mem_nhds (not_le.mp h))] with y hy
      exact ramp_low hl (le_of_lt hy)
    rw [eq.fderiv_eq, fderiv_const_apply]
  · have eq : ramp k l ∘ u =ᶠ[nhds x] (fun _ => (1:ℝ)) := by
      filter_upwards [hv.continuousAt.eventually (lt_mem_nhds (not_le.mp h))] with y hy
      exact ramp_high hl (le_of_lt hy)
    rw [eq.fderiv_eq, fderiv_const_apply]

def layer (u : Space N → ℝ) (k l : ℝ) (z : Space N) (r : ℝ) :=
  closedBall z r ∩ u ⁻¹' Icc (k+l/2) (k+l)

lemma ramp_integral (hv : Continuous u) (k : ℝ) {l : ℝ} (hl : 0 < l)
    (z : Space N) (r : ℝ) :
    ∫ y in closedBall z r, ‖fderiv ℝ (ramp k l ∘ u) y‖ =
      ∫ y in layer u k l z r, ‖fderiv ℝ (ramp k l ∘ u) y‖ := by
  rw [layer, inter_comm, ← Measure.restrict_restrict (isClosed_Icc.preimage hv).measurableSet]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [ramp_vanish hl hv hy, norm_zero]


lemma ramp_energy {B : ℝ} (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B)
    (k : ℝ) {l : ℝ} (hl : 0 < l) (z : Space N) (r : ℝ)
    (hv : Continuous u) (he : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hs : ∀ y ∈ active u η k, ContDiffAt ℝ ∞ u y)
    (hone : ∀ y ∈ closedBall z r, η y = 1) :
    (∫ y in closedBall z r, ‖fderiv ℝ (ramp k l ∘ u) y‖)^2 ≤
      volume.real (layer u k l z r) *
        ((4*B/l^2)^2 * ∫ y in active u η k, density u η k y) := by
  let P := layer u k l z r
  have cp : IsCompact P := (isCompact_closedBall z r).inter_right (isClosed_Icc.preimage hv)
  have sub : P ⊆ active u η k := by
    intro y hy
    constructor
    · apply subset_tsupport η
      exact show η y ≠ 0 by rw [hone y hy.1]; exact one_ne_zero
    · exact show k ≤ u y from le_trans (by linarith) (show k+l/2 ≤ u y from hy.2.1)
  let V := fun y => ‖fderiv ℝ (ramp k l ∘ u) y‖
  have cv : ContinuousOn V P := by
    intro y hy
    have h : ContDiffAt ℝ 1 (ramp k l ∘ u) y :=
      (ramp_smooth k l).contDiffAt.comp y ((hs y (sub hy)).of_le (by simp))
    exact (h.fderiv_right (m := 0) (by simp)).continuousAt.norm.continuousWithinAt
  rw [ramp_integral hv k hl z r]
  apply (layer_square volume cp V cv).trans
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  have hi := (density_continuous hv he hs).integrableOn_compact
    (μ := volume) (compact_active hv hc k)
  have hnn (y : Space N) : 0 ≤ density u η k y := by unfold density; positivity
  calc
    _ ≤ ∫ y in P, (4*B/l^2)^2 * density u η k y := by
      apply setIntegral_mono_on ((cv.pow 2).integrableOn_compact cp)
        (Integrable.const_mul (hi.mono_set sub) _) cp.measurableSet
      intro y hy
      exact ramp_density hB k l ((hs y (sub hy)).differentiableAt (by simp)) (hone y hy.1)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hi (Filter.Eventually.of_forall hnn)
          (Filter.Eventually.of_forall sub)) (sq_nonneg _)


def localized (u η : Space N → ℝ) (k l : ℝ) (y : Space N) :=
  η y * ramp k l (u y)

lemma localized_smooth (k : ℝ) {l : ℝ} (hl : 0 < l) (hv : Continuous u)
    (he : ContDiff ℝ 1 η) (hs : ∀ y ∈ active u η k, ContDiffAt ℝ ∞ u y) :
    ContDiff ℝ 1 (localized u η k l) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases h : y ∈ tsupport η
  · by_cases hq : k ≤ u y
    · exact he.contDiffAt.mul ((ramp_smooth k l).contDiffAt.comp y
        ((hs y ⟨h,hq⟩).of_le (by simp)))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hv.continuousAt.eventually (gt_mem_nhds (not_le.mp hq))] with z hz
    rw [localized, ramp_low hl ((le_of_lt hz).trans (by linarith)), mul_zero]
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
  simp [localized, hz]

lemma level_estimate {B : ℝ} (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B)
    (k : ℝ) {l : ℝ} (hl : 0 < l) (z : Space N) (r t R ρ : ℝ)
    (ht : 0 ≤ t) (hr : r+t ≤ R) (hρ : 0 ≤ ρ)
    (hv : Continuous u) (he : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hs : ∀ y ∈ active u η k, ContDiffAt ℝ ∞ u y)
    (hone : ∀ y ∈ closedBall z R, ∀ᶠ w in nhds y, η w = 1)
    {H : Set (Space N)} (hm : MeasurableSet H) (hH : H ⊆ closedBall z r)
    (hh : ∀ x ∈ H, k + l ≤ u x)
    (hlo : ∀ x ∈ H, ∃ L : Set (Space N), MeasurableSet L ∧ L ⊆ closedBall 0 t ∧
      ρ ≤ volume.real L ∧ ∀ h ∈ L, u (x+h) ≤ k) :
    (volume.real H * ρ)^2 ≤
      volume.real (closedBall (0:Space N) t)^2 * (t^2 *
        (volume.real (layer u k l z R) *
          ((4*B/l^2)^2 * ∫ y in active u η k, density u η k y))) := by
  let V := localized u η k l
  have h1 (x : Space N) (hx : x ∈ closedBall z R) : η x = 1 :=
    (hone x hx).self_of_nhds
  have hdiff (x : Space N) (hx : x ∈ H) :
      ∃ L : Set (Space N), MeasurableSet L ∧ L ⊆ closedBall 0 t ∧
      ρ ≤ volume.real L ∧ ∀ h ∈ L, 1 ≤ |V (x+h) - V x| := by
    obtain ⟨L,hmL,hLt,hρL,hk⟩ := hlo x hx
    refine ⟨L,hmL,hLt,hρL,?_⟩
    intro h hh'
    have hlow := ramp_low (k := k) hl ((hk h hh').trans (by linarith))
    have hi := h1 x (closedBall_subset_closedBall (by linarith : r ≤ R) (hH hx))
    simp [V, localized, hlow, ramp_high hl (hh x hx), hi]
  have hsep := separation volume V (localized_smooth k hl hv he hs) z r t R 1 ρ
    hr zero_le_one hm hH hdiff
  rw [mul_one] at hsep
  have heq : ∫ y in closedBall z R, ‖fderiv ℝ V y‖ =
      ∫ y in closedBall z R, ‖fderiv ℝ (ramp k l ∘ u) y‖ := by
    apply setIntegral_congr_fun measurableSet_closedBall
    intro y hy
    have eq : V =ᶠ[nhds y] ramp k l ∘ u := by
      filter_upwards [hone y hy] with w hw
      simp [V, localized, hw]
    exact congrArg norm (eq.fderiv_eq (𝕜 := ℝ))
  rw [heq] at hsep
  apply (pow_le_pow_left₀ (mul_nonneg measureReal_nonneg hρ) hsep 2).trans
  rw [mul_pow, mul_pow t]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ramp_energy hB k hl z R hv he hc hs h1) (sq_nonneg _)) (sq_nonneg _)


lemma low_shifts {k t r R : ℝ} {z x : Space N} (hx : x ∈ closedBall z r)
    (hr : r+t ≤ R) (hv : Continuous u)
    (hsmall : volume.real (closedBall z R ∩ {y | k ≤ u y}) ≤
      volume.real (closedBall (0 : Space N) t)/2) :
    ∃ L : Set (Space N), MeasurableSet L ∧ L ⊆ closedBall 0 t ∧
      volume.real (closedBall (0 : Space N) t)/2 ≤ volume.real L ∧
      ∀ h ∈ L, u (x+h) ≤ k := by
  let A := closedBall z R ∩ {y | k ≤ u y}
  let P := (fun h => x+h) ⁻¹' A
  let T := closedBall (0:Space N) t
  have hc : IsCompact A :=
    (isCompact_closedBall z R).inter_right (isClosed_le continuous_const hv)
  have hp : MeasurableSet P :=
    hc.measurableSet.preimage (measurable_const.add measurable_id')
  have hvol : volume P = volume A := measure_preimage_add volume x A
  have hm : volume.real (T ∩ P) ≤ volume.real A := by
    rw [Measure.real_def, Measure.real_def, ← hvol]
    exact ENNReal.toReal_mono (by rw [hvol]; exact hc.measure_lt_top.ne)
      (measure_mono inter_subset_right)
  refine ⟨T \ (T ∩ P), measurableSet_closedBall.diff (measurableSet_closedBall.inter hp),
    sdiff_subset, ?_, ?_⟩
  · rw [measureReal_sdiff inter_subset_left (measurableSet_closedBall.inter hp)
        (isCompact_closedBall _ _).measure_lt_top.ne]
    change volume.real A ≤ volume.real T / 2 at hsmall
    change volume.real T / 2 ≤ _
    linarith
  intro h hh
  by_contra! hg
  apply hh.2
  refine ⟨hh.1, ?_, hg.le⟩
  have hh' := mem_closedBall.mp hh.1
  rw [dist_zero_right] at hh'
  rw [mem_closedBall, dist_eq_norm, add_sub_right_comm]
  rw [mem_closedBall, dist_eq_norm] at hx
  exact (norm_add_le _ _).trans ((add_le_add hx hh').trans hr)

lemma fixed_shifts {k r s t : ℝ} {z x : Space N} (hx : x ∈ closedBall z r)
    (hr : s+r ≤ t) {A : Set (Space N)} (ha : MeasurableSet A)
    (hb : A ⊆ closedBall z s) (hu : ∀ y ∈ A, u y ≤ k) :
    ∃ L : Set (Space N), MeasurableSet L ∧ L ⊆ closedBall 0 t ∧
      volume.real A ≤ volume.real L ∧ ∀ h ∈ L, u (x+h) ≤ k := by
  refine ⟨(fun h => x+h) ⁻¹' A, ha.preimage (measurable_const.add measurable_id'), ?_,
    ?_, fun h hh => hu _ hh⟩
  · intro h hh
    have hh' := mem_closedBall.mp (hb hh)
    rw [mem_closedBall, dist_zero_right, ← show dist x (x+h) = ‖h‖ by simp]
    exact (dist_triangle _ z _).trans ((add_le_add (mem_closedBall.mp hx)
      (by rwa [dist_comm] : dist z (x+h) ≤ s)).trans (by linarith))
  · rw [Measure.real_def, Measure.real_def, measure_preimage_add]


/-- The estimate for a single level, including the PDE and the Dirichlet boundary. -/
lemma measure_step {m : ℕ} {M F : ℝ} {f : Space N → ℝ}
    (hd : Data m M F u a f) {k L d : ℝ}
    (he : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hk : 0 < k ∨ tsupport η ⊆ ball 0 1)
    (hd0 : 0 ≤ d) (hL : 0 ≤ L) (hF : 0 ≤ F)
    (hp : ∀ y ∈ tsupport η, |η y| ≤ 1 ∧ ‖fderiv ℝ η y‖ ≤ L ∧ extZero u y ≤ k+d)
    {B : ℝ} (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B)
    {l : ℝ} (hl : 0 < l) (z : Space N) (r t R ρ : ℝ)
    (ht : 0 ≤ t) (hr : r+t ≤ R) (hρ : 0 ≤ ρ)
    (hone : ∀ y ∈ closedBall z R, ∀ᶠ w in nhds y, η w = 1)
    {H : Set (Space N)} (hm : MeasurableSet H) (hH : H ⊆ closedBall z r)
    (hh : ∀ x ∈ H, k + l ≤ extZero u x)
    (hlo : ∀ x ∈ H, ∃ T : Set (Space N), MeasurableSet T ∧ T ⊆ closedBall 0 t ∧
      ρ ≤ volume.real T ∧ ∀ h ∈ T, extZero u (x+h) ≤ k) :
    (volume.real H * ρ)^2 ≤
      volume.real (closedBall (0:Space N) t)^2 * (t^2 *
        (volume.real (layer (extZero u) k l z R) *
          ((4*B/l^2)^2 *
            (volume.real (active (extZero u) η k) * (d^4 * (N * L^2) + F * d^3) +
             (d^4 * L / 2) * (∫ y in active (extZero u) η k, ‖a y‖))))) := by
  have hv := zero_cont hd.2.1 hd.2.2.1
  have hs (y : Space N) (hy : y ∈ active (extZero u) η k) :
      ContDiffAt ℝ ∞ (extZero u) y := by
    have h : y ∈ ball (0:Space N) 1 := by
      rcases hk with hk|hk
      · by_contra ho
        have hz : extZero u y = 0 := by
          by_cases h : y ∈ closedBall (0:Space N) 1
          · rw [extZero, indicator_of_mem h]
            exact hd.2.2.1 y (le_antisymm (mem_closedBall.mp h) (not_lt.mp (mt mem_ball.mpr ho)))
          · exact indicator_of_notMem h _
        exact hk.not_ge (le_trans hy.2 hz.le)
      exact hk hy.1
    have hn := isOpen_ball.mem_nhds h
    apply (hd.1.contDiffAt hn).congr_of_eventuallyEq
    filter_upwards [hn] with w hw using indicator_of_mem (ball_subset_closedBall hw) _
  apply (level_estimate hB k hl z r t R ρ ht hr hρ hv he hc hs hone hm hH hh hlo).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (caccioppoli hd he hc hk hd0 hL hF hp) (sq_nonneg _)) measureReal_nonneg)
    (sq_nonneg _)) (sq_nonneg _)


def cutoff (z : Space N) (R K : ℝ) (x : Space N) :=
  Real.smoothTransition ((R^2 - ‖x-z‖^2)*K)

lemma cutoff_smooth (z : Space N) (R K : ℝ) :
    ContDiff ℝ 1 (cutoff z R K) := by
  have c : ContDiff ℝ 1 (fun x : Space N => ‖x-z‖^2) :=
    (show ContDiff ℝ 1 (fun x : Space N => x-z) by fun_prop).norm_sq (𝕜 := ℝ)
  exact (Real.smoothTransition.contDiff (n := 1)).comp
    ((contDiff_const.sub c).mul contDiff_const)

lemma cutoff_support (z : Space N) {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K) :
    tsupport (cutoff z R K) ⊆ closedBall z R := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  by_contra ho
  apply hy
  rw [mem_closedBall, dist_eq_norm] at ho
  exact Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (pow_le_pow_left₀ hR (le_of_not_ge ho) 2)) hK)

lemma cutoff_one (z : Space N) {r R K : ℝ} (hK : 0 ≤ K) (hr : 1 < (R^2-r^2)*K)
    {y : Space N} (hy : y ∈ closedBall z r) : ∀ᶠ w in nhds y, cutoff z R K w = 1 := by
  rw [mem_closedBall, dist_eq_norm] at hy
  have hf : Continuous (fun w : Space N => (R^2-‖w-z‖^2)*K) := by fun_prop
  have hg : 1 < (R^2-‖y-z‖^2)*K := hr.trans_le (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) _) hK)
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hg)] with w hw
  exact Real.smoothTransition.one_of_one_le (le_of_lt hw)

lemma cutoff_gradient {B : ℝ} (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B)
    (z : Space N) {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hy : x ∈ tsupport (cutoff z R K)) :
    ‖fderiv ℝ (cutoff z R K) x‖ ≤ B * (2*R*K) := by
  have hx := cutoff_support z hR hK hy
  rw [mem_closedBall, dist_eq_norm] at hx
  have ht : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  have hd := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z).norm_sq.const_sub (R^2)).mul_const K
  have he := ((ht.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x hd).fderiv
  have hb := (abs_nonneg _).trans (hB 0)
  apply (fderiv ℝ (cutoff z R K) x).opNorm_le_bound (by positivity)
  intro v
  have eq := congrArg (fun L : Space N →L[ℝ] ℝ => L v) he
  change fderiv ℝ (cutoff z R K) x v = _ at eq
  rw [eq]
  simp only [smul_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    smul_eq_mul, id_eq, norm_mul, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg hK]
  have hi := (norm_inner_le_norm (𝕜 := ℝ) (x-z) v).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  norm_num at *
  calc
    _ ≤ B * (K * (2 * (R * ‖v‖))) := by gcongr; apply hB
    _ = _ := by ring


lemma ball_scale (z : Space N) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall z r) = r ^ N * volume.real (ball (0 : Space N) 1) := by
  simpa [Space] using Measure.addHaar_real_closedBall volume z hr

lemma drift_scaled {m : ℕ} {M F : ℝ} {f : Space N → ℝ} (hm : 1 ≤ m)
    (hd : Data m M F u a f) {S : Set (Space N)} (hs : IsCompact S)
    (hn : 0 < N) {t C : ℝ} (ht : 0 < t) (hc : volume.real S ≤ t^N * C) :
    t * (∫ x in S, ‖a x‖) ≤ t^N * (C + M) := by
  have h := drift_global hm hd hs hn (inv_nonneg.mpr ht.le)
  have he : t^N * (t⁻¹)^(N-1) = t := by
    rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity), mul_comm t,
      ← pow_succ, Nat.sub_add_cancel hn]
  have he' : t^N * (t⁻¹)^N = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow]
  have hh := mul_le_mul_of_nonneg_left h (pow_nonneg ht.le N)
  rw [← mul_assoc, he, mul_add, mul_left_comm _ (volume.real S), he', mul_one] at hh
  rw [mul_add]
  exact hh.trans (add_le_add hc le_rfl)


lemma normalized_step {X V ρ t Y P d l F L A M C B J Q : ℝ}
    {n : ℕ} (hρ : 0 < ρ) (ht : 0 < t) (_hy : 0 ≤ Y) (hp : 0 ≤ P)
    (hd : 0 < d) (hl : 0 < l) (hf : 0 ≤ F) (hL : 0 ≤ L) (_ha : 0 ≤ A)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (_hb : 0 ≤ B)
    (hY : Y ≤ t^n*C) (hA : t*A ≤ t^n*(C+M))
    (hJ : d ≤ J*l) (hQ : (n:ℝ)*(t*L)^2 + (t^2*F/d) + (t*L)/2 ≤ Q)
    (h : (X * ρ)^2 ≤ V^2 * (t^2 * (P * ((4*B/l^2)^2 *
        (Y * (d^4 * (n * L^2) + F * d^3) + (d^4 * L / 2) * A))))) :
    X^2 ≤ (V/ρ)^2 * (4*B)^2 * J^4 * (C+M) * Q * t^n * P := by
  have hQ0 : 0 ≤ Q := le_trans (by positivity) hQ
  have haux : t^2 * (Y * (d^4 * (n * L^2) + F * d^3) + (d^4 * L / 2) * A)
      ≤ d^4 * (t^n*(C+M)) * Q := by
    have hY' : Y ≤ t^n*(C+M) :=
      hY.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm) (by positivity))
    calc
      _ = d^4 * (Y * ((n:ℝ)*(t*L)^2 + t^2*F/d) + (t*A)*(t*L/2)) := by
        field_simp
      _ ≤ d^4 * (t^n*(C+M)*((n:ℝ)*(t*L)^2 + t^2*F/d) +
          (t^n*(C+M))*(t*L/2)) := by gcongr
      _ ≤ _ := by
        rw [← mul_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hQ (by positivity)
  have hdj : d/l ≤ J := (div_le_iff₀ hl).mpr hJ
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hρ)
  calc
    _ = (X * ρ)^2 := by ring
    _ ≤ _ := h
    _ = V^2 * P * (4*B/l^2)^2 *
        (t^2 * (Y * (d^4 * (n * L^2) + F * d^3) + (d^4 * L / 2) * A)) := by ring
    _ ≤ V^2 * P * (4*B/l^2)^2 * (d^4 * (t^n*(C+M)) * Q) :=
      mul_le_mul_of_nonneg_left haux (by positivity)
    _ = ρ^2 * ((V/ρ)^2 * (4*B)^2 * (d/l)^4 * (C+M) * Q * t^n * P) := by
      field_simp
    _ ≤ _ := by gcongr


def volUnit (N : ℕ) := volume.real (ball (0 : Space N) 1)
lemma volUnit_pos (n : ℕ) : 0 < volUnit n :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

def upper (v : Space N → ℝ) (z : Space N) (r k : ℝ) :=
  closedBall z r ∩ {y | k ≤ v y}

lemma upper_compact (hv : Continuous u) (z : Space N) (r k : ℝ) :
    IsCompact (upper u z r k) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hv)

lemma upper_sub {z : Space N} {r R k j : ℝ} (h : r ≤ R) (hj : j ≤ k) :
    upper u z r k ⊆ upper u z R j :=
  fun _ hy => ⟨closedBall_subset_closedBall h hy.1, hj.trans hy.2⟩

lemma one_step {m : ℕ} {M F : ℝ} {f : Space N → ℝ}
    (hn : 0 < N) (hm : 1 ≤ m) (hM : 0 ≤ M) (hF : 0 ≤ F) (hd : Data m M F u a f)
    {B : ℝ} (hb : 0 < B) (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B)
    {z : Space N} {r t R S k d l K C J Q ρ : ℝ}
    (ht : 0 < t) (hr : r+t ≤ R) (hS : 0 ≤ S)
    (hK : 0 ≤ K) (hgap : 1 < (S^2-R^2)*K)
    (hk : 0 < k ∨ closedBall z S ⊆ ball 0 1)
    (hd0 : 0 < d) (hl : 0 < l) (hJ : d ≤ J*l) (hc : 0 ≤ C)
    (hup : ∀ y ∈ closedBall z S, extZero u y ≤ k+d)
    (hy : volume.real (upper (extZero u) z S k) ≤ t^N*C)
    (hQ : let L := B * (2*S*K)
          (N:ℝ)*(t*L)^2 + (t^2*F/d) + (t*L)/2 ≤ Q)
    (hρ : 0 < ρ)
    (hlo : ∀ x ∈ closedBall z r, ∃ T : Set (Space N), MeasurableSet T ∧ T ⊆ closedBall 0 t ∧
      ρ ≤ volume.real T ∧ ∀ h ∈ T, extZero u (x+h) ≤ k) :
    volume.real (upper (extZero u) z r (k+l))^2 ≤
    (volume.real (closedBall (0:Space N) t)/ρ)^2 * (4*B)^2 * J^4 * (C+M) *
      Q * t^N * volume.real (layer (extZero u) k l z R) := by
  let η := cutoff z S K
  let V := extZero u
  let L := B * (2*S*K)
  have hv := zero_cont hd.2.1 hd.2.2.1
  have hs := cutoff_support z hS hK
  have ch : HasCompactSupport η := (isCompact_closedBall z S).of_isClosed_subset
    (isClosed_tsupport _) hs
  have hs' : active V η k ⊆ upper V z S k := fun y h => ⟨hs h.1,h.2⟩
  have hY := (measureReal_mono hs' (upper_compact hv z S k).measure_lt_top.ne).trans hy
  have hA := drift_scaled hm hd (compact_active hv ch k) hn ht hY
  have b : 0 ≤ L := by unfold L; positivity
  refine normalized_step hρ ht measureReal_nonneg measureReal_nonneg hd0 hl hF b
    (integral_nonneg fun _ => norm_nonneg _) hc hM hb.le hY hA hJ hQ ?_
  refine measure_step hd (cutoff_smooth z S K) ch (hk.imp_right (hs.trans ·))
    hd0.le b hF ?_ hB hl z r t R ρ ht.le hr hρ.le
    (fun _ hy => cutoff_one z hK hgap hy)
    (upper_compact hv z r (k+l)).measurableSet (fun _ h => h.1)
    (fun _ h => h.2) (fun x h => hlo x h.1)
  intro y h
  refine ⟨?_,cutoff_gradient hB z hS hK h,hup y (hs h)⟩
  rw [cutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _


def cost (n : ℕ) (B : ℝ) := (n:ℝ)*(32*B)^2 + 1 + 16*B

lemma cost_bound (n : ℕ) {B t F d L w : ℝ}
    (_hb : 0 ≤ B) (ht : 0 ≤ t) (hl : 0 ≤ L) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (h1 : t*L ≤ 32*B*w) (h2 : t^2*F/d ≤ w) :
    (n:ℝ)*(t*L)^2 + t^2*F/d + t*L/2 ≤ cost n B * w := by
  have he : (t*L)^2 ≤ (32*B)^2*w := by
    apply (pow_le_pow_left₀ (mul_nonneg ht hl) h1 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n),h1,h2]

def smallCost (n : ℕ) (B M : ℝ) :=
  2^2 * (4*B)^2 * 4^4 * (volUnit n+M) * cost n B * volUnit n

lemma small_constant (n : ℕ) (B M : ℝ) (hB : 0 < B) (hm : 0 ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/4 ∧
      smallCost n B M * τ ≤ ((1/64:ℝ)^n * volUnit n/2)^2 := by
  have hv := volUnit_pos n
  have hp : 0 < smallCost n B M := by unfold smallCost cost; positivity
  refine ⟨min (1/4) (((1/64:ℝ)^n * volUnit n/2)^2 / smallCost n B M),
    by positivity, min_le_left _ _, ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hp).mp (min_le_right _ _)

lemma iteration_number {X τ B M t P : ℝ} {n j : ℕ}
    (ht : 0 < t) (hτ : 0 < τ) (hb : 0 < B) (hm : 0 ≤ M)
    (hP : P ≤ t^n * volUnit n)
    (hsmall : smallCost n B M * τ ≤ ((1/64:ℝ)^n * volUnit n/2)^2)
    (h : X^2 ≤ (t^n * volUnit n / (t^n * volUnit n/2))^2 * (4*B)^2 *
      (4*2^j)^4 * (volUnit n+M) * (cost n B * (τ*(1/16)^j)) * t^n * P) :
    X ≤ (t*(1/64))^n * volUnit n/2 := by
  have hv := volUnit_pos n
  have hcost : 0 < cost n B := by unfold cost; positivity
  rw [show t^n * volUnit n / (t^n * volUnit n/2) = 2 by field_simp] at h
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := h
    _ ≤ 2^2 * (4*B)^2 * (4*2^j)^4 * (volUnit n+M) *
        (cost n B * (τ*(1/16)^j)) * t^n * (t^n * volUnit n) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ = smallCost n B M * τ * (t^n)^2 := by
      have he : ((2:ℝ)^j)^4 * (1/16)^j = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
        norm_num
      unfold smallCost
      rw [mul_pow (4:ℝ) (2^j)]
      linear_combination 2^2 * (4*B)^2 * 4^4 * (volUnit n+M) * cost n B *
        volUnit n * τ * (t^n)^2 * he
    _ ≤ ((1/64:ℝ)^n * volUnit n/2)^2 * (t^n)^2 :=
      mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
    _ = _ := by rw [mul_pow t]; ring


def radius (R : ℝ) (j : ℕ) := R * (1 + (1/2:ℝ)^j)
def height (k d : ℝ) (j : ℕ) := k + d/2 * (1-(1/2:ℝ)^j)
def stepSize (R τ : ℝ) (j : ℕ) := τ * R * (1/64:ℝ)^j

lemma small_step {m : ℕ} {M F : ℝ} {f : Space N → ℝ}
    (hn : 0 < N) (hm : 1 ≤ m) (hM : 0 ≤ M) (hF : 0 ≤ F) (hd : Data m M F u a f)
    {B : ℝ} (hb : 0 < B) (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B)
    {z : Space N} {R k d τ : ℝ} (hR : 0 < R) (hd0 : 0 < d)
    (ht : 0 < τ) (ht1 : τ ≤ 1/4)
    (hsmall : smallCost N B M * τ ≤ ((1/64:ℝ)^N * volUnit N/2)^2)
    (hk : 0 < k ∨ closedBall z (2*R) ⊆ ball 0 1)
    (hup : ∀ y ∈ closedBall z (2*R), extZero u y ≤ k+d)
    (hf : R^2*F ≤ d) (j : ℕ)
    (hy : volume.real (upper (extZero u) z (radius R j) (height k d j)) ≤
       (stepSize R τ j)^N * volUnit N/2) :
    volume.real (upper (extZero u) z (radius R (j+1)) (height k d (j+1))) ≤
       (stepSize R τ (j+1))^N * volUnit N/2 := by
  let p := (1/2:ℝ)^j
  let w := τ*(1/16:ℝ)^j
  let t := stepSize R τ j
  let S := radius R j
  let r := radius R (j+1)
  let U := R * (1+3*p/4)
  let K := 8/(R^2*p)
  let l := d*p/4
  let b := height k d j
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hw : 0 < w := by unfold w; positivity
  have hw1 : w ≤ 1 := (mul_le_of_le_one_right ht.le
    (pow_le_one₀ (by norm_num) (by norm_num))).trans (by linarith)
  have ht0 : 0 < t := by unfold t stepSize; positivity
  have hl : 0 < l := by unfold l; positivity
  have hK : 0 < K := by unfold K; positivity
  have hS : S = R*(1+p) := rfl
  have hS0 : 0 < S := by rw [hS]; positivity
  have hS2 : S ≤ 2*R := by rw [hS]; nlinarith
  have hb0 : k ≤ b := by change k ≤ k+d/2*(1-p); nlinarith
  have hU : U ≤ S := by unfold U; rw [hS]; nlinarith
  have he : t ≤ w*R*p := by
    unfold t stepSize w p
    have aux := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/64)
      (by norm_num : (1:ℝ)/64 ≤ 1/16*(1/2)) j
    rw [mul_pow] at aux
    linarith only [mul_le_mul_of_nonneg_left aux (show 0 ≤ τ*R by positivity)]
  have hrt : r+t ≤ U := by
    have hw4 : w ≤ 1/4 := (mul_le_of_le_one_right ht.le
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ht1
    have he' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw4 hR.le) hp.le)
    have eq : r = R*(1+p/2) := by unfold r radius p; rw [pow_succ]; ring
    rw [eq]
    unfold U
    linarith
  have hgap : 1 < (S^2-U^2)*K := by
    unfold K
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity), hS]
    unfold U
    nlinarith [show 0 < R^2*p by positivity, show 0 ≤ R^2*p^2 by positivity]
  have hj : d ≤ 4*2^j*l := by
    have h2 : (2:ℝ)^j*p = 1 := by unfold p; rw [← mul_pow]; norm_num
    unfold l
    exact le_of_eq (by linear_combination -d * h2)
  have hQ : (N:ℝ)*(t*(B*(2*S*K)))^2 + t^2*F/d + t*(B*(2*S*K))/2 ≤ cost N B * w := by
    apply cost_bound N hb.le ht0.le (by positivity) hw.le hw1
    · calc
        _ ≤ (w*R*p)*(B*(2*(2*R)*K)) := by gcongr
        _ = _ := by unfold K; field_simp; ring
    · rw [div_le_iff₀ hd0]
      have htr : t ≤ w*R := he.trans (mul_le_of_le_one_right (by positivity) hp1)
      calc
        _ ≤ (w*R)^2 * F := by gcongr
        _ = w^2 * (R^2 * F) := by ring
        _ ≤ w * d := mul_le_mul (by nlinarith) hf (by positivity) hw.le
  have hv := zero_cont hd.2.1 hd.2.2.1
  have hv0 := volUnit_pos N
  have hty : volume.real (upper (extZero u) z S b) ≤ t^N * volUnit N := by
    exact hy.trans (half_le_self (by positivity))
  have hs : volume.real (upper (extZero u) z S b) ≤
      volume.real (closedBall (0:Space N) t)/2 := by rw [ball_scale _ ht0.le]; exact hy
  have hh := one_step hn hm hM hF hd hb hB ht0 hrt hS0.le hK.le hgap
    (hk.imp (fun a => a.trans_le hb0) (fun a => (closedBall_subset_closedBall hS2).trans a))
    hd0 hl hj hv0.le (fun y hy => (hup y (closedBall_subset_closedBall hS2 hy)).trans
      (add_le_add_left hb0 d)) hty hQ
    (show 0 < volume.real (closedBall (0:Space N) t)/2 by
      rw [ball_scale _ ht0.le]; change 0 < t^N * volUnit N/2; positivity)
    (fun _ hx => low_shifts hx (hrt.trans hU) hv hs)
  have hP : volume.real (layer (extZero u) b l z U) ≤ t^N * volUnit N := by
    apply le_trans _ hty
    apply measureReal_mono _ (upper_compact hv z S b).measure_lt_top.ne
    intro y hy
    exact ⟨closedBall_subset_closedBall hU hy.1,
      le_trans (by linarith) (show b+l/2 ≤ extZero u y from hy.2.1)⟩
  have hheight : height k d (j+1) = b+l := by
    unfold b height l p
    rw [pow_succ]
    ring
  rw [ball_scale _ ht0.le] at hh
  rw [hheight, show stepSize R τ (j+1) = t*(1/64) by unfold t stepSize; rw [pow_succ]; ring]
  exact iteration_number ht0 ht hb hM hP hsmall hh

lemma small_volume {m : ℕ} {M F : ℝ} {f : Space N → ℝ}
    (hn : 0 < N) (hm : 1 ≤ m) (hM : 0 ≤ M) (hF : 0 ≤ F) (hd : Data m M F u a f)
    {B : ℝ} (hb : 0 < B) (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B)
    {z : Space N} {R k d τ : ℝ} (hR : 0 < R) (hd0 : 0 < d)
    (ht : 0 < τ) (ht1 : τ ≤ 1/4)
    (hsmall : smallCost N B M * τ ≤ ((1/64:ℝ)^N * volUnit N/2)^2)
    (hk : 0 < k ∨ closedBall z (2*R) ⊆ ball 0 1)
    (hup : ∀ y ∈ closedBall z (2*R), extZero u y ≤ k+d)
    (hf : R^2*F ≤ d)
    (hy : volume.real (upper (extZero u) z (2*R) k) ≤ (τ*R)^N * volUnit N/2) :
    ∀ y ∈ closedBall z R, extZero u y ≤ k+d/2 := by
  have hv := zero_cont hd.2.1 hd.2.2.1
  have hseq (j : ℕ) : volume.real (upper (extZero u) z (radius R j) (height k d j)) ≤
       (stepSize R τ j)^N * volUnit N/2 := by
    induction j with
    | zero => simpa [radius,height,stepSize,one_add_one_eq_two,mul_comm R 2] using hy
    | succ j ih => exact small_step hn hm hM hF hd hb hB hR hd0 ht ht1 hsmall hk hup hf j ih
  let T := ball z R ∩ {y | k+d/2 < extZero u y}
  have ho : IsOpen T := isOpen_ball.inter (isOpen_lt continuous_const hv)
  have bound (j : ℕ) : volume.real T ≤ (stepSize R τ j)^N * volUnit N/2 := by
    apply le_trans _ (hseq j)
    apply measureReal_mono _ (upper_compact hv _ _ _).measure_lt_top.ne
    intro y hy
    have hj : 0 < (1/2:ℝ)^j := by positivity
    have h1 : R ≤ radius R j := by unfold radius; nlinarith
    have h2 : height k d j ≤ k+d/2 := by unfold height; nlinarith
    exact ⟨closedBall_subset_closedBall h1 (ball_subset_closedBall hy.1), h2.trans hy.2.le⟩
  have lim : Filter.Tendsto (fun j : ℕ => (stepSize R τ j)^N * volUnit N/2)
      Filter.atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num)
    simpa [stepSize, hn.ne'] using!
      ((((h.const_mul (τ*R)).pow N).mul_const (volUnit N)).div_const 2)
  have hz := ge_of_tendsto' lim bound
  have aux : ball z R ⊆ {y | extZero u y ≤ k+d/2} := by
    intro y hy
    by_contra h
    change ¬ extZero u y ≤ k+d/2 at h
    have ht' : T.Nonempty := ⟨y,hy,not_le.mp h⟩
    have hfin : volume T ≠ ⊤ := ne_of_lt
      (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top)
    exact (ENNReal.toReal_pos (ho.measure_pos volume ht').ne' hfin).not_ge hz
  rw [← closure_ball z hR.ne']
  exact closure_minimal aux (isClosed_le hv continuous_const)

lemma layer_sum (hv : Continuous u) (z : Space N) (r U d : ℝ) (hd : 0 < d) (J : ℕ) :
    ∑ j ∈ Finset.range J,
      volume.real (layer u (U-d*(1/2)^j) (d*(1/2)^j/2) z r) ≤
      volume.real (closedBall z r) := by
  let S := fun j : ℕ => layer u (U-d*(1/2)^j) (d*(1/2)^j/2) z r
  have hs (j : ℕ) : IsCompact (S j) :=
    (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage hv)
  have hdis (i j : ℕ) (hij : i < j) : Disjoint (S i) (S j) := by
    apply disjoint_left.mpr
    intro y hi hj
    have hi' : u y ≤ U-d*(1/2)^i + d*(1/2)^i/2 := hi.2.2
    have hj' : U-d*(1/2)^j + d*(1/2)^j/2/2 ≤ u y := hj.2.1
    have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (show i+1 ≤ j from hij)
    rw [pow_succ] at hp
    linarith [mul_le_mul_of_nonneg_left hp hd.le, show 0 < d*(1/2:ℝ)^j by positivity]
  have hpair : (Finset.range J : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ h
    exact (lt_or_gt_of_ne h).elim (hdis i j) (fun hh => (hdis j i hh).symm)
  change ∑ j ∈ Finset.range J, volume.real (S j) ≤ _
  rw [← measureReal_biUnion_finset hpair (fun j _ => (hs j).measurableSet)
    (fun j _ => (hs j).measure_lt_top.ne)]
  apply measureReal_mono _ (isCompact_closedBall _ _).measure_lt_top.ne
  exact iUnion₂_subset fun _ _ => inter_subset_left


def largeCost (n : ℕ) (B M : ℝ) :=
  (2*12^n)^2 * (4*B)^2 * 2^4 * (2^n*volUnit n + M) * (cost n B + 144) * 12^n

lemma large_step {m : ℕ} {M F : ℝ} {f : Space N → ℝ}
    (hn : 0 < N) (hm : 1 ≤ m) (hM : 0 ≤ M) (hF : 0 ≤ F) (hd : Data m M F u a f)
    {B : ℝ} (hb : 0 < B) (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B)
    {z : Space N} {R T k d : ℝ} (hR : 0 < R) (hd0 : 0 < d)
    (hT : 4 ≤ T) (hT' : T ≤ 12)
    (hk : 0 < k ∨ closedBall z ((T+4)*R) ⊆ ball 0 1)
    (hup : ∀ y ∈ closedBall z ((T+4)*R), extZero u y ≤ k+d)
    (hf : R^2*F ≤ d)
    (hlo : ∀ x ∈ closedBall z (2*R), ∃ A : Set (Space N), MeasurableSet A ∧
      A ⊆ closedBall 0 (T*R) ∧ R^N*volUnit N/2 ≤ volume.real A ∧
      ∀ h ∈ A, extZero u (x+h) ≤ k) :
    volume.real (upper (extZero u) z (2*R) (k+d/2))^2 ≤
      largeCost N B M * R^N * volume.real (layer (extZero u) k (d/2) z ((T+2)*R)) := by
  let S := (T+4)*R
  let W := (T+2)*R
  let K := 1/(T*R^2)
  have ht : 0 < T := by linarith
  have hv := volUnit_pos N
  have hs : 0 < S := by unfold S; positivity
  have hK : 0 < K := by unfold K; positivity
  have hgap : 1 < (S^2-W^2)*K := by
    unfold S W K
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    nlinarith [show 0 < T*R^2 by positivity, sq_pos_of_pos hR]
  have hy : volume.real (upper (extZero u) z S k) ≤ (T*R)^N * (2^N*volUnit N) := by
    apply (measureReal_mono inter_subset_left (isCompact_closedBall z S).measure_lt_top.ne).trans
    rw [ball_scale z hs.le, ← mul_assoc, ← mul_pow]
    change S^N * volUnit N ≤ _
    have hS : S ≤ T*R*2 := by unfold S; nlinarith
    gcongr
  have hQ : (N:ℝ)*(T*R*(B*(2*S*K)))^2 + (T*R)^2*F/d + T*R*(B*(2*S*K))/2 ≤
      cost N B + 144 := by
    have h1 : T*R*(B*(2*S*K)) ≤ 32*B := by
      unfold S K
      field_simp
      nlinarith
    have h2 : (T*R)^2*F/d ≤ 144 := by
      rw [div_le_iff₀ hd0, mul_pow, mul_assoc]
      exact mul_le_mul (by nlinarith) hf (by positivity) (by norm_num)
    unfold cost
    linarith only [h1,h2,mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) h1 2) (Nat.cast_nonneg N)]
  have h := one_step hn hm hM hF hd hb hB (mul_pos ht hR)
    (show 2*R + T*R ≤ W by unfold W; linarith) hs.le hK.le hgap hk hd0
    (show 0 < d/2 by positivity) (show d ≤ 2*(d/2) by linarith)
    (by positivity : 0 ≤ (2:ℝ)^N*volUnit N) hup hy hQ (by positivity : 0 < R^N*volUnit N/2) hlo
  rw [ball_scale _ (mul_pos ht hR).le, mul_pow T,
      show T^N*R^N*volume.real (ball (0:Space N) 1)/(R^N*volUnit N/2) = 2*T^N by
        change T^N*R^N*volUnit N/(R^N*volUnit N/2) = _; field_simp] at h
  have hc : 0 < cost N B := by unfold cost; positivity
  apply h.trans
  unfold largeCost
  rw [mul_assoc _ ((12:ℝ)^N) (R^N)]
  gcongr

lemma choose_depth (n : ℕ) (B M τ : ℝ) (ht : 0 < τ) :
    ∃ J : ℕ, largeCost n B M * (14^n * volUnit n) <
      J * (τ^n * volUnit n / 2)^2 := by
  have hv := volUnit_pos n
  have hp : 0 < (τ^n * volUnit n / 2)^2 := by positivity
  obtain ⟨j,hj⟩ := exists_nat_gt (largeCost n B M * (14^n * volUnit n) / (τ^n*volUnit n/2)^2)
  exact ⟨j,(div_lt_iff₀ hp).mp hj⟩

lemma volume_after_layers {m : ℕ} {M F : ℝ} {f : Space N → ℝ}
    (hn : 0 < N) (hm : 1 ≤ m) (hM : 0 ≤ M) (hF : 0 ≤ F) (hd : Data m M F u a f)
    {B : ℝ} (hb : 0 < B) (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B)
    {z : Space N} {R T U d τ : ℝ} {J : ℕ} (hR : 0 < R) (hd0 : 0 < d)
    (hT : 4 ≤ T) (hT' : T ≤ 12)
    (hk : 0 < U-d ∨ closedBall z ((T+4)*R) ⊆ ball 0 1)
    (hup : ∀ y ∈ closedBall z ((T+4)*R), extZero u y ≤ U)
    (hf : R^2*F ≤ d*(1/2)^J)
    (ht : 0 < τ) (hj : largeCost N B M * (14^N * volUnit N) <
      J * (τ^N * volUnit N / 2)^2)
    (hlo : ∀ x ∈ closedBall z (2*R), ∃ A : Set (Space N), MeasurableSet A ∧
      A ⊆ closedBall 0 (T*R) ∧ R^N*volUnit N/2 ≤ volume.real A ∧
      ∀ h ∈ A, extZero u (x+h) ≤ U-d) :
    volume.real (upper (extZero u) z (2*R) (U-d*(1/2)^J)) ≤
      (τ*R)^N * volUnit N/2 := by
  let Y := fun i : ℕ => volume.real (upper (extZero u) z (2*R) (U-d*(1/2)^i))
  let P := fun i : ℕ => volume.real
    (layer (extZero u) (U-d*(1/2)^i) (d*(1/2)^i/2) z ((T+2)*R))
  have hv := zero_cont hd.2.1 hd.2.2.1
  have hvol := volUnit_pos N
  have hcost : 0 < largeCost N B M := by unfold largeCost cost; positivity
  have hmono : Antitone Y := by
    intro i j hij
    refine measureReal_mono (upper_sub le_rfl ?_) (upper_compact hv _ _ _).measure_lt_top.ne
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) hd0.le) _
  have hstep (i : ℕ) (hi : i < J) : (Y (i+1))^2 ≤ largeCost N B M * R^N * P i := by
    have hb' : U-d ≤ U-d*(1/2)^i :=
      sub_le_sub_left (mul_le_of_le_one_right hd0.le (pow_le_one₀ (by norm_num) (by norm_num))) _
    have hfi := hf.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi.le) hd0.le)
    unfold Y
    rw [show U-d*(1/2)^(i+1) = U-d*(1/2)^i + d*(1/2)^i/2 by rw [pow_succ]; ring]
    apply large_step hn hm hM hF hd hb hB hR (by positivity) hT hT'
      (hk.imp_left fun h => h.trans_le hb') _ hfi
    · intro x hx
      obtain ⟨A,ha,ht',hρ,hl⟩ := hlo x hx
      exact ⟨A,ha,ht',hρ,fun y hy => (hl y hy).trans hb'⟩
    · intro y hy
      simpa using hup y hy
  have sum := layer_sum hv z ((T+2)*R) U d hd0 J
  have hh := layer_count Y P J (largeCost N B M * R^N) _
    (by positivity) (fun _ => measureReal_nonneg) hmono sum hstep
  have hpos : 0 < T := by linarith
  have ht2 : (T+2)*R ≤ 14*R := by nlinarith
  have b := measureReal_mono (μ := (volume : Measure (Space N)))
    (closedBall_subset_closedBall (x := z) ht2) (isCompact_closedBall _ _).measure_lt_top.ne
  rw [ball_scale _ (by positivity : 0 ≤ 14*R)] at b
  by_contra! ho
  change (τ*R)^N * volUnit N/2 < Y J at ho
  have hs := hh.trans (mul_le_mul_of_nonneg_left b (by positivity))
  have ht' := mul_lt_mul_of_pos_right hj (show 0 < (R^N)^2 by positivity)
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ho.le 2)
    (Nat.cast_nonneg J (α := ℝ))
  rw [mul_pow] at hs hsq
  change (J:ℝ) * Y J ^ 2 ≤ largeCost N B M * R^N * (14^N * R^N * volUnit N) at hs
  linarith only [hs,ht',hsq]

lemma neg_data {m : ℕ} {M F : ℝ} {f : Space N → ℝ} (hd : Data m M F u a f) :
    Data m M F (-u) a (-f) := by
  obtain ⟨hu,hc,hb,ha,hdiv,hs,hM,hp,hf⟩ := hd
  refine ⟨hu.neg,hc.neg,fun y hy => by simp [hb y hy],ha,hdiv,hs,hM,?_,?_⟩
  · intro y hy
    have h : lap (-u) y = -lap u y := by
      unfold lap
      simp [fderiv_neg, Finset.sum_neg_distrib]
    rw [h, fderiv_neg, neg_apply, Pi.neg_apply, ← hp y hy]
    ring
  · filter_upwards [hf] with y hy
    simpa using hy

lemma ext_neg (v : Space N → ℝ) (y : Space N) : extZero (-v) y = -extZero v y := by
  by_cases h : y ∈ closedBall (0:Space N) 1 <;> simp [extZero,h]


lemma outside_patch {z : Space N} {R : ℝ} (hR : 0 < R)
    (ho : ¬ closedBall z (8*R) ⊆ ball (0:Space N) 1) :
    ∃ w : Space N, closedBall w R ⊆ closedBall z (10*R) ∧
      ∀ y ∈ closedBall w R, extZero u y = 0 ∨ ‖y‖ = 1 := by
  obtain ⟨c,hc,hco⟩ := not_subset.mp ho
  rw [mem_ball, dist_zero_right, not_lt] at hco
  have hcn : 0 < ‖c‖ := by linarith
  let w := (1+R/‖c‖) • c
  have hw : dist w c = R := by
    rw [dist_eq_norm]
    unfold w
    rw [add_smul, one_smul, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (by positivity), div_mul_cancel₀ _ hcn.ne']
  have hw' : ‖w‖ = ‖c‖+R := by
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, div_mul_cancel₀ _ hcn.ne']
  refine ⟨w,?_,?_⟩
  · intro y hy
    rw [mem_closedBall] at hy hc ⊢
    linarith [dist_triangle y w z,dist_triangle w c z]
  · intro y hy
    have h : 1 ≤ ‖y‖ := by
      rw [mem_closedBall,dist_comm] at hy
      linarith [norm_sub_norm_le w y,dist_eq_norm w y]
    rcases h.eq_or_lt with he|he
    · exact Or.inr he.symm
    left
    exact indicator_of_notMem (by simpa [mem_closedBall] using he) _

lemma pick_side (hv : Continuous u) (z : Space N) {R : ℝ} (hR : 0 < R) (c : ℝ) :
    ∃ A : Set (Space N), MeasurableSet A ∧ A ⊆ closedBall z (2*R) ∧
      R^N*volUnit N/2 ≤ volume.real A ∧
      ((∀ y ∈ A, u y ≤ c) ∨ (∀ y ∈ A, c ≤ u y)) := by
  let S := closedBall z (2*R)
  let A := S ∩ {y | u y ≤ c}
  have ha : MeasurableSet A := measurableSet_closedBall.inter (isClosed_le hv continuous_const).measurableSet
  have hs : A ⊆ S := inter_subset_left
  by_cases h : R^N*volUnit N/2 ≤ volume.real A
  · exact ⟨A,ha,hs,h,Or.inl fun _ hy => hy.2⟩
  refine ⟨S \ A,measurableSet_closedBall.diff ha,sdiff_subset,?_,Or.inr ?_⟩
  · rw [measureReal_sdiff hs ha (isCompact_closedBall _ _).measure_lt_top.ne]
    have b : R^N*volUnit N ≤ volume.real S := by
      rw [← show volume.real (closedBall z R) = R^N*volUnit N from ball_scale z hR.le]
      exact measureReal_mono (closedBall_subset_closedBall (by linarith))
        (isCompact_closedBall _ _).measure_lt_top.ne
    linarith
  · intro y hy
    exact le_of_not_ge fun h => hy.2 ⟨hy.1,h⟩

lemma improve {m : ℕ} {M F : ℝ} {f : Space N → ℝ}
    (hn : 0 < N) (hm : 1 ≤ m) (hM : 0 ≤ M) (hF : 0 ≤ F) (hd : Data m M F u a f)
    {B : ℝ} (hb : 0 < B) (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B)
    {z : Space N} {R T U d τ : ℝ} {J : ℕ} (hR : 0 < R) (hd0 : 0 < d)
    (hT : 4 ≤ T) (hT' : T ≤ 12)
    (hk : 0 < U-d ∨ closedBall z ((T+4)*R) ⊆ ball 0 1)
    (hup : ∀ y ∈ closedBall z ((T+4)*R), extZero u y ≤ U)
    (hf : R^2*F ≤ d*(1/2)^J)
    (ht : 0 < τ) (ht1 : τ ≤ 1/4)
    (hsmall : smallCost N B M * τ ≤ ((1/64:ℝ)^N * volUnit N/2)^2)
    (hj : largeCost N B M * (14^N * volUnit N) < J * (τ^N * volUnit N / 2)^2)
    {A : Set (Space N)} (ha : MeasurableSet A) (hsub : A ⊆ closedBall z ((T-2)*R))
    (hvol : R^N*volUnit N/2 ≤ volume.real A)
    (hlo : ∀ y ∈ A, extZero u y ≤ U-d) :
    ∀ x ∈ closedBall z R, extZero u x ≤ U-d*(1/2)^J/2 := by
  have hv := volume_after_layers hn hm hM hF hd hb hB hR hd0 hT hT' hk hup hf ht hj
    (fun x hx => by
      obtain ⟨L,hL,hs,hv,hl⟩ := fixed_shifts hx (by linarith : (T-2)*R+2*R ≤ T*R)
        ha hsub hlo
      exact ⟨L,hL,hs,hvol.trans hv,hl⟩)
  have hsub' := closedBall_subset_closedBall (x := z) (by nlinarith : 2*R ≤ (T+4)*R)
  have hk' : 0 < U-d*(1/2)^J ∨ closedBall z (2*R) ⊆ ball 0 1 := by
    apply hk.imp _ (fun h => hsub'.trans h)
    intro h
    exact h.trans_le (sub_le_sub_left
      (mul_le_of_le_one_right hd0.le (pow_le_one₀ (by norm_num) (by norm_num))) _)
  intro x hx
  have b := small_volume hn hm hM hF hd hb hB hR (by positivity) ht ht1 hsmall hk'
    (fun y hy => by simpa using hup y (hsub' hy)) hf hv x hx
  linarith

lemma shrink {m : ℕ} {M F : ℝ} {f : Space N → ℝ}
    (hn : 0 < N) (hm : 1 ≤ m) (hM : 0 ≤ M) (hF : 0 ≤ F) (hd : Data m M F u a f)
    {B : ℝ} (hb : 0 < B) (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B)
    {τ : ℝ} {J : ℕ} (ht : 0 < τ) (ht1 : τ ≤ 1/4)
    (hsmall : smallCost N B M * τ ≤ ((1/64:ℝ)^N * volUnit N/2)^2)
    (hj : largeCost N B M * (14^N * volUnit N) < J * (τ^N * volUnit N / 2)^2) :
    contracts (extZero u) (1-(1/2)^J/16) F := by
  intro z R K hR hK hosc
  have hv := zero_cont hd.2.1 hd.2.2.1
  let S := closedBall z (32*R)
  have hc : IsCompact S := isCompact_closedBall _ _
  have hs : S.Nonempty := ⟨z,mem_closedBall_self (by positivity)⟩
  obtain ⟨l,hll,hmin⟩ := hc.exists_isMinOn hs hv.continuousOn
  obtain ⟨r,hrr,hmax⟩ := hc.exists_isMaxOn hs hv.continuousOn
  let U := extZero u r
  let L := extZero u l
  let d := K/8
  let E := d*(1/2)^J/2
  have hsub : closedBall z R ⊆ S := closedBall_subset_closedBall (by linarith)
  have gap : U-L ≤ K := (le_abs_self _).trans (hosc r hrr l hll)
  have bound (x : Space N) (hx : x ∈ closedBall z R) :
      L ≤ extZero u x ∧ extZero u x ≤ U := ⟨hmin (hsub hx), hmax (hsub hx)⟩
  have goal : (1-(1/2:ℝ)^J/16)*K + F*R^2 = K-E+R^2*F := by unfold E d; ring
  have he : E ≤ K/2 := by
    have h := mul_le_of_le_one_right hK
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := J))
    unfold E d
    linarith
  have hfr : 0 ≤ R^2*F := by positivity
  have easy (h : U-L ≤ K-E+R^2*F) :
      oscLe (extZero u) z R ((1-(1/2:ℝ)^J/16)*K + F*R^2) := by
    rw [goal]
    intro x hx y hy
    exact abs_sub_le_iff.mpr ⟨(sub_le_sub (bound x hx).2 (bound y hy).1).trans h,
      (sub_le_sub (bound y hy).2 (bound x hx).1).trans h⟩
  by_cases hgap : U-L ≤ K/2
  · exact easy (by linarith)
  have hd0 : 0 < d := by unfold d; linarith
  by_cases hf : R^2*F ≤ d*(1/2)^J
  · suffices hh : (∀ x ∈ closedBall z R, extZero u x ≤ U-E) ∨
        (∀ x ∈ closedBall z R, extZero (-u) x ≤ -L-E) by
      rw [goal]
      intro x hx y hy
      have ax := bound x hx
      have ay := bound y hy
      rcases hh with h|h
      · exact abs_sub_le_iff.mpr ⟨by linarith [h x hx],by linarith [h y hy]⟩
      · have bx := h x hx
        have by' := h y hy
        rw [ext_neg] at bx by'
        exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
    have hup (T : ℝ) (hT : T ≤ 12) (x : Space N) (hx : x ∈ closedBall z ((T+4)*R)) :
        extZero u x ≤ U := hmax (closedBall_subset_closedBall (by nlinarith : (T+4)*R ≤ 32*R) hx)
    have hdn (T : ℝ) (hT : T ≤ 12) (x : Space N) (hx : x ∈ closedBall z ((T+4)*R)) :
        extZero (-u) x ≤ -L := by
      rw [ext_neg]
      exact neg_le_neg (hmin (closedBall_subset_closedBall (by nlinarith : (T+4)*R ≤ 32*R) hx))
    by_cases hin : closedBall z (8*R) ⊆ ball 0 1
    · obtain ⟨A,ha,hs',hvol,hside⟩ := pick_side hv z hR ((U+L)/2)
      have hi : closedBall z (((4:ℝ)+4)*R) ⊆ ball 0 1 := by norm_num; exact hin
      have hA : A ⊆ closedBall z (((4:ℝ)-2)*R) := by norm_num; exact hs'
      rcases hside with h|h
      · left
        apply improve hn hm hM hF hd hb hB hR hd0 le_rfl (by norm_num) (Or.inr hi)
          (hup 4 (by norm_num)) hf ht ht1 hsmall hj ha hA hvol
        intro y hy
        unfold d
        linarith [h y hy]
      · right
        apply improve hn hm hM hF (neg_data hd) hb hB hR hd0 le_rfl (by norm_num)
          (Or.inr hi) (hdn 4 (by norm_num)) hf ht ht1 hsmall hj ha hA hvol
        intro y hy
        rw [ext_neg]
        unfold d
        linarith [h y hy]
    · obtain ⟨w,hw,hw'⟩ := outside_patch (u := u) hR hin
      have hA : closedBall w R ⊆ closedBall z (((12:ℝ)-2)*R) := by norm_num; exact hw
      have hvol : R^N*volUnit N/2 ≤ volume.real (closedBall w R) := by
        rw [ball_scale w hR.le]
        exact half_le_self (mul_nonneg (by positivity) measureReal_nonneg)
      have hz (y : Space N) (hy : y ∈ closedBall w R) : extZero u y = 0 := by
        rcases hw' y hy with h|h
        · exact h
        have hys : y ∈ sphere (0:Space N) 1 := by rwa [mem_sphere,dist_zero_right]
        rw [extZero, indicator_of_mem (sphere_subset_closedBall hys), hd.2.2.1 y hys]
      by_cases hu : 0 < U-d
      · left
        apply improve hn hm hM hF hd hb hB hR hd0 (by norm_num) le_rfl (Or.inl hu)
          (hup 12 le_rfl) hf ht ht1 hsmall hj measurableSet_closedBall hA hvol
        intro y hy
        rw [hz y hy]
        exact hu.le
      · right
        have hl : 0 < -L-d := by unfold d at *; linarith
        apply improve hn hm hM hF (neg_data hd) hb hB hR hd0 (by norm_num)
          le_rfl (Or.inl hl) (hdn 12 le_rfl) hf ht ht1 hsmall hj
          measurableSet_closedBall hA hvol
        intro y hy
        rw [ext_neg, hz y hy, neg_zero]
        exact hl.le
  · apply easy
    unfold E
    linarith

lemma uniform_estimate : Estimate := by
  apply holder_of_contraction
  intro n hn M F hm hf
  obtain ⟨B,hb,hB⟩ := transition_bound
  obtain ⟨τ,ht,ht1,hsmall⟩ := small_constant n B M hb hm
  obtain ⟨J,hj⟩ := choose_depth n B M τ ht
  have h : 0 < (1/2:ℝ)^J := by positivity
  have h1 : (1/2:ℝ)^J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨1-(1/2)^J/16,F,by linarith,by linarith,hf,?_⟩
  intro m hidx u a f hd
  exact shrink hn hidx hm hf hd hb hB ht ht1 hsmall hj

end Drift



theorem OMA.solution : type_of% @OMA.S_mo_172608.main := by
  exact Drift.uniform_estimate
