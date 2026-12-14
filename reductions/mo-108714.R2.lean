import OMAStatements.S_mo_108714
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Ring

-- Reduction mo-108714.R2
-- Credit: @Eloitor

/-!
A codimension-one immersion can be lifted by one analytic coordinate if
its coincident sheets admit a closed strict order. We only need an order,
with no assigned heights or lower bounds on gaps.

First use an inverse function argument to derive proper discontinuity.
Construct analytic functions distinguishing individual orbits using
a convergent hyperbolic Poincaré series. Then interpolate ranks in each
finite fibre and glue the resulting functions with analytic peak weights.
-/

namespace OMA.R_mo_108714_R2

open OMA.S_mo_108714 Set Filter Topology
open scoped ENNReal

/-- A hypersurface immersion with an ordering of its sheets at multiple points.
The relation need only be closed on the equal-image locus. Freeness and
proper discontinuity will follow from local injectivity. -/
def H1 : Prop :=
  ∃ (n : ℕ) (Γ : Subgroup (Euclidean n ≃ₜ Euclidean n))
    (K : Set (Euclidean n)) (f : Euclidean n → Euclidean (n + 1))
    (R : Euclidean n → Euclidean n → Prop),
    10000 < n ∧
    (∀ (g : Γ) x y, coshDistance (g.val x) (g.val y) = coshDistance x y) ∧
    IsCompact K ∧
    (∀ x, ∃ y ∈ K, ∃ g : Γ, g.val y = x) ∧
    ContDiff ℝ ⊤ f ∧ (∀ x, Function.Injective (fderiv ℝ f x)) ∧
    (∀ (g : Γ) x, f (g.val x) = f x) ∧
    IsClosed {p : Euclidean n × Euclidean n | f p.1 = f p.2 ∧ R p.1 p.2} ∧
    (∀ x, ¬ R x x) ∧ (∀ a b c, R a b → R b c → R a c) ∧
    (∀ (g : Γ) a x, R a (g.val x) ↔ R a x) ∧
    ∀ x y, f x = f y → (∃ g : Γ, g.val x = y) ∨ R x y ∨ R y x

/-- A Euclidean packing problem. Sufficiently high powers of reciprocal
radial distance (regularized at zero) are summable on a separated family. -/
def H2 : Prop :=
  ∀ (n : ℕ) (ι : Type) (v : ι → Euclidean n),
    (∃ ε : ℝ, 0 < ε ∧ ∀ i j, i ≠ j → ε ≤ dist (v i) (v j)) →
    ∃ p : ℕ, Summable (fun i => (Real.sqrt (1 + ‖v i‖ ^ 2))⁻¹ ^ p)

variable {n : ℕ} {Γ : Subgroup (Euclidean n ≃ₜ Euclidean n)}
  {K : Set (Euclidean n)} {f : Euclidean n → Euclidean (n + 1)}

theorem cosh_self (x : Euclidean n) : coshDistance x x = 1 := by
  unfold coshDistance
  rw [← sq, Real.sq_sqrt (by positivity), real_inner_self_eq_norm_sq]
  ring

theorem cosh_strict {x y : Euclidean n} (hne : x ≠ y) : 1 < coshDistance x y := by
  let a := Real.sqrt (1 + ‖x‖ ^ 2)
  let b := Real.sqrt (1 + ‖y‖ ^ 2)
  have ha : a ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hb : b ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 ≤ a * b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hid : (a * b)^2 = (1 + ‖x‖ * ‖y‖)^2 + (‖x‖ - ‖y‖)^2 := by
    rw [mul_pow, ha, hb]
    ring
  have hinner := (le_abs_self _).trans (abs_real_inner_le_norm x y)
  change 1 < a * b - inner ℝ x y
  by_contra! h
  have hle : a * b ≤ 1 + ‖x‖ * ‖y‖ := by linarith
  have hl := pow_le_pow_left₀ hpos hle 2
  have eq : ‖x‖ = ‖y‖ := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have he : a = b := by simp only [a, b, eq]
  have hs : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  rw [norm_sub_sq_real, eq] at hs
  rw [he] at h
  nlinarith

theorem one_le_cosh (x y : Euclidean n) : 1 ≤ coshDistance x y := by
  by_cases he : x = y
  · rw [he, cosh_self]
  exact (cosh_strict he).le

theorem inner_normalized (x y : Euclidean n) :
    ‖inner ℝ x y / Real.sqrt (1 + ‖y‖ ^ 2)‖ ≤ ‖x‖ := by
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_iff₀ (by positivity)).mpr
  exact (abs_real_inner_le_norm x y).trans
    (mul_le_mul_of_nonneg_left (Real.lt_sqrt_of_sq_lt (by linarith)).le (norm_nonneg _))

/-- Every hyperbolic neighbourhood contains a sufficiently small sublevel
set of the Lorentz pairing. Compactness here follows from a linear lower
bound in the radial coordinate. -/
theorem cosh_gap (x : Euclidean n) {U : Set (Euclidean n)} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ d : ℝ, 1 < d ∧ ∀ y ∉ U, d ≤ coshDistance x y := by
  let c := Real.sqrt (1 + ‖x‖ ^ 2) - ‖x‖
  have hc : 0 < c := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by linarith))
  have hl (y : Euclidean n) : c * ‖y‖ ≤ coshDistance x y := by
    have hy : ‖y‖ < Real.sqrt (1 + ‖y‖ ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hy.le (Real.sqrt_nonneg (1 + ‖x‖ ^ 2))
    have h2 := (le_abs_self _).trans (abs_real_inner_le_norm x y)
    unfold c coshDistance
    linarith
  let K := Metric.closedBall (0 : Euclidean n) (2 / c) \ U
  have hK : IsCompact K := (isCompact_closedBall _ _).diff hU
  have outside (y : Euclidean n) (hy : y ∉ U) (hk : y ∉ K) : 2 ≤ coshDistance x y := by
    have h : 2 / c ≤ ‖y‖ := by
      by_contra! h
      exact hk ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h.le), hy⟩
    exact (div_le_iff₀ hc |>.mp h).trans (by rw [mul_comm]; exact hl y)
  by_cases hn : K.Nonempty
  · have hcont : Continuous (coshDistance x) := by
      unfold coshDistance
      fun_prop
    obtain ⟨a, ha, hm⟩ := hK.exists_isMinOn hn hcont.continuousOn
    have hne : x ≠ a := fun e => ha.2 (e ▸ hx)
    refine ⟨min 2 (coshDistance x a), lt_min (by norm_num) (cosh_strict hne), ?_⟩
    intro y hy
    by_cases h : y ∈ K
    · exact (min_le_right _ _).trans (hm h)
    exact (min_le_left _ _).trans (outside y hy h)
  exact ⟨2, by norm_num, fun y hy => outside y hy fun h => hn ⟨y, h⟩⟩

theorem cosh_bound (x y : Euclidean n) :
    2 * (coshDistance x y - 1) ≤ dist x y ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real]
  unfold coshDistance
  nlinarith [sq_nonneg (Real.sqrt (1 + ‖x‖ ^ 2) - Real.sqrt (1 + ‖y‖ ^ 2)),
    Real.sq_sqrt (show 0 ≤ 1 + ‖x‖ ^ 2 by positivity),
    Real.sq_sqrt (show 0 ≤ 1 + ‖y‖ ^ 2 by positivity)]

/-- Translate two orbit points back to the base point, where a single
neighbourhood witnesses proper discontinuity. -/
theorem orbit_separated (hΓ : IsHyperbolicAction Γ) (x : Euclidean n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g j : Γ, g ≠ j → ε ≤ dist (g.val x) (j.val x) := by
  obtain ⟨U, hU, hx, hdis⟩ := hΓ.2 x
  obtain ⟨d, hd, hgap⟩ := cosh_gap x hU hx
  refine ⟨Real.sqrt (2 * (d - 1)), Real.sqrt_pos.mpr (by linarith), ?_⟩
  intro g j hgj
  have hne : g⁻¹ * j ≠ 1 := fun e => hgj (inv_mul_eq_one.mp e)
  have hout : (g⁻¹ * j).val x ∉ U := fun h =>
    Set.disjoint_left.mp (hdis _ hne) h ⟨x, hx, rfl⟩
  have hlow := hgap _ hout
  have he := hΓ.1 g x ((g⁻¹ * j).val x)
  have he' : g.val ((g⁻¹ * j).val x) = j.val x := by
    change (g * (g⁻¹ * j)).val x = j.val x
    rw [mul_inv_cancel_left]
  rw [he'] at he
  apply (Real.sqrt_le_iff.mpr ⟨dist_nonneg, ?_⟩)
  linarith [cosh_bound (g.val x) (j.val x)]

/-- A summable family of weights acts on bounded families by a continuous
linear functional. -/
theorem weighted_sum {ι : Type} (w : ι → ℝ) (hw : Summable w) :
    ∃ L : lp (fun _ : ι => ℝ) ∞ →L[ℝ] ℝ, ∀ v : lp (fun _ : ι => ℝ) ∞,
      Summable (fun i => w i * v i) ∧ L v = ∑' i, w i * v i := by
  have hs (v : lp (fun _ : ι => ℝ) ∞) : Summable (fun i => w i * v i) := by
    apply (hw.norm.mul_right ‖v‖).of_norm_bounded
    intro i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero v i)
      (norm_nonneg _)
  let T : lp (fun _ : ι => ℝ) ∞ →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑' i, w i * v i
      map_add' := by
        intro v u
        simp only [lp.coeFn_add, Pi.add_apply, mul_add, (hs v).tsum_add (hs u)]
      map_smul' := by
        intro c v
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm (w _) c, (hs v).tsum_mul_left] }
  have hb : ∀ v, ‖T v‖ ≤ (∑' i, ‖w i‖) * ‖v‖ := by
    intro v
    refine (norm_tsum_le_tsum_norm (hs v).norm).trans ?_
    rw [← hw.norm.tsum_mul_right]
    apply (hs v).norm.tsum_le_tsum _ (hw.norm.mul_right _)
    intro i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero v i)
      (norm_nonneg _)
  exact ⟨T.mkContinuous _ hb, fun v => ⟨hs v, rfl⟩⟩

/-- Normalize each denominator by its value at the origin. Its dependence on
the spatial coordinates is then given by a bounded family of linear forms. -/
theorem normalized_family {ι : Type} (v : ι → Euclidean n) :
    ∃ D : Euclidean n → lp (fun _ : ι => ℝ) ∞,
      ContDiff ℝ ⊤ D ∧ (∀ x i, D x i = coshDistance x (v i) /
        Real.sqrt (1 + ‖v i‖ ^ 2)) ∧ ∀ x, IsUnit (D x) := by
  let L : Euclidean n →ₗ[ℝ] lp (fun _ : ι => ℝ) ∞ :=
    { toFun := fun x => ⟨fun i => inner ℝ x (v i) / Real.sqrt (1 + ‖v i‖ ^ 2),
        memℓp_infty ⟨‖x‖, by rintro _ ⟨i, rfl⟩; exact inner_normalized x (v i)⟩⟩
      map_add' := by
        intro a b
        apply lp.ext
        funext i
        change inner ℝ (a + b) (v i) / _ = inner ℝ a (v i) / _ + inner ℝ b (v i) / _
        rw [inner_add_left, add_div]
      map_smul' := by
        intro c x
        apply lp.ext
        funext i
        change inner ℝ (c • x) (v i) / _ = c * (inner ℝ x (v i) / _)
        rw [real_inner_smul_left, mul_div_assoc] }
  let t (x : Euclidean n) := Real.sqrt (1 + ‖x‖ ^ 2)
  let D (x : Euclidean n) := t x • (1 : lp (fun _ : ι => ℝ) ∞) - L x
  have ht : ContDiff ℝ ⊤ t :=
    (contDiff_const.add (ContDiff.norm_sq ℝ contDiff_id)).sqrt (fun x => by positivity)
  have he (x : Euclidean n) (i : ι) :
      D x i = t x - inner ℝ x (v i) / t (v i) := by
    change t x * 1 - inner ℝ x (v i) / t (v i) = _
    rw [mul_one]
  refine ⟨D, (ht.smul contDiff_const).sub L.toContinuousLinearMap.contDiff, ?_, ?_⟩
  · intro x i
    rw [he]
    change _ = (t x * t (v i) - inner ℝ x (v i)) / t (v i)
    rw [sub_div, mul_div_cancel_right₀ _ (show t (v i) ≠ 0 by unfold t; positivity)]
  · intro x
    have hg : 0 < t x - ‖x‖ := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by linarith))
    have hb (i : ι) : t x - ‖x‖ ≤ D x i := by
      rw [he]
      exact sub_le_sub_left ((le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]
        exact inner_normalized _ _)) _
    let I : lp (fun _ : ι => ℝ) ∞ :=
      ⟨fun i => (D x i)⁻¹, memℓp_infty ⟨(t x - ‖x‖)⁻¹, by
        rintro _ ⟨i, rfl⟩
        have hdi := hg.trans_le (hb i)
        change ‖(D x i)⁻¹‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdi)]
        exact (inv_le_inv₀ hdi hg).mpr (hb i)⟩⟩
    have hu : D x * I = 1 := by
      apply lp.ext
      funext i
      exact mul_inv_cancel₀ (hg.trans_le (hb i)).ne'
    exact ⟨⟨D x, I, hu, (mul_comm I (D x)).trans hu⟩, rfl⟩

/-- Analyticity of the orbit series does not require differentiating it term
by term. Invert the normalized denominator in the Banach algebra of bounded
families, take its power and apply a fixed continuous linear functional. -/
theorem analytic_series {ι : Type} (v : ι → Euclidean n) (p : ℕ)
    (hs : Summable (fun i => (Real.sqrt (1 + ‖v i‖ ^ 2))⁻¹ ^ p)) :
    ContDiff ℝ ⊤ (fun x => ∑' i, (coshDistance x (v i))⁻¹ ^ p) ∧
    ∀ x, Summable (fun i => (coshDistance x (v i))⁻¹ ^ p) := by
  obtain ⟨D, hd, he, hu⟩ := normalized_family v
  obtain ⟨L, hL⟩ := weighted_sum _ hs
  have hr : ContDiff ℝ ⊤ (Ring.inverse ∘ D) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ContDiffAt.comp x ?_ (hd.contDiffAt)
    obtain ⟨u, h⟩ := hu x
    rw [← h]
    exact contDiffAt_ringInverse ℝ u
  have hi (x : Euclidean n) (i : ι) :
      (Real.sqrt (1 + ‖v i‖ ^ 2))⁻¹ ^ p * (Ring.inverse (D x) ^ p) i =
        (coshDistance x (v i))⁻¹ ^ p := by
    have hg : Ring.inverse (D x) i * D x i = 1 :=
      congrArg (fun u : lp (fun _ : ι => ℝ) ∞ => u i) (Ring.inverse_mul_cancel _ (hu x))
    rw [he, div_eq_mul_inv, ← mul_assoc, mul_right_comm] at hg
    rw [lp.infty_coeFn_pow, Pi.pow_apply, ← mul_pow, mul_comm]
    exact congrArg (· ^ p) (eq_inv_of_mul_eq_one_left hg)
  have heq (x : Euclidean n) :
      Summable (fun i => (coshDistance x (v i))⁻¹ ^ p) ∧
        L (Ring.inverse (D x) ^ p) = ∑' i, (coshDistance x (v i))⁻¹ ^ p := by
    simpa only [hi x] using hL (Ring.inverse (D x) ^ p)
  refine ⟨?_, fun x => (heq x).1⟩
  have heq' : (fun x => ∑' i, (coshDistance x (v i))⁻¹ ^ p) =
      fun x => L (Ring.inverse (D x) ^ p) := funext fun x => (heq x).2.symm
  rw [heq']
  exact L.contDiff.comp (hr.pow p)

theorem small_off_orbit {ι : Type} (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hl : ∀ i, r i < 1)
    (p : ℕ) (hs : Summable (fun i => (r i)^p)) :
    ∃ k ≥ p, (∑' i, (r i)^k) < 1 := by
  have ht : Tendsto (fun k : ℕ => ∑' i, (r i)^k) atTop (𝓝 (∑' _ : ι, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (f := fun k i => (r i)^k) hs
      (fun i => tendsto_pow_atTop_nhds_zero_of_lt_one (hr i) (hl i)) ?_
    filter_upwards [eventually_ge_atTop p] with k hk i
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hr i) k)]
    exact pow_le_pow_of_le_one (hr i) (hl i).le hk
  rw [tsum_zero] at ht
  exact ((eventually_ge_atTop p).and (ht.eventually_lt_const zero_lt_one)).exists

/-- Large powers separate any pair of distinct orbits. At the centre the
identity term is one, while off the orbit the sum tends to zero. -/
theorem separate (hΓ : IsHyperbolicAction Γ) (hs : H2) (x y : Euclidean n)
    (hne : ¬ ∃ g : Γ, g.val x = y) :
    ∃ u : Euclidean n → ℝ, ContDiff ℝ ⊤ u ∧
      (∀ (g : Γ) a, u (g.val a) = u a) ∧ u x ≠ u y := by
  let v (g : Γ) := g.val x
  obtain ⟨p, hp⟩ := hs n Γ v (orbit_separated hΓ x)
  have hn (a : Euclidean n) (g : Γ) : 0 ≤ (coshDistance a (v g))⁻¹ :=
    inv_nonneg.mpr (zero_le_one.trans (one_le_cosh a (v g)))
  have ht (g : Γ) : (coshDistance y (v g))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (cosh_strict fun e => hne ⟨g, e.symm⟩)
  obtain ⟨k, hk, hky⟩ := small_off_orbit _ (hn y) ht p ((analytic_series v p hp).2 y)
  have hk' : Summable (fun g : Γ => (Real.sqrt (1 + ‖v g‖ ^ 2))⁻¹ ^ k) := by
    refine hp.of_norm_bounded fun g => ?_
    have hpos : 0 ≤ (Real.sqrt (1 + ‖v g‖ ^ 2))⁻¹ := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hpos _)]
    exact pow_le_pow_of_le_one hpos
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by simp))) hk
  obtain ⟨hd, hsum⟩ := analytic_series v k hk'
  refine ⟨_, hd, ?_, ?_⟩
  · intro j a
    change (∑' g : Γ, (coshDistance (j.val a) (v g))⁻¹ ^ k) = _
    rw [← (Equiv.mulLeft j).tsum_eq (fun g => (coshDistance (j.val a) (v g))⁻¹ ^ k)]
    apply tsum_congr
    intro g
    have e : v (Equiv.mulLeft j g) = j.val (v g) := rfl
    simp only [e, hΓ.1 j]
  · have hlow := (hsum x).le_tsum 1 (fun g _ => pow_nonneg (hn x g) k)
    have e : v 1 = x := rfl
    rw [e, cosh_self, inv_one, one_pow] at hlow
    exact (hky.trans_le hlow).ne'

/-- Project to a left inverse of the differential at a point and apply the
inverse function theorem. -/
theorem local_injection (hf : ContDiff ℝ ⊤ f)
    (hi : ∀ x, Function.Injective (fderiv ℝ f x)) (x : Euclidean n) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f U := by
  obtain ⟨L, hL⟩ :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (hi x)
  have he : L.comp (fderiv ℝ f x) =
      (ContinuousLinearEquiv.refl ℝ (Euclidean n)).toContinuousLinearMap := by
    exact ContinuousLinearMap.ext hL
  have hd := L.hasStrictFDerivAt.comp x (hf.hasStrictFDerivAt (by simp))
  rw [he] at hd
  let e := hd.toOpenPartialHomeomorph (L ∘ f)
  exact ⟨e.source, e.open_source, hd.mem_toOpenPartialHomeomorph_source,
    fun _ ha _ hb hab => e.injOn ha hb (congrArg L hab)⟩

/-- A symmetry of the immersion fixing one point fixes a neighbourhood of
each fixed point. Connectedness then forces the symmetry to be the identity. -/
theorem action_of_immersion (hf : ContDiff ℝ ⊤ f)
    (hi : ∀ x, Function.Injective (fderiv ℝ f x))
    (hinv : ∀ (g : Γ) x, f (g.val x) = f x)
    (hiso : ∀ (g : Γ) x y, coshDistance (g.val x) (g.val y) = coshDistance x y) :
    IsHyperbolicAction Γ := by
  refine ⟨hiso, ?_⟩
  intro x
  obtain ⟨U, hU, hx, hu⟩ := local_injection hf hi x
  refine ⟨U, hU, hx, ?_⟩
  intro g hne
  apply Set.disjoint_left.mpr
  rintro _ hgy ⟨y, hy, rfl⟩
  let S := {z : Euclidean n | g.val z = z}
  have hs : IsClopen S := by
    refine ⟨isClosed_eq g.val.continuous continuous_id, ?_⟩
    refine isOpen_iff_forall_mem_open.mpr ?_
    intro z hz
    obtain ⟨V, hV, hzV, hv⟩ := local_injection hf hi z
    refine ⟨V ∩ g.val ⁻¹' V, ?_, hV.inter (hV.preimage g.val.continuous),
      hzV, show g.val z ∈ V from (show g.val z = z from hz).symm ▸ hzV⟩
    exact fun a ha => hv ha.2 ha.1 (hinv g a)
  have hall := hs.eq_univ ⟨y, hu hgy hy (hinv g y)⟩
  apply hne
  apply Subtype.ext
  apply Homeomorph.ext
  intro a
  exact show a ∈ S by rw [hall]; trivial

/-- The compact part of a fibre is discrete, hence finite. -/
theorem finite_fiber (hK : IsCompact K) (hf : ContDiff ℝ ⊤ f)
    (hi : ∀ x, Function.Injective (fderiv ℝ f x)) (z : Euclidean (n + 1)) :
    (K ∩ f ⁻¹' {z}).Finite := by
  apply (hK.inter_right (isClosed_singleton.preimage hf.continuous)).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨U, hU, hx', hu⟩ := local_injection hf hi x
  refine ⟨U, hU, ?_⟩
  ext y
  constructor
  · intro hy
    have hfy : f y = z := hy.2.2
    have hfx : f x = z := hx.2
    exact hu hy.1 hx' (hfy.trans hfx.symm)
  · rintro (rfl : y = x)
    exact ⟨hx', hx⟩

/-- On a finite set one can interpolate any orbit-constant scalar data.
For each newly inserted point multiply pair separators to obtain a function
which is one there and vanishes on all previously processed points. -/
theorem interpolate
    (sep : ∀ x y, (¬ ∃ g : Γ, g.val x = y) →
      ∃ u : Euclidean n → ℝ, ContDiff ℝ ⊤ u ∧
        (∀ (g : Γ) a, u (g.val a) = u a) ∧ u x ≠ u y)
    (r : Euclidean n → ℝ) (hr : ∀ (g : Γ) a, r (g.val a) = r a)
    (s : Finset (Euclidean n)) :
    ∃ h : Euclidean n → ℝ, ContDiff ℝ ⊤ h ∧ (∀ (g : Γ) x, h (g.val x) = h x) ∧
      ∀ x ∈ s, h x = r x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, contDiff_const, fun _ _ => rfl, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨h, hd, hv, he⟩ := ih
    by_cases ha : h a = r a
    · refine ⟨h, hd, hv, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ha
      · exact he b hb
    have factors : ∀ b ∈ s, ∃ u : Euclidean n → ℝ, ContDiff ℝ ⊤ u ∧
        (∀ (g : Γ) x, u (g.val x) = u x) ∧ u a = 1 ∧ u b = 0 := by
      intro b hb
      obtain ⟨v, hdiff, hinv, hne⟩ := sep a b (by
        rintro ⟨g, rfl⟩
        exact ha ((hv g a).symm.trans ((he _ hb).trans (hr g a))))
      refine ⟨fun x => (v x - v b) / (v a - v b),
        (hdiff.sub contDiff_const).div_const _, ?_, div_self (sub_ne_zero.mpr hne), ?_⟩
      · intro g x
        simp only [hinv g x]
      · simp
    choose! u hu hgu hua hub using factors
    let P (x : Euclidean n) := ∏ b ∈ s, u b x
    have hp : ContDiff ℝ ⊤ P := contDiff_prod hu
    refine ⟨fun x => h x + (r a - h a) * P x, hd.add (contDiff_const.mul hp), ?_, ?_⟩
    · intro g x
      have e : P (g.val x) = P x := Finset.prod_congr rfl fun b hb => hgu b hb g x
      simp only [hv g x, e]
    · intro b hb
      rcases Finset.mem_insert.mp hb with hba | hb
      · have e : P a = 1 := Finset.prod_eq_one hua
        simp only [hba, e, mul_one]
        linarith
      · have e : P b = 0 := Finset.prod_eq_zero hb (hub b hb)
        simp only [e, mul_zero, add_zero, he b hb]

/-- Predecessor counts distinguish comparable sheets. Multiple representatives
of one orbit may occur in the count and do not affect strictness. -/
theorem rank_strict {α : Type} (s : Finset α) (R : α → α → Prop) [DecidableRel R]
    (ht : ∀ a b c, R a b → R b c → R a c) (hir : ∀ a, ¬ R a a)
    {x y : α} (hx : x ∈ s) (hxy : R x y) :
    (s.filter fun a => R a x).card < (s.filter fun a => R a y).card := by
  apply Finset.card_lt_card
  constructor
  · intro a ha
    obtain ⟨ha', hax⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha', ht a x y hax hxy⟩
  · intro h
    exact hir x (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hx, hxy⟩))).2

/-- For each image point find a scalar coordinate giving a gap of at least
two on the ordered pairs in that fibre. -/
theorem local_height (hK : IsCompact K) (hf : ContDiff ℝ ⊤ f)
    (hi : ∀ x, Function.Injective (fderiv ℝ f x))
    (sep : ∀ x y, (¬ ∃ g : Γ, g.val x = y) →
      ∃ u : Euclidean n → ℝ, ContDiff ℝ ⊤ u ∧
        (∀ (g : Γ) a, u (g.val a) = u a) ∧ u x ≠ u y)
    (R : Euclidean n → Euclidean n → Prop)
    (hir : ∀ x, ¬ R x x) (ht : ∀ a b c, R a b → R b c → R a c)
    (hr : ∀ (g : Γ) a x, R a (g.val x) ↔ R a x)
    (z : Euclidean (n + 1)) :
    ∃ h : Euclidean n → ℝ, ContDiff ℝ ⊤ h ∧ (∀ (g : Γ) x, h (g.val x) = h x) ∧
      ∀ x ∈ K, ∀ y ∈ K, f x = z → f y = z → R x y → 2 ≤ h y - h x := by
  classical
  let s := (finite_fiber hK hf hi z).toFinset
  let r (x : Euclidean n) := (s.filter fun a => R a x).card
  have hv : ∀ (g : Γ) x, (2 : ℝ) * r (g.val x) = 2 * r x := by
    intro g x
    have e : (s.filter fun a => R a (g.val x)) = s.filter fun a => R a x :=
      Finset.filter_congr fun a _ => hr g a x
    simp only [r, e]
  obtain ⟨h, hd, hg, he⟩ := interpolate sep (fun x => 2 * r x) hv s
  refine ⟨h, hd, hg, ?_⟩
  intro x hx y hy fx fy hxy
  have xs : x ∈ s := (finite_fiber hK hf hi z).mem_toFinset.mpr ⟨hx, fx⟩
  have ys : y ∈ s := (finite_fiber hK hf hi z).mem_toFinset.mpr ⟨hy, fy⟩
  have hlt : r x + 1 ≤ r y := rank_strict s R ht hir xs hxy
  have hc : (r x : ℝ) + 1 ≤ r y := by exact_mod_cast hlt
  rw [he x xs, he y ys]
  linarith

/-- Raising the weights to the same power amplifies at least one positive
contribution. Each negative contribution stays bounded independently of it. -/
theorem amplify {ι : Type} (s : Finset ι) (D W C : ι → ℝ) (N : ℕ)
    (hN : ∑ i ∈ s, C i < (2 : ℝ) ^ N)
    (hb : ∀ i ∈ s, 0 ≤ C i ∧ -(C i) ≤ D i)
    (hw : ∀ i ∈ s, 0 ≤ W i)
    (hg : ∀ i ∈ s, 1 < W i → 1 ≤ D i)
    (hp : ∃ i ∈ s, 2 < W i) :
    0 < ∑ i ∈ s, W i ^ N * D i := by
  have hn : ∀ i ∈ s, 0 ≤ W i ^ N * D i + C i := by
    intro i hi
    obtain ⟨hc, hd⟩ := hb i hi
    have hpow := pow_nonneg (hw i hi) N
    by_cases h : 1 < W i
    · exact add_nonneg (mul_nonneg hpow (zero_le_one.trans (hg i hi h))) hc
    have hlow := mul_le_mul_of_nonneg_left hd hpow
    have hu := mul_le_mul_of_nonneg_right
      (pow_le_one₀ (n := N) (hw i hi) (le_of_not_gt h)) hc
    linarith
  obtain ⟨i, hi, hwi⟩ := hp
  have ha := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hwi.le N
  have hd := hg i hi (by linarith)
  have he := mul_le_mul_of_nonneg_left hd (pow_nonneg (hw i hi) N)
  have hs := Finset.single_le_sum hn hi
  rw [Finset.sum_add_distrib] at hs
  linarith [(hb i hi).1]

/-- Analytic localization. Keep the weight at most one on the compact
image of the bad pairs, and make it greater than two at the centre. -/
theorem peak {m : ℕ} (B : Set (Euclidean m)) (hB : IsCompact B)
    (z : Euclidean m) (hz : z ∉ B) :
    ∃ w : Euclidean m → ℝ, ContDiff ℝ ⊤ w ∧ (∀ t, 0 ≤ w t) ∧
      2 < w z ∧ ∀ t ∈ B, w t ≤ 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hB.isClosed.isOpen_compl z hz
  have hpos : ∀ t : Euclidean m, 0 < r ^ 2 + 2 * ‖t - z‖ ^ 2 := by
    intro t
    positivity
  refine ⟨fun t => (3 * r ^ 2) / (r ^ 2 + 2 * ‖t - z‖ ^ 2),
    contDiff_const.div (contDiff_const.add
      (contDiff_const.mul (ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const))))
      (fun t => (hpos t).ne'), ?_, ?_, ?_⟩
  · intro t
    exact div_nonneg (by positivity) (hpos t).le
  · apply (lt_div_iff₀ (hpos z)).2
    rw [sub_self, norm_zero]
    nlinarith
  · intro t ht
    have hrt : r ≤ ‖t - z‖ := by
      rw [← dist_eq_norm]
      exact le_of_not_gt fun h => hball (Metric.mem_ball.mpr h) ht
    apply (div_le_iff₀ (hpos t)).2
    nlinarith

/-- Glue local choices on a compact family of ordered pairs. Each weight
depends only on the common image, so it acts on both endpoints equally. -/
theorem glue (hf : ContDiff ℝ ⊤ f) (hinv : ∀ (g : Γ) x, f (g.val x) = f x)
    {A : Set (Euclidean n × Euclidean n)} (hA : IsCompact A)
    (he : ∀ p ∈ A, f p.1 = f p.2)
    (hloc : ∀ z, ∃ h : Euclidean n → ℝ, ContDiff ℝ ⊤ h ∧
      (∀ (g : Γ) x, h (g.val x) = h x) ∧
      ∀ p ∈ A, f p.1 = z → 2 ≤ h p.2 - h p.1) :
    ∃ k : Euclidean n → ℝ, ContDiff ℝ ⊤ k ∧
      (∀ (g : Γ) x, k (g.val x) = k x) ∧ ∀ p ∈ A, k p.1 < k p.2 := by
  classical
  choose h hd hv hgap using hloc
  let D (z : Euclidean (n + 1)) (p : Euclidean n × Euclidean n) := h z p.2 - h z p.1
  have hc : ∀ z, Continuous (D z) := fun z =>
    ((hd z).continuous.comp continuous_snd).sub ((hd z).continuous.comp continuous_fst)
  let F (p : Euclidean n × Euclidean n) := f p.1
  have hF : Continuous F := hf.continuous.comp continuous_fst
  have peaks : ∀ z, ∃ w : Euclidean (n + 1) → ℝ, ContDiff ℝ ⊤ w ∧
      (∀ t, 0 ≤ w t) ∧ 2 < w z ∧ ∀ p ∈ A, 1 < w (F p) → 1 ≤ D z p := by
    intro z
    let B := F '' (A ∩ {p | D z p ≤ 1})
    have hB : IsCompact B :=
      (hA.inter_right (isClosed_le (hc z) continuous_const)).image hF
    have hz : z ∉ B := by
      rintro ⟨p, ⟨hp, hb⟩, hpz⟩
      change D z p ≤ 1 at hb
      have hh : 2 ≤ D z p := hgap z p hp hpz
      linarith
    obtain ⟨w, hw, hn, hwz, hbad⟩ := peak B hB z hz
    refine ⟨w, hw, hn, hwz, ?_⟩
    intro p hp hwp
    exact le_of_not_gt fun hlt => hwp.not_ge (hbad _ ⟨p, ⟨hp, hlt.le⟩, rfl⟩)
  choose w hw hn hwz hgood using peaks
  obtain ⟨s, hs⟩ := (hA.image hF).elim_finite_subcover
    (fun z => {t | 2 < w z t}) (fun z => isOpen_lt continuous_const (hw z).continuous)
    (fun t _ => mem_iUnion.mpr ⟨t, hwz t⟩)
  choose M hM using fun z => hA.exists_bound_of_continuousOn (hc z).continuousOn
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ z ∈ s, |M z|) (by norm_num : (1 : ℝ) < 2)
  let k (x : Euclidean n) := ∑ z ∈ s, w z (f x) ^ N * h z x
  refine ⟨k, ?_, ?_, ?_⟩
  · exact ContDiff.sum (f := fun z x => w z (f x) ^ N * h z x)
      (fun z _ => (((hw z).comp hf).pow N).mul (hd z))
  · intro g x
    exact Finset.sum_congr rfl fun z _ => by rw [hinv g x, hv z g x]
  · intro p hp
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hs ⟨p, hp, rfl⟩)
    obtain ⟨hzs, hwz'⟩ := mem_iUnion.mp hz
    have hpos := amplify s (fun i => D i p) (fun i => w i (F p)) (fun i => |M i|) N hN
      (fun i _ => by
        have hle := (hM i p hp).trans (le_abs_self (M i))
        rw [Real.norm_eq_abs] at hle
        exact ⟨abs_nonneg _, (abs_le.mp hle).1⟩)
      (fun i _ => hn i _) (fun i _ => hgood i p hp) ⟨z, hzs, hwz'⟩
    apply sub_pos.mp
    unfold k
    rw [← he p hp, ← Finset.sum_sub_distrib]
    simpa only [D, F, mul_sub] using hpos

/-- If an immersion factors through a differentiable map, that map is
itself an immersion. Here the factor map is a linear projection. -/
theorem lift_injective {u : Euclidean n → Euclidean (n + 2)}
    (hu : ContDiff ℝ ⊤ u) (P : Euclidean (n + 2) →L[ℝ] Euclidean (n + 1))
    (hproj : P ∘ u = f) (hi : ∀ x, Function.Injective (fderiv ℝ f x)) (x : Euclidean n) :
    Function.Injective (fderiv ℝ u x) := by
  intro a b hab
  apply hi x
  rw [← hproj, fderiv_comp x P.differentiableAt (hu.differentiable (by simp) x)]
  exact congrArg (fderiv ℝ P (u x)) hab

theorem main : H1 → H2 → type_of% @OMA.S_mo_108714.main := by
  rintro ⟨m, G, K, f, R, hm, hiso, hK, hcov, hf, hi, hinv, hcl, hir, ht, hr, hcmp⟩ hgrowth
  have hG := action_of_immersion hf hi hinv hiso
  have sep := separate hG hgrowth
  let A := (K ×ˢ K) ∩ {p : Euclidean m × Euclidean m | f p.1 = f p.2 ∧ R p.1 p.2}
  have hA : IsCompact A := (hK.prod hK).inter_right hcl
  obtain ⟨k, hk, hki, hlt⟩ := glue hf hinv hA (fun _ hp => hp.2.1) (by
    intro z
    obtain ⟨h, hd, hv, hh⟩ := local_height hK hf hi sep R hir ht hr z
    exact ⟨h, hd, hv, fun p hp hz =>
      hh _ hp.1.1 _ hp.1.2 hz (hp.2.1.symm.trans hz) hp.2.2⟩)
  let e : (Euclidean (m + 1) × ℝ) ≃L[ℝ] Euclidean (m + 2) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])).toContinuousLinearEquiv
  let u (x : Euclidean m) := e (f x, k x)
  let P := (ContinuousLinearMap.fst ℝ (Euclidean (m + 1)) ℝ).comp e.symm.toContinuousLinearMap
  have hproj : P ∘ u = f := by
    funext x
    change (e.symm (e (f x, k x))).1 = f x
    rw [e.symm_apply_apply]
  have hu : ContDiff ℝ ⊤ u := e.contDiff.comp (hf.prodMk hk)
  have ug : ∀ (g : G) x, u (g.val x) = u x := by
    intro g x
    simp only [u, hinv g x, hki g x]
  refine ⟨m, G, u, hm, hG, hu, lift_injective hu P hproj hi, ?_, K, hK, hcov⟩
  intro x y
  constructor
  · intro hxy
    obtain ⟨a, ha, g, rfl⟩ := hcov x
    obtain ⟨b, hb, j, rfl⟩ := hcov y
    rw [ug g, ug j] at hxy
    have hab : (f a, k a) = (f b, k b) := e.injective hxy
    have hfab : f a = f b := congrArg Prod.fst hab
    have hkab : k a = k b := congrArg Prod.snd hab
    rcases hcmp a b hfab with ⟨q, hq⟩ | hab' | hba'
    · refine ⟨j * (q * g⁻¹), ?_⟩
      change (j.val * (q.val * g.val⁻¹)) (g.val a) = j.val b
      simp only [Homeomorph.mul_apply, Homeomorph.inv_apply, Homeomorph.symm_apply_apply, hq]
    · exact ((hlt (a, b) ⟨⟨ha, hb⟩, hfab, hab'⟩).ne hkab).elim
    · exact ((hlt (b, a) ⟨⟨hb, ha⟩, hfab.symm, hba'⟩).ne hkab.symm).elim
  · rintro ⟨g, rfl⟩
    exact (ug g x).symm

end OMA.R_mo_108714_R2
