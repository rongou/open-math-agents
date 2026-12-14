import OMAReductions.R_arxiv_2504_16678_R1

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @mrcoven94

/-!
# The planar case of Wannerer's Conjecture 1.8

Source: https://arxiv.org/abs/2504.16678

For each corner of the bounding rectangle, choose signs $s,v$ and maximize
$v y + t s x$ over the body for $t > 0$. Write $D(t)$ for the horizontal
distance of a maximizing point from the side in direction $s$.
Integrating first over horizontal position gives the missing corner area
$\frac12 \int_0^\infty D(t)^2\,dt$.

Width, height and the four distance functions therefore give a quadratic
formula for area. Maximizers add under Minkowski addition, and the form
is nonpositive on the hyperplane of zero width. Working with compact convex
sets throughout lets us apply the same formula to the intersection slices
in the three-factor product.
-/

open MeasureTheory Filter Set Topology OMA.S_arxiv_2504_16678
noncomputable section
namespace PlanarArea

/-! ## An integral for constrained minima -/

section

abbrev V := Space 2
abbrev ray := volume.restrict (Ioi (0 : ℝ))

/-- Integrating the slope of a minimum of affine functions recovers
the cost of imposing the constraint that the slope be zero. -/
lemma penalty {K : Set V} (hc : IsCompact K) (hne : K.Nonempty)
    (a d : V → ℝ) (ha : Continuous a) (hd : Continuous d)
    (ha0 : ∀ p ∈ K, 0 ≤ a p) (hd0 : ∀ p ∈ K, 0 ≤ d p)
    (hz : ∃ p ∈ K, a p = 0)
    (m : ℝ) (hm : ∃ p ∈ K, d p = 0 ∧ a p = m)
    (hmin : ∀ p ∈ K, d p = 0 → m ≤ a p)
    (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ t → ∃ p ∈ K, d p = f t ∧
      ∀ q ∈ K, a p + t * d p ≤ a q + t * d q) :
    Integrable f ray ∧ (∫ t, f t ∂ray) = m := by
  choose p hp h using fun t : ℝ => hc.exists_isMinOn hne
    (f := fun q => a q + t * d q) (by fun_prop)
  let F := fun t => a (p t) + t * d (p t)
  have ub (t : ℝ) (q) (hq : q ∈ K) : F t ≤ a q + t * d q := h t hq
  obtain ⟨r, hr, hmax⟩ := hc.exists_isMaxOn hne hd.continuousOn
  have aux (t u : ℝ) : F t - F u ≤ d r * |t - u| := by
    have h₁ := mul_le_mul_of_nonneg_right (le_abs_self (t-u)) (hd0 _ (hp u))
    have h₂ := mul_le_mul_of_nonneg_left (show d (p u) ≤ d r from hmax (hp u))
      (abs_nonneg (t-u))
    have hh := ub t _ (hp u)
    unfold F at *
    linarith
  have hl : LipschitzWith ⟨d r, hd0 r hr⟩ F := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
    exact ⟨aux t u, by rw [abs_sub_comm]; exact aux u t⟩
  obtain ⟨z, hzK, hz⟩ := hz
  have F0 : F 0 = 0 := le_antisymm (by simpa [hz] using ub 0 z hzK)
    (by simpa [F] using ha0 _ (hp 0))
  have eq (b : ℝ) (hb : 0 ≤ b) :
      IntegrableOn f (Ioc 0 b) ∧ (∫ t in Ioc 0 b, f t) = F b := by
    have hAC := (hl.lipschitzOnWith (s := uIcc 0 b)).absolutelyContinuousOnInterval
    have he : f =ᵐ[volume.restrict (Ioc 0 b)] deriv F := by
      filter_upwards [ae_restrict_of_ae hAC.ae_differentiableAt,
        ae_restrict_mem measurableSet_Ioc] with t ht ht'
      obtain ⟨q, hq, hdf, hqmin⟩ := hf t ht'.1.le
      have et : F t = a q + t * d q := le_antisymm (ub t q hq) (hqmin _ (hp t))
      have hloc : IsLocalMax (fun u => F u - u * d q) t := by
        apply Eventually.of_forall
        intro u
        change F u - u * d q ≤ F t - t * d q
        linarith [ub u q hq]
      have hder := (ht (by rw [uIcc_of_le hb]; exact Ioc_subset_Icc_self ht')).hasDerivAt
      have := hloc.hasDerivAt_eq_zero (hder.sub ((hasDerivAt_id' t).mul_const (d q)))
      linarith
    constructor
    · exact (hAC.intervalIntegrable_deriv.1).congr he.symm
    · rw [integral_congr_ae he, ← intervalIntegral.integral_of_le hb,
        hAC.integral_deriv_eq_sub, F0, sub_zero]
  have hlim : Tendsto F atTop (𝓝 m) := by
    obtain ⟨q, hq, hdq, haq⟩ := hm
    apply tendsto_order.mpr
    constructor
    · intro b hb
      let S := K ∩ {x | a x ≤ b}
      by_cases hs : S.Nonempty
      · obtain ⟨y, hy, hymin⟩ := (hc.inter_right (isClosed_le ha continuous_const)).exists_isMinOn
          hs hd.continuousOn
        have hy' : 0 < d y := (hd0 _ hy.1).lt_of_ne fun e =>
          hb.not_ge ((hmin y hy.1 e.symm).trans hy.2)
        filter_upwards [eventually_gt_atTop (b / d y), eventually_ge_atTop 0] with t ht ht0
        by_contra! hn
        have hpt : p t ∈ S := ⟨hp t, (le_add_of_nonneg_right
          (mul_nonneg ht0 (hd0 _ (hp t)))).trans hn⟩
        have := mul_le_mul_of_nonneg_left (show d y ≤ d (p t) from hymin hpt) ht0
        unfold F at hn
        linarith [(div_lt_iff₀ hy').mp ht, ha0 _ (hp t)]
      · filter_upwards [eventually_ge_atTop 0] with t ht
        exact lt_of_not_ge fun hn => hs ⟨p t, hp t, (le_add_of_nonneg_right
          (mul_nonneg ht (hd0 _ (hp t)))).trans hn⟩
    · intro b hb
      exact Eventually.of_forall fun t => lt_of_le_of_lt (by simpa [hdq, haq] using ub t q hq) hb
  have hcov : AECover ray atTop (fun b : ℝ => Ioc 0 b) := by
    refine ⟨?_, fun _ => measurableSet_Ioc⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    filter_upwards [eventually_ge_atTop t] with b hb using ⟨ht, hb⟩
  have hr' (b : ℝ) : ray.restrict (Ioc 0 b) = volume.restrict (Ioc 0 b) :=
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self
  have hfi (b : ℝ) : IntegrableOn f (Ioc 0 b) ray := by
    rw [IntegrableOn, hr']
    rcases le_total 0 b with hb|hb
    · exact (eq b hb).1
    · simp [Ioc_eq_empty_of_le hb]
  have hn : ∀ᵐ t ∂ray, 0 ≤ f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨q, hq, he, -⟩ := hf t (le_of_lt ht)
    exact he ▸ hd0 q hq
  have ht : Tendsto (fun b => ∫ t in Ioc 0 b, f t ∂ray) atTop (𝓝 m) := by
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 0] with b hb
    rw [hr', (eq b hb).2]
  have hi := hcov.integrable_of_integral_tendsto_of_nonneg_ae m hfi hn ht
  exact ⟨hi, hcov.integral_eq_of_tendsto m hi ht⟩

end

/-! ## Supporting points and one-sided cuts -/

section

structure Body (K : Set V) : Prop where
  cp : IsCompact K
  cv : Convex ℝ K
  ne : K.Nonempty

def peak (K : Set V) (f : V → ℝ) := sSup (f '' K)

variable {K : Set V}

lemma attain (hc : IsCompact K) (hne : K.Nonempty) {f : V → ℝ} (hf : Continuous f) :
    (∃ p ∈ K, f p = peak K f) ∧ ∀ q ∈ K, f q ≤ peak K f := by
  obtain ⟨p, hp, h⟩ := hc.exists_isMaxOn hne hf.continuousOn
  have he : peak K f = f p := IsGreatest.csSup_eq ⟨mem_image_of_mem _ hp, by
    rintro _ ⟨q, hq, rfl⟩
    exact h hq⟩
  rw [he]
  exact ⟨⟨p, hp, rfl⟩, fun _ hq => h hq⟩

def edge (K : Set V) (s : ℝ) := peak K (fun p => s * p 0)
def roof (K : Set V) (v : ℝ) := peak K (fun p => v * p 1)
def width (K : Set V) := edge K 1 + edge K (-1)
def height (K : Set V) := roof K 1 + roof K (-1)
def base (K : Set V) := Icc (-edge K (-1)) (edge K 1)

lemma Body.ex (b : Body K) (s : ℝ) :
    (∃ p ∈ K, s * p 0 = edge K s) ∧ ∀ q ∈ K, s * q 0 ≤ edge K s :=
  attain b.cp b.ne (f := fun p => s * p 0) (by fun_prop)

lemma Body.ey (b : Body K) (v : ℝ) :
    (∃ p ∈ K, v * p 1 = roof K v) ∧ ∀ q ∈ K, v * q 1 ≤ roof K v :=
  attain b.cp b.ne (f := fun p => v * p 1) (by fun_prop)

lemma Body.mem (b : Body K) {p : V} (hp : p ∈ K) : p 0 ∈ base K :=
  ⟨by linarith [(b.ex (-1)).2 p hp], by linarith [(b.ex 1).2 p hp]⟩

lemma Body.bounds (b : Body K) : -edge K (-1) ≤ edge K 1 :=
  let ⟨_, hp⟩ := b.ne
  (b.mem hp).1.trans (b.mem hp).2

lemma Body.slice (b : Body K) {x : ℝ} (hx : x ∈ base K) :
    ∃ p ∈ K, p 0 = x := by
  obtain ⟨p, hp, he⟩ := (b.ex (-1)).1
  obtain ⟨q, hq, hf⟩ := (b.ex 1).1
  exact b.cv.isPreconnected.intermediate_value hp hq (continuous_apply 0).continuousOn
    (show x ∈ Icc (p 0) (q 0) from ⟨by linarith [hx.1], by linarith [hx.2]⟩)

/-- A maximizing point for each slope, with no tie-breaking requirement. -/
def Supports (K : Set V) (s v : ℝ) (X : ℝ → ℝ) :=
  ∀ t : ℝ, ∃ p ∈ K, p 0 = X t ∧
    ∀ q ∈ K, v * q 1 + t * (s * q 0) ≤ v * p 1 + t * (s * p 0)

lemma Body.trace (b : Body K) (s v : ℝ) : ∃ X, Supports K s v X := by
  choose p hp h using fun t : ℝ => b.cp.exists_isMaxOn b.ne
    (f := fun p => v * p 1 + t * (s * p 0)) (by fun_prop)
  exact ⟨fun t => p t 0, fun t => ⟨p t, hp t, rfl, fun _ hq => h t hq⟩⟩

lemma Supports.mono {s v : ℝ} {X : ℝ → ℝ} (h : Supports K s v X) :
    Monotone (fun t => s * X t) := by
  intro t u ht
  rcases ht.eq_or_lt with rfl|hlt
  · exact le_rfl
  obtain ⟨p, hp, he, hm⟩ := h t
  obtain ⟨q, hq, hf, hn⟩ := h u
  change s * X t ≤ s * X u
  rw [← he, ← hf]
  by_contra! hc
  linarith [hm q hq, hn p hp, mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hc)]

lemma bridge (b : Body K) {p q : V} (hp : p ∈ K) (hq : q ∈ K)
    {s x : ℝ} (h : s * p 0 ≤ x) (h' : x ≤ s * q 0)
    (v t z : ℝ) (h₁ : z ≤ v * p 1 + t * (s * p 0))
    (h₂ : z ≤ v * q 1 + t * (s * q 0)) :
    ∃ r ∈ K, s * r 0 = x ∧ z ≤ v * r 1 + t * x := by
  obtain ⟨r, hr, he⟩ := (convex_segment (𝕜 := ℝ) p q).isPreconnected.intermediate_value
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
    (f := fun r => s * r 0) (by fun_prop) (show x ∈ Icc _ _ from ⟨h, h'⟩)
  refine ⟨r, b.cv.segment_subset hp hq hr, he, ?_⟩
  rw [← he]
  obtain ⟨a, c, ha, hc, hac, rfl⟩ := hr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hc,
    congrArg (· * z) hac]

def cut (K : Set V) (s v x : ℝ) :=
  peak (K ∩ {p | s * x ≤ s * p 0}) (fun p => v * p 1)

lemma Body.side (b : Body K) {x : ℝ} (hx : x ∈ base K) (s v : ℝ) :
    (∃ p ∈ K, s * x ≤ s * p 0 ∧ v * p 1 = cut K s v x) ∧
    ∀ p ∈ K, s * x ≤ s * p 0 → v * p 1 ≤ cut K s v x := by
  obtain ⟨p, hp, he⟩ := b.slice hx
  obtain ⟨⟨q, hq, hf⟩, hm⟩ := attain (b.cp.inter_right
    (show IsClosed {r : V | s * x ≤ s * r 0} from isClosed_le continuous_const (by fun_prop)))
    ⟨p, hp, by simp [he]⟩ (f := fun p => v * p 1) (by fun_prop)
  exact ⟨⟨q, hq.1, hq.2, hf⟩, fun _ h h' => hm _ ⟨h, h'⟩⟩

def hinge (s : ℝ) (X : ℝ → ℝ) (x t : ℝ) := max (s * x - s * X t) 0

lemma side_integral (b : Body K) {s v x : ℝ} {X : ℝ → ℝ} (h : Supports K s v X)
    (hx : x ∈ base K) :
    Integrable (hinge s X x) ray ∧ (∫ t, hinge s X x t ∂ray) = roof K v - cut K s v x := by
  obtain ⟨⟨p, hp, hpx, he⟩, hub⟩ := b.side hx s v
  obtain ⟨z, hz, hze⟩ := (b.ey v).1
  refine penalty b.cp b.ne (fun q => roof K v - v * q 1)
    (fun q => max (s * x - s * q 0) 0) (by fun_prop) (by fun_prop)
    (fun q hq => sub_nonneg.mpr ((b.ey v).2 q hq)) (fun _ _ => le_max_right _ _)
    ⟨z, hz, sub_eq_zero.mpr hze.symm⟩ _ ⟨p, hp, max_eq_right (sub_nonpos.mpr hpx), by rw [he]⟩
    (fun q hq hd => sub_le_sub_left (hub q hq (sub_nonpos.mp
      ((le_max_left _ _).trans hd.le))) _) _ ?_
  intro t ht
  obtain ⟨r, hr, hrx, hm⟩ := h t
  unfold hinge
  rw [← hrx]
  rcases le_total (s * r 0) (s * x) with hle|hle
  · refine ⟨r, hr, rfl, fun q hq => ?_⟩
    rw [max_eq_left (sub_nonneg.mpr hle)]
    linarith [hm q hq, mul_le_mul_of_nonneg_left (le_max_left (s*x-s*q 0) 0) ht]
  · refine ⟨p, hp, by rw [max_eq_right (sub_nonpos.mpr hpx), max_eq_right (sub_nonpos.mpr hle)],
      fun q hq => ?_⟩
    rw [max_eq_right (sub_nonpos.mpr hpx), he]
    rcases le_total (s * x) (s * q 0) with hq'|hq'
    · rw [max_eq_right (sub_nonpos.mpr hq')]
      linarith [hub q hq hq']
    · obtain ⟨w, hw, hwx, hwv⟩ := bridge b hq hr hq' hle v t _ le_rfl (hm q hq)
      rw [max_eq_left (sub_nonneg.mpr hq')]
      linarith [hub w hw hwx.ge]

end

/-! ## The area missing from one corner -/

section

variable {K : Set V}

lemma triangle_integral {a b c s : ℝ} (hc : c ∈ Icc a b) (hs : s = 1 ∨ s = -1) :
    (∫ x in Icc a b, max (s*x - s*c) 0) =
      (if s = 1 then b - c else c - a)^2 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hc.1.trans hc.2),
    ← intervalIntegral.integral_add_adjacent_intervals (b := c)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h (l u : ℝ) : (∫ x in l..u, s*x - s*c) = s*((u^2-l^2)/2) - (u-l)*(s*c) := by
    rw [intervalIntegral.integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
  rcases hs with rfl|rfl
  · rw [intervalIntegral.integral_congr (g := fun _ => 0) (by
          intro x hx
          rw [uIcc_of_le hc.1] at hx
          exact max_eq_right (by linarith [hx.2])),
        intervalIntegral.integral_congr (g := fun x => 1*x-1*c) (a := c) (by
          intro x hx
          rw [uIcc_of_le hc.2] at hx
          exact max_eq_left (by linarith [hx.1])), h, if_pos rfl, intervalIntegral.integral_zero]
    ring
  · rw [intervalIntegral.integral_congr (g := fun x => -1*x- -1*c) (by
          intro x hx
          rw [uIcc_of_le hc.1] at hx
          exact max_eq_left (by linarith [hx.2])),
        intervalIntegral.integral_congr (g := fun _ => 0) (a := c) (by
          intro x hx
          rw [uIcc_of_le hc.2] at hx
          exact max_eq_right (by linarith [hx.1])), h, if_neg (by norm_num),
        intervalIntegral.integral_zero]
    ring

abbrev Hilb := Lp ℝ 2 ray
def loss (K : Set V) (s v x : ℝ) := roof K v - cut K s v x

/-- Swap slope and horizontal position to express the missing area at one
corner of the bounding box as half of a squared norm. -/
lemma corner (b : Body K) {s v : ℝ} {X : ℝ → ℝ} (h : Supports K s v X)
    (hs : s = 1 ∨ s = -1) (hv : v = 1 ∨ v = -1) :
    IntegrableOn (loss K s v) (base K) ∧
    ∃ D : Hilb, (∀ᵐ t ∂ray, D t = edge K s - s * X t) ∧
      (∫ x in base K, loss K s v x) = inner ℝ D D / 2 := by
  let μ := volume.restrict (base K)
  let f := Function.uncurry (hinge s X)
  have fm : StronglyMeasurable f := by
    exact (((measurable_const.mul measurable_fst).sub
      (h.mono.measurable.comp measurable_snd)).max measurable_const).stronglyMeasurable
  have hn (x t) : 0 ≤ f (x, t) := le_max_right _ _
  have hme : ∀ᵐ x ∂μ, x ∈ base K := ae_restrict_mem measurableSet_Icc
  have hi : Integrable f (μ.prod ray) := by
    apply (integrable_prod_iff fm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hme] with x hx using (side_integral b h hx).1
    · have hconst : Integrable (fun _ : ℝ => height K) μ :=
        integrableOn_const (by unfold base; exact isCompact_Icc.measure_ne_top)
      refine hconst.mono' fm.norm.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [hme] with x hx
      simp_rw [Real.norm_of_nonneg (hn x _)]
      rw [Real.norm_of_nonneg (integral_nonneg (hn x))]
      change (∫ t, hinge s X x t ∂ray) ≤ height K
      rw [(side_integral b h hx).2]
      obtain ⟨⟨p, hp, _, he⟩, _⟩ := b.side hx s v
      unfold height
      rcases hv with rfl|rfl
      · linarith [(b.ey (-1)).2 p hp]
      · linarith [(b.ey 1).2 p hp]
  have e : (fun x => ∫ t, f (x, t) ∂ray) =ᵐ[μ] loss K s v := by
    filter_upwards [hme] with x hx using (side_integral b h hx).2
  let d := fun t => edge K s - s * X t
  have eh (t) : (∫ x, f (x, t) ∂μ) = d t ^ 2 / 2 := by
    obtain ⟨p, hp, he, _⟩ := h t
    have hx : X t ∈ base K := he ▸ b.mem hp
    change (∫ x in base K, max (s*x-s*X t) 0) = (edge K s - s * X t)^2/2
    rw [base, triangle_integral hx hs]
    rcases hs with rfl|rfl <;> norm_num
    ring
  have hd : MemLp d 2 ray := by
    apply (memLp_two_iff_integrable_sq (measurable_const.sub h.mono.measurable).aestronglyMeasurable).mpr
    apply (hi.integral_prod_right.mul_const 2).congr
    exact Eventually.of_forall fun t => by dsimp only; rw [eh]; change d t ^ 2 / 2 * 2 = d t ^ 2; ring
  refine ⟨hi.integral_prod_left.congr e, hd.toLp d, hd.coeFn_toLp, ?_⟩
  change (∫ x, loss K s v x ∂μ) = _
  rw [integral_congr_ae e.symm]
  change (∫ x, ∫ t, hinge s X x t ∂ray ∂μ) = _
  rw [integral_integral_swap (f := hinge s X) hi]
  have heq : (fun t => ∫ x, hinge s X x t ∂μ) = fun t => d t ^ 2 / 2 := funext eh
  rw [heq, integral_div, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hd.coeFn_toLp] with t ht
  simp [ht, pow_two]

end

/-! ## Vertical sections and area -/

section

lemma fibers {α : Type} [MeasureSpace α] [TopologicalSpace α] [BorelSpace α]
    [SecondCountableTopology α] [T2Space α] [SigmaFinite (volume : Measure α)]
    [IsLocallyFiniteMeasure (volume : Measure (α × α))]
    {S : Set (α × α)} (hc : IsCompact S) :
    Integrable (fun x => volume.real (Prod.mk x ⁻¹' S)) ∧
    (∫ x, volume.real (Prod.mk x ⁻¹' S)) = volume.real (MeasurableEquiv.finTwoArrow ⁻¹' S) := by
  have h : Integrable (S.indicator (1 : α × α → ℝ)) (volume.prod volume) :=
    (integrableOn_const hc.measure_ne_top).integrable_indicator hc.measurableSet
  have e : (fun x => volume.real (Prod.mk x ⁻¹' S)) =
      (fun x => ∫ y, S.indicator (1 : α × α → ℝ) (x, y)) := by
    funext x
    rw [← integral_indicator_one (s := Prod.mk x ⁻¹' S) (hc.measurableSet.preimage (measurable_const.prodMk measurable_id))]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by simp [Set.indicator]; split_ifs <;> first | rfl | contradiction
  rw [e, (volume_preserving_finTwoArrow α).measureReal_preimage hc.measurableSet.nullMeasurableSet]
  exact ⟨h.integral_prod_left, (integral_prod _ h).symm.trans (integral_indicator_one hc.measurableSet)⟩

variable {K : Set V}
def level (K : Set V) (v x : ℝ) := roof K v - loss K 1 v x - loss K (-1) v x

lemma Body.vert (b : Body K) {x : ℝ} (hx : x ∈ base K) (v : ℝ) :
    (∃ p ∈ K, p 0 = x ∧ v * p 1 = level K v x) ∧
    ∀ p ∈ K, p 0 = x → v * p 1 ≤ level K v x := by
  obtain ⟨⟨p, hp, hpx, hep⟩, lp⟩ := b.side hx (-1) v
  obtain ⟨⟨q, hq, hqx, heq⟩, lq⟩ := b.side hx 1 v
  have eq : max (v*p 1) (v*q 1) = roof K v := by
    obtain ⟨z, hz, hez⟩ := (b.ey v).1
    refine le_antisymm (max_le ((b.ey v).2 p hp) ((b.ey v).2 q hq)) ?_
    rcases le_total (z 0) x with h|h
    · exact le_max_of_le_left (by linarith [lp z hz (by linarith)])
    · exact le_max_of_le_right (by linarith [lq z hz (by linarith)])
  have el : level K v x = min (v*p 1) (v*q 1) := by
    unfold level loss
    linarith [min_add_max (v*p 1) (v*q 1)]
  rw [el]
  have aux (r : V) (hr : r ∈ K) (er : r 0 = x) : v * r 1 ≤ min (v*p 1) (v*q 1) :=
    le_min ((lp r hr (by rw [er])).trans_eq hep.symm)
      ((lq r hr (by rw [er])).trans_eq heq.symm)
  obtain ⟨r, hr, er, le⟩ := bridge b hp hq (s := 1) (x := x) (by linarith) (by linarith) v 0
    (min (v*p 1) (v*q 1)) (by simp) (by simp)
  have he : r 0 = x := by linarith
  exact ⟨⟨r, hr, he, le_antisymm (aux _ hr he) (by linarith)⟩, aux⟩

abbrev area (K : Set V) := volume.real K

lemma sliced (b : Body K) :
    area K = ∫ x in base K, level K 1 x + level K (-1) x := by
  let S := (fun p : V => (p 0, p 1)) '' K
  have hc : IsCompact S := b.cp.image (by fun_prop)
  have em (x y : ℝ) : (x, y) ∈ S ↔ ∃ p ∈ K, p 0 = x ∧ p 1 = y := by simp [S]
  have e : MeasurableEquiv.finTwoArrow ⁻¹' S = K := by
    ext p
    change (p 0, p 1) ∈ S ↔ _
    rw [em]
    constructor
    · rintro ⟨q, hq, e₁, e₂⟩
      rwa [show p = q by funext i; fin_cases i <;> simp [e₁, e₂]]
    · exact fun h => ⟨p, h, rfl, rfl⟩
  have hf := (fibers hc).2
  rw [e] at hf
  rw [area, ← hf, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := base K) (by
    intro x hx
    have he : Prod.mk x ⁻¹' S = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨p, hp, hpx, _⟩ := (em x y).mp hy
      exact hx (hpx ▸ b.mem hp)
    rw [he, measureReal_empty])]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  obtain ⟨⟨p, hp, ep, yp⟩, lp⟩ := b.vert hx (-1)
  obtain ⟨⟨q, hq, eq, yq⟩, lq⟩ := b.vert hx 1
  have hs : Prod.mk x ⁻¹' S = Icc (p 1) (q 1) := by
    ext y
    change (x, y) ∈ S ↔ _
    rw [em]
    constructor
    · rintro ⟨z, hz, hx', rfl⟩
      exact ⟨by linarith [lp _ hz hx'], by linarith [lq _ hz hx']⟩
    · intro hy
      obtain ⟨r, hr, er⟩ := (convex_segment (𝕜 := ℝ) p q).isPreconnected.intermediate_value
        (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
        (continuous_apply 1).continuousOn hy
      refine ⟨r, b.cv.segment_subset hp hq hr, ?_, er⟩
      obtain ⟨a, c, _, _, hac, rfl⟩ := hr
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ep, eq, ← add_mul, hac, one_mul]
  dsimp only
  rw [hs, Real.volume_real_Icc, max_eq_left (by linarith [lp _ hq eq])]
  linarith

end

/-! ## Coordinates for the mixed-area form -/

section

abbrev J := Bool × Bool
def sg (i : Bool) : ℝ := if i then 1 else -1
lemma sign_ok (i : Bool) : sg i = 1 ∨ sg i = -1 := by cases i <;> simp [sg]

abbrev Coord := ℝ × ℝ × (J → Hilb)
def form (u v : Coord) :=
  u.1 * v.2.1 + u.2.1 * v.1 - ∑ i, inner ℝ (u.2.2 i) (v.2.2 i)

def Models (K : Set V) (u : Coord) :=
  u.1 = width K ∧ u.2.1 = height K ∧
    ∀ i : J, ∃ X, Supports K (sg i.1) (sg i.2) X ∧
      ∀ᵐ t ∂ray, u.2.2 i t = edge K (sg i.1) - sg i.1 * X t

variable {K : Set V}

lemma Body.model (b : Body K) : ∃ u, Models K u := by
  have h (i : J) : ∃ D : Hilb, ∃ X, Supports K (sg i.1) (sg i.2) X ∧
      ∀ᵐ t ∂ray, D t = edge K (sg i.1) - sg i.1 * X t := by
    obtain ⟨X, hX⟩ := b.trace (sg i.1) (sg i.2)
    obtain ⟨D, hD, _⟩ := (corner b hX (sign_ok _) (sign_ok _)).2
    exact ⟨D, X, hX, hD⟩
  choose D hd using h
  exact ⟨(width K, height K, D), rfl, rfl, hd⟩

open scoped Classical in
def coords (K : Set V) : Coord := if h : Body K then h.model.choose else 0

lemma Body.models (b : Body K) : Models K (coords K) := by
  rw [coords, dif_pos b]
  exact b.model.choose_spec

lemma area_form (b : Body K) {u} (hu : Models K u) : form u u = 2 * area K := by
  have side (i : J) :
      IntegrableOn (loss K (sg i.1) (sg i.2)) (base K) ∧
      (∫ x in base K, loss K (sg i.1) (sg i.2) x) = inner ℝ (u.2.2 i) (u.2.2 i) / 2 := by
    obtain ⟨X, hX, he⟩ := hu.2.2 i
    obtain ⟨hi, D, hD, hd⟩ := corner b hX (sign_ok _) (sign_ok _)
    rw [show u.2.2 i = D from Lp.ext (by filter_upwards [he, hD] with t ht ht' using ht.trans ht'.symm)]
    exact ⟨hi, hd⟩
  have row (j : Bool) : IntegrableOn (level K (sg j)) (base K) ∧
      (∫ x in base K, level K (sg j) x) = width K * roof K (sg j) -
      inner ℝ (u.2.2 (true, j)) (u.2.2 (true, j)) / 2 -
      inner ℝ (u.2.2 (false, j)) (u.2.2 (false, j)) / 2 := by
    have hc : IntegrableOn (fun _ => roof K (sg j)) (base K) :=
      integrableOn_const isCompact_Icc.measure_ne_top
    obtain ⟨h₁, e₁⟩ := side (true, j)
    obtain ⟨h₂, e₂⟩ := side (false, j)
    change (∫ x in base K, loss K 1 (sg j) x) = _ at e₁
    change (∫ x in base K, loss K (-1) (sg j) x) = _ at e₂
    change IntegrableOn (loss K 1 (sg j)) _ at h₁
    change IntegrableOn (loss K (-1) (sg j)) _ at h₂
    refine ⟨(hc.sub h₁).sub h₂, ?_⟩
    unfold level
    rw [integral_sub (f := fun x => roof K (sg j) - loss K 1 (sg j) x) (hc.sub h₁) h₂, integral_sub hc h₁, e₁, e₂, setIntegral_const,
      base, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr b.bounds), smul_eq_mul, width]
    ring
  obtain ⟨ht, et⟩ := row true
  obtain ⟨hf, ef⟩ := row false
  change (∫ x in base K, level K 1 x) = _ at et
  change (∫ x in base K, level K (-1) x) = _ at ef
  change IntegrableOn (level K 1) _ at ht
  change IntegrableOn (level K (-1)) _ at hf
  rw [sliced b, integral_add ht hf, et, ef, form, hu.1, hu.2.1, height, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, sg, if_true, Bool.false_eq_true, if_false]
  ring

lemma sym (x y : Coord) : form x y = form y x := by
  unfold form
  rw [show (∑ i, inner ℝ (x.2.2 i) (y.2.2 i)) = ∑ i, inner ℝ (y.2.2 i) (x.2.2 i)
      from Finset.sum_congr rfl fun _ _ => real_inner_comm _ _]
  ring

@[simp] lemma fzero (x : Coord) : form 0 x = 0 := by simp [form]

lemma fadd (x y z : Coord) : form (x + y) z = form x z + form y z := by
  simp only [form, Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left, Finset.sum_add_distrib]
  ring

lemma fscale (a : ℝ) (x y : Coord) : form (a • x) y = a * form x y := by
  simp only [form, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    real_inner_smul_left, ← Finset.mul_sum]
  ring

end

/-! ## Minkowski combinations and reflection -/

section

open scoped Pointwise

variable {K L : Set V} {a c : ℝ}

lemma Body.flip (h : Body K) : Body (-K) := ⟨h.cp.neg, h.cv.neg, h.ne.neg⟩

lemma Body.scale (h : Body K) (a : ℝ) : Body (a • K) :=
  ⟨h.cp.smul a, h.cv.smul a, h.ne.smul_set⟩

lemma Body.plus (h : Body K) (g : Body L) : Body (K + L) :=
  ⟨h.cp.add g.cp, h.cv.add g.cv, h.ne.add g.ne⟩

lemma peak_mix (h : Body K) (g : Body L) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (s : ℝ) (j : Fin 2) :
    peak (a • K + c • L) (fun p => s * p j) =
    a * peak K (fun p => s * p j) + c * peak L (fun p => s * p j) := by
  let f : V → ℝ := fun p => s * p j
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨⟨p, hp, ep⟩, lp⟩ := attain h.cp h.ne hf
  obtain ⟨⟨q, hq, eq⟩, lq⟩ := attain g.cp g.ne hf
  have b := (h.scale a).plus (g.scale c)
  obtain ⟨⟨r, hr, er⟩, lr⟩ := attain b.cp b.ne hf
  have add (x y : V) : f (a • x + c • y) = a * f x + c * f y := by
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change peak _ f = a * peak K f + c * peak L f
  apply le_antisymm
  · rw [← er]
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ := hr
    rw [add]
    exact add_le_add (mul_le_mul_of_nonneg_left (lp x hx) ha)
      (mul_le_mul_of_nonneg_left (lq y hy) hc)
  · rw [← ep, ← eq, ← add]
    exact lr _ ⟨_, ⟨_, hp, rfl⟩, _, ⟨_, hq, rfl⟩, rfl⟩

lemma mix (h : Body K) (g : Body L) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Models (a • K + c • L) (a • coords K + c • coords L) := by
  have e (s) : edge (a • K + c • L) s = a * edge K s + c * edge L s :=
    peak_mix h g ha hc s 0
  have r (v) : roof (a • K + c • L) v = a * roof K v + c * roof L v :=
    peak_mix h g ha hc v 1
  refine ⟨?_, ?_, ?_⟩
  · change a * (coords K).1 + c * (coords L).1 = _
    rw [h.models.1, g.models.1, width, width, width, e, e]
    ring
  · change a * (coords K).2.1 + c * (coords L).2.1 = _
    rw [h.models.2.1, g.models.2.1, height, height, height, r, r]
    ring
  intro i
  obtain ⟨X, hX, ex⟩ := h.models.2.2 i
  obtain ⟨Y, hY, ey⟩ := g.models.2.2 i
  refine ⟨fun t => a * X t + c * Y t, ?_, ?_⟩
  · intro t
    obtain ⟨p, hp, ep, lp⟩ := hX t
    obtain ⟨q, hq, eq, lq⟩ := hY t
    refine ⟨a • p + c • q, ⟨_, ⟨_, hp, rfl⟩, _, ⟨_, hq, rfl⟩, rfl⟩, by simp [ep, eq], ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (lp x hx) ha, mul_le_mul_of_nonneg_left (lq y hy) hc]
  · let U := (coords K).2.2 i
    let W := (coords L).2.2 i
    filter_upwards [ex, ey, Lp.coeFn_add (a • U) (c • W), Lp.coeFn_smul a U,
      Lp.coeFn_smul c W] with t hx hy hadd hU hW
    change U t = _ at hx
    change W t = _ at hy
    change (a • U + c • W : Hilb) t = _
    rw [hadd, Pi.add_apply, hU, hW, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hx, hy, e]
    ring

lemma expand (a c : ℝ) (x y : Coord) :
    form (a • x + c • y) (a • x + c • y) =
    a^2 * form x x + 2*a*c * form x y + c^2 * form y y := by
  rw [fadd, fscale, fscale, sym x, sym y (a • x + c • y), fadd, fadd, fscale, fscale,
    fscale, fscale, sym y x]
  ring

lemma mixed_area (h : Body K) (g : Body L) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    area (a • K + c • L) = a^2 * area K + a*c * form (coords K) (coords L) + c^2 * area L := by
  have eq := area_form ((h.scale a).plus (g.scale c)) (mix h g ha hc)
  rw [expand, area_form h h.models, area_form g g.models] at eq
  linarith

lemma area_neg (h : IsCompact K) : area (-K) = area K :=
  (Measure.measurePreserving_neg volume).measureReal_preimage h.measurableSet.nullMeasurableSet

lemma form_neg (h : Body K) (g : Body L) :
    form (coords (-K)) (coords (-L)) = form (coords K) (coords L) := by
  have hn : -K + -L = -(K + L) := by
    ext z
    rw [Set.mem_neg, Set.mem_add, Set.mem_add]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨-x, hx, -y, hy, by abel⟩
    · rintro ⟨x, hx, y, hy, hz⟩
      exact ⟨-x, by simpa using hx, -y, by simpa using hy, by rw [← neg_add, hz, neg_neg]⟩
  have e := mixed_area h.flip g.flip zero_le_one zero_le_one
  have f := mixed_area h g zero_le_one zero_le_one
  rw [one_smul, one_smul, hn, area_neg (h.plus g).cp, area_neg h.cp, area_neg g.cp] at e
  rw [one_smul, one_smul] at f
  linarith

end

/-! ## The three interpolation samples -/

section

open scoped Pointwise
abbrev T := Fin 3
def sample (i : T) : ℝ := ((i.val+1 : ℕ) : ℝ)
lemma sample_pos (i : T) : 0 < sample i := by unfold sample; positivity
def wt (d : ℕ) (i : T) := projectionWeight 2 d (i.val+1)

lemma weights (i : T) :
    wt 0 i = ![3, -3, 1] i ∧ wt 1 i = ![-5/2, 4, -3/2] i ∧ wt 2 i = ![1/2, -1, 1/2] i := by
  have e₁ : (Finset.Icc 1 (2+1)).erase 1 = ({2, 3} : Finset ℕ) := by decide
  have e₂ : (Finset.Icc 1 (2+1)).erase 2 = ({1, 3} : Finset ℕ) := by decide
  have e₃ : (Finset.Icc 1 (2+1)).erase 3 = ({1, 2} : Finset ℕ) := by decide
  have aux (a b c d : ℝ) :
      let p := (Polynomial.X - Polynomial.C a) * Polynomial.C b *
        ((Polynomial.X - Polynomial.C c) * Polynomial.C d)
      p.coeff 0 = a*b*c*d ∧ p.coeff 1 = -(a+c)*b*d ∧ p.coeff 2 = b*d := by
    dsimp only
    rw [← mul_assoc]
    refine ⟨by simp, ?_, ?_⟩
    · rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_sub_C (a := 0)]
      simp [Polynomial.coeff_mul_C, Polynomial.coeff_sub]
      left
      ring
    · rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_sub_C (a := 1)]
      simp [Polynomial.coeff_mul_C, Polynomial.coeff_sub, Polynomial.coeff_X]
  fin_cases i <;>
    simp only [wt, projectionWeight, Fin.reduceFinMk, Nat.reduceAdd,
      e₁, e₂, e₃, Finset.prod_insert (by decide : 2 ∉ ({3} : Finset ℕ)),
      Finset.prod_insert (by decide : 1 ∉ ({3} : Finset ℕ)),
      Finset.prod_insert (by decide : 1 ∉ ({2} : Finset ℕ)), Finset.prod_singleton,
      (aux _ _ _ _).1, (aux _ _ _ _).2.1, (aux _ _ _ _).2.2] <;> norm_num [Matrix.cons_val_two]

lemma extract (A B C : ℝ) :
    (∑ i : T, wt 2 i * (A + sample i * B + (sample i)^2 * C)) = C := by
  simp only [Fin.sum_univ_three, (weights _).2.2]
  norm_num [sample, Matrix.cons_val_two]
  ring

def probe (l : List (Factor 2)) (F : List (Set V) → ℝ) :=
  ∑ t : Fin l.length → T,
    (∏ i : Fin l.length, wt (l.get i).1 (t i)) *
      F (List.ofFn fun i => sample (t i) • (l.get i).2)

lemma step (d : ℕ) (K : Set V) (l : List (Factor 2)) (F : List (Set V) → ℝ) :
    probe ((d, K)::l) F =
    ∑ i : T, wt d i * probe l (fun r => F ((sample i • K)::r)) := by
  unfold probe
  erw [← (Fin.consEquiv (fun _ : Fin (l.length+1) => T)).sum_comp, Fintype.sum_prod_type]
  simp only [List.length_cons, Fin.consEquiv_apply, Fin.prod_univ_succ, List.ofFn_succ,
    Fin.cons_zero, Fin.cons_succ, List.get_cons_zero, Finset.mul_sum, mul_assoc]
  rfl

lemma stop (F : List (Set V) → ℝ) : probe [] F = F [] := by simp [probe]

open scoped Classical in
lemma scalar_one (Q : Set V) :
    scalarProduct [(0, Q)] = if Q.Nonempty then 1 else 0 := by
  classical
  change probe [(0, Q)] relativeTranslationVolume = _
  rw [step]
  have aux (i : T) : relativeTranslationVolume [sample i • Q] =
      if Q.Nonempty then 1 else 0 := by
    rw [relativeTranslationVolume]
    split_ifs with h
    · have e : {z : Fin ([] : List (Set V)).length → V |
          ∃ x ∈ sample i • Q, ∀ j, x - z j ∈ ([] : List (Set V)).get j} = univ := by
        ext z
        simp
        exact h.smul_set
      rw [e]
      simp [volume_pi]
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp
  simp only [stop, aux, Fin.sum_univ_three, (weights _).1]
  split_ifs <;> norm_num [Matrix.cons_val_two]

end

/-! ## Volumes of relative translations -/

section

open scoped Pointwise
def Nice (K : Set V) := IsCompact K ∧ Convex ℝ K

lemma nice (P : Polytope 2) : Nice P.val := by
  obtain ⟨s, hs⟩ := P.property
  rw [← hs]
  exact ⟨s.finite_toSet.isCompact_convexHull ℝ, convex_convexHull _ _⟩

variable {K L Q : Set V}
lemma Nice.neg (h : Nice K) : Nice (-K) := ⟨h.1.neg, h.2.neg⟩
lemma Nice.scale (h : Nice K) (a : ℝ) : Nice (a • K) := ⟨h.1.smul a, h.2.smul a⟩
lemma coord_empty : coords ∅ = 0 := by
  rw [coords, dif_neg (fun h => Set.not_nonempty_empty h.ne)]

lemma diff_eq (K L : Set V) : K - L = K + -L := by
  ext z
  rw [Set.mem_sub, Set.mem_add]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, -y, by simpa using hy, (sub_eq_add_neg _ _).symm⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, -y, hy, by simp⟩

lemma diff_mem (z : V) : z ∈ K - L ↔ ∃ x ∈ K, x - z ∈ L := by
  rw [Set.mem_sub]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, by simpa using hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, x-z, hy, by abel⟩

lemma compact_sub (h : Nice K) (g : Nice L) : IsCompact (K-L) := by
  rw [diff_eq]
  exact h.1.add g.1.neg

lemma two (h : Nice K) (g : Nice L) :
    relativeTranslationVolume [K, L] = area (K-L) := by
  rw [relativeTranslationVolume]
  have e : {z : Fin ([L] : List (Set V)).length → V |
      ∃ x ∈ K, ∀ i, x - z i ∈ ([L] : List (Set V)).get i} =
      MeasurableEquiv.funUnique (Fin 1) V ⁻¹' (K-L) := by
    ext z
    rw [mem_preimage, diff_mem]
    change (∃ x ∈ K, ∀ i : Fin 1, x - z i ∈ ([L] : List (Set V)).get i) ↔ _
    simp only [Fin.forall_fin_one]
    rfl
  rw [e]
  exact (volume_preserving_funUnique (Fin 1) V).measureReal_preimage
    (compact_sub h g).measurableSet.nullMeasurableSet

lemma scalar_two (h : Nice K) (g : Nice L) :
    scalarProduct [(1, K), (1, L)] = form (coords K) (coords (-L)) := by
  change probe [(1, K), (1, L)] relativeTranslationVolume = _
  simp only [step, stop, two (h.scale _) (g.scale _)]
  rcases K.eq_empty_or_nonempty with rfl|hk
  · simp [area, coord_empty]
  rcases L.eq_empty_or_nonempty with rfl|hl
  · simp [area, coord_empty, sym (coords K) 0]
  have b : Body K := ⟨h.1, h.2, hk⟩
  have d : Body L := ⟨g.1, g.2, hl⟩
  have aux (i j : T) :
      area (sample i • K - sample j • L) =
        sample i ^ 2 * area K + sample i * sample j * form (coords K) (coords (-L)) +
        sample j ^ 2 * area (-L) := by
    rw [diff_eq, ← Set.smul_set_neg]
    exact mixed_area b d.flip (sample_pos _).le (sample_pos _).le
  simp only [aux, Fin.sum_univ_three, (weights _).2.1]
  norm_num [sample, Matrix.cons_val_two]
  ring

lemma scalar_reflect (h : Nice K) (g : Nice L) :
    scalarProduct [(1, -K), (1, L)] = form (coords K) (coords L) := by
  rw [scalar_two h.neg g]
  rcases K.eq_empty_or_nonempty with rfl|hk
  · simp [coord_empty]
  rcases L.eq_empty_or_nonempty with rfl|hl
  · simp [coord_empty, sym _ 0]
  exact form_neg ⟨h.1, h.2, hk⟩ ⟨g.1, g.2, hl⟩

def sectionAt (K L : Set V) (z : V) := K ∩ {x | x - z ∈ L}

lemma sections (h : Nice K) (g : Nice L) (z : V) : Nice (sectionAt K L z) := by
  refine ⟨h.1.inter_right (g.1.isClosed.preimage (continuous_id.sub continuous_const)),
    h.2.inter ?_⟩
  intro x hx y hy a c ha hc he
  change a • x + c • y - z ∈ L
  rw [show a • x + c • y - z = a • (x-z) + c • (y-z) by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, he, one_smul]]
  exact g.2 hx hy ha hc he

lemma three (h : Nice K) (g : Nice L) (q : Nice Q) :
    Integrable (fun z => area (sectionAt K L z - Q)) ∧
    (∫ z, area (sectionAt K L z - Q)) = relativeTranslationVolume [K, L, Q] := by
  let S := (fun p : V × V × V => (p.1 - p.2.1, p.1 - p.2.2)) '' (K ×ˢ L ×ˢ Q)
  have hc : IsCompact S := (h.1.prod (g.1.prod q.1)).image (by fun_prop)
  have e (z w) : (z, w) ∈ S ↔ ∃ x ∈ K, x-z ∈ L ∧ x-w ∈ Q := by
    constructor
    · rintro ⟨⟨x, y, u⟩, ⟨hx, hy, hu⟩, he⟩
      change (x-y, x-u) = (z, w) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨x, hx, by simpa using hy, by simpa using hu⟩
    · rintro ⟨x, hx, hy, hu⟩
      exact ⟨(x, x-z, x-w), ⟨hx, hy, hu⟩, by simp⟩
  have es (z) : Prod.mk z ⁻¹' S = sectionAt K L z - Q := by
    ext w
    rw [mem_preimage, e, diff_mem]
    simp only [sectionAt, mem_inter_iff, mem_ofPred_eq, and_assoc]
  have hs := fibers hc
  simp_rw [es] at hs
  refine ⟨hs.1, hs.2.trans ?_⟩
  rw [relativeTranslationVolume]
  apply congrArg (fun A : Set (Fin 2 → V) => volume.real A)
  ext z
  change (z 0, z 1) ∈ S ↔ ∃ x ∈ K, ∀ i : Fin 2, x - z i ∈ ([L, Q] : List (Set V)).get i
  rw [e]
  simp [Fin.forall_fin_two]

end

/-! ## Projection in the third variable -/

section

open scoped Pointwise
variable {K L Q : Set V}

lemma projected_slice (h : Nice K) (g : Nice L) (q : Body Q) (z : V) :
    (∑ i : T, wt 2 i * area (sectionAt K L z - sample i • Q)) =
    (K-L).indicator (fun _ => area Q) z := by
  by_cases hz : z ∈ K - L
  · rw [indicator_of_mem hz]
    obtain ⟨x, hx, hy⟩ := (diff_mem _).mp hz
    have b : Body (sectionAt K L z) :=
      ⟨(sections h g z).1, (sections h g z).2, x, hx, hy⟩
    have e (i : T) : area (sectionAt K L z - sample i • Q) =
        area (sectionAt K L z) + sample i * form (coords (sectionAt K L z)) (coords (-Q)) +
          sample i ^ 2 * area Q := by
      have he := mixed_area b q.flip zero_le_one (sample_pos i).le
      rw [one_smul, Set.smul_set_neg, area_neg q.cp] at he
      rw [diff_eq, he]
      ring
    simp only [e, extract]
  · rw [indicator_of_notMem hz]
    have he : sectionAt K L z = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      hz ((diff_mem _).mpr ⟨x, hx.1, hx.2⟩)
    simp [he, area]

lemma projected_three (h : Nice K) (g : Nice L) (q : Body Q) :
    (∑ i : T, wt 2 i * relativeTranslationVolume [K, L, sample i • Q]) =
    relativeTranslationVolume [K, L] * area Q := by
  let f := fun (i : T) z => wt 2 i * area (sectionAt K L z - sample i • Q)
  have hf (i : T) := three h g (Nice.scale (K := Q) ⟨q.cp, q.cv⟩ (sample i))
  have he (i : T) : wt 2 i * relativeTranslationVolume [K, L, sample i • Q] =
      ∫ z, f i z := by rw [← (hf i).2, ← integral_const_mul]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => (hf i).1.const_mul (wt 2 i)), two h g]
  have eq : (fun z => ∑ i, f i z) = (K-L).indicator (fun _ => area Q) :=
    funext (projected_slice h g q)
  rw [eq, integral_indicator_const _ (compact_sub h g).measurableSet, smul_eq_mul]

lemma scalar_three (h : Nice K) (g : Nice L) (q : Body Q) :
    scalarProduct [(1, K), (1, L), (2, Q)] = form (coords K) (coords (-L)) * area Q := by
  rw [← scalar_two h g]
  change probe [(1, K), (1, L), (2, Q)] relativeTranslationVolume =
    probe [(1, K), (1, L)] relativeTranslationVolume * area Q
  simp only [step, stop, projected_three (h.scale _) (g.scale _) q, Finset.sum_mul, mul_assoc]

end

/-! ## Full dimension of the cone representatives -/

section

open scoped Pointwise
lemma annihilate {S : Set V} {u : V} {a : ℝ} (he : ∀ p ∈ S, dot u p = a)
    {w : V} (hw : w ∈ vectorSpan ℝ S) : u ⬝ᵥ w = 0 := by
  unfold vectorSpan at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_vsub.mp hx
    change u ⬝ᵥ (p-q) = 0
    rw [dotProduct_sub]
    exact sub_eq_zero.mpr ((he p hp).trans (he q hq).symm)
  | zero => simp
  | add _ _ _ _ h g => rw [dotProduct_add, h, g, add_zero]
  | smul _ _ _ h => rw [dotProduct_smul, h, smul_zero]

lemma cone_pos {E : Lines 2} (hs : spanningLines E) (hn : 2 < E.card)
    {P : Polytope 2} (h : coneRepresentative E P) :
    Body P.val ∧ 0 < area P.val := by
  obtain ⟨L, hL⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  obtain ⟨u, _, _, a, _, ⟨p, hp, _⟩, hd⟩ := h.2.2 L hL
  have b : Body P.val := ⟨(nice P).1, (nice P).2, p, hp⟩
  have full : vectorSpan ℝ P.val = ⊤ := by
    by_contra hne
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    rw [finrank_top, Module.finrank_fin_fun] at lt
    have small : Module.finrank ℝ (vectorSpan ℝ P.val) ≤ 1 := by omega
    rw [direction_affineSpan] at hd
    have hnot : vectorSpan ℝ P.val ≠ ⊥ := by
      intro he
      have le := vectorSpan_mono ℝ (show {x ∈ P.val | dot u x = a} ⊆ P.val from
        fun _ hx => hx.1)
      rw [he] at le
      rw [bot_unique le] at hd
      simp at hd
    obtain ⟨w, hw, hwn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot
    have perp (M) (hM : M ∈ E) (x : V) (hx : x ∈ M) : x ⬝ᵥ w = 0 := by
      obtain ⟨v, hv, hvn, c, _, _, hdim⟩ := h.2.2 M hM
      rw [direction_affineSpan] at hdim
      have he : vectorSpan ℝ {y ∈ P.val | dot v y = c} = vectorSpan ℝ P.val :=
        Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ fun _ hy => hy.1)
          (by rw [hdim]; exact small)
      have hvw : v ⬝ᵥ w = 0 :=
        annihilate (S := {y ∈ P.val | dot v y = c}) (a := c)
          (fun _ hy => hy.2) (by rw [he]; exact hw)
      have hspan : Submodule.span ℝ {v} = M :=
        Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem v M).mpr hv)
          (by rw [hs.1 M hM, finrank_span_singleton hvn])
      rw [← hspan, Submodule.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      rw [smul_dotProduct, hvw, smul_zero]
    apply hwn
    apply dotProduct_self_eq_zero.mp
    have hmem : w ∈ Submodule.span ℝ {x : V | ∃ M ∈ E, x ∈ M} := by
      rw [hs.2]; trivial
    suffices ∀ x ∈ Submodule.span ℝ {x : V | ∃ M ∈ E, x ∈ M}, x ⬝ᵥ w = 0 from this w hmem
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨M, hM, hy⟩ := hy; exact perp M hM y hy
    | zero => simp
    | add _ _ _ _ h g => rw [add_dotProduct, h, g, add_zero]
    | smul _ _ _ h => rw [smul_dotProduct, h, smul_zero]
  have hi : (interior P.val).Nonempty := by
    rw [b.cv.interior_nonempty_iff_affineSpan_eq_top,
      ← AffineSubspace.direction_eq_top_iff_of_nonempty
        (show (↑(affineSpan ℝ P.val) : Set V).Nonempty from ⟨p, subset_affineSpan ℝ _ hp⟩),
      direction_affineSpan, full]
  exact ⟨b, ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hi).trans_le
    (measure_mono interior_subset)).ne' b.cp.measure_ne_top⟩

lemma reflection (P : Polytope 2) : ∃ Q : Polytope 2, Q.val = -P.val := by
  obtain ⟨s, hs⟩ := P.property
  refine ⟨⟨-P.val, (s.finite_toSet.neg).toFinset, ?_⟩, rfl⟩
  rw [Set.Finite.coe_toFinset, convexHull_neg, hs]

end

/-! ## The sign on a primitive subspace -/

section

open scoped Pointwise

lemma zero_width {x : Coord} (hx : x.1 = 0) : form x x ≤ 0 := by
  have h : 0 ≤ ∑ i, inner ℝ (x.2.2 i) (x.2.2 i) :=
    Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  simpa [form, hx] using h

lemma width_pos {K : Set V} (b : Body K) (h : 0 < area K) :
    0 < (coords K).1 := by
  have hn : 0 ≤ (coords K).1 := by
    rw [b.models.1, width]
    linarith [b.bounds]
  exact hn.lt_of_ne fun he => by
    have := zero_width he.symm
    rw [area_form b b.models] at this
    linarith

lemma index_one (x y : Coord) :
    y.1^2 * form x x + 2*y.1*(-x.1) * form x y + (-x.1)^2 * form y y ≤ 0 := by
  rw [← expand]
  apply zero_width
  simp [mul_comm]

lemma positive_pair {K L : Set V} (b : Body K) (d : Body L)
    (hk : 0 < area K) (hl : 0 < area L) :
    0 < form (coords K) (coords L) := by
  have h := index_one (coords K) (coords L)
  rw [area_form b b.models, area_form d d.models] at h
  have hx := width_pos b hk
  have hy := width_pos d hl
  by_contra! hn
  have hm := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2 * (coords L).1 by positivity) (neg_nonpos.mpr hx.le)) hn
  exact (not_lt.mpr h) (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (by positivity) hm) (by positivity))

/-- On the orthogonal complement of a positive vector, the form is
negative definite. The horizontal width gives the index bound. -/
lemma primitive {x y : Coord} (hy : 0 < form y y) (h : form x y = 0) :
    form x x ≤ 0 ∧ (form x x = 0 → x = 0) := by
  have hn : y.1 ≠ 0 := fun e => hy.not_ge (zero_width e)
  have hi := index_one x y
  rw [h, mul_zero, add_zero] at hi
  constructor
  · exact nonpos_of_mul_nonpos_right
      (le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hy.le)) hi) (sq_pos_of_ne_zero hn)
  intro hz
  rw [hz, mul_zero, zero_add] at hi
  have hx : x.1 = 0 := by
    by_contra hne
    exact (mul_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr hne)) hy).not_ge hi
  have he : (∑ i, inner ℝ (x.2.2 i) (x.2.2 i)) = 0 := by simpa [form, hx] using hz
  have hd : x.2.2 = 0 := by
    funext i
    have hi' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => real_inner_self_nonneg)).mp
      he i (Finset.mem_univ _)
    exact inner_self_eq_zero.mp hi'
  have hh : x.2.1 = 0 := by simpa [form, hx, hd, hn] using h
  exact Prod.ext hx (Prod.ext hh hd)

end

/-! ## Evaluation on finite combinations -/

section

open scoped Pointwise

lemma degree_zero (A B : Polytope 2)
    (ha : Body A.val) (hb : Body B.val) (pa : 0 < area A.val) (pb : 0 < area B.val)
    (x : Combination 2 0) :
    (vanishesAfter x [A, B] → vanishesAfter x []) ∧
    0 ≤ hodgeValue x [A, B] ∧ (hodgeValue x [A, B] = 0 ↔ vanishesAfter x []) := by
  let s := (x.map Prod.fst).sum
  let m := form (coords A.val) (coords (-B.val))
  have hm : 0 < m := positive_pair ha hb.flip pa (by rw [area_neg hb.cp]; exact pb)
  have ev : vanishesAfter x [] ↔ s = 0 := by
    change (∀ Q : Polytope 2, (x.map fun a => a.1 * scalarProduct [(0, Q.val)]).sum = 0) ↔ _
    constructor
    · intro h
      have he := h A
      rw [List.sum_map_mul_right x Prod.fst, scalar_one, if_pos ha.ne, mul_one] at he
      exact he
    · intro he Q
      rw [List.sum_map_mul_right x Prod.fst]
      exact mul_eq_zero_of_left he _
  have eh : hodgeValue x [A, B] = s ^ 2 * m := by
    change (x.map fun a => (x.map fun b => (-1 : ℝ)^0 * a.1 * b.1 *
      scalarProduct [(1, A.val), (1, B.val)]).sum).sum = _
    simp only [pow_zero, one_mul, scalar_two (nice A) (nice B)]
    have row (r : ℝ) : (x.map fun b => r * b.1 * m).sum = r * s * m := by
      rw [List.sum_map_mul_right x (fun b => r * b.1), List.sum_map_mul_left x Prod.fst]
    change (x.map fun a => (x.map fun b => a.1 * b.1 * m).sum).sum = _
    simp_rw [row]
    rw [List.sum_map_mul_right x (fun a => a.1 * s), List.sum_map_mul_right x Prod.fst, pow_two]
  rw [ev, eh]
  refine ⟨?_, mul_nonneg (sq_nonneg _) hm.le, by simp [hm.ne']⟩
  intro h
  change ∀ Q : Polytope 2,
    (x.map fun a => a.1 * scalarProduct [(1, A.val), (1, B.val), (2, Q.val)]).sum = 0 at h
  have e := h A
  rw [List.sum_map_mul_right x Prod.fst, scalar_three (nice A) (nice B) ha] at e
  exact (mul_eq_zero.mp e).resolve_right (mul_pos hm pa).ne'

abbrev Entry := ℝ × (Fin 1 → Polytope 2)
def total (x : Combination 2 1) := (x.map fun a => a.1 • coords (a.2 0).val).sum

lemma total_pair (x : Combination 2 1) (u : Coord) :
    (x.map fun a => a.1 * form (coords (a.2 0).val) u).sum = form (total x) u := by
  induction x with
  | nil => simp [total]
  | cons a l ih =>
    simp only [total, List.map_cons, List.sum_cons, fadd, fscale] at *
    rw [ih]

lemma hodge_one (x : Combination 2 1) : hodgeValue x [] = -form (total x) (total x) := by
  have row (a : Entry) :
      (x.map fun b => (-1 : ℝ)^1 * a.1 * b.1 *
        scalarProduct [(1, -(a.2 0).val), (1, (b.2 0).val)]).sum =
        -1 * (a.1 * form (coords (a.2 0).val) (total x)) := by
    rw [sym (coords (a.2 0).val), ← total_pair, ← mul_assoc,
      ← List.sum_map_mul_left x (fun b => b.1 * form (coords (b.2 0).val) (coords (a.2 0).val))]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    rw [scalar_reflect (nice _) (nice _), sym]
    ring
  change (x.map fun a => (x.map fun b => (-1 : ℝ)^1 * a.1 * b.1 *
    scalarProduct [(1, (fun p : V => -p) '' (a.2 0).val), (1, (b.2 0).val)]).sum).sum = _
  simp only [image_neg_eq_neg, row]
  rw [List.sum_map_mul_left x (fun a => a.1 * form (coords (a.2 0).val) (total x)),
    total_pair, neg_one_mul]

lemma vanish_one (x : Combination 2 1) :
    vanishesAfter x [] ↔ ∀ Q : Polytope 2, form (total x) (coords (-Q.val)) = 0 := by
  change (∀ Q : Polytope 2, (x.map fun a => a.1 *
    scalarProduct [(1, (a.2 0).val), (1, Q.val)]).sum = 0) ↔ _
  apply forall_congr'
  intro Q
  rw [← total_pair]
  simp only [scalar_two (nice _) (nice _)]

lemma degree_one (C : Polytope 2) (b : Body C.val) (hp : 0 < area C.val)
    (x : Combination 2 1) (h : vanishesAfter x [C]) :
    0 ≤ hodgeValue x [] ∧ (hodgeValue x [] = 0 ↔ vanishesAfter x []) := by
  change ∀ Q : Polytope 2, (x.map fun a => a.1 *
    scalarProduct [(1, (a.2 0).val), (1, C.val), (2, Q.val)]).sum = 0 at h
  have e := h C
  simp only [scalar_three (nice _) (nice C) b, ← mul_assoc] at e
  rw [List.sum_map_mul_right x (fun a => a.1 * form (coords (a.2 0).val) (coords (-C.val))),
    total_pair] at e
  have hy : 0 < form (coords (-C.val)) (coords (-C.val)) := by
    rw [area_form b.flip b.flip.models, area_neg b.cp]
    positivity
  obtain ⟨hle, hz⟩ := primitive hy ((mul_eq_zero.mp e).resolve_right hp.ne')
  rw [hodge_one, vanish_one, neg_eq_zero]
  refine ⟨neg_nonneg.mpr hle, fun he Q => by rw [hz he, fzero], ?_⟩
  intro hv
  rw [← total_pair]
  apply List.sum_eq_zero
  intro t ht
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
  obtain ⟨Q, hQ⟩ := reflection (a.2 0)
  have he := hv Q
  rw [hQ, neg_neg, sym] at he
  rw [he, mul_zero]

end

end PlanarArea

end

open PlanarArea

/-- Hard Lefschetz and Hodge–Riemann for spanning planar arrangements with at least three lines. -/
theorem OMA.solution : OMA.R_arxiv_2504_16678_R1.H2 := by
  intro E hE hn k hk C₀ h₀ C hC
  interval_cases k
  · obtain ⟨ha,pa⟩ := cone_pos hE hn (hC 0)
    obtain ⟨hb,pb⟩ := cone_pos hE hn (hC 1)
    have h := degree_zero (C 0) (C 1) ha hb pa pb
    rw [show List.ofFn C = [C 0,C 1] from rfl]
    exact ⟨fun x _ => (h x).1, fun x _ _ => (h x).2⟩
  · obtain ⟨b,hp⟩ := cone_pos hE hn h₀
    rw [show List.ofFn C = [] from rfl]
    exact ⟨fun _ _ h => h, fun x _ => degree_one C₀ b hp x⟩
