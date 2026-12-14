import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1

-- Reduction MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.H1.R2 of step MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.H1
-- Credit: @Eloitor

namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R2

open Filter Set MontgomeryPairCorrelationConjecture
open OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1

/- Reduction to weighted moments and one boundary estimate.

For u = (x-y) log T / (2π), the test indexed by n is uⁿ w(u) on [0,1] and zero outside.
The weight u²(1-u)² makes the test functions and their first derivatives vanish at both
endpoints. In particular these tests discard the entire diagonal, regardless of multiplicity.
The zero-th weighted moment bounds the approximation error uniformly for large T.
On any compact subinterval of (0,1) the weight is bounded away from zero, so we can
divide continuous cutoffs by it. This recovers closed interval counts without separate
point-mass assumptions in the interior. Only the endpoint at 1 requires a further estimate. -/

/-- Moments against compactly supported, continuously differentiable tests. -/
def H1 : Prop :=
  RiemannHypothesis → ∀ n : ℕ,
    Tendsto (fun T : ℝ ↦
      let Z := (finite_ordinate_support T).toFinset
      (∑ y ∈ Z, ∑ x ∈ Z,
        (zetaCriticalZeroMultiplicity y : ℝ) * (zetaCriticalZeroMultiplicity x : ℝ) *
          (Icc (0 : ℝ) 1).indicator (fun u ↦ (u ^ 2 * (1 - u) ^ 2) * u ^ n)
            ((x - y) * Real.log T / (2 * Real.pi))) / ((T / (2 * Real.pi)) * Real.log T))
      atTop (nhds (∫ u in (0 : ℝ)..1, (u ^ 2 * (1 - u) ^ 2) * u ^ n * guePairKernel u))

/-- The normalized pair mass cannot accumulate at the right endpoint from below. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ c < 1 ∧
    ∀ᶠ T : ℝ in atTop,
      (zetaPairCorrelationCount T c 1 : ℝ) / ((T / (2 * Real.pi)) * Real.log T) < ε

lemma spacing_iff {T a b x : ℝ} (hT : 1 < T) :
    (2 * Real.pi * a / Real.log T ≤ x ∧ x ≤ 2 * Real.pi * b / Real.log T) ↔
      x * Real.log T / (2 * Real.pi) ∈ Icc a b := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [mem_Icc, div_le_iff₀ (Real.log_pos hT), le_div_iff₀ (Real.log_pos hT),
    le_div_iff₀ hp, div_le_iff₀ hp, mul_comm a, mul_comm b]

lemma inner_count {T : ℝ} (hT : 1 < T) (a b y : ℝ) :
    Complex.zeroCountOn riemannZeta
      {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Ioc 0 T ∧
        2 * Real.pi * a / Real.log T ≤ s.im - y ∧
        s.im - y ≤ 2 * Real.pi * b / Real.log T} =
    ∑ x ∈ (finite_ordinate_support T).toFinset,
      if (x - y) * Real.log T / (2 * Real.pi) ∈ Icc a b then zetaCriticalZeroMultiplicity x
      else 0 := by
  let S := {x ∈ Ioc 0 T | (x - y) * Real.log T / (2 * Real.pi) ∈ Icc a b}
  let φ : ℝ → ℂ := fun x ↦ 1 / 2 + Complex.I * (x : ℂ)
  have he : {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Ioc 0 T ∧
      2 * Real.pi * a / Real.log T ≤ s.im - y ∧
      s.im - y ≤ 2 * Real.pi * b / Real.log T} = φ '' S := by
    ext s
    constructor
    · rintro ⟨hr, hi, hx⟩
      exact ⟨s.im, ⟨hi, (spacing_iff hT).mp hx⟩, by apply Complex.ext <;> simp [φ, hr]⟩
    · rintro ⟨x, ⟨hi, hx⟩, rfl⟩
      simpa [φ] using And.intro (show (1 : ℝ) / 2 = 1 / 2 from rfl)
        (And.intro hi ((spacing_iff hT).mpr hx))
  have hi : Function.Injective φ := by
    intro x z hx
    simpa [φ] using congrArg Complex.im hx
  unfold Complex.zeroCountOn
  rw [he, finsum_mem_image hi.injOn, ← Finset.sum_filter]
  have hm (x : ℝ) : analyticOrderNatAt riemannZeta (φ x) = zetaCriticalZeroMultiplicity x := by
    rw [zetaCriticalZeroMultiplicity, Complex.zeroCountOn_singleton]
  simp only [hm]
  apply finsum_mem_eq_sum_of_subset
  · rintro x ⟨⟨hx, hu⟩, hn⟩
    exact Finset.mem_filter.mpr ⟨((finite_ordinate_support T).mem_toFinset).mpr ⟨hx, hn⟩, hu⟩
  · intro x hx
    obtain ⟨hz, hu⟩ := Finset.mem_filter.mp hx
    exact ⟨(((finite_ordinate_support T).mem_toFinset).mp hz).1, hu⟩


/-- Express the original count using both ordinates with multiplicity, restricted to
the same support as the moment tests. -/
lemma pair_sum {T a b : ℝ} (hT : 1 < T) (ha : 0 ≤ a) (hb : b ≤ 1) :
    (zetaPairCorrelationCount T a b : ℝ) =
      ∑ y ∈ (finite_ordinate_support T).toFinset, ∑ x ∈ (finite_ordinate_support T).toFinset,
        (zetaCriticalZeroMultiplicity y : ℝ) * (zetaCriticalZeroMultiplicity x : ℝ) *
          (Icc (0 : ℝ) 1).indicator ((Icc a b).indicator (fun _ ↦ (1 : ℝ)))
            ((x - y) * Real.log T / (2 * Real.pi)) := by
  let Z := (finite_ordinate_support T).toFinset
  have ho (g : ℝ → ℕ) :
      (∑ᶠ y ∈ Ioc 0 T, zetaCriticalZeroMultiplicity y * g y) =
        ∑ y ∈ Z, zetaCriticalZeroMultiplicity y * g y := by
    apply finsum_mem_eq_sum_of_subset
    · rintro y ⟨hy, hn⟩
      refine ((finite_ordinate_support T).mem_toFinset).mpr ⟨hy, fun he ↦ hn ?_⟩
      simp [he]
    · intro y hy
      exact (((finite_ordinate_support T).mem_toFinset).mp hy).1
  unfold zetaPairCorrelationCount
  rw [ho, Nat.cast_sum, indicator_indicator, inter_eq_self_of_subset_right (Icc_subset_Icc ha hb)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [inner_count hT, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [indicator_apply]
  split <;> simp


/-- Package the normalized finite sums as linear functionals on arbitrary tests. -/
lemma pair_functional :
    ∃ L : ℝ → (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ T : ℝ, ∀ f : ℝ → ℝ, L T f =
      (∑ y ∈ (finite_ordinate_support T).toFinset, ∑ x ∈ (finite_ordinate_support T).toFinset,
        (zetaCriticalZeroMultiplicity y : ℝ) * (zetaCriticalZeroMultiplicity x : ℝ) *
          (Icc (0 : ℝ) 1).indicator f ((x - y) * Real.log T / (2 * Real.pi))) /
        ((T / (2 * Real.pi)) * Real.log T) := by
  let Z (T : ℝ) := (finite_ordinate_support T).toFinset
  let P (T : ℝ) (f : ℝ → ℝ) :=
    (∑ y ∈ Z T, ∑ x ∈ Z T,
      (zetaCriticalZeroMultiplicity y : ℝ) * (zetaCriticalZeroMultiplicity x : ℝ) *
        (Icc (0 : ℝ) 1).indicator f ((x - y) * Real.log T / (2 * Real.pi))) /
      ((T / (2 * Real.pi)) * Real.log T)
  have hadd (T : ℝ) (f g : ℝ → ℝ) : P T (f + g) = P T f + P T g := by
    change P T (fun x ↦ f x + g x) = _
    simp only [P, indicator_add, mul_add, Finset.sum_add_distrib, add_div]
  have hsmul (T c : ℝ) (f : ℝ → ℝ) : P T (c • f) = c • P T f := by
    change P T (fun x ↦ c * f x) = c * P T f
    simp only [P, indicator_const_mul, ← mul_div_assoc, Finset.mul_sum]
    refine congrArg (· / _) (Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_)
    ring
  exact ⟨fun T ↦ { toFun := P T, map_add' := hadd T, map_smul' := hsmul T }, fun _ _ ↦ rfl⟩

lemma normalizer_pos {T : ℝ} (hT : 1 < T) : 0 < (T / (2 * Real.pi)) * Real.log T :=
  mul_pos (div_pos (zero_lt_one.trans hT) (by positivity)) (Real.log_pos hT)


/-- Linear combinations of moment limits give all polynomial tests. -/
lemma polynomial_tests (L : ℝ → (ℝ → ℝ) →ₗ[ℝ] ℝ) (w : ℝ → ℝ) (hw : Continuous w)
    (hm : ∀ n : ℕ, Tendsto (fun T ↦ L T (fun x ↦ w x * x ^ n)) atTop
      (nhds (∫ x in (0 : ℝ)..1, w x * x ^ n * guePairKernel x)))
    (p : Polynomial ℝ) :
    Tendsto (fun T ↦ L T (fun x ↦ w x * p.eval x)) atTop
      (nhds (∫ x in (0 : ℝ)..1, w x * p.eval x * guePairKernel x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hsum : (fun x ↦ w x * (p + q).eval x) =
        (fun x ↦ w x * p.eval x) + (fun x ↦ w x * q.eval x) := by
      ext x
      simp [mul_add]
    simp only [hsum, map_add]
    simp only [Polynomial.eval_add, mul_add, add_mul]
    rw [intervalIntegral.integral_add
      (f := fun x ↦ w x * p.eval x * guePairKernel x)
      (g := fun x ↦ w x * q.eval x * guePairKernel x)
      (((hw.mul p.continuous).mul guePairKernel_continuous).intervalIntegrable _ _)
      (((hw.mul q.continuous).mul guePairKernel_continuous).intervalIntegrable _ _)]
    exact hp.add hq
  | monomial n a =>
    have hscale : (fun x ↦ w x * (Polynomial.monomial n a).eval x) =
        a • (fun x ↦ w x * x ^ n) := by
      ext x
      simp only [Polynomial.eval_monomial, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [hscale, map_smul, smul_eq_mul]
    have he (x : ℝ) : w x * (Polynomial.monomial n a).eval x * guePairKernel x =
        a * (w x * x ^ n * guePairKernel x) := by
      rw [Polynomial.eval_monomial]
      ring
    simp only [he, intervalIntegral.integral_const_mul]
    exact (hm n).const_mul a


lemma polynomial_bounds (f : ℝ → ℝ) (hf : Continuous f) (ε : ℝ) (he : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ u ∈ Icc (0 : ℝ) 1, |p.eval u - f u| < ε :=
  exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn ε he

/-- Only the weighted mass (moment zero) needs an eventual bound. -/
lemma continuous_tests (L : ℝ → (ℝ → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ T : ℝ, 1 < T → ∀ f g : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x) → L T f ≤ L T g)
    (w : ℝ → ℝ) (hw : Continuous w) (hw0 : ∀ x : ℝ, 0 ≤ w x)
    (hm : ∀ n : ℕ, Tendsto (fun T ↦ L T (fun x ↦ w x * x ^ n)) atTop
      (nhds (∫ x in (0 : ℝ)..1, w x * x ^ n * guePairKernel x)))
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun T ↦ L T (fun x ↦ w x * f x)) atTop
      (nhds (∫ x in (0 : ℝ)..1, w x * f x * guePairKernel x)) := by
  let M := ∫ x in (0 : ℝ)..1, w x * guePairKernel x
  have hmass : Tendsto (fun T ↦ L T w) atTop (nhds M) := by
    simpa only [M, pow_zero, mul_one] using hm 0
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt (half_pos hε) (2 * M + 1)
  obtain ⟨p, hp⟩ := polynomial_bounds f hf δ hδ
  let F (x : ℝ) := w x * f x
  let P (x : ℝ) := w x * p.eval x
  have herr (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      -(δ * w x) ≤ P x - F x ∧ P x - F x ≤ δ * w x := by
    dsimp [P, F]
    rw [← mul_sub, ← abs_le, abs_mul, abs_of_nonneg (hw0 x), mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hp x hx).le (hw0 x)
  let J (g : ℝ → ℝ) := ∫ x in (0 : ℝ)..1, g x * guePairKernel x
  have hi (g : ℝ → ℝ) (hg : Continuous g) :
      IntervalIntegrable (fun x ↦ g x * guePairKernel x) MeasureTheory.volume 0 1 :=
    (hg.mul guePairKernel_continuous).intervalIntegrable _ _
  have hcmp (g k : ℝ → ℝ) (hg : Continuous g) (hk : Continuous k)
      (hle : ∀ x ∈ Icc (0 : ℝ) 1, g x - k x ≤ δ * w x) : J g - J k ≤ δ * M := by
    unfold J M
    rw [← intervalIntegral.integral_sub (hi g hg) (hi k hk),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one ((hi g hg).sub (hi k hk))
      ((hi w hw).const_mul δ) ?_
    intro x hx
    rw [← sub_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle x hx) (guePairKernel_even_and_mem_Icc x).2.1
  have hP : Continuous P := hw.mul p.continuous
  have hF : Continuous F := hw.mul hf
  have hip := hcmp P F hP hF fun x hx ↦ (herr x hx).2
  have hif := hcmp F P hF hP fun x hx ↦ by linarith [(herr x hx).1]
  have ht : Tendsto (fun T ↦ L T P) atTop (nhds (J P)) := polynomial_tests L w hw hm p
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hmass.eventually_lt_const (show M < M + 1 by linarith),
    (Metric.tendsto_nhds.mp ht) (ε / 2) (half_pos hε)] with T hT hmT hpT
  have hlo : L T (-(δ • w)) ≤ L T (P - F) :=
    hL T hT _ _ fun x hx ↦ (herr x hx).1
  have hhi : L T (P - F) ≤ L T (δ • w) :=
    hL T hT _ _ fun x hx ↦ (herr x hx).2
  simp only [map_neg, map_sub, map_smul, smul_eq_mul] at hlo hhi
  change dist (L T F) (J F) < ε
  rw [Real.dist_eq, abs_lt] at hpT ⊢
  constructor <;> nlinarith [mul_lt_mul_of_pos_left hmT hδ]


/-- Between two nested intervals we can interpolate by a continuous function, still
divisible by the weight with continuous quotient. -/
lemma cutoff {c a b d : ℝ} (hc : 0 < c) (hca : c < a) (hab : a ≤ b)
    (hbd : b < d) (hd : d < 1) (w : ℝ → ℝ) (hw : Continuous w)
    (hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w x) :
    ∃ f : ℝ → ℝ, Continuous f ∧
      (∀ x, (Icc a b).indicator (fun _ ↦ (1 : ℝ)) x ≤ w x * f x) ∧
      (∀ x, w x * f x ≤ (Icc c d).indicator (fun _ ↦ (1 : ℝ)) x) ∧
      (∫ x in a..b, guePairKernel x) ≤ (∫ x in (0 : ℝ)..1, w x * f x * guePairKernel x) ∧
      (∫ x in (0 : ℝ)..1, w x * f x * guePairKernel x) ≤ (∫ x in c..d, guePairKernel x) := by
  obtain ⟨g, hg0, hg1, hg⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_Ioo (a := c) (b := d)).isClosed_compl (isClosed_Icc (a := a) (b := b))
    (disjoint_compl_right_iff_subset.mpr (Icc_subset_Ioo hca hbd)).symm
  have hcd : c ≤ d := by linarith
  obtain ⟨z, hz, hzmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hcd) hw.continuousOn
  have hzpos := hpos z (Icc_subset_Ioo hc hd hz)
  let f (x : ℝ) := g x / max (w z) (w x)
  have he (x : ℝ) : w x * f x = g x := by
    unfold f
    by_cases hx : x ∈ Ioo c d
    · have hzx : w z ≤ w x := hzmin (Ioo_subset_Icc_self hx)
      rw [max_eq_right hzx, mul_div_cancel₀ _ (hzpos.trans_le hzx).ne']
    · rw [show g x = 0 from hg0 hx, zero_div, mul_zero]
  refine ⟨f, g.continuous.div (continuous_const.max hw)
    (fun x ↦ (lt_max_of_lt_left hzpos).ne'), ?_, ?_, ?_, ?_⟩
  · intro x
    rw [he, indicator_apply]
    split
    · exact le_of_eq (show g x = 1 from hg1 ‹_›).symm
    · exact (hg x).1
  · intro x
    rw [he, indicator_apply]
    split
    · exact (hg x).2
    · exact le_of_eq (hg0 (fun hx ↦ ‹x ∉ Icc c d› (Ioo_subset_Icc_self hx)))
  · simp only [he]
    have hi : Continuous (fun x ↦ g x * guePairKernel x) :=
      g.continuous.mul guePairKernel_continuous
    refine le_trans ?_ (intervalIntegral.integral_mono_interval (hc.trans hca).le hab
      (hbd.trans hd).le (Eventually.of_forall fun x ↦
        mul_nonneg (hg x).1 (guePairKernel_even_and_mem_Icc x).2.1) (hi.intervalIntegrable _ _))
    apply le_of_eq
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    simp only [show g x = 1 from hg1 hx, one_mul]
  · simp only [he]
    let G (x : ℝ) := g x * guePairKernel x
    have hi : Continuous G := g.continuous.mul guePairKernel_continuous
    have hout (r s : ℝ) (hrs : r ≤ s) (h : s ≤ c ∨ d ≤ r) :
        (∫ x in r..s, G x) = 0 := by
      have hh : EqOn G (fun _ ↦ (0 : ℝ)) (uIcc r s) := by
        rw [uIcc_of_le hrs]
        rintro x ⟨hr, hs⟩
        have hx : x ∉ Ioo c d := by
          rintro ⟨hx, hy⟩
          rcases h with h | h <;> linarith
        exact mul_eq_zero_of_left (show g x = 0 from hg0 hx) _
      rw [intervalIntegral.integral_congr hh]
      simp
    change (∫ x in (0 : ℝ)..1, G x) ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hi.intervalIntegrable 0 c) (hi.intervalIntegrable c 1),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hi.intervalIntegrable c d) (hi.intervalIntegrable d 1),
        hout 0 c hc.le (Or.inl le_rfl), hout d 1 hd.le (Or.inr le_rfl), zero_add, add_zero]
    exact intervalIntegral.integral_mono_on hcd (hi.intervalIntegrable _ _)
      (guePairKernel_intervalIntegrable _ _) fun x _ ↦
        mul_le_of_le_one_left (guePairKernel_even_and_mem_Icc x).2.1 (hg x).2


lemma kernel_split (a b c : ℝ) :
    (∫ x in a..b, guePairKernel x) + (∫ x in b..c, guePairKernel x) =
      ∫ x in a..c, guePairKernel x :=
  intervalIntegral.integral_add_adjacent_intervals
    (guePairKernel_intervalIntegrable a b) (guePairKernel_intervalIntegrable b c)

/-- Squeeze a closed interval between continuous tests using the bound K ≤ 1
on the two transition regions. -/
lemma interior (L : ℝ → (ℝ → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ T : ℝ, 1 < T → ∀ f g : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x) → L T f ≤ L T g)
    (w : ℝ → ℝ) (hw : Continuous w) (hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w x)
    (ht : ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun T ↦ L T (fun x ↦ w x * f x)) atTop
        (nhds (∫ x in (0 : ℝ)..1, w x * f x * guePairKernel x)))
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Tendsto (fun T ↦ L T ((Icc a b).indicator (fun _ ↦ (1 : ℝ)))) atTop
      (nhds (∫ x in a..b, guePairKernel x)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨δ, hδ, he⟩ := exists_between (lt_min
      (show 0 < (b - a) / 2 by linarith)
      (show 0 < ((∫ x in a..b, guePairKernel x) - l) / 2 by linarith))
    obtain ⟨hgap, hsmall⟩ := lt_min_iff.mp he
    have h1 : a < a + δ := by linarith
    have h2 : a + δ ≤ b - δ := by linarith
    have h3 : b - δ < b := by linarith
    obtain ⟨f, hf, _, hupper, hint, _⟩ := cutoff ha h1 h2 h3 hb w hw hpos
    have hlow : l < ∫ x in (0 : ℝ)..1, w x * f x * guePairKernel x := by
      linarith [kernel_split a (a + δ) b, kernel_split (a + δ) (b - δ) b,
        gueIntegral_le_sub h1.le, gueIntegral_le_sub h3.le]
    filter_upwards [eventually_gt_atTop (1 : ℝ), (ht f hf).eventually_const_lt hlow]
      with T hT hlT
    exact hlT.trans_le (hL T hT _ _ fun x _ ↦ hupper x)
  · intro r hr
    obtain ⟨δ, hδ, he⟩ := exists_between (lt_min (lt_min ha (sub_pos.mpr hb))
      (show 0 < (r - (∫ x in a..b, guePairKernel x)) / 2 by linarith))
    obtain ⟨hgap, hsmall⟩ := lt_min_iff.mp he
    obtain ⟨hleft, hright⟩ := lt_min_iff.mp hgap
    have h1 : a - δ < a := by linarith
    have h2 : b < b + δ := by linarith
    obtain ⟨f, hf, hlower, _, _, hint⟩ :=
      cutoff (sub_pos.mpr hleft) h1 hab.le h2 (by linarith) w hw hpos
    have hupp : (∫ x in (0 : ℝ)..1, w x * f x * guePairKernel x) < r := by
      linarith [kernel_split (a - δ) a (b + δ), kernel_split a b (b + δ),
        gueIntegral_le_sub h1.le, gueIntegral_le_sub h2.le]
    filter_upwards [eventually_gt_atTop (1 : ℝ), (ht f hf).eventually_lt_const hupp]
      with T hT hrT
    exact lt_of_le_of_lt (hL T hT _ _ fun x _ ↦ hlower x) hrT


/-- The moment hypothesis alone covers every compact interval inside (0,1). -/
lemma bulk_counts (h₁ : H1) (hRH : RiemannHypothesis)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Tendsto (fun T : ℝ ↦ (zetaPairCorrelationCount T a b : ℝ) /
      ((T / (2 * Real.pi)) * Real.log T)) atTop (nhds (∫ x in a..b, guePairKernel x)) := by
  obtain ⟨L, hL⟩ := pair_functional
  have hmono (T : ℝ) (hT : 1 < T) (f g : ℝ → ℝ)
      (h : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x) : L T f ≤ L T g := by
    rw [hL, hL]
    refine div_le_div_of_nonneg_right ?_ (normalizer_pos hT).le
    refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [indicator_apply, indicator_apply]
    split
    · exact h _ ‹_›
    · exact le_rfl
  let w (x : ℝ) := x ^ 2 * (1 - x) ^ 2
  have hw : Continuous w := by unfold w; fun_prop
  have hw0 (x : ℝ) : 0 ≤ w x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w x := by
    rintro x ⟨hx, hx'⟩
    exact mul_pos (pow_pos hx _) (pow_pos (sub_pos.mpr hx') _)
  have hm (n : ℕ) : Tendsto (fun T ↦ L T (fun x ↦ w x * x ^ n)) atTop
      (nhds (∫ x in (0 : ℝ)..1, w x * x ^ n * guePairKernel x)) := by
    simp only [hL]
    exact h₁ hRH n
  refine (interior L hmono w hw hpos (continuous_tests L hmono w hw hw0 hm) a b ha hab hb).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  rw [hL, pair_sum hT ha.le hb.le]


lemma upper_shell {T a c : ℝ} (hT : 1 < T) (hac : a ≤ c) (hc : c ≤ 1) :
    zetaPairCorrelationCount T a 1 ≤ zetaPairCorrelationCount T a c + zetaPairCorrelationCount T c 1 := by
  rw [← zetaPairCorrelationCount_inclusion_exclusion hT hac hc]
  exact Nat.le_add_right _ _

/-- At the endpoint we discard a strip of arbitrarily small normalized mass.
Closed windows may overlap at the cut, so only subadditivity is used here. -/
lemma endpoint (h₁ : H1) (h₂ : H2) (hRH : RiemannHypothesis)
    (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (fun T : ℝ ↦ (zetaPairCorrelationCount T a 1 : ℝ) /
      ((T / (2 * Real.pi)) * Real.log T)) atTop (nhds (∫ x in a..1, guePairKernel x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, _, hc, hsmall⟩ := h₂ hRH (ε / 2) (half_pos hε)
  obtain ⟨d, hd, hd1⟩ := exists_between
    (max_lt (max_lt ha1 hc) (show 1 - ε / 2 < 1 by linarith))
  obtain ⟨had, hcd⟩ := max_lt_iff.mp (max_lt_iff.mp hd).1
  have hclose := (max_lt_iff.mp hd).2
  have ht := Metric.tendsto_nhds.mp (bulk_counts h₁ hRH a d ha had hd1) (ε / 2) (half_pos hε)
  filter_upwards [eventually_gt_atTop (1 : ℝ), ht, hsmall] with T hT hbulk hs
  have hlo : (zetaPairCorrelationCount T a d : ℝ) ≤ zetaPairCorrelationCount T a 1 := by
    exact_mod_cast zetaPairCorrelationCount_mono hT (le_refl a) hd1.le
  have hhi : (zetaPairCorrelationCount T a 1 : ℝ) ≤
      (zetaPairCorrelationCount T a d : ℝ) + zetaPairCorrelationCount T c 1 := by
    exact_mod_cast (upper_shell hT had.le hd1.le).trans
      (Nat.add_le_add_left (zetaPairCorrelationCount_mono hT hcd.le (le_refl 1)) _)
  have hl := div_le_div_of_nonneg_right hlo (normalizer_pos hT).le
  have hu := div_le_div_of_nonneg_right hhi (normalizer_pos hT).le
  rw [add_div] at hu
  rw [Real.dist_eq, abs_lt] at hbulk ⊢
  constructor <;> linarith [kernel_split a d 1, gueIntegral_nonneg hd1.le, gueIntegral_le_sub hd1.le]

theorem main : H1 → H2 → OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1.H1 := by
  intro h₁ h₂ hRH a b ha hab hb
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  rcases hb.eq_or_lt with rfl | hb'
  · rw [Rat.cast_one] at hab' ⊢
    exact endpoint h₁ h₂ hRH a ha' hab'
  · exact bulk_counts h₁ hRH a b ha' hab' (by exact_mod_cast hb')

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R2
