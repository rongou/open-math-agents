import OMAStatements.S_mo_221485

/-
Crux (Foiaş–Singer, as presented in Lemma 2.2 of Twisted sums with C(K) spaces).
For every injective q : ℕ → ℝ such that for every m : ℕ the set
{q n | n : ℕ, m ≤ n} is dense in ℝ, and every sequence g : ℕ → BoundedContinuousFunction ℝ ℝ,
there is a t : ℝ such that the real sequence
n ↦ g n t + (if q n < t then 1 else 0) is not Cauchy.
The Baire category theorem implements the simultaneous choice of t.
-/

noncomputable section
open Filter Topology Set
open OMA.S_mo_221485

namespace OMA.DenseJumps

private abbrev Space := BoundedContinuousFunction ℝ ℝ

private def jump (q t : ℝ) : ℝ := if q < t then 1 else 0

private theorem separated {a b : ℝ} (hb : (1 / 2 : ℝ) ≤ |b|)
    (hab : |a - b| < 1 / 8) : (1 / 4 : ℝ) < |a| := by
  by_contra! ha
  have h := abs_sub_le b a 0
  rw [sub_zero, sub_zero, abs_sub_comm b a] at h
  linarith

private theorem denseJumpNotCauchy (q : ℕ → ℝ) (hq : Function.Injective q)
    (hd : ∀ m, Dense (q '' Ici m)) (g : ℕ → Space) :
    ∃ t : ℝ, ¬ CauchySeq (fun n => g n t + jump (q n) t) := by
  let f (n : ℕ) (t : ℝ) := g n t + jump (q n) t
  let U (m : ℕ) := interior {t : ℝ | ∃ n ≥ m, ∃ k ≥ m, (1 / 4 : ℝ) < |f n t - f k t|}
  have hU (m : ℕ) : Dense (U m) := by
    refine dense_iff_inter_open.mpr fun V hV hVne => ?_
    obtain ⟨_, ⟨n, hn, rfl⟩, hqV⟩ := (hd m).exists_mem_open hV hVne
    let k := n + 1
    have hk : m ≤ k := le_trans hn (Nat.le_succ n)
    have hne : q k ≠ q n := fun h => by have := hq h; omega
    let w (t : ℝ) := g n t - g k t
    let b := w (q n) - jump (q k) (q n)
    have hcont : Continuous w := (g n).continuous.sub (g k).continuous
    have hw : ∀ᶠ t in 𝓝 (q n), |w t - w (q n)| < 1 / 8 := by
      simpa only [Metric.mem_ball, Real.dist_eq] using
        hcont.continuousAt.eventually
          (Metric.ball_mem_nhds (w (q n)) (by norm_num : (0 : ℝ) < 1 / 8))
    have hj : ∀ᶠ t in 𝓝 (q n), jump (q k) t = jump (q k) (q n) := by
      rcases lt_or_gt_of_ne hne with h | h
      · filter_upwards [Ioi_mem_nhds h] with t ht
        simp [jump, h, (show q k < t from ht)]
      · filter_upwards [Iio_mem_nhds h] with t ht
        simp [jump, h.not_gt, (show t < q k from ht).not_gt]
    have he : {t | t ∈ V ∧ |w t - w (q n)| < 1 / 8 ∧
        jump (q k) t = jump (q k) (q n)} ∈ 𝓝 (q n) :=
      Filter.inter_mem (hV.mem_nhds hqV) (hw.and hj)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
    have hl : ∀ t ∈ Ioo (q n - r) (q n), t ∈ V ∧ |(f n t - f k t) - b| < 1 / 8 := by
      intro t ht
      have ht' : t ∈ Metric.ball (q n) r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨hvt, hwt, hjt⟩ := hball ht'
      have hstep : jump (q n) t = 0 := if_neg ht.2.not_gt
      refine ⟨hvt, ?_⟩
      simp only [f, b, w, hstep, hjt, add_zero]
      convert hwt using 2 <;> ring
    have hu : ∀ t ∈ Ioo (q n) (q n + r), t ∈ V ∧ |(f n t - f k t) - (b + 1)| < 1 / 8 := by
      intro t ht
      have ht' : t ∈ Metric.ball (q n) r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨hvt, hwt, hjt⟩ := hball ht'
      have hstep : jump (q n) t = 1 := if_pos ht.1
      refine ⟨hvt, ?_⟩
      simp only [f, b, w, hstep, hjt]
      convert hwt using 2 <;> ring
    by_cases hb : (1 / 2 : ℝ) ≤ |b|
    · have hsub : Ioo (q n - r) (q n) ⊆ U m :=
        interior_maximal (fun t ht => ⟨n, hn, k, hk, separated hb (hl t ht).2⟩) isOpen_Ioo
      obtain ⟨t, ht⟩ := nonempty_Ioo.mpr (show q n - r < q n by linarith)
      exact ⟨t, (hl t ht).1, hsub ht⟩
    · have hb' : (1 / 2 : ℝ) ≤ |b + 1| := by
        by_contra! h
        linarith [(abs_lt.mp (lt_of_not_ge hb)).1, (abs_lt.mp h).2]
      have hsub : Ioo (q n) (q n + r) ⊆ U m :=
        interior_maximal (fun t ht => ⟨n, hn, k, hk, separated hb' (hu t ht).2⟩) isOpen_Ioo
      obtain ⟨t, ht⟩ := nonempty_Ioo.mpr (show q n < q n + r by linarith)
      exact ⟨t, (hu t ht).1, hsub ht⟩
  obtain ⟨t, ht⟩ := (dense_iInter_of_isOpen_nat (fun _ => isOpen_interior) hU).nonempty
  refine ⟨t, fun hc => ?_⟩
  obtain ⟨m, hm⟩ := Metric.cauchySeq_iff.mp hc (1 / 4) (by norm_num)
  obtain ⟨n, hn, k, hk, hsep⟩ := interior_subset (mem_iInter.mp ht m)
  have h := hm n hn k hk
  rw [Real.dist_eq] at h
  exact (not_lt_of_gt hsep) h


private def rationalEnumeration : ℕ ≃ ℚ :=
  (@Denumerable.eqv ℚ (Denumerable.ofEncodableOfInfinite ℚ)).symm

private def jumpsAt (n : ℕ) : ℝ := (rationalEnumeration n : ℝ)

private theorem jumpsAt_injective : Function.Injective jumpsAt :=
  Rat.cast_injective.comp rationalEnumeration.injective

private theorem jumpsAt_dense (m : ℕ) : Dense (jumpsAt '' Ici m) := by
  refine dense_iff_inter_open.mpr fun V hV hVne => ?_
  let S := jumpsAt '' Iio m
  have hS : S.Finite := (Set.finite_Iio m).image _
  have hne : (V \ S).Nonempty := by
    obtain ⟨t, ht⟩ := hVne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV t ht
    have ht' : Ioo (t - r) (t + r) ⊆ V := by
      intro x hx
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    by_contra h
    exact (Ioo_infinite (show t-r < t+r by linarith)).not_finite
      (hS.subset (fun x hx => by
        by_contra hx'
        exact h ⟨x, ht' hx, hx'⟩))
  obtain ⟨a, ha⟩ :=
    Rat.denseRange_cast.exists_mem_open (hV.sdiff hS.isClosed) hne
  obtain ⟨n, rfl⟩ := rationalEnumeration.surjective a
  refine ⟨jumpsAt n, ha.1, n, ?_, rfl⟩
  change m ≤ n
  exact le_of_not_gt fun h => ha.2 ⟨n, h, rfl⟩

private def rampValue (q r t : ℝ) : ℝ :=
  min 1 (max 0 ((t-q)/r))

private theorem rampValue_nonneg (q r t : ℝ) : 0 ≤ rampValue q r t :=
  le_min zero_le_one (le_max_left _ _)

private theorem rampValue_le_one (q r t : ℝ) : rampValue q r t ≤ 1 :=
  min_le_left _ _

private def ramp (q r : ℝ) : Space :=
  BoundedContinuousFunction.ofNormedAddCommGroup (rampValue q r)
    (by unfold rampValue; fun_prop) 1
    (fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (rampValue_nonneg q r t)]
                 exact rampValue_le_one q r t)

private theorem norm_ramp_le (q r : ℝ) : ‖ramp q r‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).2
  intro t
  change ‖rampValue q r t‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (rampValue_nonneg q r t)]
  exact rampValue_le_one q r t

private theorem ramp_zero {q r t : ℝ} (hr : 0 < r) (ht : t ≤ q) : ramp q r t = 0 := by
  change rampValue q r t = 0
  have h : (t-q)/r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hr.le
  simp [rampValue, max_eq_left h]

private theorem ramp_one {q r t : ℝ} (hr : 0 < r) (ht : q + r ≤ t) : ramp q r t = 1 := by
  change rampValue q r t = 1
  have h : 1 ≤ (t-q)/r := (le_div_iff₀ hr).2 (by linarith)
  exact min_eq_left (h.trans (le_max_right _ _))

private def smallWidths : Ultrafilter ℝ :=
  Ultrafilter.of (𝓝[>] (0 : ℝ))

private theorem widths_pos : ∀ᶠ r in (smallWidths : Filter ℝ), 0 < r :=
  Ultrafilter.of_le _ self_mem_nhdsWithin

private theorem widths_lt {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in (smallWidths : Filter ℝ), r < a :=
  (Ultrafilter.of_le _).trans nhdsWithin_le_nhds (Iio_mem_nhds ha)

private theorem tendsto_ramp_eval (q t : ℝ) :
    Tendsto (fun r => ramp q r t) (smallWidths : Filter ℝ) (𝓝 (jump q t)) := by
  apply tendsto_const_nhds.congr'
  by_cases ht : q < t
  · filter_upwards [widths_pos, widths_lt (sub_pos.mpr ht)] with r hr hrt
    exact (if_pos ht).trans (ramp_one hr (by linarith)).symm
  · filter_upwards [widths_pos] with r hr
    exact (if_neg ht).trans (ramp_zero hr (le_of_not_gt ht)).symm

private theorem ramp_difference_zero {q r R t : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (ht : t ∉ Ioo q (q+R)) : ramp q r t - ramp q R t = 0 := by
  by_cases h : t ≤ q
  · rw [ramp_zero hr h, ramp_zero (hr.trans_le hR) h, sub_self]
  · have h' : q+R ≤ t := le_of_not_gt fun h' => ht ⟨lt_of_not_ge h, h'⟩
    rw [ramp_one hr (by linarith), ramp_one (hr.trans_le hR) h', sub_self]

private theorem norm_sum_ramp_difference (q : ℕ → ℝ) (s : Finset ℕ) (c : ℕ → ℝ)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hgap : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R ≤ |q i - q j|) :
    ‖∑ i ∈ s, c i • (ramp (q i) r - ramp (q i) R)‖ ≤ 1 := by
  classical
  apply (BoundedContinuousFunction.norm_le zero_le_one).2
  intro t
  let eval : Space →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ t
  change ‖eval (∑ i ∈ s, c i • (ramp (q i) r - ramp (q i) R))‖ ≤ 1
  simp only [map_sum, map_smul, map_sub, eval, BoundedContinuousFunction.evalCLM_apply]
  by_cases h : ∃ i ∈ s, t ∈ Ioo (q i) (q i+R)
  · obtain ⟨i, hi, hit⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [norm_smul]
      refine mul_le_one₀ (hc i hi) (norm_nonneg _) ?_
      change ‖rampValue (q i) r t - rampValue (q i) R t‖ ≤ 1
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [rampValue_nonneg (q i) r t, rampValue_le_one (q i) R t]
      · linarith [rampValue_le_one (q i) r t, rampValue_nonneg (q i) R t]
    · intro j hj hji
      have hjt : t ∉ Ioo (q j) (q j+R) := by
        intro hjt
        have h' := hgap j hj i hi hji
        rcases le_total (q j) (q i) with horder | horder
        · rw [abs_of_nonpos (sub_nonpos.mpr horder)] at h'
          linarith [hit.1, hjt.2]
        · rw [abs_of_nonneg (sub_nonneg.mpr horder)] at h'
          linarith [hjt.1, hit.2]
      rw [ramp_difference_zero hr hR hjt, smul_zero]
  · have hz : (∑ i ∈ s, c i • (ramp (q i) r t - ramp (q i) R t)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [ramp_difference_zero hr hR (fun ht => h ⟨i, hi, ht⟩), smul_zero]
    rw [hz, norm_zero]
    exact zero_le_one

private theorem exists_width (q : ℕ → ℝ) (hq : Function.Injective q) (s : Finset ℕ) :
    ∃ R > 0, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R ≤ |q i - q j| := by
  have h : ∀ᶠ r in (smallWidths : Filter ℝ), ∀ i ∈ s, ∀ j ∈ s,
      i ≠ j → r ≤ |q i - q j| := by
    refine (eventually_all_finset s).2 fun i _ => (eventually_all_finset s).2 fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · exact (widths_lt (abs_pos.mpr (sub_ne_zero.mpr (fun h => hij (hq h))))).mono
        (fun _ hr _ => hr.le)
  exact (widths_pos.and h).exists

universe u v

section Generic

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private abbrev embedding : E →L[𝕜] Bidual 𝕜 E :=
  NormedSpace.inclusionInDoubleDual 𝕜 E

private def projection : Bidual 𝕜 E →L[𝕜] BidualQuotient 𝕜 E where
  toFun := quotientMap 𝕜 E
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_quot_mk

private theorem projection_eq (x y : Bidual 𝕜 E) (h : quotientMap 𝕜 E x = quotientMap 𝕜 E y) :
    ∃ g : E, x = y + embedding g := by
  have hmem : x - y ∈ canonicalImage 𝕜 E := by
    apply (Submodule.Quotient.eq (R := 𝕜) (M := Bidual 𝕜 E) (canonicalImage 𝕜 E)).1
    exact h
  obtain ⟨g, hg⟩ := hmem
  change embedding g = x - y at hg
  exact ⟨g, by rw [hg]; abel⟩

private theorem exists_dual_limit {I : Type*} (U : Ultrafilter I) (F : I → E)
    (hF : ∀ i, ‖F i‖ ≤ 1) :
    ∃ z : Bidual 𝕜 E, ∀ l : StrongDual 𝕜 E,
      Tendsto (fun i => l (F i)) (U : Filter I) (𝓝 (z l)) := by
  let W (i : I) := StrongDual.toWeakDual (embedding (𝕜 := 𝕜) (F i))
  have hc := WeakDual.isCompact_closedBall (0 : Bidual 𝕜 E) 1
  have hmem : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : Bidual 𝕜 E) 1
      ∈ U.map W := by
    apply Ultrafilter.mem_map.mpr
    refine Filter.Eventually.of_forall fun i => ?_
    change embedding (F i) ∈ Metric.closedBall (0 : Bidual 𝕜 E) 1
    have hi : ‖embedding (𝕜 := 𝕜) (F i)‖ ≤ 1 :=
      (NormedSpace.double_dual_bound 𝕜 E (F i)).trans (hF i)
    exact (mem_closedBall_zero_iff (a := (embedding (𝕜 := 𝕜) (F i)))).mpr hi
  obtain ⟨z, _, hz⟩ := hc.ultrafilter_le_nhds' _ hmem
  refine ⟨WeakDual.toStrongDual z, fun l => ?_⟩
  have hW : Tendsto W (U : Filter I) (𝓝 z) := hz
  exact (WeakDual.eval_continuous l).continuousAt.tendsto.comp hW

private theorem exists_quotient_eval_bound (φ : StrongDual 𝕜 (BidualQuotient 𝕜 E)) :
    ∃ C : ℝ, ∀ w : Bidual 𝕜 E, ‖w‖ ≤ 1 → ‖φ (quotientMap 𝕜 E w)‖ ≤ C := by
  let P := φ.comp (projection (𝕜 := 𝕜) (E := E))
  have hP : Tendsto P (𝓝 0) (𝓝 0) := by
    have he : P (0 : Bidual 𝕜 E) = 0 := map_zero P
    have h : Tendsto P (𝓝 (0 : Bidual 𝕜 E)) (𝓝 (P 0)) := P.continuous.continuousAt
    rwa [he] at h
  have hsmall : {w : Bidual 𝕜 E | ‖P w‖ < 1} ∈ 𝓝 (0 : Bidual 𝕜 E) := by
    have hn := hP.eventually (Metric.ball_mem_nhds (0 : 𝕜) zero_lt_one)
    filter_upwards [hn] with w hw
    exact (mem_ball_zero_iff (a := P w)).1 hw
  obtain ⟨ε, hε, hball⟩ :=
    (Metric.mem_nhds_iff (x := (0 : Bidual 𝕜 E)) (s := {w | ‖P w‖ < 1})).mp hsmall
  let a : 𝕜 := ((ε / 2 : ℝ) : 𝕜)
  have ha : ‖a‖ = ε / 2 := by
    dsimp [a]
    rw [RCLike.norm_ofReal, abs_of_pos (half_pos hε)]
  refine ⟨1 / (ε / 2), fun w hw => ?_⟩
  have hamem : a • w ∈ Metric.ball (0 : Bidual 𝕜 E) ε := by
    apply (mem_ball_zero_iff (a := a • w)).2
    calc
      ‖a • w‖ ≤ ‖a‖ * ‖w‖ :=
        ContinuousLinearMap.opNorm_smul_le (σ₁₂ := RingHom.id 𝕜)
          (E := StrongDual 𝕜 E) (F := 𝕜) a w
      _ ≤ ε / 2 * 1 := by
        rw [ha]
        exact mul_le_mul_of_nonneg_left hw (half_pos hε).le
      _ < ε := by linarith
  have hscaled : ‖P (a • w)‖ < 1 := hball hamem
  rw [map_smul, norm_smul, ha] at hscaled
  change ‖P w‖ ≤ 1 / (ε / 2)
  exact (le_div_iff₀ (half_pos hε)).2 (by simpa only [mul_comm] using hscaled.le)

private theorem quotient_evaluations_bound
    (z : ℕ → Bidual 𝕜 E) (g : ℕ → E) (s : Finset ℕ) (c : ℕ → 𝕜)
    (φ : StrongDual 𝕜 (BidualQuotient 𝕜 E)) (C : ℝ)
    (hC : ∀ w : Bidual 𝕜 E, ‖w‖ ≤ 1 → ‖φ (quotientMap 𝕜 E w)‖ ≤ C)
    (hw : ‖∑ i ∈ s, c i • (z i - embedding (g i))‖ ≤ 1) :
    ‖∑ i ∈ s, c i • φ (quotientMap 𝕜 E (z i))‖ ≤ C := by
  let P := φ.comp (projection (𝕜 := 𝕜) (E := E))
  let w := ∑ i ∈ s, c i • (z i - embedding (g i))
  have he : P w = ∑ i ∈ s, c i • φ (quotientMap 𝕜 E (z i)) := by
    simp only [w, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg (fun b : 𝕜 => c i • b) ?_
    change φ (quotientMap 𝕜 E (z i - embedding (g i))) = φ (quotientMap 𝕜 E (z i))
    apply congrArg φ
    apply (Submodule.Quotient.eq (R := 𝕜) (M := Bidual 𝕜 E)
      (x := z i - embedding (g i)) (y := z i) (canonicalImage 𝕜 E)).2
    have hg : embedding (𝕜 := 𝕜) (g i) ∈ canonicalImage 𝕜 E := ⟨g i, rfl⟩
    have hsub : z i - embedding (g i) - z i = -embedding (g i) := by abel
    rw [hsub]
    exact Submodule.neg_mem (R := 𝕜) (M := Bidual 𝕜 E)
      (p := canonicalImage 𝕜 E) (x := embedding (g i)) hg
  rw [← he]
  exact hC w hw

end Generic
private abbrev Scalar := ULift.{u} ℝ
private abbrev WorkSpace := ULift.{v} Space

private instance : RCLike Scalar.{u} where
  toNormedField := { ULift.field, ULift.norm with
    dist_eq := fun x y => NormedField.dist_eq x.down y.down
    norm_mul := fun x y => norm_mul x.down y.down }
  lt_norm_lt a b ha hab := by
    obtain ⟨x, hx⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) a b ha hab
    exact ⟨ULift.up x, hx⟩
  __ := (inferInstance : NormedAlgebra ℝ (ULift.{u} ℝ))
  __ := (inferInstance : CompleteSpace (ULift.{u} ℝ))
  toStarRing := starRingOfComm
  re := AddEquiv.ulift.toAddMonoidHom
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax x := by
    apply ULift.down_injective
    change x.down + 0 * 0 = x.down
    ring
  ofReal_re_ax _ := rfl
  ofReal_im_ax _ := rfl
  mul_re_ax x y := by change x.down * y.down = x.down * y.down - 0 * 0; ring
  mul_im_ax x y := by change (0 : ℝ) = x.down * 0 + 0 * y.down; ring
  conj_re_ax _ := rfl
  conj_im_ax _ := by change (0 : ℝ) = -0; simp
  conj_I_ax := by apply ULift.down_injective; change (0 : ℝ) = -0; simp
  norm_sq_eq_def_ax x := by
    change ‖x.down‖ ^ 2 = x.down * x.down + 0 * 0
    rw [Real.norm_eq_abs, sq_abs]
    ring
  mul_im_I_ax _ := by change (0 : ℝ) * 0 = 0; simp
  le_iff_re_im := (and_iff_left rfl).symm

private instance : NormedSpace Scalar.{u} WorkSpace.{v} where
  __ := (ULift.module : Module Scalar.{u} WorkSpace.{v})
  norm_smul_le c x := by
    change ‖c.down • x.down‖ ≤ ‖c.down‖ * ‖x.down‖
    exact norm_smul_le c.down x.down

private abbrev QuotientSpace := BidualQuotient Scalar.{u} WorkSpace.{v}

private def evalLift (t : ℝ) : StrongDual Scalar.{u} WorkSpace.{v} where
  toFun g := ULift.up (g.down t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_uliftUp.comp
    ((BoundedContinuousFunction.evalCLM ℝ t).continuous.comp continuous_uliftDown)

private abbrev rampLift (q r : ℝ) : WorkSpace.{v} :=
  ULift.up (ramp q r)

private abbrev J : WorkSpace.{v} →L[Scalar.{u}] Bidual Scalar.{u} WorkSpace.{v} :=
  NormedSpace.inclusionInDoubleDual Scalar.{u} WorkSpace.{v}

private theorem exists_ramp_limit (q : ℝ) :
    ∃ z : Bidual Scalar.{u} WorkSpace.{v}, ∀ l : StrongDual Scalar.{u} WorkSpace.{v},
      Tendsto (fun r => l (rampLift q r)) (smallWidths : Filter ℝ) (𝓝 (z l)) :=
  exists_dual_limit (𝕜 := Scalar.{u}) (E := WorkSpace.{v}) smallWidths (rampLift q) (norm_ramp_le q)

private theorem quotient_eval_sum_bound (q : ℕ → ℝ) (hq : Function.Injective q)
    (z : ℕ → Bidual Scalar.{u} WorkSpace.{v})
    (hz : ∀ i (l : StrongDual Scalar.{u} WorkSpace.{v}),
      Tendsto (fun r => l (rampLift (q i) r)) (smallWidths : Filter ℝ) (𝓝 (z i l)))
    (φ : StrongDual Scalar.{u} QuotientSpace.{u,v}) (C : ℝ)
    (hC : ∀ w : Bidual Scalar.{u} WorkSpace.{v}, ‖w‖ ≤ 1 →
      ‖φ (quotientMap Scalar.{u} WorkSpace.{v} w)‖ ≤ C)
    (s : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) :
    ‖∑ i ∈ s, (ULift.up (c i) : Scalar.{u}) • φ (quotientMap Scalar.{u} WorkSpace.{v} (z i))‖ ≤
      C := by
  obtain ⟨R, hR, hgap⟩ := exists_width q hq s
  let v (r : ℝ) : WorkSpace.{v} := ∑ i ∈ s, (ULift.up (c i) : Scalar.{u}) • (rampLift (q i) r - rampLift (q i) R)
  let w : Bidual Scalar.{u} WorkSpace.{v} := ∑ i ∈ s, (ULift.up (c i) : Scalar.{u}) • (z i - J (rampLift (q i) R))
  have hlim (l : StrongDual Scalar.{u} WorkSpace.{v}) :
      Tendsto (fun r => l (v r)) (smallWidths : Filter ℝ) (𝓝 (w l)) := by
    simp only [v, w, map_sum, map_smul, map_sub, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, NormedSpace.dual_def]
    exact tendsto_finsetSum s fun i _ => ((hz i l).sub tendsto_const_nhds).const_smul (ULift.up (c i) : Scalar.{u})
  have hw : ‖w‖ ≤ 1 := by
    refine w.opNorm_le_bound zero_le_one fun l => le_of_tendsto (hlim l).norm ?_
    filter_upwards [widths_pos, widths_lt hR] with r hr hrR
    have hv : ‖v r‖ ≤ 1 := by
      change ‖(AddEquiv.ulift : WorkSpace.{v} ≃+ Space) (v r)‖ ≤ 1
      unfold v
      rw [map_sum]
      exact norm_sum_ramp_difference q s c hc hr hrR.le hgap
    calc
      ‖l (v r)‖ ≤ ‖l‖ * ‖v r‖ := l.le_opNorm _
      _ ≤ 1 * ‖l‖ := by simpa only [one_mul, mul_one] using
        mul_le_mul_of_nonneg_left hv (norm_nonneg l)
  exact quotient_evaluations_bound (𝕜 := Scalar.{u}) (E := WorkSpace.{v}) z (fun i => rampLift (q i) R) s
    (fun i => ULift.up (c i)) φ C hC hw

private theorem weakNull_of_sum_bound (a : ℕ → Scalar.{u}) (C : ℝ)
    (hf : ∀ (s : Finset ℕ) (c : ℕ → ℝ), (∀ i ∈ s, ‖c i‖ ≤ 1) →
      ‖∑ i ∈ s, (ULift.up (c i) : Scalar.{u}) • a i‖ ≤ C) :
    Tendsto a atTop (𝓝 0) := by
  let sign (i : ℕ) : ℝ := if 0 ≤ (a i).down then 1 else -1
  have hsign (i : ℕ) : ‖sign i‖ ≤ 1 := by
    dsimp [sign]
    split <;> norm_num
  have hsign_eq (i : ℕ) : ((ULift.up (sign i) : Scalar.{u}) • a i).down = ‖a i‖ := by
    change sign i * (a i).down = ‖(a i).down‖
    by_cases h : 0 ≤ (a i).down
    · simp only [sign, if_pos h, one_mul, Real.norm_eq_abs, abs_of_nonneg h]
    · simp only [sign, if_neg h, neg_one_mul, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge h)]
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply Summable.tendsto_atTop_zero
  refine summable_of_sum_range_le (fun _ => norm_nonneg _) (c := C) fun n => ?_
  let w : Scalar.{u} := ∑ i ∈ Finset.range n, (ULift.up (sign i) : Scalar.{u}) • a i
  calc
    (∑ i ∈ Finset.range n, ‖a i‖) = w.down := by
      change _ = (AddEquiv.ulift : Scalar.{u} ≃+ ℝ) (∑ i ∈ Finset.range n, _)
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => (hsign_eq i).symm)
    _ ≤ ‖w‖ := by
      change w.down ≤ ‖w.down‖
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ C := hf (Finset.range n) sign (fun i _ => hsign i)

private theorem no_weakCauchy_lift (z : ℕ → Bidual Scalar.{u} WorkSpace.{v})
    (hz : ∀ (n : ℕ) (l : StrongDual Scalar.{u} WorkSpace.{v}),
      Tendsto (fun r => l (rampLift (jumpsAt n) r)) (smallWidths : Filter ℝ) (𝓝 (z n l)))
    (x : ℕ → Bidual Scalar.{u} WorkSpace.{v}) (hx : ∀ n, quotientMap Scalar.{u} WorkSpace.{v} (x n) =
      quotientMap Scalar.{u} WorkSpace.{v} (z n))
    (hweak : ∀ ψ : StrongDual Scalar.{u} (Bidual Scalar.{u} WorkSpace.{v}),
      CauchySeq (fun n => ψ (x n))) : False := by
  have hrep (n : ℕ) : ∃ g : WorkSpace.{v}, x n = z n + J g :=
    projection_eq (𝕜 := Scalar.{u}) (E := WorkSpace.{v}) (x n) (z n) (hx n)
  choose g hg using hrep
  obtain ⟨t, ht⟩ := denseJumpNotCauchy jumpsAt jumpsAt_injective jumpsAt_dense (fun n => (g n).down)
  let l : StrongDual Scalar.{u} WorkSpace.{v} := evalLift t
  let ψ : StrongDual Scalar.{u} (Bidual Scalar.{u} WorkSpace.{v}) :=
    ContinuousLinearMap.apply Scalar.{u} Scalar.{u} l
  have hz' (n : ℕ) : z n l = ULift.up (jump (jumpsAt n) t) :=
    tendsto_nhds_unique (hz n l) (continuous_uliftUp.continuousAt.tendsto.comp
      (tendsto_ramp_eval (jumpsAt n) t))
  apply ht
  have heq (n : ℕ) : (ψ (x n)).down = (g n).down t + jump (jumpsAt n) t := by
    change (x n l).down = _
    rw [hg n, ContinuousLinearMap.add_apply, NormedSpace.dual_def, hz' n]
    change jump (jumpsAt n) t + (g n).down t = _
    exact add_comm _ _
  have hu : UniformContinuous (ULift.down : Scalar.{u} → ℝ) :=
    (show Isometry (ULift.down : Scalar.{u} → ℝ) from fun _ _ => rfl).uniformContinuous
  have hcauchy : CauchySeq (fun n => (ψ (x n)).down) := hu.comp_cauchySeq (hweak ψ)
  simpa only [heq] using hcauchy

private theorem counterexample :
    ∃ f : ℕ → QuotientSpace.{u,v},
      (∀ φ : StrongDual Scalar.{u} QuotientSpace.{u,v},
        Tendsto (fun n => φ (f n)) atTop (𝓝 0)) ∧
      ¬ ∃ x : ℕ → Bidual Scalar.{u} WorkSpace.{v},
        (∀ ψ : StrongDual Scalar.{u} (Bidual Scalar.{u} WorkSpace.{v}),
          CauchySeq (fun n => ψ (x n))) ∧
        ∀ n, quotientMap Scalar.{u} WorkSpace.{v} (x n) = f n := by
  have hlim (n : ℕ) := exists_ramp_limit.{u,v} (jumpsAt n)
  choose z hz using hlim
  refine ⟨fun n => quotientMap Scalar.{u} WorkSpace.{v} (z n), ?_, ?_⟩
  · intro φ
    obtain ⟨C, hC⟩ := exists_quotient_eval_bound (𝕜 := Scalar.{u}) (E := WorkSpace.{v}) φ
    exact weakNull_of_sum_bound _ C (quotient_eval_sum_bound jumpsAt jumpsAt_injective z hz φ C hC)
  · rintro ⟨x, hw, hx⟩
    exact no_weakCauchy_lift z hz x hx hw

end OMA.DenseJumps

open OMA.DenseJumps in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_221485.main) := by
  intro h
  specialize h (ULift ℝ) (ULift Space)
  exact counterexample.elim (fun f ⟨hf, hn⟩ => hn (h f hf))
