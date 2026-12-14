import OMAReductions.R_mo_103755_R1
import Mathlib

/-! Stopped Itô identity for the square of canonical Brownian motion via smooth compact cutoff,
second-order integral Taylor expansion, Brownian increment independence, and dyadic Riemann
approximation. -/

open Set Filter MeasureTheory ProbabilityTheory OMA.S_mo_103755 OMA.R_mo_103755_R1
open scoped Classical ENNReal NNReal Topology Interval

noncomputable section

namespace OMA.P_mo_103755_R1_H2

/- Section 1: Properties and measurability of `halt` and `past` -/

private lemma halt_le (T : ℝ≥0) (R : ℝ) (y : Paths) : halt T R y ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Or.inl rfl)

private lemma before_halt {T u : ℝ≥0} {R : ℝ} {y : Paths} (h : u < halt T R y) : y u < R := by
  by_contra! hn
  exact h.not_ge (csInf_le (OrderBot.bddBelow _) (Or.inr ⟨h.le.trans (halt_le _ _ _), hn⟩))

private lemma halt_mem (T : ℝ≥0) (R : ℝ) (y : Paths) :
    halt T R y = T ∨ halt T R y ≤ T ∧ R ≤ y (halt T R y) := by
  have hcl : IsClosed {s : ℝ≥0 | s = T ∨ s ≤ T ∧ R ≤ y s} :=
    isClosed_singleton.union (isClosed_Iic.inter (isClosed_le continuous_const y.continuous))
  exact hcl.csInf_mem ⟨T, Or.inl rfl⟩ (OrderBot.bddBelow _)

private lemma le_of_le_halt {T u : ℝ≥0} {R : ℝ} {y : Paths}
    (hy0 : y 0 ≤ R) (hu : u ≤ halt T R y) : y u ≤ R := by
  rcases lt_or_eq_of_le hu with hlt | rfl
  · exact (before_halt hlt).le
  · by_cases h0 : halt T R y = 0
    · simpa [h0] using hy0
    · have hpos : (0 : ℝ≥0) < halt T R y := pos_iff_ne_zero.mpr h0
      have htend : Tendsto (fun n : ℕ => halt T R y * ((n : ℝ≥0) / ((n : ℝ≥0) + 1)))
          atTop (𝓝 (halt T R y)) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
          have hsub : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := fun n => by
            field_simp; ring
          simp_rw [hsub]
          have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.sub hinv
        have h1' : Tendsto (fun n : ℕ => ((n : ℝ≥0) / ((n : ℝ≥0) + 1))) atTop (𝓝 1) := by
          rw [← NNReal.tendsto_coe]
          simpa using h1
        simpa using tendsto_const_nhds.mul h1'
      apply le_of_tendsto (y.continuous.continuousAt.tendsto.comp htend)
      refine Eventually.of_forall fun n => (before_halt (T := T) ?_).le
      have hlt1 : ((n : ℝ≥0) / ((n : ℝ≥0) + 1)) < 1 := by
        rw [div_lt_one (by positivity)]
        exact lt_add_one (n : ℝ≥0)
      simpa using mul_lt_mul_of_pos_left hlt1 hpos

private lemma halt_min {s T : ℝ≥0} (hs : s ≤ T) (R : ℝ) (y : Paths) :
    halt s R y = min s (halt T R y) := by
  rcases le_or_gt (halt T R y) s with hle | hgt
  · rw [min_eq_right hle]
    apply le_antisymm
    · rcases halt_mem T R y with hT | ⟨_, hR⟩
      · have hse : s = T := le_antisymm hs (hT ▸ hle)
        rw [hse, hT]
      · exact csInf_le (OrderBot.bddBelow _) (Or.inr ⟨hle, hR⟩)
    · refine le_csInf ⟨s, Or.inl rfl⟩ ?_
      rintro u (rfl | ⟨hu, hR⟩)
      · exact hle
      · exact csInf_le (OrderBot.bddBelow _) (Or.inr ⟨hu.trans hs, hR⟩)
  · rw [min_eq_left hgt.le]
    apply le_antisymm (halt_le s R y)
    refine le_csInf ⟨s, Or.inl rfl⟩ ?_
    rintro u (rfl | ⟨hu, hR⟩)
    · exact le_rfl
    · exact ((before_halt (hu.trans_lt hgt)).not_ge hR).elim

private lemma past_le_borel (t : ℝ≥0) : past t ≤ borel Paths := by
  refine iSup_le fun u => ?_
  have hc : Continuous (fun w : Paths => w u.val) := continuous_eval_const u.val
  exact hc.measurable.comap_le

private lemma past_mono {s t : ℝ≥0} (hst : s ≤ t) : past s ≤ past t := by
  refine iSup_le fun u => ?_
  exact le_iSup (fun v : Set.Iic t => MeasurableSpace.comap (fun w : Paths => w v.val) inferInstance)
    ⟨u.val, u.2.trans hst⟩

private lemma measurable_eval_past {t u : ℝ≥0} (hu : u ≤ t) :
    @Measurable Paths ℝ (past t) inferInstance (fun w : Paths => w u) := by
  have hle : MeasurableSpace.comap (fun w : Paths => w u) inferInstance ≤ past t :=
    le_iSup (fun v : Set.Iic t => MeasurableSpace.comap (fun w : Paths => w v.val) inferInstance)
      ⟨u, hu⟩
  exact fun _ hs => hle _ ⟨_, hs, rfl⟩

private lemma measurable_squarePath_past (s : ℝ≥0) :
    @Measurable Paths Paths (past s) (past s) squarePath := by
  rw [show past s = ⨆ t : Set.Iic s,
      MeasurableSpace.comap (fun w : Paths => w t.val) inferInstance from rfl]
  rw [measurable_iff_comap_le, MeasurableSpace.comap_iSup]
  refine iSup_le fun u => ?_
  rw [MeasurableSpace.comap_comp]
  have hmul : @Measurable Paths ℝ (past s) inferInstance (fun w => w u.val * w u.val) :=
    (measurable_eval_past u.2).mul (measurable_eval_past u.2)
  exact hmul.comap_le

private lemma lt_halt_iff {t T : ℝ≥0} (ht : t < T) (R : ℝ) (y : Paths) :
    t < halt T R y ↔ ∀ u ≤ t, y u < R := by
  constructor
  · intro h u hu
    exact before_halt (hu.trans_lt h)
  · intro hall
    have hcont : ContinuousAt y t := y.continuous.continuousAt
    have hopen : ∀ᶠ u in 𝓝 t, y u < R := hcont.eventually (Iio_mem_nhds (hall t le_rfl))
    rw [Metric.eventually_nhds_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen
    let δ : ℝ≥0 := min (T - t) ⟨ε / 2, by linarith⟩
    have hδ : 0 < δ := lt_min (tsub_pos_of_lt ht) (NNReal.coe_lt_coe.mp (show (0 : ℝ) < ε / 2 by linarith))
    have htδ : t + δ ≤ T := by
      calc t + δ ≤ t + (T - t) := add_le_add_right (min_le_left _ _) t
        _ = T := add_tsub_cancel_of_le ht.le
    have hlt : t < t + δ := lt_add_of_pos_right t hδ
    refine hlt.trans_le (le_csInf ⟨T, Or.inl rfl⟩ ?_)
    rintro u (rfl | ⟨_, hR⟩)
    · exact htδ
    · by_contra! hu
      rcases le_or_gt u t with hut | htu
      · exact (hall u hut).not_ge hR
      · have hdist : dist u t < ε := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr htu.le))]
          have h1 : (u : ℝ) - (t : ℝ) < (δ : ℝ) := by
            have : (u : ℝ) < (t : ℝ) + (δ : ℝ) := by exact_mod_cast hu
            linarith
          have h2 : (δ : ℝ) ≤ ε / 2 := by exact_mod_cast min_le_right (T - t) ⟨ε / 2, by linarith⟩
          linarith
        exact (hball hdist).not_ge hR

private lemma measurableSet_past_lt_halt (T t : ℝ≥0) (R : ℝ) :
    @MeasurableSet Paths (past t) {y : Paths | t < halt T R y} := by
  by_cases ht : t < T
  · let D : Set ℝ≥0 := {q : ℝ≥0 | q ≤ t ∧ (q = t ∨ ∃ r : ℚ, (r : ℝ) = q)}
    have hD_count : D.Countable := by
      have h1 : ({t} : Set ℝ≥0).Countable := countable_singleton t
      have h2 : (Set.range (fun r : ℚ => Real.toNNReal (r : ℝ))).Countable := countable_range _
      refine (h1.union h2).mono ?_
      rintro q ⟨_, rfl | ⟨r, hr⟩⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨r, ?_⟩
        dsimp only
        rw [hr, Real.toNNReal_coe]
    have heq : {y : Paths | t < halt T R y} =
        ⋃ n : ℕ, ⋂ q ∈ D, {y : Paths | y q ≤ R - 1 / ((n : ℝ) + 1)} := by
      ext y
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
      rw [lt_halt_iff ht]
      constructor
      · intro hall
        obtain ⟨u₀, hu₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
          ⟨0, left_mem_Icc.mpr bot_le⟩ y.continuous.continuousOn
        have hgap : 0 < R - y u₀ := sub_pos.mpr (hall u₀ hu₀.2)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgap
        refine ⟨n, fun q hq => ?_⟩
        have hle : y q ≤ y u₀ := hmax ⟨bot_le, hq.1⟩
        linarith
      · rintro ⟨n, hn⟩ u hu
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hle : y u ≤ R - 1 / ((n : ℝ) + 1) := by
          by_cases hu0 : u = t
          · subst hu0
            exact hn u ⟨le_rfl, Or.inl rfl⟩
          · have hult : (u : ℝ) < (t : ℝ) := by exact_mod_cast lt_of_le_of_ne hu hu0
            have hmem : u ∈ closure D := by
              rw [Metric.mem_closure_iff]
              intro ε hε
              obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_min hult (lt_add_of_pos_right (u : ℝ) hε))
              have hr0 : (0 : ℝ) ≤ (r : ℝ) := le_trans u.2 hr1.le
              let q : ℝ≥0 := ⟨(r : ℝ), hr0⟩
              refine ⟨q, ⟨?_, Or.inr ⟨r, rfl⟩⟩, ?_⟩
              · exact_mod_cast (hr2.trans_le (min_le_left _ _)).le
              · rw [NNReal.dist_eq]
                change |(u : ℝ) - (r : ℝ)| < ε
                rw [abs_of_nonpos (sub_nonpos.mpr hr1.le), neg_sub]
                have := hr2.trans_le (min_le_right _ _)
                linarith
            have hcl : IsClosed {v : ℝ≥0 | y v ≤ R - 1 / ((n : ℝ) + 1)} :=
              isClosed_le y.continuous continuous_const
            exact hcl.closure_subset_iff.mpr (fun q hq => hn q hq) hmem
        linarith
    rw [heq]
    refine @MeasurableSet.iUnion _ _ (past t) _ _ fun n => ?_
    refine @MeasurableSet.biInter _ _ (past t) _ _ hD_count fun q hq => ?_
    exact (measurable_eval_past hq.1) measurableSet_Iic
  · have hemp : {y : Paths | t < halt T R y} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (halt_le T R y).trans (le_of_not_gt ht)
    rw [hemp]
    exact @MeasurableSet.empty _ (past t)

private lemma measurable_halt (T : ℝ≥0) (R : ℝ) : Measurable (halt T R) :=
  measurable_of_Ioi fun t => past_le_borel t _ (measurableSet_past_lt_halt T t R)

/- Section 2: Global C² compactly-supported cutoff of F and G(s, b) = F̃(s, b^2) -/

private def partialT (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun u => H (u, p.2)) p.1
private def partialX (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun z => H (p.1, z)) p.2
private def partialXX (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun h => deriv (fun z => H (p.1, z)) h) p.2

private lemma exists_cutoff_F {T : ℝ≥0} {R : ℝ} (hR : 0 < R) (F : ℝ × ℝ → ℝ)
    (hF : ∀ s ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc 0 R, ContDiffAt ℝ 2 F (s, x)) :
    ∃ Ft : ℝ × ℝ → ℝ,
      ContDiff ℝ 2 Ft ∧
      HasCompactSupport Ft ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc 0 R, Ft =ᶠ[𝓝 (s, x)] F) := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) (T : ℝ) ×ˢ Icc 0 R
  let U : Set (ℝ × ℝ) := {p | ContDiffAt ℝ 2 F p}
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp =>
    (show ContDiffAt ℝ 2 F p from hp).eventually (by decide : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))
  have hKU : K ⊆ U := fun p hp => hF p.1 hp.1 p.2 hp.2
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU hKU
  let χ₁ : ContDiffBump ((T : ℝ) / 2) :=
    { rIn := (T : ℝ) / 2 + δ / 4
      rOut := (T : ℝ) / 2 + δ / 2
      rIn_pos := by linarith [T.2]
      rIn_lt_rOut := by linarith }
  let χ₂ : ContDiffBump (R / 2) :=
    { rIn := R / 2 + δ / 4
      rOut := R / 2 + δ / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let χ : ℝ × ℝ → ℝ := fun p => χ₁ p.1 * χ₂ p.2
  have hχ_smooth : ContDiff ℝ 2 χ :=
    ((χ₁.contDiff (n := (2 : ℕ∞))).comp contDiff_fst).mul
      ((χ₂.contDiff (n := (2 : ℕ∞))).comp contDiff_snd)
  have hχ_tsupp : tsupport χ ⊆ Icc (-(δ / 2)) ((T : ℝ) + δ / 2) ×ˢ Icc (-(δ / 2)) (R + δ / 2) := by
    have hcl : IsClosed (Icc (-(δ / 2)) ((T : ℝ) + δ / 2) ×ˢ Icc (-(δ / 2)) (R + δ / 2)) :=
      isClosed_Icc.prod isClosed_Icc
    refine closure_minimal ?_ hcl
    rintro ⟨s, x⟩ hne
    have hs : χ₁ s ≠ 0 := fun h => hne (by simp [χ, h])
    have hx : χ₂ x ≠ 0 := fun h => hne (by simp [χ, h])
    have hs' : s ∈ Metric.ball ((T : ℝ) / 2) χ₁.rOut := by
      rw [← χ₁.support_eq]; exact hs
    have hx' : x ∈ Metric.ball (R / 2) χ₂.rOut := by
      rw [← χ₂.support_eq]; exact hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs' hx'
    dsimp only [χ₁, χ₂] at hs' hx'
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hbox_sub : Icc (-(δ / 2)) ((T : ℝ) + δ / 2) ×ˢ Icc (-(δ / 2)) (R + δ / 2) ⊆ U := by
    rintro ⟨s, x⟩ ⟨⟨hs1, hs2⟩, ⟨hx1, hx2⟩⟩
    apply hthick
    rw [Metric.mem_thickening_iff]
    let s' := max 0 (min (T : ℝ) s)
    let x' := max 0 (min R x)
    refine ⟨(s', x'), ⟨⟨le_max_left _ _, max_le T.2 (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le hR.le (min_le_left _ _)⟩⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, abs_lt]
      rcases le_total s 0 with h0 | h0
      · have hs' : s' = 0 := max_eq_left ((min_le_right _ _).trans h0)
        rw [hs']; constructor <;> linarith
      · rcases le_total s (T : ℝ) with hT | hT
        · have hs' : s' = s := by dsimp [s']; rw [min_eq_right hT, max_eq_right h0]
          rw [hs']; constructor <;> linarith
        · have hs' : s' = (T : ℝ) := by
            dsimp [s']; rw [min_eq_left hT]; exact max_eq_right T.2
          rw [hs']; constructor <;> linarith
    · rw [Real.dist_eq, abs_lt]
      rcases le_total x 0 with h0 | h0
      · have hx' : x' = 0 := max_eq_left ((min_le_right _ _).trans h0)
        rw [hx']; constructor <;> linarith
      · rcases le_total x R with hRx | hRx
        · have hx' : x' = x := by dsimp [x']; rw [min_eq_right hRx, max_eq_right h0]
          rw [hx']; constructor <;> linarith
        · have hx' : x' = R := by dsimp [x']; rw [min_eq_left hRx, max_eq_right hR.le]
          rw [hx']; constructor <;> linarith
  refine ⟨fun p => χ p * F p, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ U
    · exact (hχ_smooth.contDiffAt).mul hp
    · have hp' : p ∉ tsupport χ := fun h => hp (hbox_sub (hχ_tsupp h))
      have hzero : χ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hp'
      have hprod : (fun q => χ q * F q) =ᶠ[𝓝 p] 0 := by
        filter_upwards [hzero] with q hq
        simp [hq]
      exact contDiffAt_const.congr_of_eventuallyEq hprod
  · refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -(δ / 2)) (b := (T : ℝ) + δ / 2)).prod
        (isCompact_Icc (a := -(δ / 2)) (b := R + δ / 2))) ?_
    intro p hp
    have hne : χ p ≠ 0 := fun h => hp (by simp [h])
    exact hχ_tsupp (subset_tsupport χ hne)
  · intro s hs x hx
    have h1 : Ioo (-(δ / 4)) ((T : ℝ) + δ / 4) ×ˢ Ioo (-(δ / 4)) (R + δ / 4) ∈ 𝓝 (s, x) :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    filter_upwards [h1] with p hp
    have hp1 : p.1 ∈ Metric.closedBall ((T : ℝ) / 2) χ₁.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp only [χ₁]
      exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have hp2 : p.2 ∈ Metric.closedBall (R / 2) χ₂.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp only [χ₂]
      exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    simp [χ, χ₁.one_of_mem_closedBall hp1, χ₂.one_of_mem_closedBall hp2]

private lemma partialT_eq_fderiv {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 2 H) (p : ℝ × ℝ) :
    partialT H p = fderiv ℝ H p (1, 0) := by
  have hd : HasFDerivAt H (fderiv ℝ H p) p := (hH.differentiable (by norm_num) p).hasFDerivAt
  have hline : HasDerivAt (fun u : ℝ => (u, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hd.comp_hasDerivAt p.1 hline).deriv

private lemma partialX_eq_fderiv {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 2 H) (p : ℝ × ℝ) :
    partialX H p = fderiv ℝ H p (0, 1) := by
  have hd : HasFDerivAt H (fderiv ℝ H p) p := (hH.differentiable (by norm_num) p).hasFDerivAt
  have hline : HasDerivAt (fun z : ℝ => (p.1, z)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hd.comp_hasDerivAt p.2 hline).deriv

private lemma contDiff_partialT {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 2 H) :
    ContDiff ℝ 1 (partialT H) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ H p (1, 0)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1, 0) : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff).comp h1
  have heq : partialT H = fun p : ℝ × ℝ => fderiv ℝ H p (1, 0) :=
    funext (partialT_eq_fderiv hH)
  rw [heq]
  exact h2

private lemma contDiff_partialX {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 2 H) :
    ContDiff ℝ 1 (partialX H) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ H p (0, 1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (0, 1) : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff).comp h1
  have heq : partialX H = fun p : ℝ × ℝ => fderiv ℝ H p (0, 1) :=
    funext (partialX_eq_fderiv hH)
  rw [heq]
  exact h2

private lemma partialXX_eq_fderiv {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 2 H) (p : ℝ × ℝ) :
    partialXX H p = fderiv ℝ (partialX H) p (0, 1) := by
  have hX : ContDiff ℝ 1 (partialX H) := contDiff_partialX hH
  have hd : HasFDerivAt (partialX H) (fderiv ℝ (partialX H) p) p :=
    (hX.differentiable (by norm_num) p).hasFDerivAt
  have hline : HasDerivAt (fun z : ℝ => (p.1, z)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hd.comp_hasDerivAt p.2 hline).deriv

private lemma continuous_partialT {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 2 H) :
    Continuous (partialT H) := (contDiff_partialT hH).continuous

private lemma continuous_partialX {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 2 H) :
    Continuous (partialX H) := (contDiff_partialX hH).continuous

private lemma continuous_partialXX {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 2 H) :
    Continuous (partialXX H) := by
  have hX : ContDiff ℝ 1 (partialX H) := contDiff_partialX hH
  have hcont : Continuous (fun p : ℝ × ℝ => fderiv ℝ (partialX H) p (0, 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp (hX.continuous_fderiv (by norm_num))
  exact hcont.congr fun p => (partialXX_eq_fderiv hH p).symm

private lemma hasCompactSupport_partialT {H : ℝ × ℝ → ℝ} (hc : HasCompactSupport H) :
    HasCompactSupport (partialT H) := by
  refine hc.mono' ?_
  intro p hp
  by_contra hnot
  have hzero : H =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hslice : (fun u => H (u, p.2)) =ᶠ[𝓝 p.1] 0 := by
    have hc' : ContinuousAt (fun u : ℝ => (u, p.2)) p.1 := continuousAt_id.prodMk continuousAt_const
    exact hc'.eventually hzero
  have hd : partialT H p = 0 := by
    change deriv (fun u => H (u, p.2)) p.1 = 0
    rw [hslice.deriv_eq]; simp
  exact hp hd

private lemma hasCompactSupport_partialX {H : ℝ × ℝ → ℝ} (hc : HasCompactSupport H) :
    HasCompactSupport (partialX H) := by
  refine hc.mono' ?_
  intro p hp
  by_contra hnot
  have hzero : H =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hslice : (fun z => H (p.1, z)) =ᶠ[𝓝 p.2] 0 := by
    have hc' : ContinuousAt (fun z : ℝ => (p.1, z)) p.2 := continuousAt_const.prodMk continuousAt_id
    exact hc'.eventually hzero
  have hd : partialX H p = 0 := by
    change deriv (fun z => H (p.1, z)) p.2 = 0
    rw [hslice.deriv_eq]; simp
  exact hp hd

private lemma hasCompactSupport_partialXX {H : ℝ × ℝ → ℝ} (hc : HasCompactSupport H) :
    HasCompactSupport (partialXX H) := by
  have hX : HasCompactSupport (partialX H) := hasCompactSupport_partialX hc
  refine hX.mono' ?_
  intro p hp
  by_contra hnot
  have hzero : partialX H =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hslice : (fun h => partialX H (p.1, h)) =ᶠ[𝓝 p.2] 0 := by
    have hc' : ContinuousAt (fun h : ℝ => (p.1, h)) p.2 := continuousAt_const.prodMk continuousAt_id
    exact hc'.eventually hzero
  have hd : partialXX H p = 0 := by
    change deriv (fun h => partialX H (p.1, h)) p.2 = 0
    rw [hslice.deriv_eq]; simp
  exact hp hd

private lemma partialT_congr {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : F =ᶠ[𝓝 p] G) :
    partialT F p = partialT G p := by
  have hc : ContinuousAt (fun u : ℝ => (u, p.2)) p.1 := continuousAt_id.prodMk continuousAt_const
  have hslice : (fun u => F (u, p.2)) =ᶠ[𝓝 p.1] (fun u => G (u, p.2)) := hc.eventually h
  exact hslice.deriv_eq

private lemma partialX_congr {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : F =ᶠ[𝓝 p] G) :
    partialX F p = partialX G p := by
  have hc : ContinuousAt (fun z : ℝ => (p.1, z)) p.2 := continuousAt_const.prodMk continuousAt_id
  have hslice : (fun z => F (p.1, z)) =ᶠ[𝓝 p.2] (fun z => G (p.1, z)) := hc.eventually h
  exact hslice.deriv_eq

private lemma partialXX_congr {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : F =ᶠ[𝓝 p] G) :
    partialXX F p = partialXX G p := by
  have hopen : ∀ᶠ q in 𝓝 p, F =ᶠ[𝓝 q] G := h.eventually_nhds
  have hXeq : partialX F =ᶠ[𝓝 p] partialX G := by
    filter_upwards [hopen] with q hq
    exact partialX_congr hq
  have hc : ContinuousAt (fun z : ℝ => (p.1, z)) p.2 := continuousAt_const.prodMk continuousAt_id
  have hslice : (fun z => partialX F (p.1, z)) =ᶠ[𝓝 p.2] (fun z => partialX G (p.1, z)) :=
    hc.eventually hXeq
  exact hslice.deriv_eq

private lemma square_chain_rule {Ft : ℝ × ℝ → ℝ} (hFt : ContDiff ℝ 2 Ft) (s b : ℝ) :
    let Gt : ℝ × ℝ → ℝ := fun p => Ft (p.1, p.2 ^ 2)
    partialT Gt (s, b) + (1 / 2 : ℝ) * partialXX Gt (s, b) =
      partialT Ft (s, b ^ 2) + partialX Ft (s, b ^ 2) + (2 * b ^ 2) * partialXX Ft (s, b ^ 2) := by
  intro Gt
  have hT : partialT Gt (s, b) = partialT Ft (s, b ^ 2) := rfl
  have hdF (y : ℝ) : HasDerivAt (fun z => Ft (s, z)) (partialX Ft (s, y)) y := by
    have hdiff : DifferentiableAt ℝ (fun z => Ft (s, z)) y :=
      (hFt.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) y
    exact hdiff.hasDerivAt
  have hG1 (y : ℝ) : partialX Gt (s, y) = partialX Ft (s, y ^ 2) * (2 * y) := by
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    exact ((hdF (y ^ 2)).comp y hsq).deriv
  have hdFX : HasDerivAt (fun h => partialX Ft (s, h)) (partialXX Ft (s, b ^ 2)) (b ^ 2) := by
    have hX : ContDiff ℝ 1 (partialX Ft) := contDiff_partialX hFt
    have hdiff : DifferentiableAt ℝ (fun h => partialX Ft (s, h)) (b ^ 2) :=
      (hX.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) (b ^ 2)
    exact hdiff.hasDerivAt
  have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * b) b := by
    simpa using hasDerivAt_pow 2 b
  have h2y : HasDerivAt (fun z : ℝ => 2 * z) 2 b := by
    simpa using (hasDerivAt_id b).const_mul (2 : ℝ)
  have hG2 : partialXX Gt (s, b) =
      partialXX Ft (s, b ^ 2) * (2 * b) * (2 * b) + partialX Ft (s, b ^ 2) * 2 := by
    have hfun : (fun y => partialX Gt (s, y)) = fun y => partialX Ft (s, y ^ 2) * (2 * y) :=
      funext hG1
    change deriv (fun y => partialX Gt (s, y)) b = _
    rw [hfun]
    have hcomp : HasDerivAt (fun y : ℝ => partialX Ft (s, y ^ 2))
        (partialXX Ft (s, b ^ 2) * (2 * b)) b :=
      HasDerivAt.comp (h := fun z : ℝ => z ^ 2) (h₂ := fun h => partialX Ft (s, h)) b hdFX hsq
    exact (hcomp.mul h2y).deriv
  rw [hT, hG2]
  ring

private lemma hasCompactSupport_comp_sq {Ft : ℝ × ℝ → ℝ} (hc : HasCompactSupport Ft) :
    HasCompactSupport (fun p : ℝ × ℝ => Ft (p.1, p.2 ^ 2)) := by
  obtain ⟨M, hM⟩ := hc.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let B : ℝ := max (|M| + 1) (Real.sqrt (|M| + 1) + 1)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -B) (b := B) |>.prod (isCompact_Icc (a := -B) (b := B))) ?_
  intro p hp
  have hmem : (p.1, p.2 ^ 2) ∈ Metric.closedBall (0 : ℝ × ℝ) M :=
    hM (subset_tsupport Ft hp)
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hmem
  have h1 : |p.1| ≤ |M| := by simpa [Real.norm_eq_abs] using hmem.1.trans (le_abs_self M)
  have h2 : p.2 ^ 2 ≤ |M| := by
    have := hmem.2.trans (le_abs_self M)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg p.2)] using this
  have h1B : |p.1| ≤ B := h1.trans (by linarith [le_max_left (|M| + 1) (Real.sqrt (|M| + 1) + 1)])
  have h2B : |p.2| ≤ B := by
    have hsq : |p.2| ≤ Real.sqrt (|M| + 1) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    exact hsq.trans (by linarith [le_max_right (|M| + 1) (Real.sqrt (|M| + 1) + 1)])
  exact ⟨abs_le.mp h1B, abs_le.mp h2B⟩

/- Section 3: 1D integral Taylor expansion and quadratic-quartic remainder bound -/

private lemma taylor_first_time {Gt : ℝ × ℝ → ℝ} (hGt : ContDiff ℝ 2 Gt) (t₁ t₂ b : ℝ) :
    Gt (t₂, b) - Gt (t₁, b) = ∫ u in t₁..t₂, partialT Gt (u, b) := by
  have hslice : ContDiff ℝ 2 (fun u : ℝ => Gt (u, b)) :=
    hGt.comp (contDiff_id.prodMk contDiff_const)
  have hdiff : ∀ u ∈ Set.uIcc t₁ t₂, DifferentiableAt ℝ (fun u => Gt (u, b)) u := fun u _ =>
    hslice.differentiable (by norm_num) u
  have hcont : Continuous (fun u => partialT Gt (u, b)) :=
    (continuous_partialT hGt).comp (continuous_id.prodMk continuous_const)
  exact (intervalIntegral.integral_deriv_eq_sub hdiff (hcont.intervalIntegrable t₁ t₂)).symm

private lemma taylor_second_space {Gt : ℝ × ℝ → ℝ} (hGt : ContDiff ℝ 2 Gt) (t b Δ : ℝ) :
    Gt (t, b + Δ) - Gt (t, b) - partialX Gt (t, b) * Δ - (1 / 2 : ℝ) * partialXX Gt (t, b) * Δ ^ 2 =
      Δ ^ 2 * ∫ u in (0 : ℝ)..1,
        ∫ v in (0 : ℝ)..u, (partialXX Gt (t, b + v * Δ) - partialXX Gt (t, b)) := by
  let g : ℝ → ℝ := fun x => Gt (t, x)
  have hg : ContDiff ℝ 2 g := hGt.comp (contDiff_const.prodMk contDiff_id)
  have hg' : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hg'' : Continuous (deriv (deriv g)) := hg'.continuous_deriv le_rfl
  have h1 : g (b + Δ) - g b = ∫ u in (0 : ℝ)..1, deriv g (b + u * Δ) * Δ := by
    let φ : ℝ → ℝ := fun u => g (b + u * Δ)
    have hφ : ∀ u, HasDerivAt φ (deriv g (b + u * Δ) * Δ) u := fun u => by
      have ha : HasDerivAt (fun u : ℝ => b + u * Δ) Δ u := by
        simpa using ((hasDerivAt_id u).mul_const Δ).const_add b
      exact (hg.differentiable (by norm_num) (b + u * Δ)).hasDerivAt.comp u ha
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℝ φ u := fun u _ =>
      (hφ u).differentiableAt
    have hcont : Continuous (deriv φ) := by
      have heq : deriv φ = fun u => deriv g (b + u * Δ) * Δ := funext fun u => (hφ u).deriv
      rw [heq]
      exact (hg'.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
        continuous_const
    have hint := intervalIntegral.integral_deriv_eq_sub hderiv (hcont.intervalIntegrable 0 1)
    simp only [φ, one_mul, zero_mul, add_zero] at hint
    rw [← hint]
    refine intervalIntegral.integral_congr fun u _ => (hφ u).deriv
  have h2 (u : ℝ) : deriv g (b + u * Δ) - deriv g b =
      ∫ v in (0 : ℝ)..u, deriv (deriv g) (b + v * Δ) * Δ := by
    let ψ : ℝ → ℝ := fun v => deriv g (b + v * Δ)
    have hψ : ∀ v, HasDerivAt ψ (deriv (deriv g) (b + v * Δ) * Δ) v := fun v => by
      have ha : HasDerivAt (fun v : ℝ => b + v * Δ) Δ v := by
        simpa using ((hasDerivAt_id v).mul_const Δ).const_add b
      exact (hg'.differentiable (by norm_num) (b + v * Δ)).hasDerivAt.comp v ha
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) u, DifferentiableAt ℝ ψ v := fun v _ =>
      (hψ v).differentiableAt
    have hcont : Continuous (deriv ψ) := by
      have heq : deriv ψ = fun v => deriv (deriv g) (b + v * Δ) * Δ :=
        funext fun v => (hψ v).deriv
      rw [heq]
      exact (hg''.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
        continuous_const
    have hint := intervalIntegral.integral_deriv_eq_sub hderiv (hcont.intervalIntegrable 0 u)
    simp only [ψ, zero_mul, add_zero] at hint
    rw [← hint]
    refine intervalIntegral.integral_congr fun v _ => (hψ v).deriv
  have h3 (u : ℝ) : deriv g (b + u * Δ) - deriv g b - u * (deriv (deriv g) b * Δ) =
      Δ * ∫ v in (0 : ℝ)..u, (deriv (deriv g) (b + v * Δ) - deriv (deriv g) b) := by
    have hci : IntervalIntegrable (fun v => deriv (deriv g) (b + v * Δ)) volume 0 u :=
      (hg''.comp (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable 0 u
    have hcc : IntervalIntegrable (fun _ : ℝ => deriv (deriv g) b) volume 0 u :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_sub hci hcc, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [h2 u]
    have hmul : ∫ v in (0 : ℝ)..u, deriv (deriv g) (b + v * Δ) * Δ =
        (∫ v in (0 : ℝ)..u, deriv (deriv g) (b + v * Δ)) * Δ :=
      intervalIntegral.integral_mul_const _ _
    rw [hmul]
    ring
  have h4 : (∫ u in (0 : ℝ)..1, (deriv g (b + u * Δ) - deriv g b - u * (deriv (deriv g) b * Δ))) * Δ =
      g (b + Δ) - g b - deriv g b * Δ - (1 / 2 : ℝ) * deriv (deriv g) b * Δ ^ 2 := by
    have hi1 : IntervalIntegrable (fun u => deriv g (b + u * Δ)) volume 0 1 :=
      (hg'.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun _ : ℝ => deriv g b) volume 0 1 := intervalIntegrable_const
    have hi3 : IntervalIntegrable (fun u : ℝ => u * (deriv (deriv g) b * Δ)) volume 0 1 :=
      (continuous_id.mul continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2]
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
    rw [intervalIntegral.integral_mul_const]
    have huid : (∫ u in (0 : ℝ)..1, u) = 1 / 2 := by
      simp [integral_id]
    rw [huid]
    have hmul1 : (∫ u in (0 : ℝ)..1, deriv g (b + u * Δ)) * Δ = g (b + Δ) - g b := by
      rw [h1, intervalIntegral.integral_mul_const]
    nlinarith [hmul1]
  have h5 : (∫ u in (0 : ℝ)..1, (deriv g (b + u * Δ) - deriv g b - u * (deriv (deriv g) b * Δ))) * Δ =
      Δ ^ 2 * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u, (deriv (deriv g) (b + v * Δ) - deriv (deriv g) b) := by
    have hcongr : (∫ u in (0 : ℝ)..1, (deriv g (b + u * Δ) - deriv g b - u * (deriv (deriv g) b * Δ))) =
        ∫ u in (0 : ℝ)..1, Δ * ∫ v in (0 : ℝ)..u, (deriv (deriv g) (b + v * Δ) - deriv (deriv g) b) :=
      intervalIntegral.integral_congr fun u _ => h3 u
    rw [hcongr, intervalIntegral.integral_const_mul]
    ring
  change g (b + Δ) - g b - deriv g b * Δ - (1 / 2 : ℝ) * deriv (deriv g) b * Δ ^ 2 = _
  rw [← h4, h5]
  rfl

private lemma taylor_second_space_bound {Gt : ℝ × ℝ → ℝ} (hGt : ContDiff ℝ 2 Gt)
    {ε δ M : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hM : 0 ≤ M)
    (huc : ∀ t x y : ℝ, |x - y| ≤ δ → |partialXX Gt (t, x) - partialXX Gt (t, y)| ≤ ε)
    (hbdd : ∀ p : ℝ × ℝ, |partialXX Gt p| ≤ M) (t b Δ : ℝ) :
    |Gt (t, b + Δ) - Gt (t, b) - partialX Gt (t, b) * Δ -
        (1 / 2 : ℝ) * partialXX Gt (t, b) * Δ ^ 2| ≤
      (ε / 2) * Δ ^ 2 + (M / δ ^ 2) * Δ ^ 4 := by
  rw [taylor_second_space hGt t b Δ, abs_mul, abs_of_nonneg (sq_nonneg Δ)]
  have hinner (C : ℝ) (hC : 0 ≤ C)
      (hbd : ∀ v ∈ Icc (0 : ℝ) 1, |partialXX Gt (t, b + v * Δ) - partialXX Gt (t, b)| ≤ C) :
      |∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u, (partialXX Gt (t, b + v * Δ) - partialXX Gt (t, b))| ≤
        C / 2 := by
    calc |∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u, (partialXX Gt (t, b + v * Δ) - partialXX Gt (t, b))|
        ≤ ∫ u in (0 : ℝ)..1, |∫ v in (0 : ℝ)..u, (partialXX Gt (t, b + v * Δ) - partialXX Gt (t, b))| := by
          simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
            (f := fun u : ℝ => ∫ v in (0 : ℝ)..u, (partialXX Gt (t, b + v * Δ) - partialXX Gt (t, b)))
            (a := (0 : ℝ)) (b := 1) zero_le_one
      _ ≤ ∫ u in (0 : ℝ)..1, C * u := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun u hu => ?_
          · have hcont : Continuous (fun u => ∫ v in (0 : ℝ)..u,
                (partialXX Gt (t, b + v * Δ) - partialXX Gt (t, b))) :=
              intervalIntegral.continuous_primitive (fun a b =>
                ((continuous_partialXX hGt).comp (continuous_const.prodMk
                  (continuous_const.add (continuous_id.mul continuous_const))) |>.sub
                  continuous_const).intervalIntegrable a b) 0
            exact hcont.abs.intervalIntegrable 0 1
          · exact (continuous_const.mul continuous_id).intervalIntegrable 0 1
          · have hbd' : ∀ v ∈ Set.uIoc (0 : ℝ) u,
                ‖partialXX Gt (t, b + v * Δ) - partialXX Gt (t, b)‖ ≤ C := fun v hv => by
              rw [Set.uIoc_of_le hu.1] at hv
              simpa [Real.norm_eq_abs] using hbd v ⟨hv.1.le, hv.2.trans hu.2⟩
            have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd'
            rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at hle
            linarith
      _ = C / 2 := by
          rw [intervalIntegral.integral_const_mul]
          have huid : (∫ u in (0 : ℝ)..1, u) = 1 / 2 := by
            simp [integral_id]
          rw [huid]; ring
  rcases le_or_gt |Δ| δ with hle | hgt
  · have h1 := hinner ε hε fun v hv => by
      apply huc
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hv.1]
      exact (mul_le_of_le_one_left (abs_nonneg Δ) hv.2).trans hle
    have hnon : 0 ≤ (M / δ ^ 2) * Δ ^ 4 := by positivity
    nlinarith [sq_nonneg Δ]
  · have h2 := hinner (2 * M) (by linarith) fun v _ => by
      calc |partialXX Gt (t, b + v * Δ) - partialXX Gt (t, b)|
          ≤ |partialXX Gt (t, b + v * Δ)| + |partialXX Gt (t, b)| := abs_sub _ _
        _ ≤ M + M := add_le_add (hbdd _) (hbdd _)
        _ = 2 * M := by ring
    have hδ2 : δ ^ 2 ≤ Δ ^ 2 := by
      have := sq_le_sq.mpr (show |δ| ≤ |Δ| by rw [abs_of_pos hδ]; exact hgt.le)
      exact this
    have hrat : M * Δ ^ 2 ≤ (M / δ ^ 2) * Δ ^ 4 := by
      have hpos : 0 < δ ^ 2 := sq_pos_of_pos hδ
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      have : M * Δ ^ 2 * δ ^ 2 ≤ M * Δ ^ 2 * Δ ^ 2 :=
        mul_le_mul_of_nonneg_left hδ2 (mul_nonneg hM (sq_nonneg Δ))
      nlinarith
    have hnon : 0 ≤ (ε / 2) * Δ ^ 2 := by positivity
    nlinarith [sq_nonneg Δ]

/- Section 4: Brownian increment moments and independence from `past` -/

private lemma brownian_indep_past {W : Measure Paths} (hw : wiener W)
    (t₀ h : ℝ≥0) {Z : Paths → ℝ}
    (hZ : @Measurable Paths ℝ (past t₀) inferInstance Z) :
    IndepFun (fun w : Paths => w (t₀ + h) - w t₀) Z W := by
  have hind := hw.toIsPreBrownianReal.indepFun_shift t₀
  rw [IndepFun_iff_Indep] at hind ⊢
  have hleft : MeasurableSpace.comap (fun w : Paths => w (t₀ + h) - w t₀) inferInstance ≤
      MeasurableSpace.comap (fun (w : Paths) (t : ℝ≥0) => w (t₀ + t) - w t₀) inferInstance := by
    have hcomp : (fun w : Paths => w (t₀ + h) - w t₀) =
        (fun f : ℝ≥0 → ℝ => f h) ∘ (fun (w : Paths) (t : ℝ≥0) => w (t₀ + t) - w t₀) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply h).comap_le
  have hright : MeasurableSpace.comap Z inferInstance ≤
      MeasurableSpace.comap (fun (w : Paths) (t : Set.Iic t₀) => w t.val) inferInstance := by
    have hpi : MeasurableSpace.comap (fun (w : Paths) (t : Set.Iic t₀) => w t.val)
        MeasurableSpace.pi = past t₀ := by
      change MeasurableSpace.comap (fun (w : Paths) (t : Set.Iic t₀) => w t.val)
        (⨆ t : Set.Iic t₀, MeasurableSpace.comap (fun f : Set.Iic t₀ → ℝ => f t) inferInstance) = _
      rw [MeasurableSpace.comap_iSup]
      simp_rw [MeasurableSpace.comap_comp]
      rfl
    rw [hpi]
    exact hZ.comap_le
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hleft) hright

private lemma brownian_hasLaw_incr {W : Measure Paths} (hw : wiener W) (t₀ h : ℝ≥0) :
    HasLaw (fun w : Paths => w (t₀ + h) - w t₀) (gaussianReal 0 h) W := by
  simpa using (hw.toIsPreBrownianReal.shift t₀).hasLaw_eval h

private lemma brownian_incr_first_moment {W : Measure Paths} (hw : wiener W) (t₀ h : ℝ≥0) :
    ∫ w, (w (t₀ + h) - w t₀) ∂W = 0 := by
  have hlaw := brownian_hasLaw_incr hw t₀ h
  have h1 : ∫ w, (w (t₀ + h) - w t₀) ∂W = ∫ x : ℝ, x ∂gaussianReal 0 h := by
    rw [← hlaw.map_eq, integral_map (f := fun x : ℝ => x) hlaw.aemeasurable
      measurable_id.aestronglyMeasurable]
  rw [h1, integral_id_gaussianReal]

private lemma brownian_incr_second_moment {W : Measure Paths} (hw : wiener W) (t₀ h : ℝ≥0) :
    ∫ w, (w (t₀ + h) - w t₀) ^ 2 ∂W = (h : ℝ) := by
  have hlaw := brownian_hasLaw_incr hw t₀ h
  have h1 : ∫ w, (w (t₀ + h) - w t₀) ^ 2 ∂W = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 h := by
    rw [← hlaw.map_eq, integral_map (f := fun x : ℝ => x ^ 2) hlaw.aemeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable]
  rw [h1]
  have hvar := variance_id_gaussianReal (μ := 0) (v := h)
  rw [variance_eq_integral (measurable_id.aemeasurable)] at hvar
  simpa [integral_id_gaussianReal] using hvar

private def gaussFourth : ℝ := ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1

private lemma gaussFourth_nonneg : 0 ≤ gaussFourth :=
  integral_nonneg fun z => by positivity

private lemma integrable_pow_four_gauss :
    Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
  have hmem : MemLp (id : ℝ → ℝ) (4 : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal 4
  have hint := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
  refine hint.congr (Eventually.of_forall fun z => ?_)
  have h1 : ‖z‖ ^ (4 : ℝ) = z ^ 4 := by
    rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  exact h1

private lemma brownian_incr_fourth_moment {W : Measure Paths} (hw : wiener W) (t₀ h : ℝ≥0) :
    ∫ w, (w (t₀ + h) - w t₀) ^ 4 ∂W = gaussFourth * (h : ℝ) ^ 2 := by
  have hlaw := brownian_hasLaw_incr hw t₀ h
  have h1 : ∫ w, (w (t₀ + h) - w t₀) ^ 4 ∂W = ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 h := by
    rw [← hlaw.map_eq, integral_map (f := fun x : ℝ => x ^ 4) hlaw.aemeasurable
      (measurable_id.pow_const 4).aestronglyMeasurable]
  rw [h1]
  have hmap : Measure.map (fun z : ℝ => Real.sqrt (h : ℝ) * z) (gaussianReal 0 1) =
      gaussianReal 0 h := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.sq_sqrt h.2
  rw [← hmap, integral_map (f := fun x : ℝ => x ^ 4) (φ := fun z : ℝ => Real.sqrt (h : ℝ) * z)
    (continuous_const.mul continuous_id).measurable.aemeasurable
    (measurable_id.pow_const 4).aestronglyMeasurable]
  have hpow : (fun z : ℝ => (Real.sqrt (h : ℝ) * z) ^ 4) =
      fun z : ℝ => (h : ℝ) ^ 2 * z ^ 4 := by
    funext z
    have hsq : Real.sqrt (h : ℝ) ^ 2 = (h : ℝ) := Real.sq_sqrt h.2
    calc (Real.sqrt (h : ℝ) * z) ^ 4 = (Real.sqrt (h : ℝ) ^ 2) ^ 2 * z ^ 4 := by ring
      _ = (h : ℝ) ^ 2 * z ^ 4 := by rw [hsq]
  rw [hpow, integral_const_mul, mul_comm]
  rfl

private lemma brownian_incr_integrable_pow {W : Measure Paths} (hw : wiener W) (t₀ h : ℝ≥0)
    (k : ℕ) : Integrable (fun w : Paths => (w (t₀ + h) - w t₀) ^ k) W := by
  have hlaw := brownian_hasLaw_incr hw t₀ h
  have hiff := integrable_map_measure (μ := W) (f := fun w : Paths => w (t₀ + h) - w t₀)
    (g := fun x : ℝ => x ^ k) (measurable_id.pow_const k).aestronglyMeasurable hlaw.aemeasurable
  rw [hlaw.map_eq] at hiff
  refine hiff.mp ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hmem : MemLp (id : ℝ → ℝ) (k : ℝ≥0) (gaussianReal 0 h) := memLp_id_gaussianReal k
    have hint := hmem.integrable_norm_rpow (by exact_mod_cast hk) (by norm_num)
    refine hint.mono' (measurable_id.pow_const k).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    simp only [id_eq, Real.norm_eq_abs, abs_pow, ENNReal.coe_natCast, ENNReal.toReal_natCast,
      Real.rpow_natCast, le_refl]

/- Section 5: Integrability of terminal and accumulated on P = W.map squarePath -/

private lemma ae_support_squarePath {W : Measure Paths} (hw : wiener W) :
    ∀ᵐ y ∂(W.map squarePath), y 0 = 0 ∧ ∀ u : ℝ≥0, 0 ≤ y u := by
  have hmap : Continuous squarePath := continuous_id.mul continuous_id
  have hclosed : IsClosed {y : Paths | y 0 = 0 ∧ ∀ u : ℝ≥0, 0 ≤ y u} := by
    refine (isClosed_eq (continuous_eval_const (0 : ℝ≥0)) continuous_const).inter ?_
    have : {y : Paths | ∀ u : ℝ≥0, 0 ≤ y u} = ⋂ u : ℝ≥0, {y : Paths | 0 ≤ y u} := by
      ext y; simp
    change IsClosed {y : Paths | ∀ u : ℝ≥0, 0 ≤ y u}
    rw [this]
    exact isClosed_iInter fun u => isClosed_le continuous_const (continuous_eval_const u)
  rw [ae_map_iff hmap.measurable.aemeasurable hclosed.measurableSet]
  filter_upwards [hw.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw0
  exact ⟨by simp [squarePath, hw0], fun u => mul_self_nonneg (w u)⟩

private lemma integrable_terminal_and_accumulated {W : Measure Paths} (hw : wiener W)
    {T : ℝ≥0} {R : ℝ} (hR : 0 < R) (F : ℝ × ℝ → ℝ)
    {Ft : ℝ × ℝ → ℝ} (hFt : ContDiff ℝ 2 Ft) (hFt_c : HasCompactSupport Ft)
    (hFt_eq : ∀ s ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc 0 R, Ft =ᶠ[𝓝 (s, x)] F) :
    let P := W.map squarePath
    let L : ℝ × ℝ → ℝ := fun p => partialT Ft p + partialX Ft p + (2 * p.2) * partialXX Ft p
    (terminal T R F =ᵐ[P] fun y => Ft ((halt T R y : ℝ), y (halt T R y))) ∧
    (accumulated squareCoef F T R =ᵐ[P]
      fun y => ∫ u in (0 : ℝ)..(halt T R y : ℝ), L (u, y u.toNNReal)) ∧
    Integrable (terminal T R F) P ∧
    Integrable (accumulated squareCoef F T R) P := by
  intro P L
  have hmap : Continuous squarePath := continuous_id.mul continuous_id
  have hprobW : IsProbabilityMeasure W := hw.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hprobP : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map hmap.measurable.aemeasurable
  have hae := ae_support_squarePath hw
  have hterm_ae : terminal T R F =ᵐ[P] fun y => Ft ((halt T R y : ℝ), y (halt T R y)) := by
    filter_upwards [hae] with y ⟨hy0, hynon⟩
    have hleT : (halt T R y : ℝ) ≤ (T : ℝ) := by exact_mod_cast halt_le T R y
    have hyR : y (halt T R y) ≤ R := le_of_le_halt (by linarith) le_rfl
    exact (hFt_eq _ ⟨(halt T R y).2, hleT⟩ _ ⟨hynon _, hyR⟩).eq_of_nhds.symm
  have hacc_ae : accumulated squareCoef F T R =ᵐ[P]
      fun y => ∫ u in (0 : ℝ)..(halt T R y : ℝ), L (u, y u.toNNReal) := by
    filter_upwards [hae] with y ⟨hy0, hynon⟩
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (show (0 : ℝ) ≤ (halt T R y : ℝ) from (halt T R y).2)] at hu
    have huT : u ≤ (T : ℝ) := hu.2.trans (by exact_mod_cast halt_le T R y)
    have hunn : u.toNNReal ≤ halt T R y := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu.1]
      exact hu.2
    have hyR : y u.toNNReal ≤ R := le_of_le_halt (by linarith) hunn
    have hyn : 0 ≤ y u.toNNReal := hynon _
    have hnhds := hFt_eq u ⟨hu.1, huT⟩ (y u.toNNReal) ⟨hyn, hyR⟩
    have hT := partialT_congr hnhds
    have hX := partialX_congr hnhds
    have hXX := partialXX_congr hnhds
    have hsig : squareCoef (y u.toNNReal) ^ 2 / 2 = 2 * y u.toNNReal := by
      unfold squareCoef
      have hsq : Real.sqrt (y u.toNNReal) ^ 2 = y u.toNNReal := Real.sq_sqrt hyn
      nlinarith
    unfold generator
    change partialT F (u, y u.toNNReal) + partialX F (u, y u.toNNReal) +
        squareCoef (y u.toNNReal) ^ 2 / 2 * partialXX F (u, y u.toNNReal) =
      partialT Ft (u, y u.toNNReal) + partialX Ft (u, y u.toNNReal) +
        (2 * y u.toNNReal) * partialXX Ft (u, y u.toNNReal)
    rw [hT, hX, hXX, hsig]
  have hmeas_pair : Measurable (fun y : Paths => ((halt T R y : ℝ), y (halt T R y))) := by
    have h1 : Measurable (fun y : Paths => (halt T R y : ℝ)) :=
      NNReal.continuous_coe.measurable.comp (measurable_halt T R)
    have h2 : Measurable (fun y : Paths => y (halt T R y)) :=
      continuous_eval.measurable.comp (measurable_id.prodMk (measurable_halt T R))
    exact h1.prodMk h2
  have hterm_int : Integrable (terminal T R F) P := by
    obtain ⟨M, hM⟩ := hFt_c.exists_bound_of_continuous hFt.continuous
    have hint' : Integrable (fun y : Paths => Ft ((halt T R y : ℝ), y (halt T R y))) P :=
      Integrable.of_bound (hFt.continuous.measurable.comp hmeas_pair).aestronglyMeasurable M
        (Eventually.of_forall fun y => hM _)
    exact hint'.congr hterm_ae.symm
  have hL_cont : Continuous L :=
    ((continuous_partialT hFt).add (continuous_partialX hFt)).add
      ((continuous_const.mul continuous_snd).mul (continuous_partialXX hFt))
  have hL_supp : HasCompactSupport L :=
    ((hasCompactSupport_partialT hFt_c).add (hasCompactSupport_partialX hFt_c)).add
      ((hasCompactSupport_partialXX hFt_c).mul_left)
  have hacc_int : Integrable (accumulated squareCoef F T R) P := by
    obtain ⟨ML, hML⟩ := hL_supp.exists_bound_of_continuous hL_cont
    have hML0 : 0 ≤ ML := (norm_nonneg _).trans (hML (0, 0))
    have hrew (y : Paths) : (∫ u in (0 : ℝ)..(halt T R y : ℝ), L (u, y u.toNNReal)) =
        ∫ u : ℝ, (if u ∈ Ioc (0 : ℝ) (halt T R y : ℝ) then L (u, y u.toNNReal) else 0)
          ∂(volume.restrict (Ioc (0 : ℝ) (T : ℝ))) := by
      rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (halt T R y : ℝ) from (halt T R y).2)]
      have hsub : Ioc (0 : ℝ) (halt T R y : ℝ) ⊆ Ioc (0 : ℝ) (T : ℝ) :=
        Ioc_subset_Ioc_right (by exact_mod_cast halt_le T R y)
      rw [← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Ioc]
      congr 1
      ext u
      by_cases hu : u ∈ Ioc (0 : ℝ) (halt T R y : ℝ) <;> simp [hu]
    have hsm : StronglyMeasurable (fun y : Paths =>
        ∫ u in (0 : ℝ)..(halt T R y : ℝ), L (u, y u.toNNReal)) := by
      simp_rw [hrew]
      refine StronglyMeasurable.integral_prod_right ?_
      have hmeas_cond : MeasurableSet {p : Paths × ℝ | p.2 ∈ Ioc (0 : ℝ) (halt T R p.1 : ℝ)} := by
        have h1 : MeasurableSet {p : Paths × ℝ | (0 : ℝ) < p.2} :=
          measurableSet_lt measurable_const measurable_snd
        have h2 : MeasurableSet {p : Paths × ℝ | p.2 ≤ (halt T R p.1 : ℝ)} :=
          measurableSet_le measurable_snd
            ((NNReal.continuous_coe.measurable.comp (measurable_halt T R)).comp measurable_fst)
        exact h1.inter h2
      have hmeas_val : Measurable (fun p : Paths × ℝ => L (p.2, p.1 p.2.toNNReal)) := by
        have heval : Measurable (fun p : Paths × ℝ => p.1 p.2.toNNReal) :=
          continuous_eval.measurable.comp
            (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
        exact hL_cont.measurable.comp (measurable_snd.prodMk heval)
      exact (Measurable.ite hmeas_cond hmeas_val measurable_const).stronglyMeasurable
    have hint' : Integrable (fun y : Paths =>
        ∫ u in (0 : ℝ)..(halt T R y : ℝ), L (u, y u.toNNReal)) P := by
      refine Integrable.of_bound hsm.aestronglyMeasurable (ML * (T : ℝ))
        (Eventually.of_forall fun y => ?_)
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u : ℝ => L (u, y u.toNNReal)) (a := (0 : ℝ))
        (b := (halt T R y : ℝ)) (C := ML) (fun u _ => hML _)
      rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg (halt T R y))] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast halt_le T R y) hML0)
    exact hint'.congr hacc_ae.symm
  exact ⟨hterm_ae, hacc_ae, hterm_int, hacc_int⟩

/- Section 6: Discrete dyadic Itô identity and limit -/

private lemma ito_brownian_stopped {W : Measure Paths} (hw : wiener W)
    {s T : ℝ≥0} (hsT : s < T) {R : ℝ}
    {Gt : ℝ × ℝ → ℝ} (hGt : ContDiff ℝ 2 Gt) (hGt_c : HasCompactSupport Gt)
    {B : Set Paths} (hB : @MeasurableSet Paths (past s) B) :
    let τ : ℝ≥0 → Paths → ℝ≥0 := fun u w => halt u R (squarePath w)
    let LG : ℝ × ℝ → ℝ := fun p => partialT Gt p + (1 / 2 : ℝ) * partialXX Gt p
    (∫ w in B, (Gt ((τ T w : ℝ), w (τ T w)) - Gt ((τ s w : ℝ), w (τ s w))) ∂W) =
      ∫ w in B, (∫ u in (τ s w : ℝ)..(τ T w : ℝ), LG (u, w u.toNNReal)) ∂W := by
  intro τ LG
  have hprobW : IsProbabilityMeasure W := hw.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hB_borel : MeasurableSet B := past_le_borel s B hB
  have hTs_pos : (0 : ℝ) < (T : ℝ) - (s : ℝ) := by
    have : (s : ℝ) < (T : ℝ) := by exact_mod_cast hsT
    linarith
  have hTs_nn : (0 : ℝ≥0) < T - s := tsub_pos_of_lt hsT
  have hLG_cont : Continuous LG :=
    (continuous_partialT hGt).add (continuous_const.mul (continuous_partialXX hGt))
  have hLG_supp : HasCompactSupport LG :=
    (hasCompactSupport_partialT hGt_c).add ((hasCompactSupport_partialXX hGt_c).mul_left)
  obtain ⟨MG, hMG⟩ := hGt_c.exists_bound_of_continuous hGt.continuous
  obtain ⟨ML, hML⟩ := hLG_supp.exists_bound_of_continuous hLG_cont
  obtain ⟨MX, hMX⟩ := (hasCompactSupport_partialX hGt_c).exists_bound_of_continuous (continuous_partialX hGt)
  obtain ⟨MXX, hMXX⟩ := (hasCompactSupport_partialXX hGt_c).exists_bound_of_continuous (continuous_partialXX hGt)
  have hMG0 : 0 ≤ MG := (norm_nonneg _).trans (hMG (0, 0))
  have hML0 : 0 ≤ ML := (norm_nonneg _).trans (hML (0, 0))
  have hMXX0 : 0 ≤ MXX := (norm_nonneg _).trans (hMXX (0, 0))
  have hucT : UniformContinuous (partialT Gt) :=
    (hasCompactSupport_partialT hGt_c).uniformContinuous_of_continuous (continuous_partialT hGt)
  have hucXX : UniformContinuous (partialXX Gt) :=
    (hasCompactSupport_partialXX hGt_c).uniformContinuous_of_continuous (continuous_partialXX hGt)
  let N : ℕ → ℕ := fun n => 2 ^ n
  let h : ℕ → ℝ≥0 := fun n => (T - s) / (N n : ℝ≥0)
  let t : ℕ → ℕ → ℝ≥0 := fun n k => s + (k : ℝ≥0) * h n
  have h_pos (n : ℕ) : 0 < h n := div_pos hTs_nn (by positivity)
  have h_coe (n : ℕ) : ((h n : ℝ≥0) : ℝ) = ((T : ℝ) - (s : ℝ)) / (N n : ℝ) := by
    simp [h, NNReal.coe_sub hsT.le]
  have h_tendsto : Tendsto (fun n => ((h n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simp_rw [h_coe]
    have hpow : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hpow' : Tendsto (fun n : ℕ => (N n : ℝ)) atTop atTop := by
      simpa [N] using hpow
    exact tendsto_const_nhds.div_atTop hpow'
  have t_zero (n : ℕ) : t n 0 = s := by simp [t]
  have t_N (n : ℕ) : t n (N n) = T := by
    dsimp [t, h]
    have hne : (N n : ℝ≥0) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hne, add_tsub_cancel_of_le hsT.le]
  have t_succ (n k : ℕ) : t n (k + 1) = t n k + h n := by
    dsimp [t]
    push_cast
    ring
  have t_strictMono (n : ℕ) : StrictMono (t n) := by
    intro i j hij
    dsimp [t]
    have hij' : (i : ℝ≥0) < (j : ℝ≥0) := Nat.cast_lt.mpr hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right hij' (h_pos n)) s
  have t_ge_s (n k : ℕ) : s ≤ t n k := le_add_right le_rfl
  let A : ℕ → ℕ → Set Paths := fun n k => B ∩ {w : Paths | t n k < τ T w}
  have hA_past (n k : ℕ) : @MeasurableSet Paths (past (t n k)) (A n k) := by
    have h1 : @MeasurableSet Paths (past (t n k)) B := past_mono (t_ge_s n k) B hB
    have h2 : @MeasurableSet Paths (past (t n k)) {w : Paths | t n k < τ T w} :=
      measurable_squarePath_past (t n k) (measurableSet_past_lt_halt T (t n k) R)
    exact @MeasurableSet.inter _ (past (t n k)) _ _ h1 h2
  have hA_borel (n k : ℕ) : MeasurableSet (A n k) := past_le_borel (t n k) _ (hA_past n k)
  let LHS : ℕ → Paths → ℝ := fun n w =>
    ∑ k ∈ Finset.range (N n),
      (A n k).indicator (fun w => Gt ((t n (k + 1) : ℝ), w (t n (k + 1))) - Gt ((t n k : ℝ), w (t n k))) w
  let RHS : ℕ → Paths → ℝ := fun n w =>
    ∑ k ∈ Finset.range (N n),
      (A n k).indicator (fun w => LG ((t n k : ℝ), w (t n k)) * (h n : ℝ)) w
  -- Step 1: ∫ (LHS n - RHS n) → 0
  have hdiff_zero : Tendsto (fun n => ∫ w, (LHS n w - RHS n w) ∂W) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let ε : ℝ := η / (4 * ((T : ℝ) - (s : ℝ)))
    have hε : 0 < ε := div_pos hη (by linarith)
    rw [Metric.uniformContinuous_iff] at hucT hucXX
    obtain ⟨δ₁, hδ₁, hT_uc⟩ := hucT ε hε
    obtain ⟨δ₂, hδ₂, hXX_uc⟩ := hucXX ε hε
    let δ : ℝ := min δ₁ δ₂ / 2
    have hδ : 0 < δ := by positivity
    have hXX_uc_space : ∀ t0 x y : ℝ, |x - y| ≤ δ →
        |partialXX Gt (t0, x) - partialXX Gt (t0, y)| ≤ ε := fun t0 x y hxy => by
      have hdist : dist (t0, x) (t0, y) < δ₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
        dsimp only [δ] at hxy
        linarith [min_le_right δ₁ δ₂]
      simpa [Real.dist_eq] using (hXX_uc hdist).le
    have hMXX_abs : ∀ p : ℝ × ℝ, |partialXX Gt p| ≤ MXX := fun p => by
      simpa [Real.norm_eq_abs] using hMXX p
    have hbound_h : ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ((h n : ℝ≥0) : ℝ) < δ ∧
        (MXX / δ ^ 2) * gaussFourth * ((T : ℝ) - (s : ℝ)) * ((h n : ℝ≥0) : ℝ) < η / 2 := by
      have h1 : ∀ᶠ n in atTop, ((h n : ℝ≥0) : ℝ) < δ :=
        h_tendsto.eventually (gt_mem_nhds hδ)
      have h2 : ∀ᶠ n in atTop,
          (MXX / δ ^ 2) * gaussFourth * ((T : ℝ) - (s : ℝ)) * ((h n : ℝ≥0) : ℝ) < η / 2 := by
        have ht : Tendsto (fun n =>
            (MXX / δ ^ 2) * gaussFourth * ((T : ℝ) - (s : ℝ)) * ((h n : ℝ≥0) : ℝ))
            atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul h_tendsto)
        exact ht.eventually (gt_mem_nhds (by linarith))
      exact eventually_atTop.mp (h1.and h2)
    obtain ⟨N₀, hN₀⟩ := hbound_h
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨hhδ, hhη⟩ := hN₀ n hn
    rw [Real.dist_eq, sub_zero]
    -- Decompose LHS n - RHS n step by step
    let term : ℕ → Paths → ℝ := fun k w =>
      (A n k).indicator (fun w =>
        Gt ((t n (k + 1) : ℝ), w (t n (k + 1))) - Gt ((t n k : ℝ), w (t n k)) -
        LG ((t n k : ℝ), w (t n k)) * (h n : ℝ)) w
    have hsum_eq : (fun w => LHS n w - RHS n w) = fun w => ∑ k ∈ Finset.range (N n), term k w := by
      funext w
      dsimp [LHS, RHS, term]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hwA : w ∈ A n k <;> simp [hwA]
    have hterm_int (k : ℕ) : Integrable (term k) W := by
      have hcont : Continuous (fun w : Paths =>
          Gt ((t n (k + 1) : ℝ), w (t n (k + 1))) - Gt ((t n k : ℝ), w (t n k)) -
          LG ((t n k : ℝ), w (t n k)) * (h n : ℝ)) :=
        ((hGt.continuous.comp (continuous_const.prodMk (continuous_eval_const _))).sub
          (hGt.continuous.comp (continuous_const.prodMk (continuous_eval_const _)))).sub
          ((hLG_cont.comp (continuous_const.prodMk (continuous_eval_const _))).mul continuous_const)
      refine (Integrable.of_bound hcont.measurable.aestronglyMeasurable
        (2 * MG + ML * (h n : ℝ)) (Eventually.of_forall fun w => ?_)).indicator (hA_borel n k)
      have h1 := hGt.continuous
      calc ‖Gt ((t n (k + 1) : ℝ), w (t n (k + 1))) - Gt ((t n k : ℝ), w (t n k)) -
              LG ((t n k : ℝ), w (t n k)) * (h n : ℝ)‖
          ≤ ‖Gt ((t n (k + 1) : ℝ), w (t n (k + 1))) - Gt ((t n k : ℝ), w (t n k))‖ +
              ‖LG ((t n k : ℝ), w (t n k)) * (h n : ℝ)‖ := norm_sub_le _ _
        _ ≤ (‖Gt ((t n (k + 1) : ℝ), w (t n (k + 1)))‖ + ‖Gt ((t n k : ℝ), w (t n k))‖) +
              ‖LG ((t n k : ℝ), w (t n k))‖ * (h n : ℝ) := by
            have hnorm_h : ‖(h n : ℝ)‖ = (h n : ℝ) := by
              rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg (h n))]
            rw [norm_mul, hnorm_h]
            exact add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ (MG + MG) + ML * (h n : ℝ) :=
            add_le_add (add_le_add (hMG _) (hMG _)) (mul_le_mul_of_nonneg_right (hML _) (h n).2)
        _ = 2 * MG + ML * (h n : ℝ) := by ring
    have hstep_bound (k : ℕ) : |∫ w, term k w ∂W| ≤
        2 * ε * (h n : ℝ) + (MXX / δ ^ 2) * gaussFourth * (h n : ℝ) ^ 2 := by
      let Δ : Paths → ℝ := fun w => w (t n (k + 1)) - w (t n k)
      let Z₁ : Paths → ℝ := (A n k).indicator (fun w => partialX Gt ((t n (k + 1) : ℝ), w (t n k)))
      let Z₂ : Paths → ℝ := (A n k).indicator (fun w =>
        (1 / 2 : ℝ) * partialXX Gt ((t n (k + 1) : ℝ), w (t n k)))
      let E_time : Paths → ℝ := (A n k).indicator (fun w =>
        (Gt ((t n (k + 1) : ℝ), w (t n k)) - Gt ((t n k : ℝ), w (t n k))) -
        partialT Gt ((t n k : ℝ), w (t n k)) * (h n : ℝ))
      let E_shift : Paths → ℝ := (A n k).indicator (fun w =>
        (1 / 2 : ℝ) * (partialXX Gt ((t n (k + 1) : ℝ), w (t n k)) -
          partialXX Gt ((t n k : ℝ), w (t n k))) * (h n : ℝ))
      let E_rem : Paths → ℝ := (A n k).indicator (fun w =>
        Gt ((t n (k + 1) : ℝ), w (t n (k + 1))) - Gt ((t n (k + 1) : ℝ), w (t n k)) -
        partialX Gt ((t n (k + 1) : ℝ), w (t n k)) * Δ w -
        (1 / 2 : ℝ) * partialXX Gt ((t n (k + 1) : ℝ), w (t n k)) * (Δ w) ^ 2)
      let M₁ : Paths → ℝ := fun w => Z₁ w * Δ w
      let M₂ : Paths → ℝ := fun w => Z₂ w * ((Δ w) ^ 2 - (h n : ℝ))
      have hdecomp : term k = fun w => E_time w + E_shift w + E_rem w + M₁ w + M₂ w := by
        funext w
        by_cases hwA : w ∈ A n k
        · simp only [term, E_time, E_shift, E_rem, M₁, M₂, Z₁, Z₂, LG, Δ,
            indicator_of_mem hwA]
          ring
        · simp [term, E_time, E_shift, E_rem, M₁, M₂, Z₁, Z₂, indicator_of_notMem hwA]
      -- Past measurability of Z₁ and Z₂
      have hZ₁_past : @Measurable Paths ℝ (past (t n k)) inferInstance Z₁ :=
        (((continuous_partialX hGt).measurable.comp
          (measurable_const.prodMk (measurable_eval_past le_rfl)))).indicator (hA_past n k)
      have hZ₂_past : @Measurable Paths ℝ (past (t n k)) inferInstance Z₂ :=
        (measurable_const.mul ((continuous_partialXX hGt).measurable.comp
          (measurable_const.prodMk (measurable_eval_past le_rfl)))).indicator (hA_past n k)
      have hZ₁_meas : Measurable Z₁ := hZ₁_past.mono (past_le_borel _) le_rfl
      have hZ₂_meas : Measurable Z₂ := hZ₂_past.mono (past_le_borel _) le_rfl
      have hΔ_eq : Δ = fun w : Paths => w (t n k + h n) - w (t n k) := by
        funext w; simp [Δ, t_succ]
      have hΔ_meas : Measurable Δ :=
        (continuous_eval_const _).measurable.sub (continuous_eval_const _).measurable
      have hind₁ : IndepFun Z₁ Δ W := by
        rw [hΔ_eq]
        exact (brownian_indep_past hw (t n k) (h n) hZ₁_past).symm
      have hind₂ : IndepFun Z₂ (fun w => (Δ w) ^ 2) W := by
        rw [hΔ_eq]
        have := (brownian_indep_past hw (t n k) (h n) hZ₂_past).symm
        exact this.comp measurable_id (measurable_id.pow_const 2)
      -- Integrability and zero expectation of M₁ and M₂
      have hM₁_int : Integrable M₁ W := by
        have hΔ1 : Integrable Δ W := by
          rw [hΔ_eq]; simpa using brownian_incr_integrable_pow hw (t n k) (h n) 1
        refine (hΔ1.norm.const_mul MX).mono' (hZ₁_meas.mul hΔ_meas).aestronglyMeasurable
          (Eventually.of_forall fun w => ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        by_cases hwA : w ∈ A n k
        · simp only [Z₁, indicator_of_mem hwA]; exact hMX _
        · simp only [Z₁, indicator_of_notMem hwA, norm_zero]
          exact (norm_nonneg _).trans (hMX (0, 0))
      have hM₁_zero : ∫ w, M₁ w ∂W = 0 := by
        change ∫ w, Z₁ w * Δ w ∂W = 0
        rw [hind₁.integral_fun_mul_eq_mul_integral hZ₁_meas.aestronglyMeasurable hΔ_meas.aestronglyMeasurable]
        rw [hΔ_eq, brownian_incr_first_moment hw (t n k) (h n), mul_zero]
      have hZ₂_int : Integrable Z₂ W :=
        Integrable.of_bound hZ₂_meas.aestronglyMeasurable ((1 / 2 : ℝ) * MXX)
          (Eventually.of_forall fun w => by
            by_cases hwA : w ∈ A n k
            · simp only [Z₂, indicator_of_mem hwA, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
              exact mul_le_mul_of_nonneg_left (hMXX _) (by positivity)
            · simp only [Z₂, indicator_of_notMem hwA, norm_zero]; positivity)
      have hZ₂Δ2_int : Integrable (fun w => Z₂ w * (Δ w) ^ 2) W := by
        have hΔ2 : Integrable (fun w => (Δ w) ^ 2) W := by
          rw [hΔ_eq]; exact brownian_incr_integrable_pow hw (t n k) (h n) 2
        refine (hΔ2.norm.const_mul ((1 / 2 : ℝ) * MXX)).mono'
          (hZ₂_meas.mul (hΔ_meas.pow_const 2)).aestronglyMeasurable
          (Eventually.of_forall fun w => ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        by_cases hwA : w ∈ A n k
        · simp only [Z₂, indicator_of_mem hwA, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
          exact mul_le_mul_of_nonneg_left (hMXX _) (by positivity)
        · simp only [Z₂, indicator_of_notMem hwA, norm_zero]; positivity
      have hM₂_int : Integrable M₂ W := by
        have hsub : M₂ = fun w => Z₂ w * (Δ w) ^ 2 - Z₂ w * (h n : ℝ) := by
          funext w; dsimp [M₂]; ring
        rw [hsub]
        exact hZ₂Δ2_int.sub (hZ₂_int.mul_const _)
      have hM₂_zero : ∫ w, M₂ w ∂W = 0 := by
        have hsub : M₂ = fun w => Z₂ w * (Δ w) ^ 2 - Z₂ w * (h n : ℝ) := by
          funext w; dsimp [M₂]; ring
        rw [hsub, integral_sub hZ₂Δ2_int (hZ₂_int.mul_const _), integral_mul_const]
        rw [hind₂.integral_fun_mul_eq_mul_integral hZ₂_meas.aestronglyMeasurable
          (hΔ_meas.pow_const 2).aestronglyMeasurable]
        rw [hΔ_eq, brownian_incr_second_moment hw (t n k) (h n), sub_self]
      -- Deterministic bounds on E_time and E_shift
      have hEt_bd (w : Paths) : ‖E_time w‖ ≤ ε * (h n : ℝ) := by
        by_cases hwA : w ∈ A n k
        · simp only [E_time, indicator_of_mem hwA, Real.norm_eq_abs]
          rw [taylor_first_time hGt (t n k : ℝ) (t n (k + 1) : ℝ) (w (t n k))]
          have hsub_t : (t n (k + 1) : ℝ) - (t n k : ℝ) = (h n : ℝ) := by
            rw [t_succ]; push_cast; ring
          have hle_t : (t n k : ℝ) ≤ (t n (k + 1) : ℝ) := by
            rw [t_succ]; push_cast; linarith [(h n).2]
          have hci : IntervalIntegrable (fun u => partialT Gt (u, w (t n k))) volume
              (t n k : ℝ) (t n (k + 1) : ℝ) :=
            ((continuous_partialT hGt).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
          have hrew : (∫ u in (t n k : ℝ)..(t n (k + 1) : ℝ), partialT Gt (u, w (t n k))) -
              partialT Gt ((t n k : ℝ), w (t n k)) * (h n : ℝ) =
              ∫ u in (t n k : ℝ)..(t n (k + 1) : ℝ),
                (partialT Gt (u, w (t n k)) - partialT Gt ((t n k : ℝ), w (t n k))) := by
            rw [intervalIntegral.integral_sub hci intervalIntegrable_const,
              intervalIntegral.integral_const, smul_eq_mul, hsub_t, mul_comm]
          rw [hrew]
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun u : ℝ => partialT Gt (u, w (t n k)) - partialT Gt ((t n k : ℝ), w (t n k)))
            (C := ε) (fun u hu => by
            rw [Set.uIoc_of_le hle_t] at hu
            have hdist : dist (u, w (t n k)) ((t n k : ℝ), w (t n k)) < δ₁ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
                abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
              have : u - (t n k : ℝ) ≤ (h n : ℝ) := by linarith [hu.2, hsub_t]
              have hδ1 : δ < δ₁ := by dsimp only [δ]; linarith [min_le_left δ₁ δ₂]
              linarith
            simpa [Real.norm_eq_abs, Real.dist_eq] using (hT_uc hdist).le)
          rw [Real.norm_eq_abs, hsub_t, abs_of_nonneg (NNReal.coe_nonneg (h n))] at hbd
          exact hbd
        · simp only [E_time, indicator_of_notMem hwA, norm_zero]
          exact mul_nonneg hε.le (h n).2
      have hEs_bd (w : Paths) : ‖E_shift w‖ ≤ (ε / 2) * (h n : ℝ) := by
        by_cases hwA : w ∈ A n k
        · simp only [E_shift, indicator_of_mem hwA, Real.norm_eq_abs, abs_mul]
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (NNReal.coe_nonneg (h n))]
          have hdist : dist ((t n (k + 1) : ℝ), w (t n k)) ((t n k : ℝ), w (t n k)) < δ₂ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
            have hsub_t : (t n (k + 1) : ℝ) - (t n k : ℝ) = (h n : ℝ) := by
              rw [t_succ]; push_cast; ring
            rw [hsub_t, abs_of_nonneg (NNReal.coe_nonneg (h n))]
            have hδ2 : δ < δ₂ := by dsimp only [δ]; linarith [min_le_right δ₁ δ₂]
            linarith
          have hle : |partialXX Gt ((t n (k + 1) : ℝ), w (t n k)) -
              partialXX Gt ((t n k : ℝ), w (t n k))| ≤ ε := by
            simpa [Real.dist_eq] using (hXX_uc hdist).le
          have hnon : (0 : ℝ) ≤ (h n : ℝ) := (h n).2
          nlinarith
        · simp only [E_shift, indicator_of_notMem hwA, norm_zero]
          exact mul_nonneg (by positivity) (h n).2
      have hEr_bd (w : Paths) : ‖E_rem w‖ ≤ (ε / 2) * (Δ w) ^ 2 + (MXX / δ ^ 2) * (Δ w) ^ 4 := by
        by_cases hwA : w ∈ A n k
        · simp only [E_rem, indicator_of_mem hwA, Real.norm_eq_abs]
          have heq_w : w (t n (k + 1)) = w (t n k) + Δ w := by dsimp [Δ]; ring
          rw [heq_w]
          exact taylor_second_space_bound hGt hε.le hδ hMXX0 hXX_uc_space hMXX_abs
            (t n (k + 1) : ℝ) (w (t n k)) (Δ w)
        · simp only [E_rem, indicator_of_notMem hwA, norm_zero]
          positivity
      -- Integrability of E_time, E_shift, E_rem
      have hEt_int : Integrable E_time W := by
        have hcont : Continuous (fun w : Paths =>
            (Gt ((t n (k + 1) : ℝ), w (t n k)) - Gt ((t n k : ℝ), w (t n k))) -
            partialT Gt ((t n k : ℝ), w (t n k)) * (h n : ℝ)) :=
          ((hGt.continuous.comp (continuous_const.prodMk (continuous_eval_const _))).sub
            (hGt.continuous.comp (continuous_const.prodMk (continuous_eval_const _)))).sub
            (((continuous_partialT hGt).comp (continuous_const.prodMk (continuous_eval_const _))).mul
              continuous_const)
        exact Integrable.of_bound (hcont.measurable.indicator (hA_borel n k)).aestronglyMeasurable
          (ε * (h n : ℝ)) (Eventually.of_forall hEt_bd)
      have hEs_int : Integrable E_shift W := by
        have hcont : Continuous (fun w : Paths =>
            (1 / 2 : ℝ) * (partialXX Gt ((t n (k + 1) : ℝ), w (t n k)) -
              partialXX Gt ((t n k : ℝ), w (t n k))) * (h n : ℝ)) :=
          (continuous_const.mul (((continuous_partialXX hGt).comp
            (continuous_const.prodMk (continuous_eval_const _))).sub
            ((continuous_partialXX hGt).comp
              (continuous_const.prodMk (continuous_eval_const _))))).mul continuous_const
        exact Integrable.of_bound (hcont.measurable.indicator (hA_borel n k)).aestronglyMeasurable
          ((ε / 2) * (h n : ℝ)) (Eventually.of_forall hEs_bd)
      have hEr_int : Integrable E_rem W := by
        have hdom : Integrable (fun w => (ε / 2) * (Δ w) ^ 2 + (MXX / δ ^ 2) * (Δ w) ^ 4) W := by
          rw [hΔ_eq]
          exact ((brownian_incr_integrable_pow hw (t n k) (h n) 2).const_mul _).add
            ((brownian_incr_integrable_pow hw (t n k) (h n) 4).const_mul _)
        have hcont : Continuous (fun w : Paths =>
            Gt ((t n (k + 1) : ℝ), w (t n (k + 1))) - Gt ((t n (k + 1) : ℝ), w (t n k)) -
            partialX Gt ((t n (k + 1) : ℝ), w (t n k)) * Δ w -
            (1 / 2 : ℝ) * partialXX Gt ((t n (k + 1) : ℝ), w (t n k)) * (Δ w) ^ 2) :=
          (((hGt.continuous.comp (continuous_const.prodMk (continuous_eval_const _))).sub
            (hGt.continuous.comp (continuous_const.prodMk (continuous_eval_const _)))).sub
            (((continuous_partialX hGt).comp (continuous_const.prodMk (continuous_eval_const _))).mul
              ((continuous_eval_const _).sub (continuous_eval_const _)))).sub
            ((continuous_const.mul ((continuous_partialXX hGt).comp
              (continuous_const.prodMk (continuous_eval_const _)))).mul
              (((continuous_eval_const _).sub (continuous_eval_const _)).pow 2))
        exact hdom.mono' (hcont.measurable.indicator (hA_borel n k)).aestronglyMeasurable
          (Eventually.of_forall hEr_bd)
      -- Combine the 5 integrals
      have hInt_decomp : ∫ w, term k w ∂W =
          ∫ w, E_time w ∂W + ∫ w, E_shift w ∂W + ∫ w, E_rem w ∂W := by
        rw [hdecomp]
        have h1 : Integrable (fun w => E_time w + E_shift w) W := hEt_int.add hEs_int
        have h2 : Integrable (fun w => E_time w + E_shift w + E_rem w) W := h1.add hEr_int
        have h3 : Integrable (fun w => E_time w + E_shift w + E_rem w + M₁ w) W := h2.add hM₁_int
        rw [integral_add h3 hM₂_int, integral_add h2 hM₁_int, integral_add h1 hEr_int,
          integral_add hEt_int hEs_int, hM₁_zero, hM₂_zero, add_zero, add_zero]
      rw [hInt_decomp]
      have hI1 : |∫ w, E_time w ∂W| ≤ ε * (h n : ℝ) := by
        calc |∫ w, E_time w ∂W| ≤ ∫ w, ‖E_time w‖ ∂W := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm E_time
          _ ≤ ∫ _, (ε * (h n : ℝ)) ∂W :=
              integral_mono hEt_int.norm (integrable_const _) hEt_bd
          _ = ε * (h n : ℝ) := by simp
      have hI2 : |∫ w, E_shift w ∂W| ≤ (ε / 2) * (h n : ℝ) := by
        calc |∫ w, E_shift w ∂W| ≤ ∫ w, ‖E_shift w‖ ∂W := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm E_shift
          _ ≤ ∫ _, ((ε / 2) * (h n : ℝ)) ∂W :=
              integral_mono hEs_int.norm (integrable_const _) hEs_bd
          _ = (ε / 2) * (h n : ℝ) := by simp
      have hI3 : |∫ w, E_rem w ∂W| ≤ (ε / 2) * (h n : ℝ) + (MXX / δ ^ 2) * gaussFourth * (h n : ℝ) ^ 2 := by
        have hdom_int : Integrable (fun w => (ε / 2) * (Δ w) ^ 2 + (MXX / δ ^ 2) * (Δ w) ^ 4) W := by
          rw [hΔ_eq]
          exact ((brownian_incr_integrable_pow hw (t n k) (h n) 2).const_mul _).add
            ((brownian_incr_integrable_pow hw (t n k) (h n) 4).const_mul _)
        calc |∫ w, E_rem w ∂W| ≤ ∫ w, ‖E_rem w‖ ∂W := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm E_rem
          _ ≤ ∫ w, ((ε / 2) * (Δ w) ^ 2 + (MXX / δ ^ 2) * (Δ w) ^ 4) ∂W :=
              integral_mono hEr_int.norm hdom_int hEr_bd
          _ = (ε / 2) * (∫ w, (Δ w) ^ 2 ∂W) + (MXX / δ ^ 2) * (∫ w, (Δ w) ^ 4 ∂W) := by
              rw [integral_add, integral_const_mul, integral_const_mul]
              · rw [hΔ_eq]; exact (brownian_incr_integrable_pow hw (t n k) (h n) 2).const_mul _
              · rw [hΔ_eq]; exact (brownian_incr_integrable_pow hw (t n k) (h n) 4).const_mul _
          _ = (ε / 2) * (h n : ℝ) + (MXX / δ ^ 2) * gaussFourth * (h n : ℝ) ^ 2 := by
              rw [hΔ_eq, brownian_incr_second_moment hw (t n k) (h n),
                brownian_incr_fourth_moment hw (t n k) (h n)]
              ring
      calc |∫ w, E_time w ∂W + ∫ w, E_shift w ∂W + ∫ w, E_rem w ∂W|
          ≤ |∫ w, E_time w ∂W + ∫ w, E_shift w ∂W| + |∫ w, E_rem w ∂W| := abs_add_le _ _
        _ ≤ |∫ w, E_time w ∂W| + |∫ w, E_shift w ∂W| + |∫ w, E_rem w ∂W| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ ε * (h n : ℝ) + (ε / 2) * (h n : ℝ) +
              ((ε / 2) * (h n : ℝ) + (MXX / δ ^ 2) * gaussFourth * (h n : ℝ) ^ 2) :=
            add_le_add (add_le_add hI1 hI2) hI3
        _ = 2 * ε * (h n : ℝ) + (MXX / δ ^ 2) * gaussFourth * (h n : ℝ) ^ 2 := by ring
    rw [hsum_eq, integral_finsetSum _ (fun k _ => hterm_int k)]
    have hsum_bd : |∑ k ∈ Finset.range (N n), ∫ w, term k w ∂W| ≤
        (N n : ℝ) * (2 * ε * (h n : ℝ) + (MXX / δ ^ 2) * gaussFourth * (h n : ℝ) ^ 2) := by
      calc |∑ k ∈ Finset.range (N n), ∫ w, term k w ∂W|
          ≤ ∑ k ∈ Finset.range (N n), |∫ w, term k w ∂W| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range (N n),
              (2 * ε * (h n : ℝ) + (MXX / δ ^ 2) * gaussFourth * (h n : ℝ) ^ 2) :=
            Finset.sum_le_sum fun k _ => hstep_bound k
        _ = (N n : ℝ) * (2 * ε * (h n : ℝ) + (MXX / δ ^ 2) * gaussFourth * (h n : ℝ) ^ 2) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hNh : (N n : ℝ) * ((h n : ℝ≥0) : ℝ) = (T : ℝ) - (s : ℝ) := by
      rw [h_coe]
      have hNne : (N n : ℝ) ≠ 0 := by positivity
      exact mul_div_cancel₀ _ hNne
    have hsimp : (N n : ℝ) * (2 * ε * (h n : ℝ) + (MXX / δ ^ 2) * gaussFourth * (h n : ℝ) ^ 2) =
        η / 2 + (MXX / δ ^ 2) * gaussFourth * ((T : ℝ) - (s : ℝ)) * ((h n : ℝ≥0) : ℝ) := by
      have h1 : (N n : ℝ) * (2 * ε * (h n : ℝ)) = 2 * ε * ((N n : ℝ) * (h n : ℝ)) := by ring
      have h2 : (N n : ℝ) * ((MXX / δ ^ 2) * gaussFourth * (h n : ℝ) ^ 2) =
          (MXX / δ ^ 2) * gaussFourth * ((N n : ℝ) * (h n : ℝ)) * (h n : ℝ) := by ring
      rw [mul_add, h1, h2, hNh]
      have hε2 : 2 * ε * ((T : ℝ) - (s : ℝ)) = η / 2 := by
        dsimp [ε]
        field_simp [hTs_pos.ne']
        ring
      rw [hε2]
    linarith
  -- Step 2: Limit of ∫ LHS n via telescoping + DCT
  have hLHS_lim : Tendsto (fun n => ∫ w, LHS n w ∂W) atTop
      (𝓝 (∫ w in B, (Gt ((τ T w : ℝ), w (τ T w)) - Gt ((τ s w : ℝ), w (τ s w))) ∂W)) := by
    rw [← integral_indicator hB_borel]
    have hLHS_tele (n : ℕ) (w : Paths) :
        LHS n w =
          if w ∈ B ∧ s < τ T w then
            let m := ((Finset.range (N n)).filter (fun k => t n k < τ T w)).card
            Gt ((t n m : ℝ), w (t n m)) - Gt ((s : ℝ), w s)
          else 0 := by
      by_cases hwB : w ∈ B
      · by_cases hst : s < τ T w
        · simp only [hwB, hst, and_self, ↓reduceIte]
          let S := (Finset.range (N n)).filter (fun k => t n k < τ T w)
          have hS_eq : S = Finset.range S.card := by
            have hdown : ∀ a b, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb => by
              simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
              exact ⟨lt_of_le_of_lt hab hb.1, (t_strictMono n).monotone hab |>.trans_lt hb.2⟩
            have hle : ∀ x ∈ S, x < S.card := by
              intro x hx
              have hsub : Finset.range (x + 1) ⊆ S := fun y hy =>
                hdown y x (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)) hx
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_range] at hcard
              omega
            exact Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_range.mpr (hle x hx))
              (by rw [Finset.card_range])
          have hsum_filter : LHS n w = ∑ k ∈ S,
              (Gt ((t n (k + 1) : ℝ), w (t n (k + 1))) - Gt ((t n k : ℝ), w (t n k))) := by
            dsimp [LHS]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : t n k < τ T w
            · simp [A, hwB, hk]
            · simp [A, hwB, hk]
          rw [hsum_filter, hS_eq, Finset.sum_range_sub (fun k => Gt ((t n k : ℝ), w (t n k))),
            t_zero]
        · simp only [hwB, hst, and_false, ↓reduceIte]
          dsimp [LHS]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hnot : ¬ (t n k < τ T w) := fun hk => hst ((t_ge_s n k).trans_lt hk)
          simp [A, hnot]
      · simp only [hwB, false_and, ↓reduceIte]
        dsimp [LHS]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [A, hwB]
    have hLHS_meas (n : ℕ) : AEStronglyMeasurable (LHS n) W := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
      have hcont : Continuous (fun w : Paths =>
          Gt ((t n (k + 1) : ℝ), w (t n (k + 1))) - Gt ((t n k : ℝ), w (t n k))) :=
        (hGt.continuous.comp (continuous_const.prodMk (continuous_eval_const _))).sub
          (hGt.continuous.comp (continuous_const.prodMk (continuous_eval_const _)))
      exact (hcont.measurable.indicator (hA_borel n k)).aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * MG) hLHS_meas
      (integrable_const _) (fun n => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
    · rw [hLHS_tele n w]
      split_ifs
      · calc ‖Gt ((t n _ : ℝ), w (t n _)) - Gt ((s : ℝ), w s)‖
            ≤ ‖Gt ((t n _ : ℝ), w (t n _))‖ + ‖Gt ((s : ℝ), w s)‖ := norm_sub_le _ _
          _ ≤ MG + MG := add_le_add (hMG _) (hMG _)
          _ = 2 * MG := by ring
      · rw [norm_zero]; linarith
    · by_cases hwB : w ∈ B
      · by_cases hst : s < τ T w
        · have hτs : τ s w = s := by
            dsimp [τ]; rw [halt_min hsT.le, min_eq_left hst.le]
          rw [indicator_of_mem hwB, hτs]
          let m : ℕ → ℕ := fun n => ((Finset.range (N n)).filter (fun k => t n k < τ T w)).card
          have hm_tendsto : Tendsto (fun n => t n (m n)) atTop (𝓝 (τ T w)) := by
            have hle_and_ge (n : ℕ) : τ T w ≤ t n (m n) ∧ t n (m n) ≤ τ T w + h n := by
              let S := (Finset.range (N n)).filter (fun k => t n k < τ T w)
              have hS_eq : S = Finset.range (m n) := by
                have hdown : ∀ a b, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb => by
                  simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
                  exact ⟨lt_of_le_of_lt hab hb.1, (t_strictMono n).monotone hab |>.trans_lt hb.2⟩
                have hle : ∀ x ∈ S, x < m n := fun x hx => by
                  have hsub : Finset.range (x + 1) ⊆ S := fun y hy =>
                    hdown y x (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)) hx
                  have hcard : (Finset.range (x + 1)).card ≤ m n := Finset.card_le_card hsub
                  rw [Finset.card_range] at hcard
                  omega
                exact Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_range.mpr (hle x hx))
                  (by rw [Finset.card_range])
              have h0mem : 0 ∈ S := by
                simp only [S, Finset.mem_filter, Finset.mem_range]
                exact ⟨by positivity, by rwa [t_zero]⟩
              have hm_pos : 0 < m n := Finset.card_pos.mpr ⟨0, h0mem⟩
              have hm_le : m n ≤ N n := by
                simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.range (N n)))
              have hpred_mem : m n - 1 ∈ S := by
                rw [hS_eq, Finset.mem_range]; omega
              have hpred_lt : t n (m n - 1) < τ T w := (Finset.mem_filter.mp hpred_mem).2
              have hge : τ T w ≤ t n (m n) := by
                rcases eq_or_lt_of_le hm_le with heq | hlt
                · rw [heq, t_N]; exact halt_le T R (squarePath w)
                · by_contra! hlt'
                  have : m n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hlt'⟩
                  rw [hS_eq, Finset.mem_range] at this
                  exact lt_irrefl _ this
              have hle : t n (m n) ≤ τ T w + h n := by
                have h1 : m n = (m n - 1) + 1 := by omega
                rw [h1, t_succ]
                exact add_le_add_left hpred_lt.le (h n)
              exact ⟨hge, hle⟩
            rw [← NNReal.tendsto_coe]
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa using tendsto_const_nhds.add h_tendsto)
              (fun n => by exact_mod_cast (hle_and_ge n).1)
              (fun n => by exact_mod_cast (hle_and_ge n).2)
          have hlim : Tendsto (fun n => Gt ((t n (m n) : ℝ), w (t n (m n))) - Gt ((s : ℝ), w s))
              atTop (𝓝 (Gt ((τ T w : ℝ), w (τ T w)) - Gt ((s : ℝ), w s))) := by
            have hc1 : Tendsto (fun n => (t n (m n) : ℝ)) atTop (𝓝 (τ T w : ℝ)) :=
              NNReal.tendsto_coe.mpr hm_tendsto
            have hc2 : Tendsto (fun n => w (t n (m n))) atTop (𝓝 (w (τ T w))) :=
              w.continuous.continuousAt.tendsto.comp hm_tendsto
            exact ((hGt.continuous.continuousAt.tendsto.comp (hc1.prodMk_nhds hc2)).sub tendsto_const_nhds)
          refine hlim.congr fun n => ?_
          rw [hLHS_tele n w]
          simp [hwB, hst, m]
        · have hτs : τ s w = τ T w := by
            dsimp [τ]; rw [halt_min hsT.le, min_eq_right (le_of_not_gt hst)]
          rw [indicator_of_mem hwB, hτs, sub_self]
          have h0 : (fun n => LHS n w) = fun _ => 0 := funext fun n => by
            rw [hLHS_tele n w]; simp [hwB, hst]
          rw [h0]
          exact tendsto_const_nhds
      · rw [indicator_of_notMem hwB]
        have h0 : (fun n => LHS n w) = fun _ => 0 := funext fun n => by
          rw [hLHS_tele n w]; simp [hwB]
        rw [h0]
        exact tendsto_const_nhds
  -- Step 3: Limit of ∫ RHS n via Riemann sum DCT
  have hRHS_lim : Tendsto (fun n => ∫ w, RHS n w ∂W) atTop
      (𝓝 (∫ w in B, (∫ u in (τ s w : ℝ)..(τ T w : ℝ), LG (u, w u.toNNReal)) ∂W)) := by
    rw [← integral_indicator hB_borel]
    have hRHS_meas (n : ℕ) : AEStronglyMeasurable (RHS n) W := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
      have hcont : Continuous (fun w : Paths => LG ((t n k : ℝ), w (t n k)) * (h n : ℝ)) :=
        (hLG_cont.comp (continuous_const.prodMk (continuous_eval_const _))).mul continuous_const
      exact (hcont.measurable.indicator (hA_borel n k)).aestronglyMeasurable
    have hRHS_bd (n : ℕ) (w : Paths) : ‖RHS n w‖ ≤ ML * ((T : ℝ) - (s : ℝ)) := by
      calc ‖RHS n w‖
          ≤ ∑ k ∈ Finset.range (N n),
              ‖(A n k).indicator (fun w => LG ((t n k : ℝ), w (t n k)) * (h n : ℝ)) w‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (N n), ML * (h n : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hwA : w ∈ A n k
            · have hnorm_h : ‖(h n : ℝ)‖ = (h n : ℝ) := by
                rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg (h n))]
              rw [indicator_of_mem hwA, norm_mul, hnorm_h]
              exact mul_le_mul_of_nonneg_right (hML _) (h n).2
            · simp only [indicator_of_notMem hwA, norm_zero]
              exact mul_nonneg hML0 (h n).2
        _ = (N n : ℝ) * (ML * (h n : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ML * ((N n : ℝ) * (h n : ℝ)) := by ring
        _ = ML * ((T : ℝ) - (s : ℝ)) := by
            rw [h_coe, mul_div_cancel₀ _ (by positivity)]
    refine tendsto_integral_of_dominated_convergence (fun _ => ML * ((T : ℝ) - (s : ℝ)))
      hRHS_meas (integrable_const _) (fun n => Eventually.of_forall (hRHS_bd n))
      (Eventually.of_forall fun w => ?_)
    by_cases hwB : w ∈ B
    · rw [indicator_of_mem hwB]
      -- Express RHS n w as an integral over Ioc s T of a piecewise constant function
      let step : ℕ → ℝ → ℝ := fun n u =>
        let k := Nat.floor ((u - (s : ℝ)) / ((h n : ℝ≥0) : ℝ))
        if t n k < τ T w then LG ((t n k : ℝ), w (t n k)) else 0
      have hRHS_eq_int (n : ℕ) :
          RHS n w = ∫ u in Ioc (s : ℝ) (T : ℝ), step n u := by
        have hpart : ∫ u in (s : ℝ)..(T : ℝ), step n u =
            ∑ k ∈ Finset.range (N n), ∫ u in (t n k : ℝ)..(t n (k + 1) : ℝ), step n u := by
          have h0 : (t n 0 : ℝ) = (s : ℝ) := by rw [t_zero]
          have hN : (t n (N n) : ℝ) = (T : ℝ) := by rw [t_N]
          rw [← h0, ← hN]
          refine (intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (t n k : ℝ))
            (f := step n) (μ := volume) fun k _ => ?_).symm
          -- On Ioo (t n k) (t n (k+1)), step n is constant!
          have hle_k : (t n k : ℝ) ≤ (t n (k + 1) : ℝ) := by
            rw [t_succ]; push_cast; linarith [(h n).2]
          have hae_const : step n =ᵐ[volume.restrict (Ioc (t n k : ℝ) (t n (k + 1) : ℝ))]
              fun _ => if t n k < τ T w then LG ((t n k : ℝ), w (t n k)) else 0 := by
            have hne : ∀ᵐ u : ℝ ∂volume, u ≠ (t n (k + 1) : ℝ) := by simp [ae_iff]
            filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with u hu hne'
            have hlt : u < (t n (k + 1) : ℝ) := lt_of_le_of_ne hu.2 hne'
            have hfloor : Nat.floor ((u - (s : ℝ)) / ((h n : ℝ≥0) : ℝ)) = k := by
              rw [Nat.floor_eq_iff]
              · have hhp : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast h_pos n
                constructor
                · rw [le_div_iff₀ hhp]
                  have : (t n k : ℝ) = (s : ℝ) + (k : ℝ) * (h n : ℝ) := by simp [t]
                  linarith [hu.1]
                · rw [div_lt_iff₀ hhp]
                  have : (t n (k + 1) : ℝ) = (s : ℝ) + ((k : ℝ) + 1) * (h n : ℝ) := by
                    simp [t]
                  linarith [hlt]
              · have hhp : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast h_pos n
                have hts : (s : ℝ) ≤ (t n k : ℝ) := by exact_mod_cast t_ge_s n k
                exact div_nonneg (by linarith [hu.1]) hhp.le
            simp [step, hfloor]
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle_k]
          exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun_ae hae_const.symm
        rw [← intervalIntegral.integral_of_le (show (s : ℝ) ≤ (T : ℝ) by exact_mod_cast hsT.le), hpart]
        dsimp [RHS]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hle_k : (t n k : ℝ) ≤ (t n (k + 1) : ℝ) := by
          rw [t_succ]; push_cast; linarith [(h n).2]
        have hsub_t : (t n (k + 1) : ℝ) - (t n k : ℝ) = (h n : ℝ) := by
          rw [t_succ]; push_cast; ring
        have hae_const : step n =ᵐ[volume.restrict (Ioc (t n k : ℝ) (t n (k + 1) : ℝ))]
            fun _ => if t n k < τ T w then LG ((t n k : ℝ), w (t n k)) else 0 := by
          have hne : ∀ᵐ u : ℝ ∂volume, u ≠ (t n (k + 1) : ℝ) := by simp [ae_iff]
          filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with u hu hne'
          have hlt : u < (t n (k + 1) : ℝ) := lt_of_le_of_ne hu.2 hne'
          have hfloor : Nat.floor ((u - (s : ℝ)) / ((h n : ℝ≥0) : ℝ)) = k := by
            rw [Nat.floor_eq_iff]
            · have hhp : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast h_pos n
              constructor
              · rw [le_div_iff₀ hhp]
                have : (t n k : ℝ) = (s : ℝ) + (k : ℝ) * (h n : ℝ) := by simp [t]
                linarith [hu.1]
              · rw [div_lt_iff₀ hhp]
                have : (t n (k + 1) : ℝ) = (s : ℝ) + ((k : ℝ) + 1) * (h n : ℝ) := by
                  simp [t]
                linarith [hlt]
            · have hhp : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast h_pos n
              have hts : (s : ℝ) ≤ (t n k : ℝ) := by exact_mod_cast t_ge_s n k
              exact div_nonneg (by linarith [hu.1]) hhp.le
          simp [step, hfloor]
        rw [intervalIntegral.integral_of_le hle_k, integral_congr_ae hae_const,
          setIntegral_const, Real.volume_real_Ioc_of_le hle_k, hsub_t, smul_eq_mul, mul_comm]
        by_cases hk : t n k < τ T w
        · simp [A, hwB, hk]
        · simp [A, hwB, hk]
      -- Rewrite the target integral over (τ s w)..(τ T w) as an integral over Ioc s T
      have htarget_eq : (∫ u in (τ s w : ℝ)..(τ T w : ℝ), LG (u, w u.toNNReal)) =
          ∫ u in Ioc (s : ℝ) (T : ℝ), (if u < (τ T w : ℝ) then LG (u, w u.toNNReal) else 0) := by
        rcases le_or_gt (τ T w) s with hle | hgt
        · have hτs : τ s w = τ T w := by dsimp [τ]; rw [halt_min hsT.le, min_eq_right hle]
          rw [hτs, intervalIntegral.integral_same]
          symm
          refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
          have : ¬ (u < (τ T w : ℝ)) := by
            have hle' : (τ T w : ℝ) ≤ (s : ℝ) := by exact_mod_cast hle
            linarith [hu.1]
          simp [this]
        · have hτs : τ s w = s := by dsimp [τ]; rw [halt_min hsT.le, min_eq_left hgt.le]
          rw [hτs, intervalIntegral.integral_of_le (by exact_mod_cast hgt.le)]
          have hsub : Ioc (s : ℝ) (τ T w : ℝ) ⊆ Ioc (s : ℝ) (T : ℝ) :=
            Ioc_subset_Ioc_right (by exact_mod_cast halt_le T R (squarePath w))
          rw [← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae ?_
          have hne : ∀ᵐ u : ℝ ∂volume, u ≠ (τ T w : ℝ) := by simp [ae_iff]
          filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with u hu hne'
          by_cases hlt : u < (τ T w : ℝ)
          · have hmem : u ∈ Ioc (s : ℝ) (τ T w : ℝ) := ⟨hu.1, hlt.le⟩
            simp [hmem, hlt]
          · have hnot : u ∉ Ioc (s : ℝ) (τ T w : ℝ) := fun hm =>
              hlt (lt_of_le_of_ne hm.2 hne')
            simp [hnot, hlt]
      simp_rw [hRHS_eq_int]
      rw [htarget_eq]
      have hstep_meas (n : ℕ) : AEStronglyMeasurable (step n) (volume.restrict (Ioc (s : ℝ) (T : ℝ))) := by
        have hfl : Measurable (fun u : ℝ => Nat.floor ((u - (s : ℝ)) / ((h n : ℝ≥0) : ℝ))) :=
          Nat.measurable_floor.comp ((measurable_id.sub measurable_const).div_const _)
        have hg : Measurable (fun k : ℕ => if t n k < τ T w then LG ((t n k : ℝ), w (t n k)) else 0) :=
          measurable_of_countable _
        exact (hg.comp hfl).aestronglyMeasurable
      refine tendsto_integral_of_dominated_convergence (fun _ => ML) hstep_meas
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun n => Eventually.of_forall fun u => by
          dsimp [step]
          split_ifs
          · exact hML _
          · simp [hML0]) ?_
      have hne : ∀ᵐ u : ℝ ∂volume, u ≠ (τ T w : ℝ) := by simp [ae_iff]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with u hu hne'
      have hu0 : (0 : ℝ) ≤ u := le_trans s.2 hu.1.le
      let k : ℕ → ℕ := fun n => Nat.floor ((u - (s : ℝ)) / ((h n : ℝ≥0) : ℝ))
      have ht_tendsto : Tendsto (fun n => t n (k n)) atTop (𝓝 u.toNNReal) := by
        rw [← NNReal.tendsto_coe, Real.coe_toNNReal u hu0]
        have hbounds (n : ℕ) : u - (h n : ℝ) ≤ (t n (k n) : ℝ) ∧ (t n (k n) : ℝ) ≤ u := by
          have hhp : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast h_pos n
          have hq0 : 0 ≤ (u - (s : ℝ)) / (h n : ℝ) := div_nonneg (by linarith [hu.1]) hhp.le
          have h1 : ((k n : ℕ) : ℝ) ≤ (u - (s : ℝ)) / (h n : ℝ) := Nat.floor_le hq0
          have h2 : (u - (s : ℝ)) / (h n : ℝ) < ((k n : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
          have htk : (t n (k n) : ℝ) = (s : ℝ) + ((k n : ℕ) : ℝ) * (h n : ℝ) := by simp [t]
          rw [htk]
          constructor
          · have := (div_lt_iff₀ hhp).mp h2
            linarith
          · have := (le_div_iff₀ hhp).mp h1
            linarith
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa using tendsto_const_nhds.sub h_tendsto)
          tendsto_const_nhds (fun n => (hbounds n).1) (fun n => (hbounds n).2)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · simp only [hlt, ↓reduceIte]
        have hev : ∀ᶠ n in atTop, t n (k n) < τ T w := by
          have hlt' : u.toNNReal < τ T w := by
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu0]; exact hlt
          exact ht_tendsto.eventually (gt_mem_nhds hlt')
        have hlim : Tendsto (fun n => LG ((t n (k n) : ℝ), w (t n (k n)))) atTop
            (𝓝 (LG (u, w u.toNNReal))) := by
          have hc1 : Tendsto (fun n => (t n (k n) : ℝ)) atTop (𝓝 u) := by
            have := NNReal.tendsto_coe.mpr ht_tendsto
            rwa [Real.coe_toNNReal u hu0] at this
          have hc2 : Tendsto (fun n => w (t n (k n))) atTop (𝓝 (w u.toNNReal)) :=
            w.continuous.continuousAt.tendsto.comp ht_tendsto
          exact hLG_cont.continuousAt.tendsto.comp (hc1.prodMk_nhds hc2)
        refine hlim.congr' ?_
        filter_upwards [hev] with n hn
        simp [step, k, hn]
      · have hnot : ¬ (u < (τ T w : ℝ)) := not_lt_of_gt hgt
        simp only [hnot, ↓reduceIte]
        have hev : ∀ᶠ n in atTop, ¬ (t n (k n) < τ T w) := by
          have hgt' : τ T w < u.toNNReal := by
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu0]; exact hgt
          filter_upwards [ht_tendsto.eventually (lt_mem_nhds hgt')] with n hn
          exact not_lt_of_gt hn
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        simp [step, k, hn]
    · rw [indicator_of_notMem hwB]
      have h0 : (fun n => RHS n w) = fun _ => 0 := funext fun n => by
        dsimp [RHS]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [A, hwB]
      rw [h0]
      exact tendsto_const_nhds
  -- Step 4: Conclude equality of limits
  have hsub_lim : Tendsto (fun n => ∫ w, (LHS n w - RHS n w) ∂W) atTop
      (𝓝 ((∫ w in B, (Gt ((τ T w : ℝ), w (τ T w)) - Gt ((τ s w : ℝ), w (τ s w))) ∂W) -
          (∫ w in B, (∫ u in (τ s w : ℝ)..(τ T w : ℝ), LG (u, w u.toNNReal)) ∂W))) := by
    have heq (n : ℕ) : (∫ w, (LHS n w - RHS n w) ∂W) = (∫ w, LHS n w ∂W) - (∫ w, RHS n w ∂W) := by
      have hL_int : Integrable (LHS n) W := by
        refine integrable_finsetSum _ fun k _ => ?_
        have hcont : Continuous (fun w : Paths =>
            Gt ((t n (k + 1) : ℝ), w (t n (k + 1))) - Gt ((t n k : ℝ), w (t n k))) :=
          (hGt.continuous.comp (continuous_const.prodMk (continuous_eval_const _))).sub
            (hGt.continuous.comp (continuous_const.prodMk (continuous_eval_const _)))
        exact (Integrable.of_bound hcont.measurable.aestronglyMeasurable (2 * MG)
          (Eventually.of_forall fun w => by
            calc ‖Gt ((t n (k + 1) : ℝ), w (t n (k + 1))) - Gt ((t n k : ℝ), w (t n k))‖
                ≤ ‖Gt ((t n (k + 1) : ℝ), w (t n (k + 1)))‖ + ‖Gt ((t n k : ℝ), w (t n k))‖ := norm_sub_le _ _
              _ ≤ MG + MG := add_le_add (hMG _) (hMG _)
              _ = 2 * MG := by ring)).indicator (hA_borel n k)
      have hR_int : Integrable (RHS n) W := by
        refine integrable_finsetSum _ fun k _ => ?_
        have hcont : Continuous (fun w : Paths => LG ((t n k : ℝ), w (t n k)) * (h n : ℝ)) :=
          (hLG_cont.comp (continuous_const.prodMk (continuous_eval_const _))).mul continuous_const
        exact (Integrable.of_bound hcont.measurable.aestronglyMeasurable (ML * (h n : ℝ))
          (Eventually.of_forall fun w => by
            have hnorm_h : ‖(h n : ℝ)‖ = (h n : ℝ) := by
              rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg (h n))]
            rw [norm_mul, hnorm_h]
            exact mul_le_mul_of_nonneg_right (hML _) (h n).2)).indicator (hA_borel n k)
      exact integral_sub hL_int hR_int
    simp_rw [heq]
    exact hLHS_lim.sub hRHS_lim
  exact sub_eq_zero.mp (tendsto_nhds_unique hsub_lim hdiff_zero)

private theorem solves_square {W : Measure Paths} (hw : wiener W) :
    solves (W.map squarePath) 0 squareCoef := by
  let P := W.map squarePath
  have hmap : Continuous squarePath := continuous_id.mul continuous_id
  have hprobW : IsProbabilityMeasure W := hw.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hprobP : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map hmap.measurable.aemeasurable
  refine ⟨hprobP, ae_support_squarePath hw, ?_⟩
  intro T R _ hR F hF
  obtain ⟨Ft, hFt, hFt_c, hFt_eq⟩ := exists_cutoff_F hR F hF
  obtain ⟨htermT_ae, haccT_ae, htermT_int, haccT_int⟩ :=
    integrable_terminal_and_accumulated hw hR F hFt hFt_c hFt_eq
  refine ⟨htermT_int, haccT_int, ?_⟩
  intro s hsT A hA
  rcases eq_or_lt_of_le hsT with rfl | hsT_lt
  · rfl
  · have hFt_eqs : ∀ u ∈ Icc (0 : ℝ) s, ∀ x ∈ Icc 0 R, Ft =ᶠ[𝓝 (u, x)] F :=
      fun u hu x hx => hFt_eq u ⟨hu.1, hu.2.trans (by exact_mod_cast hsT)⟩ x hx
    obtain ⟨htermS_ae, haccS_ae, htermS_int, haccS_int⟩ :=
      integrable_terminal_and_accumulated hw hR F hFt hFt_c hFt_eqs
    have hA_borel : MeasurableSet A := past_le_borel s A hA
    let B : Set Paths := squarePath ⁻¹' A
    have hB_past : @MeasurableSet Paths (past s) B := measurable_squarePath_past s hA
    have hB_borel : MeasurableSet B := past_le_borel s B hB_past
    let Gt : ℝ × ℝ → ℝ := fun p => Ft (p.1, p.2 ^ 2)
    have hGt : ContDiff ℝ 2 Gt :=
      hFt.comp (contDiff_fst.prodMk (contDiff_snd.pow 2))
    have hGt_c : HasCompactSupport Gt := hasCompactSupport_comp_sq hFt_c
    let L : ℝ × ℝ → ℝ := fun p => partialT Ft p + partialX Ft p + (2 * p.2) * partialXX Ft p
    let LG : ℝ × ℝ → ℝ := fun p => partialT Gt p + (1 / 2 : ℝ) * partialXX Gt p
    have hL_cont : Continuous L :=
      ((continuous_partialT hFt).add (continuous_partialX hFt)).add
        ((continuous_const.mul continuous_snd).mul (continuous_partialXX hFt))
    have hLG_eq (u b : ℝ) : LG (u, b) = L (u, b ^ 2) := square_chain_rule hFt u b
    have hito := ito_brownian_stopped (R := R) hw hsT_lt hGt hGt_c hB_past
    -- Pull back both sides of the goal from P = W.map squarePath to W
    have hL_pull : (∫ y in A, terminal T R F y - accumulated squareCoef F T R y ∂P) =
        ∫ w in B, (Gt ((halt T R (squarePath w) : ℝ), w (halt T R (squarePath w))) -
          ∫ u in (0 : ℝ)..(halt T R (squarePath w) : ℝ), LG (u, w u.toNNReal)) ∂W := by
      have hae' : (fun y => terminal T R F y - accumulated squareCoef F T R y) =ᵐ[P.restrict A]
          fun y => Ft ((halt T R y : ℝ), y (halt T R y)) -
            ∫ u in (0 : ℝ)..(halt T R y : ℝ), L (u, y u.toNNReal) :=
        ae_restrict_of_ae (htermT_ae.sub haccT_ae)
      rw [integral_congr_ae hae']
      have hmeas_rhs : AEStronglyMeasurable
          (fun y => Ft ((halt T R y : ℝ), y (halt T R y)) -
            ∫ u in (0 : ℝ)..(halt T R y : ℝ), L (u, y u.toNNReal)) P :=
        (htermT_int.congr htermT_ae).aestronglyMeasurable.sub
          (haccT_int.congr haccT_ae).aestronglyMeasurable
      rw [setIntegral_map hA_borel hmeas_rhs hmap.measurable.aemeasurable]
      refine setIntegral_congr_fun hB_borel fun w _ => ?_
      have hsq (u : ℝ≥0) : squarePath w u = (w u) ^ 2 := by simp [squarePath, sq]
      simp only [Gt, hsq]
      congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [hLG_eq]
    have hR_pull : (∫ y in A, terminal s R F y - accumulated squareCoef F s R y ∂P) =
        ∫ w in B, (Gt ((halt s R (squarePath w) : ℝ), w (halt s R (squarePath w))) -
          ∫ u in (0 : ℝ)..(halt s R (squarePath w) : ℝ), LG (u, w u.toNNReal)) ∂W := by
      have hae' : (fun y => terminal s R F y - accumulated squareCoef F s R y) =ᵐ[P.restrict A]
          fun y => Ft ((halt s R y : ℝ), y (halt s R y)) -
            ∫ u in (0 : ℝ)..(halt s R y : ℝ), L (u, y u.toNNReal) :=
        ae_restrict_of_ae (htermS_ae.sub haccS_ae)
      rw [integral_congr_ae hae']
      have hmeas_rhs : AEStronglyMeasurable
          (fun y => Ft ((halt s R y : ℝ), y (halt s R y)) -
            ∫ u in (0 : ℝ)..(halt s R y : ℝ), L (u, y u.toNNReal)) P :=
        (htermS_int.congr htermS_ae).aestronglyMeasurable.sub
          (haccS_int.congr haccS_ae).aestronglyMeasurable
      rw [setIntegral_map hA_borel hmeas_rhs hmap.measurable.aemeasurable]
      refine setIntegral_congr_fun hB_borel fun w _ => ?_
      have hsq (u : ℝ≥0) : squarePath w u = (w u) ^ 2 := by simp [squarePath, sq]
      simp only [Gt, hsq]
      congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [hLG_eq]
    rw [hL_pull, hR_pull]
    -- Show integrability of the 4 pulled-back terms on W.restrict B
    have hT1_int : IntegrableOn
        (fun w => Gt ((halt T R (squarePath w) : ℝ), w (halt T R (squarePath w)))) B W := by
      have h1 : Integrable (fun y => Ft ((halt T R y : ℝ), y (halt T R y))) P :=
        htermT_int.congr htermT_ae
      have h2 := (integrable_map_measure h1.aestronglyMeasurable hmap.measurable.aemeasurable).mp h1
      refine (h2.congr (Eventually.of_forall fun w => ?_)).integrableOn
      simp [Gt, squarePath, sq]
    have hT2_int : IntegrableOn
        (fun w => ∫ u in (0 : ℝ)..(halt T R (squarePath w) : ℝ), LG (u, w u.toNNReal)) B W := by
      have h1 : Integrable (fun y => ∫ u in (0 : ℝ)..(halt T R y : ℝ), L (u, y u.toNNReal)) P :=
        haccT_int.congr haccT_ae
      have h2 := (integrable_map_measure h1.aestronglyMeasurable hmap.measurable.aemeasurable).mp h1
      refine (h2.congr (Eventually.of_forall fun w => ?_)).integrableOn
      refine intervalIntegral.integral_congr fun u _ => ?_
      change L (u, (squarePath w) u.toNNReal) = LG (u, w u.toNNReal)
      rw [hLG_eq]; simp [squarePath, sq]
    have hS1_int : IntegrableOn
        (fun w => Gt ((halt s R (squarePath w) : ℝ), w (halt s R (squarePath w)))) B W := by
      have h1 : Integrable (fun y => Ft ((halt s R y : ℝ), y (halt s R y))) P :=
        htermS_int.congr htermS_ae
      have h2 := (integrable_map_measure h1.aestronglyMeasurable hmap.measurable.aemeasurable).mp h1
      refine (h2.congr (Eventually.of_forall fun w => ?_)).integrableOn
      simp [Gt, squarePath, sq]
    have hS2_int : IntegrableOn
        (fun w => ∫ u in (0 : ℝ)..(halt s R (squarePath w) : ℝ), LG (u, w u.toNNReal)) B W := by
      have h1 : Integrable (fun y => ∫ u in (0 : ℝ)..(halt s R y : ℝ), L (u, y u.toNNReal)) P :=
        haccS_int.congr haccS_ae
      have h2 := (integrable_map_measure h1.aestronglyMeasurable hmap.measurable.aemeasurable).mp h1
      refine (h2.congr (Eventually.of_forall fun w => ?_)).integrableOn
      refine intervalIntegral.integral_congr fun u _ => ?_
      change L (u, (squarePath w) u.toNNReal) = LG (u, w u.toNNReal)
      rw [hLG_eq]; simp [squarePath, sq]
    have hacc_sub :
        (∫ w in B, (∫ u in (halt s R (squarePath w) : ℝ)..(halt T R (squarePath w) : ℝ),
          LG (u, w u.toNNReal)) ∂W) =
        (∫ w in B, (∫ u in (0 : ℝ)..(halt T R (squarePath w) : ℝ), LG (u, w u.toNNReal)) ∂W) -
        (∫ w in B, (∫ u in (0 : ℝ)..(halt s R (squarePath w) : ℝ), LG (u, w u.toNNReal)) ∂W) := by
      rw [← integral_sub hT2_int hS2_int]
      refine setIntegral_congr_fun hB_borel fun w _ => ?_
      have hLG_cont : Continuous LG :=
        (continuous_partialT hGt).add (continuous_const.mul (continuous_partialXX hGt))
      have hcont_u : Continuous (fun u : ℝ => LG (u, w u.toNNReal)) :=
        hLG_cont.comp (continuous_id.prodMk (w.continuous.comp continuous_real_toNNReal))
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont_u.intervalIntegrable (μ := volume) (0 : ℝ) (halt s R (squarePath w) : ℝ))
        (hcont_u.intervalIntegrable (μ := volume) (halt s R (squarePath w) : ℝ) (halt T R (squarePath w) : ℝ))
      linarith
    rw [integral_sub hT1_int hT2_int, integral_sub hS1_int hS2_int]
    dsimp only at hito
    rw [integral_sub hT1_int hS1_int, hacc_sub] at hito
    linarith

end OMA.P_mo_103755_R1_H2

theorem OMA.solution : OMA.R_mo_103755_R1.H2 :=
  fun _ hw => OMA.P_mo_103755_R1_H2.solves_square hw
