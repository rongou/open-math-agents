import OMAStatements.S_mo_79691
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open OMA.S_mo_79691

namespace OMA.P_mo_79691


open Classical in
/-- pathwise stopping -/
noncomputable def stopP (f : ℝ≥0 → ℝ) (k : ℝ) (t : ℝ≥0) : ℝ :=
  if ∃ s ≤ t, f s = k then k else f t

/-- link -/
lemma stoppedAt_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (k : ℝ) (t : ℝ≥0) (ω : Ω) :
    stoppedAt X k t ω = stopP (fun s => X s ω) k t := rfl

/-- rational approximation -/
lemma exists_rat_near {f : ℝ≥0 → ℝ} (hf : Continuous f) {U : Set ℝ} (hU : IsOpen U)
    {t T : ℝ≥0} (ht : t ≤ T) (hft : f t ∈ U) : ∃ q : ℚ, f (min (Real.toNNReal q) T) ∈ U := by
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hf) t hft
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t:ℝ) < t + e by linarith)
  refine ⟨q, hball ?_⟩
  have hq0 : (0:ℝ) ≤ q := le_trans t.2 hq1.le
  have hqc : ((Real.toNNReal q : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
  rw [Metric.mem_ball, NNReal.dist_eq]
  have h1 : t ≤ min (Real.toNNReal q) T :=
    le_min (by rw [← NNReal.coe_le_coe, hqc]; exact hq1.le) ht
  have h2 : ((min (Real.toNNReal q) T : ℝ≥0) : ℝ) ≤ q := by
    have h3 := NNReal.coe_le_coe.2 (min_le_left (Real.toNNReal q) T)
    rw [hqc] at h3; exact h3
  have h1' : (t:ℝ) ≤ ((min (Real.toNNReal q) T : ℝ≥0) : ℝ) := by exact_mod_cast h1
  rw [abs_lt]; constructor <;> linarith

/-- IVT -/
lemma ivt_hit {g : ℝ≥0 → ℝ} (hg : Continuous g) {k : ℝ} {a : ℝ≥0} (h0 : g 0 ≤ k)
    (ha : k ≤ g a) : ∃ r ≤ a, g r = k := by
  obtain ⟨r, hr, hrk⟩ := intermediate_value_Icc (show (0:ℝ≥0) ≤ a by simp) hg.continuousOn ⟨h0, ha⟩
  exact ⟨r, hr.2, hrk⟩

/-- first hit -/
lemma hit_facts {f : ℝ≥0 → ℝ} (hf : Continuous f) {k : ℝ} (h : ∃ s, f s = k) :
    f (sInf {s | f s = k}) = k ∧ ∀ s < sInf {s | f s = k}, f s ≠ k := by
  have hc : IsClosed {s | f s = k} := isClosed_eq hf continuous_const
  refine ⟨hc.csInf_mem h (OrderBot.bddBelow _), fun s hs hsk => ?_⟩
  exact not_le.2 hs (csInf_le (OrderBot.bddBelow _) hsk)

/-- below the first hit -/
lemma lt_of_lt_hit {f : ℝ≥0 → ℝ} (hf : Continuous f) {k : ℝ} (hf0 : f 0 < k)
    (h : ∃ s, f s = k) : ∀ s < sInf {s | f s = k}, f s < k := by
  intro s hs
  by_contra hcon
  obtain ⟨r, hr, hrk⟩ := ivt_hit hf hf0.le (not_lt.1 hcon)
  exact (hit_facts hf h).2 r (lt_of_le_of_lt hr hs) hrk

/-- stopped path formula -/
lemma stopP_eq_min {f : ℝ≥0 → ℝ} (hf : Continuous f) {k : ℝ} (h : ∃ s, f s = k) (t : ℝ≥0) :
    stopP f k t = f (min t (sInf {s | f s = k})) := by
  obtain ⟨h1, h2⟩ := hit_facts hf h
  unfold stopP
  split_ifs with hh
  · obtain ⟨s, hs, hsk⟩ := hh
    have : sInf {s | f s = k} ≤ t := le_trans (csInf_le (OrderBot.bddBelow _) hsk) hs
    rw [min_eq_right this, h1]
  · have : t < sInf {s | f s = k} := by
      by_contra hc
      exact hh ⟨_, not_lt.1 hc, h1⟩
    rw [min_eq_left this.le]

/-- continuity of stopped path -/
lemma stopP_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (k : ℝ) :
    Continuous (stopP f k) := by
  by_cases h : ∃ s, f s = k
  · have : stopP f k = fun t => f (min t (sInf {s | f s = k})) :=
      funext (stopP_eq_min hf h)
    rw [this]; fun_prop
  · have : stopP f k = f := by
      funext t; unfold stopP
      rw [if_neg]; rintro ⟨s, -, hs⟩; exact h ⟨s, hs⟩
    rw [this]; exact hf

open Classical in
/-- countable version -/
noncomputable def stopQ (f : ℝ≥0 → ℝ) (k : ℝ) (t : ℝ≥0) : ℝ :=
  if ∀ m : ℕ, ∃ q : ℚ, |f (min (Real.toNNReal q) t) - k| < 1 / ((m:ℝ) + 1) then k else f t

/-- countable version agrees -/
lemma stopQ_eq {f : ℝ≥0 → ℝ} (hf : Continuous f) (k : ℝ) (t : ℝ≥0) :
    stopQ f k t = stopP f k t := by
  have key : (∃ s ≤ t, f s = k) ↔
      ∀ m : ℕ, ∃ q : ℚ, |f (min (Real.toNNReal q) t) - k| < 1 / ((m:ℝ) + 1) := by
    constructor
    · rintro ⟨s, hs, hsk⟩ m
      have hU : IsOpen {x : ℝ | |x - k| < 1 / ((m:ℝ) + 1)} :=
        isOpen_lt (by fun_prop) continuous_const
      exact exists_rat_near hf hU hs (by simp [hsk]; positivity)
    · intro hm
      by_contra hno
      push Not at hno
      obtain ⟨s0, hs0, hmin⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := t)).exists_isMinOn
        ⟨0, by simp⟩ (by fun_prop : Continuous fun s => |f s - k|).continuousOn
      have hc : 0 < |f s0 - k| := abs_pos.2 (sub_ne_zero.2 (hno s0 hs0.2))
      obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hc
      obtain ⟨q, hq⟩ := hm m
      have := hmin (show min (Real.toNNReal q) t ∈ Set.Icc 0 t from ⟨by simp, min_le_right _ _⟩)
      simp only [Set.mem_ofPred_eq] at this
      linarith
  unfold stopQ stopP
  by_cases h : ∃ s ≤ t, f s = k
  · rw [if_pos h, if_pos (key.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (key.2 h'))]

/-- deterministic stability of stopping -/
lemma det {f : ℝ≥0 → ℝ} (hf : Continuous f) {k : ℝ} (hk : 0 < k) (hf0 : f 0 = 0)
    (hnl : ∀ s δ : ℝ≥0, 0 < δ → f s = k → (∀ t ≤ s + δ, f t ≤ k) → False)
    (g : ℕ → ℝ≥0 → ℝ) (hg : ∀ j, Continuous (g j)) (T : ℝ≥0)
    (hconv : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ t ≤ T + 1, |g j t - f t| ≤ η)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t ≤ T, |stopP (g j) k t - stopP f k t| ≤ ε := by
  by_cases hA : ∃ s ≤ T, f s = k
  · obtain ⟨s1, hs1T, hs1⟩ := hA
    have hex : ∃ s, f s = k := ⟨s1, hs1⟩
    set τ := sInf {s | f s = k} with hτdef
    have hτk : f τ = k := (hit_facts hf hex).1
    have hbelow : ∀ s < τ, f s < k := lt_of_lt_hit hf (by rw [hf0]; exact hk) hex
    have hτT : τ ≤ T := le_trans (csInf_le (OrderBot.bddBelow _) hs1) hs1T
    have hτpos : 0 < τ := by
      rw [pos_iff_ne_zero]; intro h; rw [h, hf0] at hτk; linarith
    have huc := (isCompact_Icc (a := (0:ℝ≥0)) (b := T + 1)).uniformContinuousOn_of_continuous
      hf.continuousOn
    obtain ⟨ρ0, hρ0, hucρ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (by linarith)
    set ρ : ℝ≥0 := Real.toNNReal (min (ρ0 / 2) 1) with hρdef
    have hρc : (ρ : ℝ) = min (ρ0 / 2) 1 := Real.coe_toNNReal _ (by positivity)
    have hρpos : 0 < ρ := by
      rw [← NNReal.coe_pos, hρc]; positivity
    have hρlt : (ρ : ℝ) < ρ0 := by
      rw [hρc]; have := min_le_left (ρ0 / 2) 1; linarith
    have hρ1 : ρ ≤ 1 := by
      rw [← NNReal.coe_le_coe, hρc]; simp
    -- crossing point
    have hcross : ∃ ts ≤ τ + ρ, k < f ts := by
      by_contra hc
      push Not at hc
      exact hnl τ ρ hρpos hτk hc
    obtain ⟨ts, htsle, htsk⟩ := hcross
    have htsT : ts ≤ T + 1 := le_trans htsle (add_le_add hτT hρ1)
    -- lower bound
    obtain ⟨s0, hs0, hmax⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := τ - ρ)).exists_isMaxOn
      ⟨0, by simp⟩ hf.continuousOn
    have hs0k : f s0 < k := hbelow s0 (lt_of_le_of_lt hs0.2 (tsub_lt_self hτpos hρpos))
    set β := f ts - k with hβ
    set γ := k - f s0 with hγ
    have hβpos : 0 < β := by rw [hβ]; linarith
    have hγpos : 0 < γ := by rw [hγ]; linarith
    set η := min (min (ε / 2) (β / 2)) (min (γ / 2) (k / 2)) with hη
    have hηpos : 0 < η := by positivity
    have hη1 : η ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hη2 : η ≤ β / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hη3 : η ≤ γ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hη4 : η ≤ k / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hTT : T ≤ T + 1 := le_add_of_nonneg_right zero_le_one
    filter_upwards [hconv η hηpos] with j hj t ht
    have hjt := hj t (le_trans ht hTT)
    have hgts : k < g j ts := by
      have := hj ts htsT; rw [abs_le] at this; linarith
    have hglow : ∀ s ≤ τ - ρ, g j s < k := by
      intro s hs
      have h1 := hj s (le_trans hs (le_trans tsub_le_self (le_trans hτT hTT)))
      have h2 : f s ≤ f s0 := hmax ⟨by simp, hs⟩
      rw [abs_le] at h1; linarith
    have hg0 : g j 0 ≤ k := by
      have := hj 0 (by simp); rw [abs_le, hf0] at this; linarith
    have hmem : ∀ x : ℝ≥0, x ≤ T + 1 → x ∈ Set.Icc (0:ℝ≥0) (T + 1) := fun x hx => ⟨by simp, hx⟩
    unfold stopP
    split_ifs with h1 h2 h2
    · simp; linarith
    · -- g hit, f not
      obtain ⟨s, hs, hsk⟩ := h1
      have htτ : t < τ := by
        by_contra hc
        exact h2 ⟨τ, not_lt.1 hc, hτk⟩
      have hτlt : τ < t + ρ := by
        by_contra hc
        have : t ≤ τ - ρ := le_tsub_of_add_le_right (not_lt.1 hc)
        have := hglow s (le_trans hs this)
        linarith
      have hd : dist τ t < ρ0 := by
        rw [NNReal.dist_eq, abs_lt]
        have a1 : (t:ℝ) < τ := by exact_mod_cast htτ
        have a2 : (τ:ℝ) < t + ρ := by exact_mod_cast hτlt
        constructor <;> linarith
      have := hucρ τ (hmem τ (le_trans hτT hTT)) t (hmem t (le_trans ht hTT)) hd
      rw [Real.dist_eq, hτk] at this
      linarith
    · -- f hit, g not
      obtain ⟨s, hs, hsk⟩ := h2
      have hτt : τ ≤ t := le_trans (csInf_le (OrderBot.bddBelow _) hsk) hs
      have htts : t < ts := by
        by_contra hc
        obtain ⟨r, hr, hrk⟩ := ivt_hit (hg j) hg0 hgts.le
        exact h1 ⟨r, le_trans hr (not_lt.1 hc), hrk⟩
      have hd : dist t τ < ρ0 := by
        rw [NNReal.dist_eq, abs_lt]
        have a1 : (τ:ℝ) ≤ t := by exact_mod_cast hτt
        have a2 : (t:ℝ) < ts := by exact_mod_cast htts
        have a3 : (ts:ℝ) ≤ τ + ρ := by exact_mod_cast htsle
        constructor <;> linarith
      have := hucρ t (hmem t (le_trans ht hTT)) τ (hmem τ (le_trans hτT hTT)) hd
      rw [Real.dist_eq, hτk] at this
      rw [abs_le] at hjt ⊢
      rw [abs_lt] at this
      constructor <;> linarith
    · linarith
  · push Not at hA
    have hlt : ∀ s ≤ T, f s < k := by
      intro s hs
      by_contra hc
      obtain ⟨r, hr, hrk⟩ := ivt_hit hf (by rw [hf0]; exact hk.le) (not_lt.1 hc)
      exact hA r (le_trans hr hs) hrk
    obtain ⟨s0, hs0, hmax⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := T)).exists_isMaxOn
      ⟨0, by simp⟩ hf.continuousOn
    have hγpos : 0 < k - f s0 := by have := hlt s0 hs0.2; linarith
    have hTT : T ≤ T + 1 := le_add_of_nonneg_right zero_le_one
    filter_upwards [hconv (min ((k - f s0) / 2) ε) (by positivity)] with j hj t ht
    unfold stopP
    rw [if_neg, if_neg]
    · exact le_trans (hj t (le_trans ht hTT)) (min_le_right _ _)
    · rintro ⟨s, hs, hsk⟩; exact hA s (le_trans hs ht) hsk
    · rintro ⟨s, hs, hsk⟩
      have h1 := hj s (le_trans (le_trans hs ht) hTT)
      have h2 : f s ≤ f s0 := hmax ⟨by simp, le_trans hs ht⟩
      have h3 := min_le_left ((k - f s0) / 2) ε
      rw [abs_le] at h1; linarith



/-- independent sum with atomless law -/
lemma null_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hind : IndepFun Y X P)
    (hna : NullSingletonClass (P.map X)) (c : ℝ) : P {ω | X ω + Y ω = c} = 0 := by
  have hS : MeasurableSet {z : ℝ × ℝ | z.2 + z.1 = c} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hY hX).1 hind
  have : {ω | X ω + Y ω = c} = (fun ω => (Y ω, X ω)) ⁻¹' {z : ℝ × ℝ | z.2 + z.1 = c} := rfl
  rw [this, ← Measure.map_apply_of_aemeasurable (hY.prodMk hX) hS, hmap,
    Measure.measure_prod_null hS]
  refine Filter.Eventually.of_forall (fun y => ?_)
  have : Prod.mk y ⁻¹' {z : ℝ × ℝ | z.2 + z.1 = c} = {c - y} := by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  simp only [Pi.zero_apply]
  rw [this]
  exact measure_singleton _

/-- index set -/
abbrev Ush (p q : ℚ) : Type := {u : ℚ // 0 ≤ u ∧ u ≤ q - p}

/-- sup of increments -/
noncomputable def Ysup {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (p q : ℚ) (ω : Ω) : ℝ :=
  ⨆ u : Ush p q, (B (Real.toNNReal p + Real.toNNReal (u : ℚ)) ω - B (Real.toNNReal p) ω)

/-- null event -/
lemma null_pq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (k : ℝ) (p q : ℚ) (hp : 0 < p) :
    P {ω | B (Real.toNNReal p) ω + Ysup B p q ω = k} = 0 := by
  set p' := Real.toNNReal p
  have hp' : p' ≠ 0 := by
    simp [p', Real.toNNReal_eq_zero]; exact_mod_cast hp
  have hind := hB.indepFun_shift p'
  have hφ : Measurable (fun h : ℝ≥0 → ℝ => ⨆ u : Ush p q, h (Real.toNNReal (u : ℚ))) :=
    Measurable.iSup (fun u => measurable_pi_apply _)
  have hψ : Measurable (fun h : Set.Iic p' → ℝ => h ⟨p', Set.mem_Iic.2 le_rfl⟩) :=
    measurable_pi_apply (⟨p', Set.mem_Iic.2 le_rfl⟩ : Set.Iic p')
  have hind2 := hind.comp hφ hψ
  have hX : AEMeasurable (B p') P := hB.aemeasurable p'
  have hY : AEMeasurable (Ysup B p q) P :=
    AEMeasurable.iSup (fun u => (hB.aemeasurable _).sub (hB.aemeasurable _))
  have hna : NullSingletonClass (P.map (B p')) := by
    rw [(hB.hasLaw_eval p').map_eq]; exact nullSingletonClass_gaussianReal hp'
  exact null_sum hX hY hind2 hna k

/-- no local max at level k -/
lemma no_locmax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {k : ℝ} (hk : 0 < k) :
    ∀ᵐ ω ∂P, ∀ s δ : ℝ≥0, 0 < δ → B s ω = k → (∀ t ≤ s + δ, B t ω ≤ k) → False := by
  have hG : ∀ᵐ ω ∂P, Continuous (fun t => B t ω) ∧ B 0 ω = 0 := by
    filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero] with ω h1 h2 using ⟨h1, h2⟩
  have hN : P (⋃ pq : {pq : ℚ × ℚ // 0 < pq.1},
      {ω | B (Real.toNNReal pq.1.1) ω + Ysup B pq.1.1 pq.1.2 ω = k}) = 0 :=
    measure_iUnion_null (fun pq => null_pq hB k pq.1.1 pq.1.2 pq.2)
  rw [ae_iff] at hG ⊢
  refine measure_mono_null ?_ (measure_union_null hG hN)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω
  push Not at hω
  obtain ⟨s, δ, hδ, hsk, hle, -⟩ := hω
  by_cases hgood : Continuous (fun t => B t ω) ∧ B 0 ω = 0
  swap
  · left; exact hgood
  right
  obtain ⟨hc, h0⟩ := hgood
  have hs : (0:ℝ) < s := by
    rcases eq_or_lt_of_le s.2 with h | h
    · exfalso
      have : s = 0 := by ext; exact h.symm
      rw [this, h0] at hsk; linarith
    · exact h
  have hδr : (0:ℝ) < δ := by exact_mod_cast hδ
  obtain ⟨p, hp0, hps⟩ := exists_rat_btwn hs
  obtain ⟨q, hsq, hqs⟩ := exists_rat_btwn (show (s:ℝ) < s + δ by linarith)
  have hp0' : (0:ℚ) < p := by exact_mod_cast hp0
  refine Set.mem_iUnion.2 ⟨⟨(p, q), hp0'⟩, ?_⟩
  simp only [Set.mem_ofPred_eq]
  set p' := Real.toNNReal p with hp'def
  have hpc : (p' : ℝ) = p := Real.coe_toNNReal _ hp0.le
  set f := fun t => B t ω with hfdef
  have hpq : (p:ℝ) < q := lt_trans hps hsq
  have : Nonempty (Ush p q) := ⟨⟨0, le_rfl, by
    have : (p:ℝ) ≤ q := hpq.le
    have : p ≤ q := by exact_mod_cast this
    linarith⟩⟩
  have htime : ∀ u : Ush p q,
      ((p' + Real.toNNReal ((u : ℚ) : ℝ) : ℝ≥0) : ℝ) = p + (u : ℚ) := by
    intro u
    rw [NNReal.coe_add, hpc, Real.coe_toNNReal _ (by exact_mod_cast u.2.1)]
  have hbd : ∀ u : Ush p q, B (p' + Real.toNNReal ((u : ℚ) : ℝ)) ω - B p' ω ≤ k - B p' ω := by
    intro u
    have : B (p' + Real.toNNReal ((u : ℚ) : ℝ)) ω ≤ k := by
      apply hle
      rw [← NNReal.coe_le_coe, htime, NNReal.coe_add]
      have : ((u:ℚ):ℝ) ≤ (q:ℝ) - p := by
        have := u.2.2; exact_mod_cast this
      linarith
    linarith
  have hY1 : Ysup B p q ω ≤ k - B p' ω := ciSup_le hbd
  apply le_antisymm (by linarith)
  by_contra hlt
  push Not at hlt
  set c := B p' ω + Ysup B p q ω
  have hev : ∀ᶠ t in 𝓝 s, c < f t := (hc.tendsto s).eventually (lt_mem_nhds (by
    simp only [hfdef]; rw [hsk]; exact hlt))
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max (p:ℝ) (s - e) < s by
    apply max_lt hps; linarith)
  have hpr : (p:ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hr1
  have hser : (s:ℝ) - e < r := lt_of_le_of_lt (le_max_right _ _) hr1
  let u : Ush p q := ⟨r - p, by
    constructor
    · have : (p:ℚ) < r := by exact_mod_cast hpr
      linarith
    · have : (r:ℝ) < q := lt_trans hr2 hsq
      have : r < q := by exact_mod_cast this
      linarith⟩
  have hu : B (p' + Real.toNNReal ((u : ℚ) : ℝ)) ω - B p' ω ≤ Ysup B p q ω :=
    le_ciSup ⟨k - B p' ω, by rintro _ ⟨v, rfl⟩; exact hbd v⟩ u
  have hdist : dist (p' + Real.toNNReal ((u : ℚ) : ℝ)) s < e := by
    rw [NNReal.dist_eq, htime]
    have : (((u:ℚ)):ℝ) = r - p := by simp [u]
    rw [this, abs_lt]; constructor <;> linarith
  have := hball hdist
  simp only [hfdef] at this
  linarith

/-- glue -/
lemma glue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (Bn : ℕ → ℝ≥0 → Ω → ℝ) (S : ℝ≥0 → Ω → ℝ) (Sn : ℕ → ℝ≥0 → Ω → ℝ)
    (G : Set Ω) (hG : ∀ᵐ ω ∂P, ω ∈ G)
    (hScont : ∀ ω ∈ G, Continuous (fun t => S t ω) ∧ ∀ n, Continuous (fun t => Sn n t ω))
    (hSmeas : ∀ t, AEMeasurable (S t) P) (hSnmeas : ∀ n t, AEMeasurable (Sn n t) P)
    (hdet : ∀ ω ∈ G, ∀ T : ℝ≥0, ∀ g : ℕ → ℕ,
      (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ t ≤ T + 1, |Bn (g j) t ω - B t ω| ≤ η) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ≤ T, |Sn (g j) t ω - S t ω| ≤ ε)
    (hconv : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |Bn n t ω - B t ω|}) atTop (𝓝 0)) :
    ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |Sn n t ω - S t ω|}) atTop (𝓝 0) := by
  intro T ε hε
  set G0 := (toMeasurable P Gᶜ)ᶜ with hG0
  have hG0c : P G0ᶜ = 0 := by
    rw [hG0, compl_compl, measure_toMeasurable]; exact hG
  have hG0G : G0 ⊆ G := by
    intro ω hω; by_contra h; exact hω (subset_toMeasurable P Gᶜ h)
  set A := fun n => {ω | ∃ t ≤ T, ε < |Sn n t ω - S t ω|} with hA
  set A' := fun n => {ω | ∃ q : ℚ, ε < |Sn n (min (Real.toNNReal q) T) ω -
    S (min (Real.toNNReal q) T) ω|} with hA'
  have hA'm : ∀ n, NullMeasurableSet (A' n) P := by
    intro n
    simp only [hA', Set.setOf_exists]
    refine NullMeasurableSet.iUnion (fun q => ?_)
    exact nullMeasurableSet_lt aemeasurable_const
      ((hSnmeas n _).sub (hSmeas _)).abs
  have hAA' : ∀ n, A n ∩ G0 = A' n ∩ G0 := by
    intro n
    ext ω
    simp only [hA, hA', Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨t, ht, hlt⟩, hω⟩
      refine ⟨?_, hω⟩
      obtain ⟨h1, h2⟩ := hScont ω (hG0G hω)
      exact exists_rat_near (f := fun t => |Sn n t ω - S t ω|) (by fun_prop)
        isOpen_Ioi ht hlt
    · rintro ⟨⟨q, hq⟩, hω⟩
      exact ⟨⟨_, min_le_right _ _, hq⟩, hω⟩
  set E := fun n => A' n ∩ G0 with hE
  have hEm : ∀ n, NullMeasurableSet (E n) P := fun n =>
    (hA'm n).inter (measurableSet_toMeasurable P Gᶜ).compl.nullMeasurableSet
  have hPE : ∀ n, P (A n) = P (E n) := by
    intro n
    rw [hE]; simp only
    rw [← hAA', measure_inter_conull hG0c]
  show Tendsto (fun n => P (A n)) atTop (𝓝 0)
  simp_rw [hPE]
  rw [ENNReal.tendsto_atTop_zero]
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ, hfreq⟩ := hcon
  have hN : ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      P {ω | ∃ t ≤ T + 1, 1 / ((j:ℝ) + 1) < |Bn n t ω - B t ω|} ≤ (2⁻¹ : ENNReal) ^ j := by
    intro j
    exact ENNReal.tendsto_atTop_zero.1 (hconv (T + 1) (1 / ((j:ℝ) + 1)) (by positivity))
      _ (ENNReal.pow_pos (by norm_num) _)
  choose N hNspec using hN
  have hg : ∀ j : ℕ, ∃ n, N j ≤ n ∧ δ < P (E n) := fun j => hfreq (N j)
  choose g hgN hgE using hg
  set C := fun j : ℕ => {ω | ∃ t ≤ T + 1, 1 / ((j:ℝ) + 1) < |Bn (g j) t ω - B t ω|} with hC
  have hsum : ∑' j, P (C j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun j => hNspec j (g j) (hgN j)))
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  have hae := ae_eventually_notMem hsum
  have hev : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ω ∉ E (g j) := by
    filter_upwards [hae, hG] with ω hω hωG
    have hconvω : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ t ≤ T + 1,
        |Bn (g j) t ω - B t ω| ≤ η := by
      intro η hη
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
      filter_upwards [hω, eventually_ge_atTop m] with j hj hjm t ht
      simp only [hC, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hj
      have hmj : ((m:ℝ) + 1) ≤ (j:ℝ) + 1 := by
        have : (m:ℝ) ≤ j := by exact_mod_cast hjm
        linarith
      have : 1 / ((j:ℝ) + 1) ≤ 1 / ((m:ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hmj
      linarith [hj t ht]
    filter_upwards [hdet ω hωG T g hconvω (ε / 2) (by linarith)] with j hj hjE
    obtain ⟨⟨q, hq⟩, -⟩ := hjE
    have := hj (min (Real.toNNReal q) T) (min_le_right _ _)
    linarith
  set F := fun j => ⋃ i, ⋃ (_ : j ≤ i), E (g i) with hF
  have hFm : ∀ j, NullMeasurableSet (F j) P := fun j =>
    NullMeasurableSet.iUnion (fun i => NullMeasurableSet.iUnion (fun _ => hEm _))
  have hanti : Antitone F := by
    intro a b hab ω hω
    simp only [hF, Set.mem_iUnion] at hω ⊢
    obtain ⟨i, hi, h⟩ := hω
    exact ⟨i, le_trans hab hi, h⟩
  have hlim : P (⋂ j, F j) = 0 := by
    rw [ae_iff] at hev
    refine measure_mono_null ?_ hev
    intro ω hω hev'
    obtain ⟨J, hJ⟩ := eventually_atTop.1 hev'
    have := Set.mem_iInter.1 hω J
    simp only [hF, Set.mem_iUnion] at this
    obtain ⟨i, hi, h⟩ := this
    exact hJ i hi h
  have ht := tendsto_measure_iInter_atTop hFm hanti ⟨0, measure_ne_top _ _⟩
  rw [hlim] at ht
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  have hsub : E (g j) ⊆ F j := by
    intro ω hω
    simp only [hF, Set.mem_iUnion]
    exact ⟨j, le_rfl, hω⟩
  have := lt_of_le_of_lt (measure_mono hsub) hj
  exact absurd (hgE j) (not_lt.2 this.le)


/-- measurability of stopped values -/
lemma aemeas_stop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (X : ℝ≥0 → Ω → ℝ)
    (hXm : ∀ t, AEMeasurable (X t) P) (hXc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (k : ℝ) (t : ℝ≥0) : AEMeasurable (stoppedAt X k t) P := by
  set X' := fun s => (hXm s).mk (X s) with hX'
  have hX'm : ∀ s, Measurable (X' s) := fun s => (hXm s).measurable_mk
  have h1 : ∀ᵐ ω ∂P, ∀ q : ℚ, X (min (Real.toNNReal q) t) ω = X' (min (Real.toNNReal q) t) ω :=
    ae_all_iff.2 (fun q => (hXm _).ae_eq_mk)
  have h2 : ∀ᵐ ω ∂P, X t ω = X' t ω := (hXm t).ae_eq_mk
  have hmeas : Measurable (fun ω => stopQ (fun s => X' s ω) k t) := by
    unfold stopQ
    refine Measurable.ite ?_ measurable_const (hX'm t)
    simp only [Set.setOf_forall, Set.setOf_exists]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q =>
      measurableSet_lt (((hX'm _).sub_const k).abs) measurable_const
  refine ⟨_, hmeas, ?_⟩
  filter_upwards [hXc, h1, h2] with ω hc hq ht
  rw [stoppedAt_eq, ← stopQ_eq hc]
  unfold stopQ
  by_cases hcd : ∀ m : ℕ, ∃ q : ℚ, |X (min (Real.toNNReal q) t) ω - k| < 1 / ((m:ℝ) + 1)
  · rw [if_pos hcd, if_pos (by simpa only [hq] using hcd)]
  · rw [if_neg hcd, if_neg (by simpa only [hq] using hcd)]
    exact ht

/-- the case of a positive level -/
lemma main_pos {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (Bn : ℕ → ℝ≥0 → Ω → ℝ) (k : ℝ) (hk : 0 < k)
    (hB : IsBrownianReal B P) (hBn : ∀ n, IsBrownianReal (Bn n) P)
    (hconv : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |Bn n t ω - B t ω|}) atTop (𝓝 0)) :
    ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ∃ t ≤ T,
        ε < |stoppedAt (Bn n) k t ω - stoppedAt B k t ω|}) atTop (𝓝 0) := by
  set G := {ω | Continuous (fun t => B t ω) ∧ B 0 ω = 0 ∧
    (∀ s δ : ℝ≥0, 0 < δ → B s ω = k → (∀ t ≤ s + δ, B t ω ≤ k) → False) ∧
    ∀ n, Continuous (fun t => Bn n t ω)} with hGdef
  have hG : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero, no_locmax hB hk,
      ae_all_iff.2 (fun n => (hBn n).cont)] with ω h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  refine glue B Bn (stoppedAt B k) (fun n => stoppedAt (Bn n) k) G hG ?_ ?_ ?_ ?_ hconv
  · intro ω hω
    exact ⟨stopP_continuous hω.1 k, fun n => stopP_continuous (hω.2.2.2 n) k⟩
  · exact fun t => aemeas_stop B hB.aemeasurable hB.cont k t
  · exact fun n t => aemeas_stop (Bn n) (hBn n).aemeasurable (hBn n).cont k t
  · intro ω hω T g hcv ε hε
    exact det hω.1 hk hω.2.1 hω.2.2.1 (fun j t => Bn (g j) t ω)
      (fun j => hω.2.2.2 (g j)) T hcv ε hε

/-- negation of a stopped process -/
lemma stoppedAt_neg {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (k : ℝ) (t : ℝ≥0) (ω : Ω) :
    stoppedAt (fun s ω => -X s ω) (-k) t ω = -stoppedAt X k t ω := by
  unfold stoppedAt
  have hiff : (∃ s ≤ t, -X s ω = -k) ↔ (∃ s ≤ t, X s ω = k) := by simp only [neg_inj]
  by_cases h : ∃ s ≤ t, X s ω = k
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

end OMA.P_mo_79691

open OMA.P_mo_79691 in
theorem OMA.solution : type_of% @OMA.S_mo_79691.main := by
  intro Ω _ P _ B Bn k hB hBn hconv
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have hB' : IsBrownianReal (fun s ω => -B s ω) P := hB.neg
    have hBn' : ∀ n, IsBrownianReal (fun s ω => -Bn n s ω) P := fun n => (hBn n).neg
    have hconv' : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |-Bn n t ω - -B t ω|}) atTop (𝓝 0) := by
      intro T ε hε
      have : ∀ n, {ω | ∃ t ≤ T, ε < |-Bn n t ω - -B t ω|} =
          {ω | ∃ t ≤ T, ε < |Bn n t ω - B t ω|} := by
        intro n; ext ω
        simp only [Set.mem_ofPred_eq]
        have : ∀ t, |-Bn n t ω - -B t ω| = |Bn n t ω - B t ω| := by
          intro t; rw [← abs_neg]; ring_nf
        simp only [this]
      simp only [this]
      exact hconv T ε hε
    have := main_pos P (fun s ω => -B s ω) (fun n s ω => -Bn n s ω) (-k) (by linarith)
      hB' hBn' hconv'
    intro T ε hε
    have hset : ∀ n, {ω | ∃ t ≤ T, ε < |stoppedAt (Bn n) k t ω - stoppedAt B k t ω|} =
        {ω | ∃ t ≤ T, ε < |stoppedAt (fun s ω => -Bn n s ω) (-k) t ω -
          stoppedAt (fun s ω => -B s ω) (-k) t ω|} := by
      intro n; ext ω
      simp only [Set.mem_ofPred_eq, stoppedAt_neg]
      have : ∀ t, |-stoppedAt (Bn n) k t ω - -stoppedAt B k t ω| =
          |stoppedAt (Bn n) k t ω - stoppedAt B k t ω| := by
        intro t; rw [← abs_neg]; ring_nf
      simp only [this]
    simp only [hset]
    exact this T ε hε
  · subst hk
    intro T ε hε
    have hnull : ∀ n, P {ω | ∃ t ≤ T, ε < |stoppedAt (Bn n) 0 t ω - stoppedAt B 0 t ω|} = 0 := by
      intro n
      have h0 : ∀ᵐ ω ∂P, B 0 ω = 0 ∧ Bn n 0 ω = 0 := by
        filter_upwards [hB.eval_zero_ae_eq_zero, (hBn n).eval_zero_ae_eq_zero] with ω h1 h2
        exact ⟨h1, h2⟩
      rw [ae_iff] at h0
      refine measure_mono_null ?_ h0
      intro ω hω hω0
      obtain ⟨t, -, ht⟩ := hω
      have e1 : stoppedAt B 0 t ω = 0 := by
        unfold stoppedAt; rw [if_pos ⟨0, by simp, hω0.1⟩]
      have e2 : stoppedAt (Bn n) 0 t ω = 0 := by
        unfold stoppedAt; rw [if_pos ⟨0, by simp, hω0.2⟩]
      rw [e1, e2] at ht
      simp at ht
      linarith
    simp only [hnull]
    exact tendsto_const_nhds
  · exact main_pos P B Bn k hk hB hBn hconv
