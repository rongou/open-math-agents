import OMAStatements.S_mo_320673
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Source: https://mathoverflow.net/questions/320673
Credit: @Midvoy

Each level is a running supremum. Right continuity is exactly the absence
of a new record separated from the old supremum immediately after a time.
Monotonicity supplies left limits and finite variation. At the endpoint
exponent, such an immediate record can occur even for a deterministic,
continuous path of bounded variation with its canonical scalar lift.
-/

namespace OMA.S_mo_320673

open Set Filter MeasureTheory
open scoped Topology

private lemma values_mono (q : ℝ → ℝ → ℝ) {s t : ℝ} (h : s ≤ t) :
    values q s ⊆ values q t := by
  rintro v (hz | ⟨a, b, ha, hab, hb, hv⟩)
  · exact Or.inl hz
  · exact Or.inr ⟨a, b, ha, hab, hb.trans h, hv⟩

private lemma values_ne (q : ℝ → ℝ → ℝ) (t : ℝ) : (values q t).Nonempty :=
  ⟨0, Or.inl rfl⟩

private lemma extended_finite (q : ℝ → ℝ → ℝ) (t : ℝ) :
    extendedPeak q t ≠ ⊤ ↔ BddAbove (values q t) := by
  constructor
  · intro h
    refine ⟨(extendedPeak q t).toReal, ?_⟩
    rintro v (rfl | ⟨s, u, hs, hsu, hu, rfl⟩)
    · exact ENNReal.toReal_nonneg
    · apply (ENNReal.ofReal_le_iff_le_toReal h).mp
      exact le_iSup (fun z : window t => ENNReal.ofReal (q z.1.1 z.1.2))
        ⟨(s,u), hs, hsu, hu⟩
  · rintro ⟨C, hC⟩
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    apply iSup_le
    intro z
    exact ENNReal.ofReal_le_ofReal (hC (Or.inr ⟨_, _, z.2.1, z.2.2.1, z.2.2.2, rfl⟩))

private lemma peak_as_real (q : ℝ → ℝ → ℝ) (T t : ℝ) :
    peak q T t = (extendedPeak q (min t T)).toReal := by
  let v := min t T
  change sSup (values q v) = (extendedPeak q v).toReal
  by_cases hb : BddAbove (values q v)
  · have he := (extended_finite q v).mpr hb
    have hz : 0 ≤ sSup (values q v) := le_csSup hb (Or.inl rfl)
    apply le_antisymm
    · apply csSup_le (values_ne _ _)
      rintro a (rfl | ⟨s, u, hs, hsu, hu, rfl⟩)
      · exact ENNReal.toReal_nonneg
      · exact (ENNReal.ofReal_le_iff_le_toReal he).mp
          (le_iSup (fun z : window v => ENNReal.ofReal (q z.1.1 z.1.2)) ⟨(s,u), hs, hsu, hu⟩)
    · apply (ENNReal.le_ofReal_iff_toReal_le he hz).mp
      apply iSup_le
      intro z
      exact ENNReal.ofReal_le_ofReal (le_csSup hb (Or.inr ⟨_, _, z.2.1, z.2.2.1, z.2.2.2, rfl⟩))
  · have he : extendedPeak q v = ⊤ := not_ne_iff.mp (fun h => hb ((extended_finite q v).mp h))
    rw [Real.sSup_of_not_bddAbove hb, he, ENNReal.toReal_top]

private lemma peak_adapted {Ω : Type} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ m) (T : ℝ)
    (q : Ω → ℝ → ℝ → ℝ) (h : regularIncrements ℱ T q) :
    Adapted ℱ (fun t ω => peak (q ω) T t) := by
  intro t
  let v := min t T
  have sub : window v ⊆ window T := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans (min_le_right _ _)⟩
  have mpeak : Measurable[ℱ t] (fun ω => extendedPeak (q ω) v) := by
    have meas (z : window v) : Measurable[ℱ t] (fun ω => ENNReal.ofReal (q ω z.1.1 z.1.2)) :=
      ENNReal.measurable_ofReal.comp ((h.1 z.1 (sub z.2)).mono
        (ℱ.mono (z.2.2.2.trans (min_le_left _ _))) le_rfl)
    have cont (ω : Ω) : Continuous (fun z : window v => ENNReal.ofReal (q ω z.1.1 z.1.2)) :=
      ENNReal.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp ((h.2 ω).mono sub))
    have hm := measurable_iSup_of_lowerSemicontinuous meas (fun ω => (cont ω).lowerSemicontinuous)
    have heq : (fun ω => extendedPeak (q ω) v) =
        ⨆ z : window v, (fun ω => ENNReal.ofReal (q ω z.1.1 z.1.2)) := by
      funext ω
      rw [iSup_apply]
      rfl
    rw [heq]
    exact hm
  change Measurable[ℱ t] (fun ω => peak (q ω) T t)
  have heq : (fun ω => peak (q ω) T t) =
      ENNReal.toReal ∘ (fun ω => extendedPeak (q ω) v) :=
    funext (fun ω => peak_as_real (q ω) T t)
  rw [heq]
  exact ENNReal.measurable_toReal.comp mpeak

private lemma le_peak {q : ℝ → ℝ → ℝ} {T t v : ℝ} (hb : BddAbove (values q T))
    (hv : v ∈ values q (min t T)) : v ≤ peak q T t :=
  le_csSup (hb.mono (values_mono q (min_le_right t T))) hv

private lemma peak_mono {q : ℝ → ℝ → ℝ} {T : ℝ} (hb : BddAbove (values q T)) :
    Monotone (peak q T) := by
  intro t u h
  apply csSup_le (values_ne _ _)
  exact fun _ hv => le_peak hb (values_mono q (min_le_min_right T h) hv)

private lemma test_iff {q : ℝ → ℝ → ℝ} {T t : ℝ} (hb : BddAbove (values q T)) :
    incrementCondition T q t ↔
      ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ peak q T (t+h) ≤ peak q T t + ε := by
  constructor
  · intro hc ε he
    obtain ⟨h, hh, hnew⟩ := hc ε he
    refine ⟨h, hh, csSup_le (values_ne _ _) ?_⟩
    rintro v (rfl | ⟨s, u, hs, hsu, hu, rfl⟩)
    · have hz : (0 : ℝ) ≤ peak q T t := le_peak hb (Or.inl rfl)
      linarith
    · rcases le_or_gt u t with h | h
      · have hold : q s u ≤ peak q T t :=
          le_peak hb (Or.inr ⟨s, u, hs, hsu, le_min h (hu.trans (min_le_right _ _)), rfl⟩)
        linarith
      · exact hnew s u hs hsu h hu
  · intro hc ε he
    obtain ⟨h, hh, hbound⟩ := hc ε he
    exact ⟨h, hh, fun s u hs hsu _ hu =>
      (le_peak hb (Or.inr ⟨s, u, hs, hsu, hu, rfl⟩)).trans hbound⟩

private lemma rc_iff {f : ℝ → ℝ} (hf : Monotone f) (t : ℝ) :
    ContinuousWithinAt f (Ici t) t ↔
      ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ f (t+h) ≤ f t + ε := by
  rw [Metric.continuousWithinAt_iff]
  constructor
  · intro hc ε he
    obtain ⟨δ, hd, hδ⟩ := hc ε he
    have hx : t + δ/2 ∈ Ici t := by change t ≤ _; linarith
    have hdist : dist (t + δ/2) t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx)]; linarith
    have hv := hδ hx hdist
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf hx))] at hv
    exact ⟨δ/2, by linarith, by linarith⟩
  · intro hc ε he
    obtain ⟨h, hh, hbound⟩ := hc (ε/2) (by linarith)
    refine ⟨h, hh, ?_⟩
    intro x hx hdist
    change t ≤ x at hx
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx)] at hdist
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf hx))]
    have hle := hf (show x ≤ t + h by linarith)
    linarith

private lemma running_rc {q r : ℝ → ℝ → ℝ} {T : ℝ}
    (hq : BddAbove (values q T)) (hr : BddAbove (values r T)) (t : ℝ) :
    ContinuousWithinAt (running T q r) (Ici t) t ↔
      incrementCondition T q t ∧ incrementCondition T r t := by
  have mq := peak_mono hq
  have mr := peak_mono hr
  have mm : Monotone (running T q r) := fun _ _ h => add_le_add (mq h) (mr h)
  rw [rc_iff mm, test_iff hq, test_iff hr]
  constructor
  · intro h
    have both : ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧
        peak q T (t+h) ≤ peak q T t + ε ∧ peak r T (t+h) ≤ peak r T t + ε := by
      intro ε he
      obtain ⟨h, hh, hsum⟩ := h ε he
      have hi : t ≤ t+h := by linarith
      change peak q T (t+h) + peak r T (t+h) ≤ peak q T t + peak r T t + ε at hsum
      exact ⟨h, hh, by linarith [mr hi], by linarith [mq hi]⟩
    constructor
    · intro ε he
      obtain ⟨h, hh, hq', _⟩ := both ε he
      exact ⟨h, hh, hq'⟩
    · intro ε he
      obtain ⟨h, hh, _, hr'⟩ := both ε he
      exact ⟨h, hh, hr'⟩
  · rintro ⟨hq', hr'⟩ ε he
    obtain ⟨h, hh, h1⟩ := hq' (ε/2) (by linarith)
    obtain ⟨k, hk, h2⟩ := hr' (ε/2) (by linarith)
    refine ⟨min h k, lt_min hh hk, ?_⟩
    have h3 := mq (add_le_add_right (min_le_left h k) t)
    have h4 := mr (add_le_add_right (min_le_right h k) t)
    unfold running
    linarith

private lemma zero_local {Ω : Type} {m : MeasurableSpace Ω}
    (ℱ : Filtration ℝ m) (μ : Measure Ω) : LocalMart ℱ μ (fun _ _ => 0) := by
  refine ⟨fun _ _ => ⊤, ?_, ?_, ?_⟩
  · intro n t
    simp
  · exact Filter.Eventually.of_forall fun _ =>
      ⟨monotone_const, fun _ => ⟨0, le_top⟩⟩
  · intro n
    rw [stoppedProcess_const_top]
    exact martingale_zero ℝ ℱ μ

private lemma mono_bv {f : ℝ → ℝ} (hf : Monotone f) (a b : ℝ) :
    BoundedVariationOn f (Icc a b) := by
  apply (hf.monotoneOn (Icc a b)).boundedVariationOn (C := |f a| + |f b|)
  intro x hx
  apply abs_le.mpr
  constructor
  · linarith [hf hx.1, neg_abs_le (f a), abs_nonneg (f b)]
  · linarith [hf hx.2, le_abs_self (f b), abs_nonneg (f a)]

private lemma process_criterion {Ω : Type} {m : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℝ m) (T : ℝ) (q r : Ω → ℝ → ℝ → ℝ)
    (hb : ∀ᵐ ω ∂μ, BddAbove (values (q ω) T) ∧ BddAbove (values (r ω) T)) :
    Semimart ℱ μ (fun t ω => running T (q ω) (r ω) t) ↔
      Adapted ℱ (fun t ω => running T (q ω) (r ω) t) ∧
        ∀ᵐ ω ∂μ, ∀ t, incrementCondition T (q ω) t ∧ incrementCondition T (r ω) t := by
  constructor
  · rintro ⟨ha, hc, _⟩
    refine ⟨ha, ?_⟩
    filter_upwards [hb, hc] with ω h c
    exact fun t => (running_rc h.1 h.2 t).mp (c t).1
  · rintro ⟨ha, htest⟩
    have facts : ∀ᵐ ω ∂μ, Cadlag (running T (q ω) (r ω)) ∧
        ∀ a b : ℝ, BoundedVariationOn (running T (q ω) (r ω)) (Icc a b) := by
      filter_upwards [hb, htest] with ω h ht
      have hm : Monotone (running T (q ω) (r ω)) :=
        fun _ _ hle => add_le_add (peak_mono h.1 hle) (peak_mono h.2 hle)
      exact ⟨fun t => ⟨(running_rc h.1 h.2 t).mpr (ht t), _, hm.tendsto_leftLim t⟩,
        mono_bv hm⟩
    refine ⟨ha, facts.mono (fun _ h => h.1), (fun _ _ => 0),
      (fun t ω => running T (q ω) (r ω) t), zero_local ℱ μ, ha, ?_⟩
    filter_upwards [facts] with ω h
    exact ⟨fun _ => ⟨continuousWithinAt_const, 0, tendsto_const_nhds⟩, h.1, h.2,
      fun _ => (zero_add _).symm⟩

private lemma cusp_increment {s u : ℝ} (h : s ≤ u) :
    0 ≤ cusp u - cusp s ∧ (cusp u - cusp s) ^ 2 ≤ u-s := by
  have hm : cusp s ≤ cusp u := Real.sqrt_le_sqrt (by linarith)
  have hs : 0 ≤ cusp s := Real.sqrt_nonneg _
  have ha : cusp s ^ 2 = max (s-1) 0 := Real.sq_sqrt'
  have hb : cusp u ^ 2 = max (u-1) 0 := Real.sq_sqrt'
  have hc : max (u-1) 0 - max (s-1) 0 ≤ u-s := by
    rcases le_total u 1 with hu | hu
    · rw [max_eq_right (by linarith : u-1 ≤ 0), max_eq_right (by linarith : s-1 ≤ 0)]
      linarith
    · rw [max_eq_left (by linarith : 0 ≤ u-1)]
      linarith [le_max_left (s-1) 0]
  exact ⟨sub_nonneg.mpr hm, by nlinarith [mul_nonneg hs (sub_nonneg.mpr hm)]⟩

private lemma cusp_levels {s u : ℝ} (h : s < u) :
    first cusp (fun _ => 0) s u ≤ 1 ∧
      second (scalarArea cusp) (fun _ _ => 0) s u ≤ 1/2 := by
  obtain ⟨hp, hs⟩ := cusp_increment h.le
  have hgap : 0 < u-s := sub_pos.mpr h
  have hsqrt := Real.sqrt_pos.mpr hgap
  simp only [first, second, scalarArea, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg hp, abs_of_nonneg (by positivity : 0 ≤ (cusp u - cusp s)^2/2)]
  constructor
  · apply (div_le_iff₀ hsqrt).mpr
    simpa [abs_of_nonneg hp] using Real.abs_le_sqrt hs
  · apply (div_le_iff₀ hgap).mpr
    linarith

private lemma cusp_attains {u : ℝ} (hu : 1 < u) :
    first cusp (fun _ => 0) 1 u = 1 ∧
      second (scalarArea cusp) (fun _ _ => 0) 1 u = 1/2 := by
  have hp : 0 < u-1 := sub_pos.mpr hu
  have hroot := Real.sqrt_pos.mpr hp
  simp only [first, second, scalarArea, cusp, sub_self, Real.sqrt_zero, sub_zero,
    Real.norm_eq_abs, abs_of_nonneg hroot.le, Real.sq_sqrt hp.le,
    abs_of_nonneg (by positivity : 0 ≤ (u-1)/2)]
  exact ⟨div_self hroot.ne', (div_eq_iff hp.ne').mpr (by linarith)⟩

private lemma example_value (t : ℝ) :
    exampleDistance t = if t ≤ 1 then 0 else 3/2 := by
  let q := first cusp (fun _ => 0)
  let r := second (scalarArea cusp) (fun _ _ => 0)
  have bounds {p : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
      (h : ∀ s u, s < u → p s u ≤ C) (v : ℝ) : C ∈ upperBounds (values p v) := by
    rintro _ (rfl | ⟨s, u, _, hsu, _, rfl⟩)
    · exact hC
    · exact h s u hsu
  have hq : ∀ v, (1 : ℝ) ∈ upperBounds (values q v) :=
    bounds (by norm_num) (fun _ _ h => (cusp_levels h).1)
  have hr : ∀ v, (1/2 : ℝ) ∈ upperBounds (values r v) :=
    bounds (by norm_num) (fun _ _ h => (cusp_levels h).2)
  change peak q 2 t + peak r 2 t = _
  split_ifs with ht
  · have zero {p : ℝ → ℝ → ℝ} (hb : BddAbove (values p 2))
        (h : ∀ s u, s < u → u ≤ 1 → p s u = 0) : peak p 2 t = 0 := by
      refine le_antisymm (csSup_le (values_ne _ _) ?_) (le_peak hb (Or.inl rfl))
      rintro _ (rfl | ⟨s, u, _, hsu, hle, rfl⟩)
      · exact le_rfl
      · exact (h s u hsu ((hle.trans (min_le_left _ _)).trans ht)).le
    have cz : ∀ v : ℝ, v ≤ 1 → cusp v = 0 := fun _ h =>
      Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [zero ⟨1, hq 2⟩ (by
      intro s u h hu
      simp [q, first, cz s (h.le.trans hu), cz u hu]),
      zero ⟨1/2, hr 2⟩ (by
      intro s u h hu
      simp [r, second, scalarArea, cz s (h.le.trans hu), cz u hu]), add_zero]
  · have hu : 1 < min t 2 := lt_min (lt_of_not_ge ht) (by norm_num)
    obtain ⟨a, b⟩ := cusp_attains hu
    have eqpeak {p : ℝ → ℝ → ℝ} {C : ℝ}
        (hb : ∀ v, C ∈ upperBounds (values p v)) (att : p 1 (min t 2) = C) :
        peak p 2 t = C :=
      le_antisymm (csSup_le (values_ne _ _) (hb _))
        (le_peak ⟨C, hb 2⟩ (Or.inr ⟨1, min t 2, by norm_num, hu, le_rfl, att⟩))
    rw [eqpeak hq a, eqpeak hr b]
    norm_num

private lemma example_not_rc : ¬ ContinuousWithinAt exampleDistance (Ici 1) 1 := by
  intro hc
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousWithinAt_iff.mp hc 1 (by norm_num)
  have h : 1 < 1 + δ/2 := by linarith
  have close : dist (1+δ/2) 1 < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h.le)]; linarith
  have hn := hδ h.le close
  rw [example_value, if_neg (not_le.mpr h), example_value, if_pos le_rfl] at hn
  norm_num [Real.dist_eq] at hn

private lemma cusp_semimart :
    Semimart (Filtration.const ℝ (inferInstance : MeasurableSpace Unit) le_rfl)
      (Measure.dirac ()) (fun t _ => cusp t) := by
  have hcon : Continuous cusp := Real.continuous_sqrt.comp (continuous_id.sub continuous_const)
  have hcad : Cadlag cusp := fun t =>
    ⟨hcon.continuousAt.continuousWithinAt, cusp t, hcon.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  have hm : Monotone cusp := fun _ _ h => Real.sqrt_le_sqrt (sub_le_sub_right h 1)
  have ha : Adapted (Filtration.const ℝ (inferInstance : MeasurableSpace Unit) le_rfl)
      (fun t (_ : Unit) => cusp t) :=
    fun _ => measurable_const
  refine ⟨ha, Filter.Eventually.of_forall (fun _ => hcad), (fun _ _ => 0),
    (fun t _ => cusp t), zero_local _ _, ha, Filter.Eventually.of_forall ?_⟩
  exact fun _ => ⟨fun _ => ⟨continuousWithinAt_const, 0, tendsto_const_nhds⟩, hcad,
    mono_bv hm, fun _ => (zero_add _).symm⟩

end OMA.S_mo_320673

open OMA.S_mo_320673 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_320673.main := by
  refine ⟨?_, ?_, ?_, ⟨cusp_semimart, ?_⟩, example_value, ?_⟩
  · intro q r T
    rw [ENNReal.add_ne_top, extended_finite, extended_finite]
  · intro Ω m ℱ T q r hq hr t
    exact (peak_adapted ℱ T q hq t).add (peak_adapted ℱ T r hr t)
  · intro E F Ω _ _ m μ _ ℱ T _ x a y b
    exact process_criterion μ ℱ T _ _
  · intro s u v
    unfold scalarArea
    ring
  · intro Z hz hsemi
    have hpoint (t : ℝ) : Z t () = exampleDistance t := by
      simpa [Filter.EventuallyEq] using hz t
    have hc : Cadlag (fun t => Z t ()) := by
      simpa using hsemi.2.1
    apply example_not_rc
    have heq : (fun t => Z t ()) = exampleDistance := funext hpoint
    rw [heq] at hc
    exact (hc 1).1
