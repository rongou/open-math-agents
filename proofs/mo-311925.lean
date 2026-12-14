import OMAStatements.S_mo_311925

/-
Crux: For every n : ℕ, every f : Space n → ℝ, and every measurable set
S ⊆ ℝ with volume S = 0, if f and every function partialDerivative f i
(i : Fin n) are a.e. measurable for Euclidean volume, then for almost
every x : Space n, f x ∈ S implies ∀ i : Fin n, partialDerivative f i x = 0.
-/

open OMA.S_mo_311925
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

private theorem real_deriv_zero_ae_on_null_preimage (g : ℝ → ℝ) (S : Set ℝ)
    (hS : volume S = 0) :
    ∀ᵐ t ∂volume, g t ∈ S → deriv g t = 0 := by
  classical
  let s : Set ℝ := {t | g t ∈ S ∧ deriv g t ≠ 0}
  rw [ae_iff]
  simp only [Classical.not_imp]
  change volume s = 0
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  let A (t : ℝ) : ℝ →L[ℝ] ℝ := (1 : ℝ →L[ℝ] ℝ).smulRight (deriv g t)
  have hA (t : ℝ) (ht : t ∈ s) : HasFDerivWithinAt g (A t) s t := by
    exact (differentiableAt_of_deriv_ne_zero ht.2).hasDerivAt.hasFDerivAt.hasFDerivWithinAt
  have hdet (t : ℝ) : (A t).det = deriv g t := by
    simp [A, ContinuousLinearMap.det]
  have hchoose (L : ℝ →L[ℝ] ℝ) :
      ∃ δ : ℝ≥0, δ ≠ 0 ∧ (L.det ≠ 0 → ∀ u : Set ℝ,
        ApproximatesLinearOn g L u δ → volume (g '' u) = 0 → volume u = 0) := by
    by_cases hL : L.det = 0
    · exact ⟨1, one_ne_zero, fun h => (h hL).elim⟩
    obtain ⟨m, hm, hml⟩ := exists_between (ENNReal.ofReal_pos.mpr (abs_pos.mpr hL))
    lift m to ℝ≥0 using (hml.trans_le le_top).ne
    obtain ⟨δ, hδ, hδpos⟩ := ((mul_le_addHaar_image_of_lt_det volume L hml).and
      self_mem_nhdsWithin).exists
    refine ⟨δ, ne_of_gt hδpos, fun _ u hu hgu => ?_⟩
    have h := hδ u g hu
    rw [hgu, nonpos_iff_eq_zero, mul_eq_zero] at h
    exact h.resolve_left hm.ne'
  -- On each piece, the nonzero linear model gives a lower bound on image volume.
  choose δ hδ using hchoose
  obtain ⟨u, L, _, _, hcover, happrox, heq⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt g s A hA δ
      (fun B => (hδ B).1)
  have hnull (k : ℕ) : volume (s ∩ u k) = 0 := by
    obtain ⟨t, ht, hLt⟩ := heq hs k
    apply (hδ (L k)).2 (by simpa [hLt, hdet] using ht.2) _ (happrox k)
    exact measure_mono_null (by rintro _ ⟨t, ht, rfl⟩; exact ht.1.1) hS
  refine measure_mono_null (show s ⊆ ⋃ k, s ∩ u k from ?_) (measure_iUnion_null hnull)
  rw [← inter_iUnion]
  exact subset_inter Subset.rfl hcover

private theorem partial_at_translate {n : ℕ} (f : Space n → ℝ) (i : Fin n)
    (x : Space n) (t : ℝ) :
    partialDerivative f i (x + t • EuclideanSpace.single i 1) =
      deriv (coordinateLine f i x) t := by
  unfold partialDerivative
  have h : coordinateLine f i (x + t • EuclideanSpace.single i 1) =
      fun a => coordinateLine f i x (t + a) := by
    funext a
    simp only [coordinateLine, add_smul, add_assoc]
  rw [h, deriv_comp_const_add, add_zero]

private theorem partials_zero_ae_on_null_preimage {n : ℕ}
    (f : Space n → ℝ) (hf : AEMeasurable f volume)
    (hd : ∀ i : Fin n, AEMeasurable (partialDerivative f i) volume)
    (S : Set ℝ) (hSm : MeasurableSet S) (hS : volume S = 0) :
    ∀ᵐ x ∂volume, f x ∈ S → ∀ i : Fin n, partialDerivative f i x = 0 := by
  classical
  have one_coordinate (i : Fin n) :
      ∀ᵐ x ∂volume, f x ∈ S → partialDerivative f i x = 0 := by
    let e : Space n := EuclideanSpace.single i 1
    let B : Set (Space n) := {x | f x ∈ S ∧ partialDerivative f i x ≠ 0}
    have hBm : NullMeasurableSet B volume :=
      (hf.nullMeasurable hSm).inter ((hd i).nullMeasurable (measurableSet_singleton 0)).compl
    -- Take a measurable subset with the same volume to apply Fubini.
    obtain ⟨C, hCB, hCm, hCe⟩ := hBm.exists_measurable_subset_ae_eq
    have htrans : ∀ x : Space n, ∀ᵐ t : ℝ ∂volume, x + t • e ∉ C := by
      intro x
      filter_upwards [real_deriv_zero_ae_on_null_preimage (coordinateLine f i x) S hS]
        with t ht hc
      have hb := hCB hc
      exact hb.2 (by rw [partial_at_translate]; exact ht hb.1)
    have hm : MeasurableSet {z : Space n × ℝ | z.1 + z.2 • e ∉ C} :=
      hCm.compl.preimage (by fun_prop)
    have hs : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : Space n ∂volume, x + t • e ∉ C :=
      (Measure.ae_ae_comm hm).mp (Eventually.of_forall htrans)
    obtain ⟨t, ht⟩ := hs.exists
    have hC : volume C = 0 := by
      have he : volume ((fun x : Space n => x + t • e) ⁻¹' C) = 0 := by
        simpa only [ae_iff, not_not, preimage] using ht
      rwa [measure_preimage_add_right] at he
    have hB : volume B = 0 := (measure_congr hCe).symm.trans hC
    simpa only [ae_iff, Classical.not_imp, B] using hB
  filter_upwards [ae_all_iff.2 one_coordinate] with x hx hSx i using hx i hSx

private theorem rearranged_critical_values_null {n : ℕ} (f : Space n → ℝ) :
    volume (rearranged f '' {x | x ≠ 0 ∧ 0 < rearranged f x ∧
      HasFDerivAt (rearranged f) (0 : Space n →L[ℝ] ℝ) x}) = 0 := by
  let q (r : ℝ) : ℝ := sSup (insert 0 {t : ℝ | 0 < t ∧
    volume (Metric.ball (0 : Space n) |r|) < volume {y : Space n | t < f y}})
  let K : Set ℝ := {r | HasDerivAt q 0 r}
  have hK : volume (q '' K) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
    · intro r hr
      have hd : HasDerivAt q 0 r := hr
      simpa using hd.hasFDerivAt.hasFDerivWithinAt (s := K)
    · intro r hr
      simp [ContinuousLinearMap.det]
  apply measure_mono_null _ hK
  rintro _ ⟨x, hx, rfl⟩
  -- Restrict the rearrangement to the ray through the critical point.
  let u : Space n := ‖x‖⁻¹ • x
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx.1
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), hnorm]
  have hux : ‖x‖ • u = x := by
    simp [u, smul_smul, hnorm]
  have hq (r : ℝ) : rearranged f (r • u) = q r := by
    simp [rearranged, q, norm_smul, hu, Real.norm_eq_abs]
  have hd : HasDerivAt (fun r : ℝ => r • u) u ‖x‖ := by
    simpa using (hasDerivAt_id' ‖x‖).smul_const u
  have hc : HasFDerivAt (rearranged f) (0 : Space n →L[ℝ] ℝ) (‖x‖ • u) :=
    hux.symm ▸ hx.2.2
  refine ⟨‖x‖, ?_, by rw [← hq, hux]⟩
  have hcomp := hc.comp_hasDerivAt ‖x‖ hd
  change HasDerivAt q 0 ‖x‖
  simpa only [ContinuousLinearMap.zero_apply, hq, Function.comp_def] using hcomp

private noncomputable def heightCut (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem heightCut_pos (k : ℕ) : 0 < heightCut k := by
  unfold heightCut
  positivity

private theorem heightCut_antitone : Antitone heightCut := by
  intro i j hij
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add_left (Nat.cast_le.mpr hij) 1

private theorem superlevel_iUnion {α : Type*} (g : α → ℝ) (t : ℝ) :
    {x | t < g x} = ⋃ k : ℕ, {x | t + heightCut k < g x} := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    exact ⟨k, by linarith [show heightCut k < g x - t from hk]⟩
  · rintro ⟨k, hk⟩
    linarith [heightCut_pos k]

private noncomputable def tailVolume {n : ℕ} (f : Space n → ℝ) (t : ℝ) : ℝ≥0∞ :=
  volume {x | t < f x}

private theorem tailVolume_antitone {n : ℕ} (f : Space n → ℝ) :
    Antitone (tailVolume f) :=
  fun _ _ h => measure_mono fun _ hx => h.trans_lt hx

private theorem exists_lt_tailVolume_above {n : ℕ} (f : Space n → ℝ)
    {a : ℝ≥0∞} {t : ℝ} (h : a < tailVolume f t) :
    ∃ u > t, a < tailVolume f u := by
  have hm : Monotone (fun k : ℕ => {x : Space n | t + heightCut k < f x}) :=
    fun i j hij x hx => (add_le_add_right (heightCut_antitone hij) t).trans_lt hx
  have he : tailVolume f t = ⨆ k : ℕ, tailVolume f (t + heightCut k) := by
    unfold tailVolume
    rw [superlevel_iUnion f t, hm.measure_iUnion]
  rw [he, lt_iSup_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨t + heightCut k, by linarith [heightCut_pos k], hk⟩

private theorem exists_tailVolume_lt {n : ℕ} (f : Space n → ℝ)
    (hf : AEMeasurable f volume) (hfin : ∀ t > 0, tailVolume f t < ⊤)
    {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ u : ℝ, 0 < u ∧ tailVolume f u < a := by
  let E (k : ℕ) : Set (Space n) := {x | (k : ℝ) + 1 < f x}
  have hEm (k : ℕ) : NullMeasurableSet (E k) volume :=
    hf.nullMeasurableSet_preimage (measurableSet_Ioi (a := (k : ℝ) + 1))
  have hanti : Antitone E := by
    intro i j hij x hx
    change (i : ℝ) + 1 < f x
    have hx' : (j : ℝ) + 1 < f x := hx
    exact (add_le_add_left (Nat.cast_le.mpr hij) 1).trans_lt hx'
  have hE : (⋂ k, E k) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (f x)
    have hxk : (k : ℝ) + 1 < f x := mem_iInter.mp hx k
    linarith
  have hEfin : volume (E 0) ≠ ⊤ := by
    simpa only [E, tailVolume, Nat.cast_zero, zero_add] using (hfin 1 zero_lt_one).ne
  have hEq : (⨅ k : ℕ, volume (E k)) = 0 := by
    rw [← hanti.measure_iInter hEm ⟨0, hEfin⟩, hE, measure_empty]
  obtain ⟨k, hk⟩ := iInf_lt_iff.mp (hEq.trans_lt ha)
  exact ⟨(k : ℝ) + 1, by positivity, hk⟩

private theorem rearranged_pos_level_iff {n : ℕ} [Nonempty (Fin n)]
    (f : Space n → ℝ) (hf : AEMeasurable f volume)
    (hfin : ∀ t > 0, tailVolume f t < ⊤) {x : Space n} (hx : x ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    t < rearranged f x ↔ volume (Metric.ball (0 : Space n) ‖x‖) < tailVolume f t := by
  let b := volume (Metric.ball (0 : Space n) ‖x‖)
  let H := insert (0 : ℝ) {u | 0 < u ∧ b < tailVolume f u}
  change t < sSup H ↔ b < tailVolume f t
  have H0 : (0 : ℝ) ∈ H := mem_insert _ _
  constructor
  · intro hs
    by_contra hb
    have hupper (u : ℝ) (hu : u ∈ H) : u ≤ t := by
      rcases mem_insert_iff.mp hu with rfl | hu
      · exact ht.le
      by_contra! htu
      exact hb (hu.2.trans_le (tailVolume_antitone f htu.le))
    exact hs.not_ge (csSup_le ⟨0, H0⟩ hupper)
  · intro hb
    obtain ⟨u, hu, hbu⟩ := exists_tailVolume_lt f hf hfin
      (Metric.measure_ball_pos volume (0 : Space n) (norm_pos_iff.mpr hx))
    have hH : BddAbove H := by
      refine ⟨u, fun v hv => ?_⟩
      rcases mem_insert_iff.mp hv with rfl | hv
      · exact hu.le
      by_contra! huv
      have hle : tailVolume f v ≤ tailVolume f u := tailVolume_antitone f huv.le
      exact (hv.2.trans_le hle).not_ge hbu.le
    obtain ⟨v, hv, hbv⟩ := exists_lt_tailVolume_above f hb
    exact lt_csSup_of_lt hH (mem_insert_of_mem _ ⟨ht.trans hv, hbv⟩) hv

private theorem ballVolume_eq {n : ℕ} [Nonempty (Fin n)] {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : Space n) r) =
      ENNReal.ofReal (r ^ n) * volume (Metric.ball (0 : Space n) 1) := by
  rw [Measure.addHaar_ball volume 0 hr, finrank_euclideanSpace, Fintype.card_fin]

private theorem exists_ballVolume_eq {n : ℕ} [Nonempty (Fin n)] (hn : 0 < n)
    (a : ℝ≥0∞) (ha : a ≠ ⊤) :
    ∃ r : ℝ, 0 ≤ r ∧ volume (Metric.ball (0 : Space n) r) = a := by
  let b := volume (Metric.ball (0 : Space n) 1)
  have hbfin : b ≠ ⊤ := measure_ball_lt_top.ne
  have hbpos : 0 < b := Metric.measure_ball_pos volume 0 zero_lt_one
  have hb : 0 < b.toReal := ENNReal.toReal_pos hbpos.ne' hbfin
  let c := a.toReal / b.toReal
  have hc : 0 ≤ c := div_nonneg ENNReal.toReal_nonneg hb.le
  let r : ℝ := c ^ (n : ℝ)⁻¹
  have hr : 0 ≤ r := Real.rpow_nonneg hc _
  have hpow : r ^ n = c := by
    rw [← Real.rpow_natCast]
    change (c ^ (n : ℝ)⁻¹) ^ (n : ℝ) = c
    rw [← Real.rpow_mul hc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
  refine ⟨r, hr, ?_⟩
  rw [ballVolume_eq hr, hpow]
  change ENNReal.ofReal c * b = a
  have hbof : ENNReal.ofReal b.toReal = b := ENNReal.ofReal_toReal hbfin
  rw [← hbof, ← ENNReal.ofReal_mul hc]
  change ENNReal.ofReal (a.toReal / b.toReal * b.toReal) = a
  rw [div_mul_cancel₀ _ hb.ne', ENNReal.ofReal_toReal ha]

private theorem ballVolume_strictMono {n : ℕ} [Nonempty (Fin n)] (hn : 0 < n) :
    StrictMonoOn (fun r : ℝ => volume (Metric.ball (0 : Space n) r)) (Ici 0) := by
  intro r hr s hs hrs
  change volume (Metric.ball (0 : Space n) r) < volume (Metric.ball (0 : Space n) s)
  rw [ballVolume_eq hr, ballVolume_eq hs]
  apply ENNReal.mul_lt_mul_left (Metric.measure_ball_pos volume (0 : Space n) zero_lt_one).ne'
    measure_ball_lt_top.ne
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (pow_nonneg hr n)).2
    (pow_lt_pow_left₀ hrs hr hn.ne')

private theorem rearranged_same_tails {n : ℕ} (hn : 0 < n)
    (f : Space n → ℝ) (hf : AEMeasurable f volume)
    (hfin : ∀ t > 0, tailVolume f t < ⊤) :
    AEMeasurable (rearranged f) volume ∧
      ∀ t > 0, tailVolume (rearranged f) t = tailVolume f t := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let g (x : Space n) : ℝ := if x = 0 then 0 else rearranged f x
  have hzero : ∀ᵐ x : Space n ∂volume, x ≠ 0 := by simp [ae_iff]
  have hge : g =ᵐ[volume] rearranged f := by
    filter_upwards [hzero] with x hx
    simp [g, hx]
  have hg_nonneg (x : Space n) : 0 ≤ g x := by
    unfold g
    split
    · exact le_rfl
    · exact Real.sSup_nonneg' ⟨0, mem_insert _ _, le_rfl⟩
  have hlevel (t : ℝ) (ht : 0 < t) :
      ∃ r, g ⁻¹' Ioi t = Metric.ball (0 : Space n) r \ {0} ∧
        volume (Metric.ball (0 : Space n) r) = tailVolume f t := by
    obtain ⟨r, hr, hvol⟩ := exists_ballVolume_eq (n := n) hn _ (hfin t ht).ne
    refine ⟨r, ?_, hvol⟩
    ext x
    by_cases hx : x = 0
    · subst x
      simp [g, ht.not_gt]
    simp only [mem_preimage, mem_Ioi, g, Set.mem_sdiff, mem_singleton_iff,
      hx, if_false, not_false_eq_true, and_true, Metric.mem_ball, dist_zero_right]
    rw [rearranged_pos_level_iff f hf hfin hx ht, ← hvol]
    refine ⟨fun h => lt_of_not_ge fun hle => h.not_ge (measure_mono (Metric.ball_subset_ball hle)),
      fun h => ballVolume_strictMono hn (norm_nonneg x) hr h⟩
  have hmeas_pos (t : ℝ) (ht : 0 < t) : MeasurableSet (g ⁻¹' Ioi t) := by
    obtain ⟨r, hgr, _⟩ := hlevel t ht
    rw [hgr]
    exact measurableSet_ball.diff (measurableSet_singleton 0)
  have hgm : Measurable g := measurable_of_Ioi fun t => by
    rcases lt_trichotomy 0 t with ht | rfl | ht
    · exact hmeas_pos t ht
    · change MeasurableSet {x | 0 < g x}
      rw [superlevel_iUnion g 0]
      exact MeasurableSet.iUnion fun k => by
        simpa only [zero_add, Set.preimage, mem_Ioi] using hmeas_pos (heightCut k) (heightCut_pos k)
    · have : g ⁻¹' Ioi t = univ := eq_univ_of_forall fun x => ht.trans_le (hg_nonneg x)
      rw [this]
      exact MeasurableSet.univ
  refine ⟨hgm.aemeasurable.congr hge, fun t ht => ?_⟩
  obtain ⟨r, hgr, hvol⟩ := hlevel t ht
  calc
    tailVolume (rearranged f) t = volume (g ⁻¹' Ioi t) := by
      apply measure_congr
      filter_upwards [hge] with x hx
      change (t < rearranged f x) = (t < g x)
      rw [hx]
    _ = volume (Metric.ball (0 : Space n) r \ {0}) := by rw [hgr]
    _ = tailVolume f t := (measure_sdiff_null (measure_singleton 0)).trans hvol

private theorem measures_eq_on_positive (μ ν : Measure ℝ)
    (hfin : ∀ t > 0, μ (Ioi t) < ⊤)
    (htails : ∀ t > 0, μ (Ioi t) = ν (Ioi t))
    (S : Set ℝ) (hSm : MeasurableSet S) (hS : S ⊆ Ioi 0) :
    μ S = ν S := by
  -- The restrictions above each positive cutoff are finite.
  have hrestrict (c : ℝ) (hc : 0 < c) : μ.restrict (Ioi c) = ν.restrict (Ioi c) := by
    let μc := μ.restrict (Ioi c)
    let νc := ν.restrict (Ioi c)
    have htotal : μc univ = νc univ := by
      simpa [μc, νc, Measure.restrict_apply] using htails c hc
    have : IsFiniteMeasure μc := ⟨by simpa [μc, Measure.restrict_apply] using hfin c hc⟩
    have : IsFiniteMeasure νc := ⟨htotal ▸ measure_lt_top μc univ⟩
    change μc = νc
    apply Measure.ext_of_Iic
    intro t
    have htail : μc (Ioi t) = νc (Ioi t) := by
      simp only [μc, νc, Measure.restrict_apply measurableSet_Ioi, Ioi_inter_Ioi]
      exact htails (max t c) (hc.trans_le (le_max_right t c))
    rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_lt_top μc _).ne,
      measure_compl measurableSet_Ioi (measure_lt_top νc _).ne, htotal, htail]
  -- Exhaust the positive part by letting the cutoff decrease to zero.
  let E (k : ℕ) := S ∩ Ioi (heightCut k)
  have hE : (⋃ k, E k) = S := by
    ext x
    simp only [E, mem_iUnion, mem_inter_iff, mem_Ioi]
    constructor
    · rintro ⟨k, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < x from hS hx)
      exact ⟨k, hx, hk⟩
  have hm : Monotone E := fun i j hij => inter_subset_inter_right _
    (fun _ hx => (heightCut_antitone hij).trans_lt hx)
  have heq (k : ℕ) : μ (E k) = ν (E k) := by
    have h := congrArg (fun m : Measure ℝ => m S) (hrestrict _ (heightCut_pos k))
    simpa only [E, Measure.restrict_apply hSm] using h
  rw [← hE, hm.measure_iUnion, hm.measure_iUnion]
  exact iSup_congr heq

private theorem rearranged_same_positive_values {n : ℕ} (hn : 0 < n)
    (f : Space n → ℝ) (hf : AEMeasurable f volume)
    (hfin : ∀ t : ℝ, 0 < t → volume {x | t < f x} < ⊤)
    (S : Set ℝ) (hSm : MeasurableSet S) (hS : S ⊆ Ioi 0) :
    volume (rearranged f ⁻¹' S) = volume (f ⁻¹' S) := by
  obtain ⟨hg, htails⟩ := rearranged_same_tails hn f hf hfin
  have h (t : ℝ) :
      Measure.map f volume (Ioi t) = tailVolume f t :=
    Measure.map_apply_of_aemeasurable hf measurableSet_Ioi
  have h' (t : ℝ) :
      Measure.map (rearranged f) volume (Ioi t) = tailVolume (rearranged f) t :=
    Measure.map_apply_of_aemeasurable hg measurableSet_Ioi
  have he := measures_eq_on_positive (Measure.map f volume) (Measure.map (rearranged f) volume)
    (fun t ht => (h t).trans_lt (hfin t ht)) (fun t ht => (h t).trans ((htails t ht).symm.trans (h' t).symm))
    S hSm hS
  rw [Measure.map_apply_of_aemeasurable hf hSm, Measure.map_apply_of_aemeasurable hg hSm] at he
  exact he.symm

theorem OMA.solution : type_of% @OMA.S_mo_311925.main := by
  intro n hn p hp f hf hnonneg hfin
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let C : Set (Space n) := {x | 0 < rearranged f x ∧
    HasFDerivAt (rearranged f) (0 : Space n →L[ℝ] ℝ) x}
  let C' : Set (Space n) := {x | x ≠ 0 ∧ x ∈ C}
  let D : Set (Space n) := {x | 0 < f x ∧ ∀ i : Fin n, partialDerivative f i x = 0}
  have hC' : volume C = volume C' := by
    apply measure_congr
    have hzero : ∀ᵐ x : Space n ∂volume, x ≠ 0 := by
      simp [ae_iff]
    filter_upwards [hzero] with x hx
    apply propext
    change (x ∈ C ↔ x ≠ 0 ∧ x ∈ C)
    simp [hx]
  obtain ⟨S, hCS, hSm, hS⟩ :=
    exists_measurable_superset_of_null (rearranged_critical_values_null f)
  let T := S ∩ Ioi (0 : ℝ)
  have hTm : MeasurableSet T := hSm.inter measurableSet_Ioi
  have hT : volume T = 0 := measure_mono_null inter_subset_left hS
  have hCsub : C' ⊆ rearranged f ⁻¹' T :=
    fun x hx => ⟨hCS ⟨x, hx, rfl⟩, hx.2.1⟩
  have ha := partials_zero_ae_on_null_preimage f hf.1.aestronglyMeasurable.aemeasurable
    (fun i => (hf.2 i).2.aestronglyMeasurable.aemeasurable) T hTm hT
  have hD : f ⁻¹' T ≤ᵐ[volume] D := by
    filter_upwards [ha] with x hx hxt
    exact ⟨hxt.2, hx hxt⟩
  exact hC'.trans_le ((measure_mono hCsub).trans
    ((rearranged_same_positive_values hn f hf.1.aestronglyMeasurable.aemeasurable hfin T
      hTm inter_subset_right).trans_le (measure_mono_ae hD)))
