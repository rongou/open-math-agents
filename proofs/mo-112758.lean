import OMAStatements.S_mo_112758

-- The diagonal radius lemma is the crux.
-- For every H G : ℝ≥0 → ℝ, if for every a b : ℝ≥0 with 0 < a ≤ b we have H b ≤ H a
-- and Tendsto G (𝓝[>] 0) atTop, there exists a monotone d : ℝ≥0 → ℝ≥0
-- with (∀ r : ℝ≥0, 2 * r ≤ d r) and Tendsto d (𝓝[>] 0) (𝓝 0),
-- such that for every B : ℝ≥0 with 0 < B, eventually in r at 𝓝[>] 0
-- both B * r ≤ d r and H (d r) ≤ G (B * r) hold.

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal
open OMA.S_mo_112758

set_option maxHeartbeats 1000000 in
private lemma diagonalRadius (H G : ℝ≥0 → ℝ)
    (hH : ∀ ⦃a b⦄, 0 < a → a ≤ b → H b ≤ H a)
    (hG : Tendsto G (𝓝[>] 0) atTop) :
    ∃ d : ℝ≥0 → ℝ≥0, Monotone d ∧ (∀ r, 2 * r ≤ d r) ∧
      Tendsto d (𝓝[>] 0) (𝓝 0) ∧
      ∀ B : ℝ≥0, 0 < B → ∀ᶠ r in 𝓝[>] 0, B * r ≤ d r ∧ H (d r) ≤ G (B * r) := by
  classical
  let δ : ℕ → ℝ≥0 := fun k => ((k : ℝ≥0) + 1)⁻¹
  have δpos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have δanti : Antitone δ := by
    intro a b hab
    dsimp [δ]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  have δlim : Tendsto δ atTop (𝓝 0) := by
    have hcast : Tendsto (fun k : ℕ => (k : ℝ≥0)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    have hadd : Tendsto (fun k : ℕ => (k : ℝ≥0) + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) hcast
    exact tendsto_inv_atTop_zero.comp hadd
  have small (k : ℕ) : ∃ t : ℝ≥0, 0 < t ∧ ∀ s : ℝ≥0, 0 < s → s ≤ t → H (δ k) ≤ G s := by
    have he := tendsto_atTop.1 hG (H (δ k))
    obtain ⟨t, ht, hsub⟩ := (nhdsGT_basis_Ioc (0 : ℝ≥0)).mem_iff.mp he
    exact ⟨t, ht, fun s hs hst => hsub ⟨hs, hst⟩⟩
  choose τ τpos τle using small
  let σ (k : ℕ) : ℝ≥0 := min (τ (k + 1)) (δ (k + 1)) / ((↑(k + 1) : ℝ≥0) + 1)
  have σpos (k : ℕ) : 0 < σ k := by
    dsimp [σ]
    exact div_pos (lt_min (τpos _) (δpos _)) (by positivity)
  have σle (k : ℕ) : σ k ≤ δ (k + 1) := by
    exact (div_le_self zero_le (le_add_of_nonneg_left zero_le)).trans
      (min_le_right _ _)
  have σsmall (r : ℝ≥0) (hr : 0 < r) : ∃ k, σ k < r := by
    have hsucc : Tendsto (fun k : ℕ => k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
    have he : ∀ᶠ k in atTop, δ (k + 1) < r :=
      (δlim.comp hsucc).eventually (gt_mem_nhds hr)
    obtain ⟨k, hk⟩ := he.exists
    exact ⟨k, (σle k).trans_lt hk⟩
  let idx (r : ℝ≥0) : ℕ := if hr : 0 < r then Nat.find (σsmall r hr) else 0
  have idxSpec {r : ℝ≥0} (hr : 0 < r) : σ (idx r) < r := by
    simpa only [idx, dif_pos hr] using Nat.find_spec (σsmall r hr)
  have idxMin {r : ℝ≥0} (hr : 0 < r) {j : ℕ} (hj : j < idx r) : r ≤ σ j := by
    simp only [idx, dif_pos hr] at hj
    exact le_of_not_gt (Nat.find_min (σsmall r hr) hj)
  have hpos : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  have idxlim : Tendsto idx (𝓝[>] 0) atTop := by
    apply tendsto_atTop.2
    have hsmall (K : ℕ) : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, ∀ j < K, r ≤ σ j := by
      induction K with
      | zero => simp
      | succ K ih =>
        have hK := (gt_mem_nhds (σpos K)).filter_mono
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ≥0) ≤ 𝓝 0)
        filter_upwards [ih, hK] with r hr hK j hj
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
        · exact hr j h
        · exact hK.le
    intro K
    filter_upwards [hpos, hsmall K] with r hr hsmall
    exact le_of_not_gt (fun hk => (not_lt_of_ge (hsmall _ hk)) (idxSpec hr))
  let d (r : ℝ≥0) := if 0 < r then max (2 * r) (δ (idx r)) else 0
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : 0 < a
    · have hb := ha.trans_le hab
      simp only [d, if_pos ha, if_pos hb]
      refine max_le_max (mul_le_mul_of_nonneg_left hab zero_le) (δanti ?_)
      exact le_of_not_gt (fun h => (not_lt_of_ge (hab.trans (idxMin hb h))) (idxSpec ha))
    · simp [d, ha]
  · intro r
    by_cases hr : 0 < r
    · simp only [d, if_pos hr]
      exact le_max_left _ _
    · have : r = 0 := le_antisymm (le_of_not_gt hr) zero_le
      simp [d, this]
  · have hlim : Tendsto (fun r : ℝ≥0 => max (2 * r) (δ (idx r))) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun r : ℝ≥0 => r) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero, max_self, Function.comp_def] using
        ((tendsto_const_nhds (x := (2 : ℝ≥0))).mul hid).max (δlim.comp idxlim)
    exact hlim.congr' (hpos.mono fun r hr => (if_pos hr).symm)
  · intro B hB
    obtain ⟨K, hK⟩ := exists_nat_gt B
    filter_upwards [hpos, tendsto_atTop.1 idxlim (K + 1)] with r hr hrK
    obtain ⟨k, hk⟩ : ∃ k, idx r = k + 1 := ⟨idx r - 1, by omega⟩
    have hbr : B * r ≤ min (τ (k + 1)) (δ (k + 1)) := by
      have hbound : r ≤ σ k := idxMin hr (by omega)
      have hcast : B ≤ (↑(k + 1) : ℝ≥0) + 1 := by
        exact hK.le.trans ((Nat.cast_le.mpr (show K ≤ k + 1 by omega)).trans (le_add_of_nonneg_right zero_le_one))
      exact (mul_le_mul_of_nonneg_right hcast zero_le).trans (by
        rw [mul_comm]
        exact (le_div_iff₀ (by positivity)).1 hbound)
    have hd : δ (k + 1) ≤ d r := by
      simp only [d, if_pos hr, hk]
      exact le_max_right _ _
    exact ⟨(hbr.trans (min_le_right _ _)).trans hd,
      (hH (δpos _) hd).trans (τle _ _ (mul_pos hB hr) (hbr.trans (min_le_left _ _)))⟩

private lemma finiteCover {X : Type*} [MetricSpace X] {F : Set X}
    (hF : IsCompact F) {r : ℝ≥0} (hr : 0 < r) : N r F ≠ ⊤ := by
  have hr' : (0 : ℝ) < (r / 2 : ℝ≥0) := by
    exact_mod_cast (show 0 < r / 2 from div_pos hr (by norm_num))
  obtain ⟨A, hA, hsub⟩ := Metric.totallyBounded_iff.mp hF.totallyBounded _ hr'
  have hcover : Metric.IsCover (r / 2) F A :=
    Metric.isCover_iff_subset_iUnion_closedBall.mpr
      (hsub.trans (iUnion₂_mono fun a _ => Metric.ball_subset_closedBall))
  have hle := (Metric.coveringNumber_two_mul_le_externalCoveringNumber (r / 2) F).trans
    hcover.externalCoveringNumber_le_encard
  have heq : 2 * (r / 2) = r := by ring
  rw [heq] at hle
  exact ne_of_lt (hle.trans_lt (Set.encard_lt_top_iff.mpr hA))

private lemma entropyAnti {X : Type*} [MetricSpace X] {F : Set X}
    (hF : IsCompact F) : ∀ ⦃a b : ℝ≥0⦄, 0 < a → a ≤ b →
      entropy b F ≤ entropy a F := by
  intro a b ha hab
  have hle := ENat.toNat_le_toNat (Metric.coveringNumber_anti (A := F) hab) (finiteCover hF ha)
  by_cases hF' : F.Nonempty
  · have hbtop := finiteCover hF (ha.trans_le hab)
    have hb : 0 < N b F := Metric.coveringNumber_pos_iff.mpr hF'
    have hb' : 0 < (N b F).toNat := by
      have hc : ((N b F).toNat : ℕ∞) = N b F := ENat.coe_toNat hbtop
      exact_mod_cast (show 0 < ((N b F).toNat : ℕ∞) by rw [hc]; exact hb)
    exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hb') (by exact_mod_cast hle)
  · simp [Set.not_nonempty_iff_eq_empty.mp hF', entropy]

private lemma entropyTendsto {X : Type*} [MetricSpace X] {F : Set X}
    (hF : IsCompact F) (hFi : F.Infinite) :
    Tendsto (fun r => entropy r F) (𝓝[>] 0) atTop := by
  have hid : Tendsto (fun r : ℝ≥0 => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r : ℝ≥0 => 2 * r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ≥0))).mul hid
  have hnat : Tendsto (fun r => (N r F).toNat) (𝓝[>] 0) atTop := by
    apply tendsto_atTop.2
    intro k
    obtain ⟨A, hAF, hAk⟩ := hFi.exists_subset_card_eq k
    have hsep : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0,
        ∀ p ∈ (↑A : Set X) ×ˢ (↑A : Set X), p.1 ≠ p.2 → 2 * r < nndist p.1 p.2 := by
      apply (A.finite_toSet.prod A.finite_toSet).eventually_all.2
      intro p _
      by_cases hp : p.1 = p.2
      · simp [hp]
      · have hdist : (0 : ℝ≥0) < nndist p.1 p.2 :=
          pos_iff_ne_zero.mpr (fun hz => hp (nndist_eq_zero.mp hz))
        filter_upwards [hlim.eventually (gt_mem_nhds hdist)] with r hr using fun _ => hr
    have hpos : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
    filter_upwards [hsep, hpos] with r hr hrpos
    have hs : Metric.IsSeparated (↑(2 * r : ℝ≥0) : ℝ≥0∞) (↑A : Set X) := by
      intro x hx y hy hxy
      rw [edist_nndist, ENNReal.coe_lt_coe]
      exact hr (x, y) ⟨hx, hy⟩ hxy
    have hle := (hs.encard_le_packingNumber hAF).trans
      ((Metric.packingNumber_two_mul_le_externalCoveringNumber r F).trans
        (Metric.externalCoveringNumber_le_coveringNumber r F))
    have hle' : (k : ℕ∞) ≤ N r F := by simpa [hAk] using hle
    simpa using ENat.toNat_le_toNat hle' (finiteCover hF hrpos)
  have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp (hcast.comp hnat)

private lemma easyOfCompactSample {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (L : ℕ → X → Y) (F : Set X) (hF : IsCompact F) (hFi : F.Infinite)
    (h : ∃ n, IsCompact (sample L n F) ∧ (sample L n F).Infinite) : Easy L F := by
  obtain ⟨n, hn, hni⟩ := h
  obtain ⟨d, hdm, hdr, hdl, hB⟩ :=
    diagonalRadius (fun r => entropy r F) (fun r => entropy r (sample L n F))
      (entropyAnti hF) (entropyTendsto hn hni)
  refine ⟨d, hdm, hdr, hdl, ?_⟩
  have hpos : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  have hdpos : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, d r ∈ Ioi 0 :=
    hpos.mono fun r hr => (mul_pos (by norm_num : (0 : ℝ≥0) < 2) hr).trans_le (hdr r)
  have hdwithin : Tendsto d (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hdl, hdpos⟩
  have hden := (entropyTendsto hF hFi).comp hdwithin
  intro B hBp
  have hqual : ∀ᶠ r in 𝓝[>] 0, qualifies L F (B * r) (d r) n := by
    filter_upwards [hB B hBp, hpos, hdpos] with r hr hrp hdp
    exact ⟨hr.1, finiteCover hF hdp, finiteCover hn (mul_pos hBp hrp), hr.2⟩
  refine ⟨hqual.mono (fun _ hr => ⟨n, hr⟩), ?_⟩
  have hdenpos : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, 0 < entropy (d r) F := hden.eventually_gt_atTop 0
  apply squeeze_zero' _ _ (hden.const_div_atTop (n : ℝ))
  · filter_upwards [hdenpos] with r hr using div_nonneg (Nat.cast_nonneg _) hr.le
  · filter_upwards [hqual, hdenpos] with r hr hp
    apply div_le_div_of_nonneg_right _ hp.le
    exact Nat.cast_le.mpr (Nat.sInf_le hr)

private lemma variationOfEasy {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (L : ℕ → X → Y) (F : Set X) (hF : IsCompact F) (hFi : F.Infinite)
    (hE : Easy L F) : ∃ i x y, x ∈ F ∧ y ∈ F ∧ L i x ≠ L i y := by
  by_contra! h
  obtain ⟨x, hx⟩ := hFi.nonempty
  have hs (n : ℕ) : sample L n F = {fun j => L j.val x} := by
    ext a
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact Set.mem_singleton_iff.mpr (funext fun j => h j.val y x hy hx)
    · rw [Set.mem_singleton_iff]
      rintro rfl
      exact ⟨x, hx, rfl⟩
  obtain ⟨d, _, hdr, hdl, hqual⟩ := hE
  have hpos : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  have hdwithin : Tendsto d (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hdl, hpos.mono fun r hr =>
      (mul_pos (by norm_num : (0 : ℝ≥0) < 2) hr).trans_le (hdr r)⟩
  have hden := ((entropyTendsto hF hFi).comp hdwithin).eventually_gt_atTop 0
  obtain ⟨r, ⟨n, hq⟩, hr⟩ := ((hqual 1 zero_lt_one).1.and hden).exists
  have hle := hq.2.2.2
  rw [hs n] at hle
  simp [entropy, Metric.coveringNumber_singleton] at hle
  exact (not_le_of_gt hr) hle

private lemma segmentCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))

private lemma convexInfinite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set E} (hF : Convex ℝ F) {x y : E} (hx : x ∈ F) (hy : y ∈ F)
    (hxy : x ≠ y) : F.Infinite := by
  apply Set.Infinite.mono (hF.segment_subset hx hy)
  rw [segment_eq_image]
  apply (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).image
  apply Function.Injective.injOn
  have hrewrite (t : ℝ) : (1 - t) • x + t • y = t • (y - x) + x := by
    rw [sub_smul, smul_sub, one_smul]
    abel
  simp_rw [hrewrite]
  intro a b hab
  have hzero : (a - b) • (y - x) = 0 := by
    rw [sub_smul, add_right_cancel hab, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hxy.symm))

private lemma easyOfLinearVariation {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : ℕ → X →ₗ[ℝ] Y) (F : Set X) (hF : IsCompact F) (hFc : Convex ℝ F)
    (hFi : F.Infinite) (hL : ∀ i, ContinuousOn (L i) F)
    (hv : ∃ i x y, x ∈ F ∧ y ∈ F ∧ L i x ≠ L i y) : Easy (fun i x => L i x) F := by
  obtain ⟨i, x, y, hx, hy, hxy⟩ := hv
  let S : X →ₗ[ℝ] (Fin (i + 1) → Y) := LinearMap.pi (fun j => L j.val)
  have hS : ContinuousOn S F := continuousOn_pi.mpr fun j => hL j.val
  have hne : S x ≠ S y := fun he => hxy (congrFun he ⟨i, Nat.lt_succ_self i⟩)
  refine easyOfCompactSample _ _ hF hFi ⟨i + 1, ?_, ?_⟩
  · exact hF.image_of_continuousOn hS
  · exact convexInfinite (hFc.linear_image S) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hne

private lemma linearExists {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : ℕ → X →ₗ[ℝ] Y) :
    (∃ F : Set X, IsCompact F ∧ Convex ℝ F ∧ F.Infinite ∧
      Easy (fun i x => L i x) F) ↔ ∃ i x, L i x ≠ 0 := by
  constructor
  · rintro ⟨F, hF, _, hFi, he⟩
    obtain ⟨i, x, y, _, _, hxy⟩ := variationOfEasy _ _ hF hFi he
    exact ⟨i, x - y, by simpa only [map_sub, sub_ne_zero] using hxy⟩
  · rintro ⟨i, x, hx⟩
    let F := segment ℝ (0 : X) x
    have hF : IsCompact F := segmentCompact _ _
    have hFc : Convex ℝ F := convex_segment _ _
    have hne : (0 : X) ≠ x := fun he => hx (by rw [← he, map_zero])
    have hFi : F.Infinite := convexInfinite hFc (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) hne
    refine ⟨F, hF, hFc, hFi, easyOfCompactSample _ _ hF hFi ⟨i + 1, ?_⟩⟩
    let S : X →ₗ[ℝ] (Fin (i + 1) → Y) := LinearMap.pi (fun j => L j.val)
    have hs : sample (fun j z => L j z) (i + 1) F = segment ℝ (S 0) (S x) := by
      change S '' segment ℝ 0 x = segment ℝ (S 0) (S x)
      rw [segment_eq_image, segment_eq_image, Set.image_image]
      simp only [map_add, map_smul]
    rw [hs]
    have hS : S 0 ≠ S x := by
      intro he
      apply hx
      have h := congrFun he (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1))
      change L i 0 = L i x at h
      simpa only [map_zero] using h.symm
    exact ⟨segmentCompact _ _, convexInfinite (convex_segment _ _)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) hS⟩

private noncomputable def l2Coefficient (T : ℝ) [Fact (0 < T)] (i : ℤ) :
    CircleL2 T →L[ℂ] ℂ := innerSL ℂ (fourierBasis (T := T) i)

private lemma l2Coefficient_apply (T : ℝ) [Fact (0 < T)] (f : CircleL2 T) (i : ℤ) :
    l2Coefficient T i f = fourierCoeff f i := by
  rw [l2Coefficient, innerSL_apply_apply, ← HilbertBasis.repr_apply_apply, fourierBasis_repr]

private lemma l2FourierInjective (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ) :
    Function.Injective (fun f j => FourierL2 T order j f) := by
  intro f g h
  apply (fourierBasis (T := T)).repr.injective
  apply lp.ext
  funext i
  obtain ⟨j, rfl⟩ := order.surjective i
  simpa only [fourierBasis_repr, FourierL2] using congrFun h j

private noncomputable def uniformCoefficient (T : ℝ) [Fact (0 < T)] (i : ℤ) :
    C(AddCircle T, ℂ) →L[ℝ] (ℝ × ℝ) :=
  (Complex.reCLM.prod Complex.imCLM).comp
    (((l2Coefficient T i).restrictScalars ℝ).comp
      (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := T)) ℝ))

private lemma uniformCoeff_toLp (T : ℝ) [Fact (0 < T)] (f : C(AddCircle T, ℂ)) (i : ℤ) :
    fourierCoeff ((ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := T)) ℝ) f : CircleL2 T) i =
      fourierCoeff (f : AddCircle T → ℂ) i := by
  exact congrFun (fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp _ (𝕜 := ℝ) f)) i

private lemma uniformCoefficient_apply (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ)
    (j : ℕ) (f : C(AddCircle T, ℂ)) : uniformCoefficient T (order j) f = FourierUniform T order j f := by
  change ((l2Coefficient T (order j) ((ContinuousMap.toLp 2 _ ℝ) f)).re,
    (l2Coefficient T (order j) ((ContinuousMap.toLp 2 _ ℝ) f)).im) = _
  rw [l2Coefficient_apply, uniformCoeff_toLp]
  rfl

private lemma uniformFourierInjective (T : ℝ) [Fact (0 < T)] (order : ℕ ≃ ℤ) :
    Function.Injective (fun f j => FourierUniform T order j f) := by
  intro f g h
  apply ContinuousMap.toLp_injective (AddCircle.haarAddCircle (T := T)) (p := 2) (𝕜 := ℝ)
  apply l2FourierInjective T order
  funext j
  simp only [FourierL2, uniformCoeff_toLp]
  have hj := congrFun h j
  exact Complex.ext (congrArg Prod.fst hj) (congrArg Prod.snd hj)

private lemma easyOfInjectiveLinear {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : ℕ → X →L[ℝ] Y) (hL : Function.Injective (fun x i => L i x))
    (F : Set X) (hF : IsCompact F) (hFc : Convex ℝ F) (hFi : F.Infinite) :
    Easy (fun i x => L i x) F := by
  apply easyOfLinearVariation (fun i => (L i).toLinearMap) F hF hFc hFi
    (fun i => (L i).continuous.continuousOn)
  obtain ⟨x, hx⟩ := hFi.nonempty
  have hne : ¬ F ⊆ {x} := fun h => hFi (Set.finite_singleton x |>.subset h)
  obtain ⟨y, hy, hyx⟩ := Set.not_subset.mp hne
  have hyx' : y ≠ x := fun he => hyx (Set.mem_singleton_iff.mpr he)
  have hv : ∃ i, L i y ≠ L i x := by
    by_contra! h
    exact hyx' (hL (funext h))
  obtain ⟨i, hi⟩ := hv
  exact ⟨i, y, x, hy, hx, hi⟩

theorem OMA.solution : type_of% @OMA.S_mo_112758.main := by
  refine ⟨easyOfCompactSample, linearExists, ?_, ?_, ?_, ?_⟩
  · intro X Y _ _ _ _ L F hF hFc hFi hL
    exact ⟨variationOfEasy _ _ hF hFi, easyOfLinearVariation L F hF hFc hFi hL⟩
  · intro T _ r F
    simp only [Metric.coveringNumber, Metric.isCover_iff_subset_iUnion_closedBall,
      Set.subset_def, Set.mem_iUnion, exists_prop, Metric.mem_closedBall,
      ContinuousMap.dist_le (show 0 ≤ (r : ℝ) by positivity)]
  · intro T _ order
    have hinj := uniformFourierInjective T order
    refine ⟨hinj, ?_⟩
    intro F hF hFc hFi
    have happly := uniformCoefficient_apply T order
    rw [← funext (fun j => funext (happly j))]
    exact easyOfInjectiveLinear (fun j => uniformCoefficient T (order j))
      (by simpa only [happly] using hinj) F hF hFc hFi
  · intro T _ order F hF hFc hFi
    have happly (j : ℕ) (f : CircleL2 T) :
        ((l2Coefficient T (order j)).restrictScalars ℝ) f = FourierL2 T order j f :=
      l2Coefficient_apply T f _
    rw [← funext (fun j => funext (happly j))]
    exact easyOfInjectiveLinear (fun j => (l2Coefficient T (order j)).restrictScalars ℝ)
      (by simpa only [happly] using l2FourierInjective T order) F hF hFc hFi
