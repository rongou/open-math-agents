import OMAStatements.S_mo_420888
/- Crux. For every N : ℕ and every Γ K : Set (E N), if SmoothCodimTwo Γ,
Γ is nonempty, K is compact and K ∩ closure Γ ⊆ Γ, there exist δ : ℝ
and C : ℝ≥0∞ with 0 < δ and C ≠ ⊤ such that for every r : ℝ with
0 < r and r < δ, volume (K ∩ {y | Metric.infDist y Γ < r}) ≤ C * ENNReal.ofReal (r ^ 2).
-/

open OMA.S_mo_420888
open Set Filter Metric MeasureTheory Function InnerProductSpace
open scoped Topology ENNReal NNReal ContDiff BigOperators Gradient Laplacian Pointwise

noncomputable section

private theorem projection_coordinates {N : ℕ} (D : E N →L[ℝ] E 2)
    (hD : Surjective D) :
    ∃ L : E N ≃L[ℝ] (D.ker × E 2), ∀ y, (L y).2 = D y := by
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl D.ker
  let M := Submodule.prodEquivOfIsCompl D.ker T hT
  let A := D.toLinearMap.domRestrict T
  have hA : Bijective A :=
    ⟨LinearMap.injective_domRestrict_iff.2 hT.disjoint.symm,
      (LinearMap.surjective_domRestrict_iff hD).2 hT.symm.codisjoint⟩
  let B := LinearEquiv.ofBijective A hA
  let L := (M.symm.trans ((LinearEquiv.refl ℝ D.ker).prodCongr B)).toContinuousLinearEquiv
  refine ⟨L, ?_⟩
  intro y
  change A (M.symm y).2 = D y
  have hy : y = M (M.symm y) := (M.apply_symm_apply y).symm
  conv_rhs => rw [hy]
  change D ↑(M.symm y).2 = D (↑(M.symm y).1 + ↑(M.symm y).2)
  have hz : D ↑(M.symm y).1 = 0 := (M.symm y).1.property
  rw [map_add, hz, zero_add]

/- Near a regular zero, each section of the tube in the two transverse coordinates
has diameter bounded by a constant times the tube radius. -/
set_option maxHeartbeats 1200000 in
private theorem local_tube_volume {N : ℕ} {Γ : Set (E N)}
    (hΓ : SmoothCodimTwo Γ) {x : E N} (hx : x ∈ Γ) :
    ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ r : ℝ, 0 < r → r < s →
      volume (ball x s ∩ {y | infDist y Γ < r}) ≤ C * ENNReal.ofReal (r ^ 2) := by
  obtain ⟨U, F, hU, hxU, hF, hD, hzero⟩ := hΓ x hx
  let D := fderiv ℝ F x
  obtain ⟨L, hL⟩ := projection_coordinates D hD
  let J : (D.ker × E 2) →L[ℝ] E N := L.symm
  let c : ℝ≥0 := (2 * (‖J‖₊ + 1))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hcJ : (c : ℝ) * ‖J‖ ≤ 1 / 2 := by
    change ((2 * (‖J‖ + 1))⁻¹ : ℝ) * ‖J‖ ≤ 1 / 2
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hstrict : HasStrictFDerivAt F D x :=
    ((hF x hxU).contDiffAt (hU.mem_nhds hxU)).hasStrictFDerivAt (by simp)
  obtain ⟨S, hS, happrox⟩ := hstrict.approximates_deriv_on_nhds (Or.inr hc)
  obtain ⟨d, hd, hdS⟩ := Metric.mem_nhds_iff.mp (inter_mem hS (hU.mem_nhds hxU))
  let s := d / 2
  have hs : 0 < s := by dsimp [s]; positivity
  let A : ℝ := ‖D‖ + c + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hsmall : ∀ {y r}, y ∈ ball x s → r < s → infDist y Γ < r → ‖F y‖ < A * r := by
    intro y r hy hr hyr
    obtain ⟨z, hzΓ, hyz⟩ := (infDist_lt_iff ⟨x, hx⟩).mp hyr
    have hy' : y ∈ ball x d := ball_subset_ball (by dsimp [s]; linarith) hy
    have hz : z ∈ ball x d := by
      rw [mem_ball] at hy ⊢
      have := dist_triangle z y x
      rw [dist_comm z y] at this
      dsimp [s] at hr hy
      linarith
    have hLip := happrox.lipschitz.dist_le_mul ⟨y, (hdS hy').1⟩ ⟨z, (hdS hz).1⟩
    change dist (F y) (F z) ≤ ((‖D‖₊ + c : ℝ≥0) : ℝ) * dist y z at hLip
    rw [(hzero z (hdS hz).2).mp hzΓ, dist_zero_right] at hLip
    have hr0 : 0 < r := (dist_nonneg (x := y) (y := z)).trans_lt hyz
    push_cast at hLip
    exact hLip.trans_lt (by
      calc
        (‖D‖ + (c : ℝ)) * dist y z ≤ (‖D‖ + (c : ℝ)) * r :=
          mul_le_mul_of_nonneg_left hyz.le (by positivity)
        _ < A * r := by dsimp [A]; nlinarith)
  have hvertical : ∀ {y z}, y ∈ ball x s → z ∈ ball x s → (L y).1 = (L z).1 →
      dist (L y).2 (L z).2 ≤ 2 * ‖F y - F z‖ := by
    intro y z hy hz he
    have hsd : ball x s ⊆ ball x d := ball_subset_ball (by dsimp [s]; linarith)
    have heq : L (y - z) = (0, D (y - z)) := by
      ext <;> simp [hL, ← he]
    have hJ : y - z = J (0, D (y - z)) := by
      rw [← heq]; exact (L.symm_apply_apply _).symm
    have hnorm : ‖y - z‖ ≤ ‖J‖ * ‖D (y - z)‖ := by
      conv_lhs => rw [hJ]
      simpa [Prod.norm_def] using J.le_opNorm (0, D (y - z))
    have hap := happrox y (hdS (hsd hy)).1 z (hdS (hsd hz)).1
    have he' : ‖D (y - z)‖ ≤ ‖F y - F z‖ + ‖F y - F z - D (y - z)‖ := by
      simpa only [sub_sub_cancel, norm_sub_rev] using
        norm_sub_le (F y - F z) (F y - F z - D (y - z))
    calc
      dist (L y).2 (L z).2 = ‖D (y - z)‖ := by rw [hL, hL, dist_eq_norm, map_sub]
      _ ≤ 2 * ‖F y - F z‖ := by
        have h1 := mul_le_mul_of_nonneg_left hnorm c.coe_nonneg
        have h2 := mul_le_mul_of_nonneg_right hcJ (norm_nonneg (D (y - z)))
        rw [← mul_assoc] at h1
        linarith
  let μ : Measure D.ker := Measure.addHaar
  let ν : Measure (E 2) := volume
  let a := Measure.addHaarScalarFactor (Measure.map L volume) (μ.prod ν)
  let R := ‖(L : E N →L[ℝ] (D.ker × E 2))‖ * s + 1
  let B := ball (L x).1 R
  let C₀ := ν (ball 0 1) * ENNReal.ofReal ((4 * A) ^ 2)
  refine ⟨s, hs, (a : ℝ≥0∞) * (C₀ * μ B), ?_, ?_⟩
  · apply ENNReal.mul_ne_top ENNReal.coe_ne_top
    apply ENNReal.mul_ne_top _ measure_ball_lt_top.ne
    exact ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top
  intro r hr hrs
  let W := ball x s ∩ {y | infDist y Γ < r}
  let V := L '' W
  have hW : MeasurableSet W := isOpen_ball.measurableSet.inter
    ((continuous_infDist_pt (s := Γ)).isOpen_preimage _ isOpen_Iio).measurableSet
  have hV : MeasurableSet V := L.toHomeomorph.measurableEmbedding.measurableSet_image.2 hW
  have hbase : V ⊆ Prod.fst ⁻¹' B := by
    rintro _ ⟨y, hy, rfl⟩
    change dist (L y).1 (L x).1 < R
    have hl := (L : E N →L[ℝ] (D.ker × E 2)).lipschitz.dist_le_mul y x
    have hf : dist (L y).1 (L x).1 ≤ dist (L y) (L x) := by
      rw [Prod.dist_eq]; exact le_max_left ..
    have hmul := mul_le_mul_of_nonneg_left (mem_ball.mp hy.1).le
      (norm_nonneg (L : E N →L[ℝ] (D.ker × E 2)))
    dsimp [R]
    push_cast at hl
    linarith
  have hslices : ∀ p : D.ker, ν (Prod.mk p ⁻¹' V) ≤ C₀ * ENNReal.ofReal (r ^ 2) := by
    intro p
    by_cases hp : (Prod.mk p ⁻¹' V).Nonempty
    · obtain ⟨q, hq⟩ := hp
      have hsub : Prod.mk p ⁻¹' V ⊆ ball q (4 * A * r) := by
        intro q' hq'
        obtain ⟨y, hy, hyL⟩ := hq'
        obtain ⟨z, hz, hzL⟩ := hq
        have h := hvertical hy.1 hz.1 (by simp [hyL, hzL])
        have hnn := norm_sub_le (F y) (F z)
        rw [hyL, hzL] at h
        exact mem_ball.mpr (by linarith [hsmall hy.1 hrs hy.2, hsmall hz.1 hrs hz.2])
      refine (measure_mono hsub).trans_eq ?_
      have hb := Measure.addHaar_ball_of_pos ν q (r := 4 * A * r) (by positivity)
      rw [hb, finrank_euclideanSpace]
      dsimp [C₀]
      rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
      ac_rfl
    · simp [Set.not_nonempty_iff_eq_empty.mp hp]
  have hmap : Measure.map L volume = a • μ.prod ν := by
    haveI := L.isAddHaarMeasure_map (volume : Measure (E N))
    exact Measure.isAddLeftInvariant_eq_smul _ _
  have hmeas : (Measure.map L volume) V = volume W := by
    change (Measure.map L.toHomeomorph volume) V = volume W
    rw [L.toHomeomorph.measurableEmbedding.map_apply]
    exact congrArg volume (L.injective.preimage_image W)
  rw [← hmeas, hmap, Measure.smul_apply, Measure.prod_apply hV]
  change (a : ℝ≥0∞) * (∫⁻ p, ν (Prod.mk p ⁻¹' V) ∂μ) ≤ _
  rw [mul_assoc]
  gcongr
  calc
    (∫⁻ p, ν (Prod.mk p ⁻¹' V) ∂μ) ≤
        ∫⁻ p, B.indicator (fun _ => C₀ * ENNReal.ofReal (r ^ 2)) p ∂μ := by
      apply lintegral_mono
      intro p
      by_cases hp : p ∈ B
      · simpa [hp] using hslices p
      · have he : Prod.mk p ⁻¹' V = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          (fun q hq => by
            have hh : (p, q) ∈ V := hq
            have hpb := hbase hh
            exact hp hpb)
        simp [hp, he]
    _ = C₀ * μ B * ENNReal.ofReal (r ^ 2) := by
      rw [lintegral_indicator measurableSet_ball, lintegral_const, Measure.restrict_apply_univ]
      ac_rfl

private theorem compact_tube_volume {N : ℕ} {Γ K : Set (E N)}
    (hΓ : SmoothCodimTwo Γ) (hne : Γ.Nonempty) (hK : IsCompact K)
    (hclean : K ∩ closure Γ ⊆ Γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ r : ℝ, 0 < r → r < δ →
      volume (K ∩ {y | infDist y Γ < r}) ≤ C * ENNReal.ofReal (r ^ 2) := by
  classical
  have hloc (x : K) : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ r : ℝ, 0 < r → r < s →
        volume (ball (x : E N) s ∩ {y | infDist y Γ < r}) ≤ C * ENNReal.ofReal (r ^ 2) := by
    by_cases hx : (x : E N) ∈ closure Γ
    · exact local_tube_volume hΓ (hclean ⟨x.property, hx⟩)
    · have hd := (infDist_pos_iff_notMem_closure hne).1 hx
      let q := infDist (x : E N) Γ / 2
      have hq : 0 < q := by dsimp [q]; positivity
      have hn : {y : E N | q < infDist y Γ} ∈ 𝓝 (x : E N) :=
        (continuousAt_const.eventually_lt ((lipschitz_infDist_pt Γ).continuous.continuousAt)
          (by dsimp [q]; linarith))
      obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp hn
      refine ⟨min q s, lt_min hq hs, 0, by simp, fun r _ hr => ?_⟩
      have hempty : ball (x : E N) (min q s) ∩ {y | infDist y Γ < r} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        have h₁ : q < infDist y Γ := hsub (ball_subset_ball (min_le_right ..) hy.1)
        have h₂ : infDist y Γ < r := hy.2
        linarith [hr.trans_le (min_le_left q s)]
      simp [hempty]
  choose s hs C hC hloc using hloc
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover (fun x : K => ball (x : E N) (s x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hs ⟨x, hx⟩)⟩)
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ I, δ ≤ s i := by
    by_cases hi : I.Nonempty
    · obtain ⟨i, _, hi⟩ := I.exists_min_image s hi
      exact ⟨s i, hs i, hi⟩
    · exact ⟨1, by norm_num, by simpa [Finset.not_nonempty_iff_eq_empty.mp hi]⟩
  obtain ⟨δ, hδ, hδI⟩ := hδ
  refine ⟨δ, hδ, ∑ i ∈ I, C i, ENNReal.sum_ne_top.2 (fun i _ => hC i), ?_⟩
  intro r hr hrδ
  have hsub : K ∩ {y | infDist y Γ < r} ⊆
      ⋃ i ∈ I, ball (i : E N) (s i) ∩ {y | infDist y Γ < r} := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hI hy.1)
    obtain ⟨hiI, hiy⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiI, ⟨hiy, hy.2⟩⟩⟩
  calc
    _ ≤ volume (⋃ i ∈ I, ball (i : E N) (s i) ∩ {y | infDist y Γ < r}) := measure_mono hsub
    _ ≤ ∑ i ∈ I, volume (ball (i : E N) (s i) ∩ {y | infDist y Γ < r}) :=
      measure_biUnion_finset_le _ _
    _ ≤ (∑ i ∈ I, C i) * ENNReal.ofReal (r ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi => hloc i r hr (hrδ.trans_le (hδI i hi))

private theorem cutoff_clamp {N : ℕ} {Γ : Set (E N)} (hΓ : Γ.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    logCutoff Γ ε = fun x =>
      Real.log (min (max (infDist x Γ) (ε ^ 2)) ε / ε ^ 2) / Real.log (1 / ε) := by
  ext x
  have ha : ε ^ 2 < ε := by nlinarith
  have hl : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).2 hε')
  unfold logCutoff
  dsimp only
  rw [if_neg hΓ.ne_empty]
  split_ifs with h h'
  · simp [max_eq_right h, min_eq_left ha.le, div_self (pow_ne_zero _ hε.ne')]
  · have he : ε / ε ^ 2 = 1 / ε := by field_simp
    simp only [max_eq_left ((not_le.mp h).le), min_eq_right h', he, div_self hl.ne']
  · simp [max_eq_left ((not_le.mp h).le), min_eq_left ((not_le.mp h').le)]

private theorem cutoff_inner_lip {a L t : ℝ} (ha : 0 < a) (hL : 0 < L) (ht : 0 < t) :
    LipschitzOnWith ⟨(t * L)⁻¹, by positivity⟩
      (fun r : ℝ => Real.log (r / a) / L) (Ici t) := by
  have hderiv (r : ℝ) (hr : r ∈ Ici t) :
      HasDerivAt (fun r : ℝ => Real.log (r / a) / L) ((r * L)⁻¹) r := by
    have hr' : 0 < r := ht.trans_le hr
    have hd := (((Real.hasDerivAt_log hr'.ne').sub_const (Real.log a)).div_const L)
    have he : (fun y : ℝ => (Real.log y - Real.log a) / L) =ᶠ[𝓝 r]
        (fun y : ℝ => Real.log (y / a) / L) := by
      filter_upwards [Ioi_mem_nhds hr'] with y hy
      rw [Real.log_div (ne_of_gt (show 0 < y from hy)) ha.ne']
    have hd' := hd.congr_of_eventuallyEq he.symm
    rw [show (r * L)⁻¹ = r⁻¹ / L by field_simp]
    exact hd'
  apply (convex_Ici t).lipschitzOnWith_of_nnnorm_deriv_le
  · exact fun r hr => (hderiv r hr).differentiableAt
  · intro r hr
    change ‖deriv (fun r : ℝ => Real.log (r / a) / L) r‖ ≤ (t * L)⁻¹
    rw [(hderiv r hr).deriv, Real.norm_of_nonneg]
    · exact inv_anti₀ (mul_pos ht hL) (mul_le_mul_of_nonneg_right hr hL.le)
    · exact inv_nonneg.mpr (mul_nonneg (ht.trans_le hr).le hL.le)

private theorem cutoff_lip {N : ℕ} {Γ : Set (E N)} (hΓ : Γ.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {t : ℝ} (ht : 0 < t) (htε : t ≤ ε) :
    LipschitzOnWith ⟨(t * Real.log (1 / ε))⁻¹, by
        have := Real.log_pos ((one_lt_div hε).2 hε')
        positivity⟩
      (logCutoff Γ ε) {x | t ≤ max (infDist x Γ) (ε ^ 2)} := by
  rw [cutoff_clamp hΓ hε hε']
  let S : Set (E N) := {x | t ≤ max (infDist x Γ) (ε ^ 2)}
  let u (x : E N) := min (max (infDist x Γ) (ε ^ 2)) ε
  have hu : LipschitzOnWith 1 u S :=
    (((lipschitz_infDist_pt Γ).max_const (ε ^ 2)).min_const ε).lipschitzOnWith
  have hm : MapsTo u S (Ici t) := fun _ hx => le_min hx htε
  let B : ℝ≥0 := ⟨(t * Real.log (1 / ε))⁻¹, by
    have := Real.log_pos ((one_lt_div hε).2 hε')
    positivity⟩
  have hh : LipschitzOnWith (B * 1) (fun x => Real.log (u x / ε ^ 2) / Real.log (1 / ε)) S :=
    (cutoff_inner_lip (pow_pos hε 2)
      (Real.log_pos ((one_lt_div hε).2 hε')) ht).comp hu hm
  have hB : B * 1 = B := mul_one B
  change LipschitzOnWith B (fun x => Real.log (u x / ε ^ 2) / Real.log (1 / ε)) S
  rw [← hB]
  exact hh

private theorem cutoff_gradient_zero {N : ℕ} {Γ : Set (E N)} (hΓ : Γ.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) {x : E N}
    (hx : infDist x Γ < ε ^ 2 ∨ ε < infDist x Γ) :
    gradient (logCutoff Γ ε) x = 0 := by
  have hdist : Continuous fun y : E N => infDist y Γ := (lipschitz_infDist_pt Γ).continuous
  rcases hx with hx | hx
  · have he : logCutoff Γ ε =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(hdist.continuousAt.eventually_lt continuousAt_const hx)] with y hy
      simp [logCutoff, hΓ.ne_empty, hy.le]
    rw [he.gradient_eq]
    simp [gradient]
  · have he : logCutoff Γ ε =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(continuousAt_const.eventually_lt hdist.continuousAt hx)] with y hy
      have hn : ¬ infDist y Γ ≤ ε ^ 2 := by
        have : ε ^ 2 < ε := by nlinarith
        exact not_le.mpr (this.trans hy)
      simp [logCutoff, hΓ.ne_empty, hy.le, hn]
    rw [he.gradient_eq]
    simp [gradient]

private theorem cutoff_gradient_bound {N : ℕ} {Γ : Set (E N)} (hΓ : Γ.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) {x : E N} {t : ℝ}
    (ht : 0 < t) (htε : t ≤ ε) (hx : t < infDist x Γ) :
    ‖gradient (logCutoff Γ ε) x‖ ≤ (t * Real.log (1 / ε))⁻¹ := by
  have hn : {y : E N | t ≤ max (infDist y Γ) (ε ^ 2)} ∈ 𝓝 x := by
    filter_upwards [continuousAt_const.eventually_lt
      ((lipschitz_infDist_pt Γ).continuous.continuousAt (x := x)) hx] with y hy
    exact hy.le.trans (le_max_left ..)
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitzOn ℝ hn (cutoff_lip hΓ hε hε' ht htε)

private theorem cutoff_is_lipschitz {N : ℕ} {Γ : Set (E N)}
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) : ∃ K, LipschitzWith K (logCutoff Γ ε) := by
  rcases eq_empty_or_nonempty Γ with rfl | hΓ
  · exact ⟨0, by simpa [logCutoff] using (lipschitzWith_const (α := E N) (1 : ℝ))⟩
  · have hs : {x : E N | ε ^ 2 ≤ max (infDist x Γ) (ε ^ 2)} = univ := by
      ext y; simp [le_max_right]
    have he : ε ^ 2 ≤ ε := by nlinarith
    have hh := cutoff_lip hΓ hε hε' (pow_pos hε 2) he
    rw [hs] at hh
    exact ⟨_, lipschitzOnWith_univ.mp hh⟩

private theorem cutoff_pointwise {N : ℕ} {Ω Γ : Set (E N)} (ho : IsOpen (Ω \ Γ))
    {x : E N} (hx : x ∈ Ω \ Γ) :
    Tendsto (fun ε => logCutoff Γ ε x) (𝓝[>] 0) (𝓝 1) := by
  rcases eq_empty_or_nonempty Γ with rfl | hΓ
  · simpa [logCutoff] using tendsto_const_nhds (x := (1 : ℝ))
  have hcl : x ∉ closure Γ := by
    have hopen : Ω \ Γ ⊆ (closure Γ)ᶜ :=
      by simpa only [interior_compl] using
        (ho.subset_interior_iff.mpr (fun _ hy => hy.2) : Ω \ Γ ⊆ interior Γᶜ)
    exact hopen hx
  have hd := (infDist_pos_iff_notMem_closure hΓ).1 hcl
  have he : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 ∧ ε < infDist x Γ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
      nhdsWithin_le_nhds (Iio_mem_nhds hd)] with ε h0 h1 h2
    exact ⟨h0, h1, h2⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he] with ε ⟨h0, h1, h2⟩
  have ha : ε ^ 2 < ε := by nlinarith
  simp [logCutoff, hΓ.ne_empty, not_le.mpr (ha.trans h2), h2.le]


/- On each dyadic shell, the squared gradient bound cancels the square of the
shell radius in the volume bound. -/
private theorem cutoff_energy_bound {N : ℕ} {K Γ : Set (E N)}
    (hK : IsCompact K) (hΓ : Γ.Nonempty) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {δ : ℝ}
    (htube : ∀ r : ℝ, 0 < r → r < δ →
      volume (K ∩ {y | infDist y Γ < r}) ≤ C * ENNReal.ofReal (r ^ 2))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδε : 2 * ε < δ)
    (hlog : 1 ≤ Real.log (1 / ε)) :
    (∫⁻ x in K, ‖gradient (logCutoff Γ ε) x‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal (C.toReal * 16 * (1 / Real.log 2 + 2) * (Real.log (1 / ε))⁻¹) := by
  let L := Real.log (1 / ε)
  have hL : 0 < L := zero_lt_one.trans_le hlog
  let a (n : ℕ) := ε / (2 : ℝ) ^ n
  have ha (n) : 0 < a n := by dsimp [a]; positivity
  have haε (n) : a n ≤ ε := by
    dsimp [a]
    exact div_le_self hε.le (one_le_pow₀ (by norm_num))
  have has (n) : a (n + 1) = a n / 2 := by simp [a, pow_succ, div_div]
  let f (x : E N) := ‖gradient (logCutoff Γ ε) x‖ₑ ^ (2 : ℕ)
  let S (n : ℕ) := K ∩ {x | a (n + 1) < infDist x Γ ∧ infDist x Γ ≤ a n}
  let A (n : ℕ) := K ∩ {x | a n < infDist x Γ ∧ infDist x Γ ≤ ε}
  let B := C * ENNReal.ofReal (16 / L ^ 2)
  have hS (n : ℕ) : (∫⁻ x in S n, f x) ≤ B := by
    have hvol : volume (S n) ≤ C * ENNReal.ofReal ((2 * a n) ^ 2) := by
      have hsub : S n ⊆ K ∩ {x | infDist x Γ < 2 * a n} := by
        intro x hx
        exact ⟨hx.1, hx.2.2.trans_lt (by linarith [ha n])⟩
      exact (measure_mono hsub).trans (htube _ (by positivity) (by linarith [haε n]))
    let M := ENNReal.ofReal (((a (n + 1) * L)⁻¹) ^ 2)
    have hpt : ∀ x ∈ S n, f x ≤ M := by
      intro x hx
      have h := cutoff_gradient_bound hΓ hε hε' (ha (n + 1)) (haε (n + 1)) hx.2.1
      dsimp only [f, M]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h _)
    calc
      _ ≤ ∫⁻ _ in S n, M := setLIntegral_mono measurable_const hpt
      _ = M * volume (S n) := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ M * (C * ENNReal.ofReal ((2 * a n) ^ 2)) := by gcongr
      _ = B := by
        dsimp only [M, B]
        rw [mul_left_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 2
        rw [has]
        field_simp [(ha n).ne', hL.ne']
        <;> ring
  have hA (n : ℕ) : (∫⁻ x in A n, f x) ≤ (n : ℝ≥0∞) * B := by
    induction n with
    | zero =>
      have he : A 0 = ∅ := by simp [A, a, Set.eq_empty_iff_forall_notMem, not_lt_of_ge]
      simp [he]
    | succ n ih =>
      have hsub : A (n + 1) ⊆ A n ∪ S n := by
        intro x hx
        by_cases hh : a n < infDist x Γ
        · exact Or.inl ⟨hx.1, hh, hx.2.2⟩
        · exact Or.inr ⟨hx.1, hx.2.1, le_of_not_gt hh⟩
      calc
        _ ≤ ∫⁻ x in A n ∪ S n, f x := lintegral_mono_set hsub
        _ ≤ (∫⁻ x in A n, f x) + (∫⁻ x in S n, f x) := lintegral_union_le ..
        _ ≤ (n : ℝ≥0∞) * B + B := add_le_add ih (hS n)
        _ = (↑(n + 1) : ℝ≥0∞) * B := by rw [Nat.cast_succ, add_mul, one_mul]
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let m : ℕ := ⌈L / Real.log 2⌉₊ + 1
  have hm₁ : L < (m : ℝ) * Real.log 2 := by
    rw [← div_lt_iff₀ htwo]
    have h := Nat.le_ceil (L / Real.log 2)
    dsimp [m]
    push_cast
    linarith
  have hm₂ : (m : ℝ) ≤ (1 / Real.log 2 + 2) * L := by
    have h := Nat.ceil_lt_add_one (div_nonneg hL.le htwo.le)
    have he : 2 ≤ 2 * L := by linarith [show 1 ≤ L from hlog]
    dsimp [m]
    push_cast
    rw [add_mul, div_mul_eq_mul_div, one_mul]
    linarith
  have ham : a m < ε ^ 2 := by
    have h : 1 / ε < (2 : ℝ) ^ m := by
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      simpa only [Real.log_pow] using hm₁
    dsimp [a]
    apply (div_lt_iff₀ (by positivity)).mpr
    have hh := (div_lt_iff₀ hε).mp h
    nlinarith [mul_lt_mul_of_pos_left hh hε]
  have hzero : (∫⁻ x in K \ A m, f x) = 0 := by
    have hm : MeasurableSet (K \ A m) := by
      apply hK.measurableSet.diff
      refine hK.measurableSet.inter (MeasurableSet.inter ?_ ?_)
      · exact measurableSet_lt measurable_const (lipschitz_infDist_pt Γ).continuous.measurable
      · exact measurableSet_le (lipschitz_infDist_pt Γ).continuous.measurable measurable_const
    refine (setLIntegral_congr_fun hm (g := fun _ => 0) ?_).trans (by simp)
    intro x hx
    have he : infDist x Γ < ε ^ 2 ∨ ε < infDist x Γ := by
      by_contra! hh
      exact hx.2 ⟨hx.1, ham.trans_le hh.1, hh.2⟩
    simp [f, cutoff_gradient_zero hΓ hε hε' he]
  have hfull : (∫⁻ x in K, f x) ≤ (m : ℝ≥0∞) * B := by
    have hcov : K ⊆ A m ∪ (K \ A m) := by
      intro x hx
      by_cases hh : x ∈ A m
      · exact Or.inl hh
      · exact Or.inr ⟨hx, hh⟩
    refine (lintegral_mono_set hcov).trans ((lintegral_union_le ..).trans ?_)
    rw [hzero, add_zero]
    exact hA m
  refine hfull.trans ?_
  dsimp only [B]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal hC,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    (m : ℝ) * (C.toReal * (16 / L ^ 2)) ≤
        ((1 / Real.log 2 + 2) * L) * (C.toReal * (16 / L ^ 2)) :=
      mul_le_mul_of_nonneg_right hm₂ (by positivity)
    _ = _ := by
      rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      change ((1 / Real.log 2 + 2) * L) * (C.toReal * (16 / L ^ 2)) =
        C.toReal * 16 * (1 / Real.log 2 + 2) * L⁻¹
      field_simp [hL.ne']
      <;> ring

private theorem cutoff_energy {N : ℕ} {K Γ : Set (E N)} (hΓ : SmoothCodimTwo Γ)
    (hK : IsCompact K) (hclean : K ∩ closure Γ ⊆ Γ) :
    Tendsto (fun ε => ∫⁻ x in K, ‖gradient (logCutoff Γ ε) x‖ₑ ^ (2 : ℕ))
      (𝓝[>] 0) (𝓝 0) := by
  rcases eq_empty_or_nonempty Γ with rfl | hne
  · have he (ε : ℝ) : logCutoff (∅ : Set (E N)) ε = fun _ => 1 := by
      ext x
      simp [logCutoff]
    have hg (ε : ℝ) (x : E N) : gradient (logCutoff (∅ : Set (E N)) ε) x = 0 := by
      rw [he]
      simp [gradient]
    simpa only [hg, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0))
  obtain ⟨δ, hδ, C, hC, htube⟩ := compact_tube_volume hΓ hne hK hclean
  have hL : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hlim := ENNReal.tendsto_ofReal (hL.inv_tendsto_atTop.const_mul
    (C.toReal * 16 * (1 / Real.log 2 + 2)))
  simp only [mul_zero, ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < δ / 2 by positivity)),
    (tendsto_atTop.1 hL) 1] with ε hε hε' hδε hlog
  exact cutoff_energy_bound hK hne hC htube hε hε' (by change ε < δ / 2 at hδε; linarith) hlog

private theorem integrable_of_bounded_support {N : ℕ} {f : E N → ℝ} {K : Set (E N)}
    (hm : Measurable f) (hK : IsCompact K) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (hs : support f ⊆ K) : Integrable f := by
  have hi : Integrable (K.indicator fun _ => C) :=
    (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_ne_top)
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with x
  by_cases hx : x ∈ K
  · simpa [hx] using hC x
  · simp [hx, notMem_support.mp (fun h => hx (hs h))]

private theorem dir_zero {N : ℕ} {f : E N → ℝ} {K : Set (E N)}
    (hK : IsClosed K) (hs : support f ⊆ K) {x : E N} (hx : x ∉ K) (v : E N) :
    fderiv ℝ f x v = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact notMem_support.mp (fun h => hy (hs h))
  rw [he.fderiv_eq]
  simp

private theorem lip_mul_bounded {N : ℕ} {f g : E N → ℝ} {A B : ℝ≥0}
    (hf : LipschitzWith A f) (hg : LipschitzWith B g) {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hp : ∀ x, ‖f x‖ ≤ P) (hq : ∀ x, ‖g x‖ ≤ Q) :
    ∃ C, LipschitzWith C (fun x => f x * g x) := by
  refine ⟨⟨P * B + Q * A, by positivity⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm]
  change ‖f x * g x - f y * g y‖ ≤ (P * B + Q * A) * dist x y
  calc
    _ = ‖f x * (g x - g y) + (f x - f y) * g y‖ := by congr 1; ring
    _ ≤ ‖f x * (g x - g y)‖ + ‖(f x - f y) * g y‖ := norm_add_le _ _
    _ ≤ P * (B * dist x y) + (A * dist x y) * Q := by
      rw [norm_mul, norm_mul]
      apply add_le_add
      · exact mul_le_mul (hp x) (by simpa only [dist_eq_norm] using hg.dist_le_mul x y)
          (norm_nonneg _) hP
      · exact mul_le_mul (by simpa only [dist_eq_norm] using hf.dist_le_mul x y)
          (hq y) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem ibp {N : ℕ} {f g : E N → ℝ} {A B : ℝ≥0}
    (hf : LipschitzWith A f) (hg : LipschitzWith B g) (hs : HasCompactSupport g) (v : E N) :
    (∫ x, fderiv ℝ f x v * g x) = -(∫ x, fderiv ℝ g x v * f x) := by
  calc
    _ = ∫ x, lineDeriv ℝ f x v * g x := by
      apply integral_congr_ae
      filter_upwards [hf.ae_differentiableAt (μ := volume)] with x hx
      rw [(hx.hasFDerivAt.hasLineDerivAt v).lineDeriv]
    _ = ∫ x, lineDeriv ℝ g x (-v) * f x :=
      LipschitzWith.integral_lineDeriv_mul_eq hf hg hs v
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hg.ae_differentiableAt (μ := volume)] with x hx
      rw [(hx.hasFDerivAt.hasLineDerivAt (-v)).lineDeriv, map_neg, neg_mul]

private theorem dir_bound {N : ℕ} {f : E N → ℝ} {A : ℝ≥0}
    (hf : LipschitzWith A f) (x v : E N) :
    ‖fderiv ℝ f x v‖ ≤ (A : ℝ) * ‖v‖ :=
  ((fderiv ℝ f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))

private theorem dir_sq_integrable {N : ℕ} {f : E N → ℝ} {A : ℝ≥0} {K : Set (E N)}
    (hf : LipschitzWith A f) (hK : IsCompact K) (hs : support f ⊆ K) (v : E N) :
    Integrable (fun x => (fderiv ℝ f x v) ^ 2) := by
  apply integrable_of_bounded_support ((measurable_fderiv_apply_const (𝕜 := ℝ) f v).pow_const 2) hK
    (C := ((A : ℝ) * ‖v‖) ^ 2)
  · intro x
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (dir_bound hf x v) _
  · intro x hx
    by_contra h
    exact hx (by simp [dir_zero hK.isClosed hs h v])

private theorem energy_poincare {N : ℕ} {K : Set (E N)} {f : E N → ℝ}
    {A : ℝ≥0} (hf : LipschitzWith A f) (hK : IsCompact K) (hs : support f ⊆ K)
    {R M : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hM : 0 ≤ M) (hbound : ∀ x, ‖f x‖ ≤ M)
    {v : E N} (hv : ‖v‖ = 1) :
    (∫ x, f x ^ 2) ≤ (4 * R ^ 2) * ∫ x, (fderiv ℝ f x v) ^ 2 := by
  let ℓ : E N →L[ℝ] ℝ := innerSL ℝ v
  let f₂ (x : E N) := f x * f x
  obtain ⟨B, hB⟩ := lip_mul_bounded hf hf hM hM hbound hbound
  have hB' : LipschitzWith B f₂ := hB
  have hs₂ : support f₂ ⊆ K := by
    intro x hx
    apply hs
    contrapose! hx
    simp [f₂, notMem_support.mp hx]
  have hc₂ : HasCompactSupport f₂ :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hs₂ hK.isClosed)
  have hf₂ : Integrable (fun x => f x ^ 2) := by
    simpa only [pow_two] using hB'.continuous.integrable_of_hasCompactSupport hc₂
  have h1 : (∫ x, f x ^ 2) = ∫ x, -(2 * ℓ x * f x * fderiv ℝ f x v) := by
    have hi := ibp ℓ.lipschitz hB' hc₂ v
    have hℓ : ℓ v = 1 := by
      change ⟪v, v⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, hv]; norm_num
    rw [← integral_neg] at hi
    calc
      _ = ∫ x, fderiv ℝ ℓ x v * f₂ x := by simp [ℓ.fderiv, hℓ, f₂, pow_two]
      _ = _ := hi.trans (integral_congr_ae (by
        filter_upwards [hf.ae_differentiableAt (μ := volume)] with x hx
        have hd := (hx.hasFDerivAt.mul hx.hasFDerivAt).fderiv
        rw [show fderiv ℝ f₂ x = _ from hd]
        simp
        ring))
  have h2 : ∀ x, -(2 * ℓ x * f x * fderiv ℝ f x v) ≤
      f x ^ 2 / 2 + (2 * R ^ 2) * (fderiv ℝ f x v) ^ 2 := by
    intro x
    by_cases hx : x ∈ K
    · have hl : ‖ℓ x‖ ≤ R := by
        change ‖⟪v, x⟫_ℝ‖ ≤ R
        simpa only [hv, one_mul] using (norm_inner_le_norm v x).trans
          (mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg v))
      have hl' : (ℓ x) ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hl _
      have := mul_le_mul_of_nonneg_right hl' (sq_nonneg (fderiv ℝ f x v))
      nlinarith [sq_nonneg (f x + 2 * ℓ x * fderiv ℝ f x v)]
    · simp [notMem_support.mp (fun h => hx (hs h)), dir_zero hK.isClosed hs hx v]
  have hd := dir_sq_integrable hf hK hs v
  have hi : Integrable (fun x => -(2 * ℓ x * f x * fderiv ℝ f x v)) := by
    apply integrable_of_bounded_support (by exact (ℓ.continuous.measurable.const_mul 2 |>.mul
      hf.continuous.measurable |>.mul (measurable_fderiv_apply_const (𝕜 := ℝ) f v)).neg) hK
      (C := 2 * max R 0 * M * ((A : ℝ) * ‖v‖))
    · intro x
      by_cases hx : x ∈ K
      · have hl : ‖ℓ x‖ ≤ max R 0 := by
          change ‖⟪v, x⟫_ℝ‖ ≤ max R 0
          exact (norm_inner_le_norm v x).trans (by rw [hv, one_mul]; exact (hR x hx).trans (le_max_left ..))
        simp only [norm_neg, norm_mul, Real.norm_ofNat]
        gcongr
        · exact hbound x
        · exact dir_bound hf x v
      · simp [notMem_support.mp (fun h => hx (hs h))]
        positivity
    · intro x hx
      by_contra hn
      exact hx (by simp [notMem_support.mp (fun h => hn (hs h))])
  have hle := integral_mono hi ((hf₂.div_const 2).add (hd.const_mul (2 * R ^ 2))) h2
  change (∫ x, -(2 * ℓ x * f x * fderiv ℝ f x v)) ≤
      (∫ x, f x ^ 2 / 2 + 2 * R ^ 2 * (fderiv ℝ f x v) ^ 2) at hle
  rw [integral_add (hf₂.div_const 2) (hd.const_mul _), integral_div, integral_const_mul, ← h1] at hle
  linarith


private theorem gradient_sq_integrable {N : ℕ} {K : Set (E N)} {γ : E N → ℝ}
    {A : ℝ≥0} (hK : IsCompact K) (hγ : LipschitzWith A γ) :
    Integrable (K.indicator fun x => ‖gradient γ x‖ ^ 2) := by
  have hm : Measurable (fun x => ‖gradient γ x‖ ^ 2) := by
    simp only [gradient, LinearIsometryEquiv.norm_map]
    exact (measurable_fderiv ℝ γ).norm.pow_const 2
  apply integrable_of_bounded_support (hm.indicator hK.measurableSet) hK (C := (A : ℝ) ^ 2)
  · intro x
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx, norm_pow, Real.norm_of_nonneg (norm_nonneg _),
        gradient, LinearIsometryEquiv.norm_map]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hγ) 2
    · simp [hx]
  · intro x hx
    by_contra hn
    exact hx (by simp [hn])

private theorem gradient_sq_integral_eq {N : ℕ} {K : Set (E N)} {γ : E N → ℝ}
    {A : ℝ≥0} (hK : IsCompact K) (hγ : LipschitzWith A γ) :
    (∫ x, K.indicator (fun x => ‖gradient γ x‖ ^ 2) x) =
      (∫⁻ x in K, ‖gradient γ x‖ₑ ^ (2 : ℕ)).toReal := by
  have hi := gradient_sq_integrable hK hγ
  have hn : ∀ x, 0 ≤ K.indicator (fun x => ‖gradient γ x‖ ^ 2) x :=
    fun _ => indicator_nonneg (fun _ _ => sq_nonneg _) _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hi.1]
  congr 1
  rw [← lintegral_indicator hK.measurableSet]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ K
  · simp only [indicator_of_mem hx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · simp [hx]

/- Test the Laplacian against the squared cutoff times the positive truncation,
then use the directional Poincaré inequality. -/
set_option maxHeartbeats 1000000 in
private theorem truncated_energy {N : ℕ} {K : Set (E N)} (hK : IsCompact K)
    {W γ : E N → ℝ} (hW : ContDiff ℝ 2 W) (hWs : HasCompactSupport W)
    {A : ℝ≥0} (hγ : LipschitzWith A γ) (hγ0 : ∀ x, 0 ≤ γ x) (hγ1 : ∀ x, γ x ≤ 1)
    {t M R : ℝ} (hM : 0 ≤ M) (hpM : ∀ x, max (W x - t) 0 ≤ M)
    (hR : ∀ x ∈ K, ‖x‖ ≤ R)
    (hs : ∀ x, 0 < γ x → t < W x → x ∈ K)
    (hΔ : ∀ x, 0 < γ x → t < W x → Δ W x = 0) (i₀ : Fin N) :
    (∫ x, (γ x * max (W x - t) 0) ^ 2) ≤
      (4 * R ^ 2) * ((N : ℝ) * (M ^ 2 * (∫⁻ x in K, ‖gradient γ x‖ₑ ^ (2 : ℕ)).toReal)) := by
  classical
  let p (x : E N) := max (W x - t) 0
  let u (x : E N) := γ x * p x
  let g (x : E N) := γ x * u x
  obtain ⟨B, hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hWs hW (by norm_num)
  have hl : LipschitzWith B (fun x => W x - t) := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hB.dist_le_mul x y
  have hp : LipschitzWith B p := hl.max_const 0
  have hp₀ (x) : 0 ≤ p x := le_max_right _ _
  have hu₀ (x) : 0 ≤ u x := mul_nonneg (hγ0 x) (hp₀ x)
  have hg₀ (x) : 0 ≤ g x := mul_nonneg (hγ0 x) (hu₀ x)
  have hbγ (x) : ‖γ x‖ ≤ 1 := by simpa [Real.norm_of_nonneg (hγ0 x)] using hγ1 x
  have hbp (x) : ‖p x‖ ≤ M := by rw [Real.norm_of_nonneg (hp₀ x)]; exact hpM x
  have hbu (x) : ‖u x‖ ≤ M := by
    dsimp only [u]
    rw [norm_mul]
    exact (mul_le_mul (hbγ x) (hbp x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  obtain ⟨C, hC⟩ := lip_mul_bounded hγ hp zero_le_one hM hbγ hbp
  obtain ⟨D, hD⟩ := lip_mul_bounded hγ (show LipschitzWith C u from hC) zero_le_one hM hbγ hbu
  have hsu : support u ⊆ K := by
    intro x hx
    have hz : 0 < u x := lt_of_le_of_ne (hu₀ x) (Ne.symm hx)
    exact hs x (by by_contra! hh; simp [u, le_antisymm hh (hγ0 x)] at hz)
      (by by_contra! hh; simp [u, p, max_eq_right (sub_nonpos.mpr hh)] at hz)
  have hsg : support g ⊆ K := by
    intro x hx
    exact hsu fun hh => hx (by simp [g, show u x = 0 from hh])
  have hgc : HasCompactSupport g :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hsg hK.isClosed)
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  let F (i : Fin N) (x : E N) := fderiv ℝ W x (e i)
  have hf (i) : ContDiff ℝ 1 (F i) :=
    (hW.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiff_const
  have hfs (i) : HasCompactSupport (F i) :=
    hWs.fderiv_apply ℝ (e i)
  have hib (i) : (∫ x, F i x * fderiv ℝ g x (e i)) =
      -(∫ x, fderiv ℝ (F i) x (e i) * g x) := by
    obtain ⟨T, hT⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hfs i) (hf i) (by norm_num)
    have hh := ibp hT hD hgc (e i)
    have hcomm : (∫ x, F i x * fderiv ℝ g x (e i)) =
        ∫ x, fderiv ℝ g x (e i) * F i x :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [hcomm]
    linarith
  have hi₁ (i) : Integrable (fun x => F i x * fderiv ℝ g x (e i)) := by
    apply integrable_of_bounded_support
      ((hf i).continuous.measurable.mul (measurable_fderiv_apply_const ℝ g (e i))) hK
      (C := ((B : ℝ) * ‖e i‖) * ((D : ℝ) * ‖e i‖))
    · intro x
      change ‖F i x * fderiv ℝ g x (e i)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (dir_bound hB x (e i)) (dir_bound hD x (e i))
        (norm_nonneg _) (by positivity)
    · intro x hx
      by_contra hn
      exact hx (by simp [dir_zero hK.isClosed hsg hn (e i)])
  have hcancel : (∑ i, ∫ x, F i x * fderiv ℝ g x (e i)) = 0 := by
    simp_rw [hib, ← integral_neg]
    rw [← integral_finsetSum]
    · apply integral_eq_zero_of_ae
      filter_upwards with x
      change (∑ i : Fin N, -(fderiv ℝ (F i) x (e i) * g x)) = (0 : ℝ)
      rw [Finset.sum_neg_distrib, neg_eq_zero, ← Finset.sum_mul]
      by_cases hx : g x = 0
      · simp [hx]
      · have hγp : 0 < γ x := by
          by_contra! hh
          exact hx (by simp [g, le_antisymm hh (hγ0 x)])
        have hWp : t < W x := by
          by_contra! hh
          exact hx (by simp [g, u, p, max_eq_right (sub_nonpos.mpr hh)])
        apply mul_eq_zero.mpr
        left
        have hL := hΔ x hγp hWp
        rw [laplacian_eq_iteratedFDeriv_orthonormalBasis W e] at hL
        rw [← hL]
        apply Finset.sum_congr rfl
        intro i _
        simp only [F, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hdf : DifferentiableAt ℝ (fderiv ℝ W) x :=
          (hW.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable (by norm_num) x
        rw [fderiv_clm_apply hdf (differentiableAt_const (e i))]
        simp
    · intro i _
      apply Integrable.neg
      apply Continuous.integrable_of_hasCompactSupport
      · exact ((hf i).continuous_fderiv (by norm_num)).clm_apply continuous_const |>.mul hD.continuous
      · exact hgc.mul_left
  let b (x : E N) := K.indicator (fun x => ‖gradient γ x‖ ^ 2) x
  have hbint : Integrable b := gradient_sq_integrable hK hγ
  have hineq (i : Fin N) :
      (∫ x, (fderiv ℝ u x (e i)) ^ 2) ≤
        M ^ 2 * (∫ x, b x) + ∫ x, F i x * fderiv ℝ g x (e i) := by
    rw [← integral_const_mul, ← integral_add (hbint.const_mul _) (hi₁ i)]
    apply integral_mono_ae (dir_sq_integrable hC hK hsu (e i)) ((hbint.const_mul _).add (hi₁ i))
    filter_upwards [hγ.ae_differentiableAt (μ := volume)] with x hx
    change (fderiv ℝ u x (e i)) ^ 2 ≤ M ^ 2 * b x + F i x * fderiv ℝ g x (e i)
    by_cases hpx : t < W x
    · have hp' : HasFDerivAt p (fderiv ℝ W x) x := by
        have he : p =ᶠ[𝓝 x] fun y => W y - t := by
          filter_upwards [continuousAt_const.eventually_lt hW.continuous.continuousAt hpx] with y hy
          exact max_eq_left (sub_nonneg.mpr hy.le)
        exact (((hW.differentiable (by norm_num) x).hasFDerivAt).sub_const t).congr_of_eventuallyEq he
      have hu := hx.hasFDerivAt.mul hp'
      have hg := hx.hasFDerivAt.mul hu
      have heq : (fderiv ℝ u x (e i)) ^ 2 =
          p x ^ 2 * (fderiv ℝ γ x (e i)) ^ 2 + F i x * fderiv ℝ g x (e i) := by
        rw [show fderiv ℝ u x = _ from hu.fderiv, show fderiv ℝ g x = _ from hg.fderiv]
        simp [F, u]
        ring
      rw [heq]
      apply add_le_add ?_ le_rfl
      by_cases hxK : x ∈ K
      · rw [show b x = _ from indicator_of_mem hxK _]
        have hd := (fderiv ℝ γ x).le_opNorm (e i)
        rw [e.norm_eq_one, mul_one, ← show ‖gradient γ x‖ = ‖fderiv ℝ γ x‖ by
          rw [gradient, LinearIsometryEquiv.norm_map]] at hd
        have hp₂ : p x ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hp₀ x) (hpM x) 2
        have hd₂ : (fderiv ℝ γ x (e i)) ^ 2 ≤ ‖gradient γ x‖ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hd 2
        exact mul_le_mul hp₂ hd₂ (sq_nonneg _) (sq_nonneg _)
      · have heγ : γ x = 0 := le_antisymm (le_of_not_gt fun hh => hxK (hs x hh hpx)) (hγ0 x)
        have hmin : IsLocalMin γ x := Filter.Eventually.of_forall fun y => heγ ▸ hγ0 y
        simp [b, hxK, hmin.fderiv_eq_zero]
    · have hu : u x = 0 := by simp [u, p, max_eq_right (sub_nonpos.mpr (le_of_not_gt hpx))]
      have hg : g x = 0 := by simp [g, hu]
      have hum : IsLocalMin u x := Filter.Eventually.of_forall fun y => hu ▸ hu₀ y
      have hgm : IsLocalMin g x := Filter.Eventually.of_forall fun y => hg ▸ hg₀ y
      rw [hum.fderiv_eq_zero, hgm.fderiv_eq_zero]
      have hb : 0 ≤ b x := indicator_nonneg (fun _ _ => sq_nonneg _) _
      simpa using mul_nonneg (sq_nonneg M) hb
  calc
    _ ≤ (4 * R ^ 2) * ∫ x, (fderiv ℝ u x (e i₀)) ^ 2 :=
      energy_poincare hC hK hsu hR hM hbu (e.norm_eq_one i₀)
    _ ≤ (4 * R ^ 2) * ∑ i : Fin N, ∫ x, (fderiv ℝ u x (e i)) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.single_le_sum
        (f := fun i : Fin N => ∫ x, (fderiv ℝ u x (e i)) ^ 2)
        (fun i _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i₀)
    _ ≤ (4 * R ^ 2) * ∑ i : Fin N, (M ^ 2 * (∫ x, b x) + ∫ x, F i x * fderiv ℝ g x (e i)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hineq i) (by positivity)
    _ = _ := by
      rw [Finset.sum_add_distrib, hcancel, add_zero]
      simp [b, gradient_sq_integral_eq hK hγ]

private theorem smooth_plateau {N : ℕ} {P U : Set (E N)}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hP : IsCompact P) (hp : P.Nonempty)
    (hsub : P ⊆ U) :
    ∃ β : E N → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ U ∧
      (∀ y, 0 ≤ β y ∧ β y ≤ 1) ∧ ∀ y ∈ P, β =ᶠ[𝓝 y] fun _ => 1 := by
  obtain ⟨b, hbU, hbd, hbr⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨z, hz, hmin⟩ := hP.exists_isMinOn hp hbd.continuous.continuousOn
  have hbz : 0 < b z := by
    have hne : b z ≠ 0 := by
      apply mem_support.mp
      rw [hbU]
      exact hsub hz
    exact lt_of_le_of_ne (hbr (mem_range_self z)).1 hne.symm
  let c := b z / 3
  have hc : 0 < c := by dsimp [c]; positivity
  let β (y : E N) := Real.smoothTransition ((b y - c) / c)
  have hs : tsupport β ⊆ {y | c ≤ b y} := by
    apply closure_minimal _ (isClosed_le continuous_const hbd.continuous)
    intro y hy
    change c ≤ b y
    by_contra! hn
    exact hy (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hn.le) hc.le))
  have hsU : tsupport β ⊆ U := by
    intro y hy
    rw [← hbU]
    exact mem_support.mpr (hc.trans_le (hs hy)).ne'
  refine ⟨β, Real.smoothTransition.contDiff.comp ((hbd.sub contDiff_const).div_const c),
    isCompact_of_isClosed_isBounded (isClosed_tsupport β) (hb.subset hsU), hsU, fun y => ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩, ?_⟩
  intro y hy
  have hzy : b z ≤ b y := hmin hy
  have hh : 2 * c < b y := by dsimp [c]; linarith
  filter_upwards [continuousAt_const.eventually_lt hbd.continuous.continuousAt hh] with q hq
  exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hc).2 (by change 2 * c < b q at hq; linarith))

private theorem superlevel_compact {N : ℕ} {Ω Γ : Set (E N)} {w : E N → ℝ}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hsub : Γ ⊆ Ω)
    (hcont : ContinuousOn w (closure Ω \ Γ)) (hwall : ∀ x ∈ frontier Ω, w x = 0)
    {t : ℝ} (ht : 0 < t) :
    IsCompact (closure ((Ω \ Γ) ∩ {x | t < w x})) ∧
      closure ((Ω \ Γ) ∩ {x | t < w x}) ⊆ Ω := by
  let A := (Ω \ Γ) ∩ {x | t < w x}
  have hA : A ⊆ closure Ω := fun x hx => subset_closure hx.1.1
  have hAc := closure_minimal hA isClosed_closure
  refine ⟨isCompact_of_isClosed_isBounded isClosed_closure (hb.closure.subset hAc), ?_⟩
  intro z hz
  by_contra hn
  have hfr : z ∈ frontier Ω := ⟨hAc hz, by rwa [hΩ.interior_eq]⟩
  have hz' : z ∈ closure Ω \ Γ := ⟨hAc hz, fun h => hn (hsub h)⟩
  have hwz : w z < t := hwall z hfr ▸ ht
  have hne : ∀ᶠ p in 𝓝[closure Ω \ Γ] z, w p < t :=
    (hcont z hz').eventually (Iio_mem_nhds hwz)
  rw [eventually_nhdsWithin_iff] at hne
  obtain ⟨V, hV', hV, hzV⟩ := _root_.eventually_nhds_iff.mp hne
  obtain ⟨y, hyV, hyA⟩ := (_root_.mem_closure_iff.mp hz) V hV hzV
  exact (hV' y hyV ⟨hA hyA, hyA.1.2⟩).not_gt hyA.2

private theorem cutoff_range {N : ℕ} {Γ : Set (E N)} {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (y : E N) : 0 ≤ logCutoff Γ ε y ∧ logCutoff Γ ε y ≤ 1 := by
  unfold logCutoff
  dsimp only
  split_ifs with h₁ h₂ h₃
  · norm_num
  · norm_num
  · norm_num
  have hL : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).2 hε')
  have ha : 0 < ε ^ 2 := pow_pos hε 2
  have hr : ε ^ 2 < infDist y Γ := lt_of_not_ge h₂
  have he : ε / ε ^ 2 = 1 / ε := by field_simp
  refine ⟨div_nonneg (Real.log_nonneg ((one_le_div ha).2 hr.le)) hL.le, (div_le_one hL).2 ?_⟩
  rw [← he]
  exact Real.log_le_log (div_pos (ha.trans hr) ha) (div_le_div_of_nonneg_right (lt_of_not_ge h₃).le ha.le)

private theorem open_sdiff_avoids_closure {N : ℕ} {Ω Γ : Set (E N)}
    (ho : IsOpen (Ω \ Γ)) : Ω \ Γ ⊆ (closure Γ)ᶜ := by
  simpa only [interior_compl] using
    (ho.subset_interior_iff.mpr (fun _ hy => hy.2) : Ω \ Γ ⊆ interior Γᶜ)

/- A positive value gives a ball where the cutoff truncation stays uniformly
positive. Its squared integral contradicts the vanishing cutoff energy. -/
set_option maxHeartbeats 1200000 in
private theorem harmonic_nonpositive {N : ℕ} {Ω Γ : Set (E N)}
    (hN : 2 ≤ N) (hΩ : SmoothBoundedDomain Ω) (hsub : Γ ⊆ Ω)
    (ho : IsOpen (Ω \ Γ)) (hc : CutoffEstimate Ω Γ)
    (w : E N → ℝ) (hw : HarmonicOnNhd w (Ω \ Γ))
    (hb : Bornology.IsBounded (w '' (Ω \ Γ))) (hcont : ContinuousOn w (closure Ω \ Γ))
    (hwall : ∀ x ∈ frontier Ω, w x = 0) (x : E N) (hx : x ∈ Ω \ Γ) : w x ≤ 0 := by
  by_contra! hxw
  let U := Ω \ Γ
  let t := w x / 2
  let c := w x / 4
  have ht : 0 < t := by dsimp [t]; positivity
  have htc : t + c < w x := by dsimp [t, c]; linarith
  have hcp : 0 < c := by dsimp [c]; positivity
  let K := closure (U ∩ {y | t < w y})
  obtain ⟨hK, hKO⟩ := superlevel_compact hΩ.1 hΩ.2.2.1 hsub hcont hwall ht
  have hclean : K ∩ closure Γ ⊆ Γ := by
    intro y hy
    by_contra hn
    exact open_sdiff_avoids_closure ho ⟨hKO hy.1, hn⟩ hy.2
  obtain ⟨M, hM, hMb⟩ := hb.exists_pos_norm_le
  obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
  let d (y : E N) := if Γ = ∅ then 1 else infDist y Γ
  have hd : Continuous d := by
    by_cases h : Γ = ∅
    · simpa only [d, if_pos h] using (continuous_const : Continuous (fun _ : E N => (1 : ℝ)))
    · simpa only [d, if_neg h] using (lipschitz_infDist_pt Γ).continuous
  have hdx : 0 < d x := by
    by_cases h : Γ = ∅
    · simp [d, h]
    · simpa [d, h] using (infDist_pos_iff_notMem_closure (nonempty_iff_ne_empty.mpr h)).1
        (open_sdiff_avoids_closure ho hx)
  have hwx := (hw x hx).1.continuousAt
  let r := d x / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hxr : r < d x := by dsimp [r]; linarith
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hx) (inter_mem
      (continuousAt_const.eventually_lt hwx htc) (continuousAt_const.eventually_lt hd.continuousAt hxr)))
  let B := ball x s
  let q := c ^ 2 * (volume B).toReal
  have hq : 0 < q := by
    exact mul_pos (pow_pos hcp 2) (ENNReal.toReal_pos (measure_ball_pos volume x hs).ne'
      measure_ball_lt_top.ne)
  have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hc.2.2 K hK (hKO.trans subset_closure) hclean)
  have hlim' : Tendsto (fun ε => (4 * R ^ 2) * ((N : ℝ) * (M ^ 2 *
      (∫⁻ y in K, ‖gradient (logCutoff Γ ε) y‖ₑ ^ (2 : ℕ)).toReal))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using
      (((hlim.const_mul (M ^ 2)).const_mul (N : ℝ)).const_mul (4 * R ^ 2))
  have he : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 ∧ ε < r ∧
      (4 * R ^ 2) * ((N : ℝ) * (M ^ 2 *
        (∫⁻ y in K, ‖gradient (logCutoff Γ ε) y‖ₑ ^ (2 : ℕ)).toReal)) < q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
      nhdsWithin_le_nhds (Iio_mem_nhds hr), hlim'.eventually (Iio_mem_nhds hq)] with ε h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  obtain ⟨ε, hε, hε', hεr, hsmall⟩ := he.exists
  have hε₂ : ε ^ 2 < ε := by nlinarith
  let P := K ∩ {y | ε ^ 2 ≤ d y}
  have hP : IsCompact P := hK.inter_right (isClosed_le continuous_const hd)
  have hBP : B ⊆ P := by
    intro y hy
    obtain ⟨hyU, hyw, hyd⟩ := hball hy
    change t + c < w y at hyw
    exact ⟨subset_closure ⟨hyU, show t < w y by linarith⟩,
      hε₂.le.trans (hεr.le.trans hyd.le)⟩
  have hPsub : P ⊆ U := by
    intro y hy
    refine ⟨hKO hy.1, ?_⟩
    intro hyΓ
    have hne : Γ ≠ ∅ := (show Γ.Nonempty from ⟨y, hyΓ⟩).ne_empty
    have hdy : d y = 0 := by simp [d, hne, infDist_zero_of_mem hyΓ]
    have hle : ε ^ 2 ≤ d y := hy.2
    rw [hdy] at hle
    exact (not_le_of_gt (pow_pos hε 2)) hle
  obtain ⟨β, hβ, hβc, hβU, hβr, hβP⟩ :=
    smooth_plateau ho (hΩ.2.2.1.subset diff_subset) hP ⟨x, hBP (mem_ball_self hs)⟩ hPsub
  let W (y : E N) := β y * w y
  have hWs : HasCompactSupport W := hβc.mul_right
  have hW : ContDiff ℝ 2 W := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact ((hβ.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ 2 β).contDiffAt).mul (hw y hy).1
    · have heq : W =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport (f := β)).isOpen_compl.mem_nhds
          (show y ∉ tsupport β from fun h => hy (hβU h))] with z hz
        simp [W, notMem_support.mp (fun h => hz (subset_tsupport β h))]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  let γ := logCutoff Γ ε
  obtain ⟨A, hγ⟩ := hc.1 ε hε hε'
  have hγr := cutoff_range (Γ := Γ) hε hε'
  have hwt : ∀ y, t < W y → y ∈ U ∧ t < w y := by
    intro y hy
    have hβne : β y ≠ 0 := by intro hh; simp [W, hh] at hy; linarith
    have hyU := hβU (subset_tsupport β (mem_support.mpr hβne))
    have hwp : 0 < w y := by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos (hβr y).1 hn
      dsimp [W] at hy
      linarith
    have hWle : W y ≤ w y := mul_le_of_le_one_left hwp.le (hβr y).2
    exact ⟨hyU, hy.trans_le hWle⟩
  have hPpos : ∀ y, 0 < γ y → t < W y → y ∈ P := by
    intro y hyγ hyW
    refine ⟨subset_closure (hwt y hyW), ?_⟩
    by_cases hh : Γ = ∅
    · simpa [d, hh] using hε₂.le.trans hε'.le
    · change ε ^ 2 ≤ d y
      by_contra! hn
      have hh' : infDist y Γ ≤ ε ^ 2 := by simpa only [d, if_neg hh] using hn.le
      simp [γ, logCutoff, hh, hh'] at hyγ
  have hΔ : ∀ y, 0 < γ y → t < W y → Δ W y = 0 := by
    intro y hyγ hyW
    have hy := hPpos y hyγ hyW
    have heq : W =ᶠ[𝓝 y] w := (hβP y hy).mono (fun z hz => by simp [W, hz])
    exact ((harmonicAt_congr_nhds heq).2 (hw y (hPsub hy))).2.self_of_nhds
  have hpM : ∀ y, max (W y - t) 0 ≤ M := by
    intro y
    apply max_le _ hM.le
    by_cases hy : t < W y
    · obtain ⟨hyU, hwy⟩ := hwt y hy
      have hB := hMb (w y) (mem_image_of_mem w hyU)
      rw [Real.norm_of_nonneg (ht.le.trans hwy.le)] at hB
      have hWle : W y ≤ w y := mul_le_of_le_one_left (ht.le.trans hwy.le) (hβr y).2
      linarith
    · linarith
  have hu := truncated_energy hK hW hWs hγ (fun y => (hγr y).1) (fun y => (hγr y).2)
    hM.le hpM hR (fun y h₁ h₂ => (hPpos y h₁ h₂).1) hΔ ⟨0, by omega⟩
  let u (y : E N) := γ y * max (W y - t) 0
  have huB : ∀ y ∈ B, c ≤ u y := by
    intro y hy
    obtain ⟨hyU, hyw, hyd⟩ := hball hy
    have hβy := (hβP y (hBP hy)).self_of_nhds
    have hγy : γ y = 1 := by
      by_cases hh : Γ = ∅
      · simp [γ, logCutoff, hh]
      · have hle : ε < infDist y Γ := by simpa only [d, if_neg hh] using hεr.trans hyd
        simp [γ, logCutoff, hh, hle.le, (hε₂.trans hle).not_ge]
    simp only [u, hγy, one_mul, W, hβy]
    change t + c < w y at hyw
    exact (by linarith : c ≤ w y - t).trans (le_max_left ..)
  have hsu : support u ⊆ K := by
    intro y hy
    have hne : γ y * max (W y - t) 0 ≠ 0 := hy
    have hγy : 0 < γ y :=
      lt_of_le_of_ne (hγr y).1 (fun h => hne (by rw [← h, zero_mul]))
    have hWy : t < W y := by
      by_contra! hn
      exact hne (by simp [max_eq_right (sub_nonpos.mpr hn)])
    exact (hPpos y hγy hWy).1
  have hui : Integrable (fun y => u y ^ 2) :=
    (show Continuous (fun y => u y ^ 2) by
      exact (hγ.continuous.mul ((hW.continuous.sub continuous_const).max continuous_const)).pow 2)
    |>.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun y hy => hsu (fun hh => hy (by simp [hh]))) hK.isClosed))
  have hlow : q ≤ ∫ y, u y ^ 2 := by
    have hbint : Integrable (B.indicator fun _ => c ^ 2) :=
      (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
    have hh := integral_mono hbint hui (fun y => by
      by_cases hy : y ∈ B
      · simpa [hy] using pow_le_pow_left₀ hcp.le (huB y hy) 2
      · simp [hy, sq_nonneg])
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm] at hh
    exact hh
  exact (not_lt_of_ge (hlow.trans hu)) hsmall

private theorem harmonic_uniqueness {N : ℕ} {Ω Γ : Set (E N)}
    (hN : 2 ≤ N) (hΩ : SmoothBoundedDomain Ω) (hsub : Γ ⊆ Ω)
    (ho : IsOpen (Ω \ Γ)) (hc : CutoffEstimate Ω Γ)
    (w : E N → ℝ) (hw : HarmonicOnNhd w (Ω \ Γ))
    (hb : Bornology.IsBounded (w '' (Ω \ Γ))) (hcont : ContinuousOn w (closure Ω \ Γ))
    (hwall : ∀ x ∈ frontier Ω, w x = 0) : ∀ x ∈ Ω \ Γ, w x = 0 := by
  intro x hx
  apply le_antisymm (harmonic_nonpositive hN hΩ hsub ho hc w hw hb hcont hwall x hx)
  have hb' : Bornology.IsBounded ((-w) '' (Ω \ Γ)) := by
    have he : ((-w) '' (Ω \ Γ)) = -(w '' (Ω \ Γ)) := by
      rw [← Set.image_neg_eq_neg, image_image]
      rfl
    exact he.symm ▸ hb.neg
  have h := harmonic_nonpositive hN hΩ hsub ho hc (-w) hw.neg hb' hcont.neg
    (fun y hy => by simp [hwall y hy]) x hx
  exact neg_nonpos.mp h

theorem OMA.solution : type_of% @OMA.S_mo_420888.main := by
  intro N hN Ω Γ hΩ hsub ho hΓ
  have hc : CutoffEstimate Ω Γ :=
    ⟨fun _ hε hε' => cutoff_is_lipschitz hε hε',
      fun _ hx => cutoff_pointwise ho hx, fun _ hK _ hclean => cutoff_energy hΓ hK hclean⟩
  exact ⟨hc, harmonic_uniqueness hN hΩ hsub ho hc⟩
