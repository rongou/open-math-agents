import OMAStatements.S_mo_352704

open OMA.S_mo_352704
open Set Filter Topology Metric

private theorem envelope {X : Type*} [TopologicalSpace X]
    (K : Set (Functions X)) (hK : IsCompact K) (hne : K.Nonempty)
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ f ∈ K, ‖f‖ ≤ r) :
    ∃ g : Functions X, ‖g‖ ≤ r ∧ ∀ f ∈ K, ∀ x, |f x| ≤ g x := by
  let v (x : X) := sSup ((fun f : Functions X => |f x|) '' K)
  have hc : Continuous (fun p : X × Functions X => |p.2 p.1|) := by
    have he : Continuous (fun p : X × Functions X => p.2 p.1) :=
      continuous_eval.comp (ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp
        continuous_snd |>.prodMk continuous_fst)
    exact he.abs
  have hv : Continuous v := hK.continuous_sSup hc
  have hm (x : X) : ∃ f ∈ K, v x = |f x| ∧ ∀ h ∈ K, |h x| ≤ |f x| :=
    hK.exists_sSup_image_eq_and_ge hne
      (hc.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hz : Tendsto v (cocompact X) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨T, hTK, hT, hcov⟩ := hK.finite_cover_balls (half_pos he)
    have hsmall : ∀ᶠ x in cocompact X, ∀ f ∈ T, dist (f x) 0 < e / 2 :=
      hT.eventually_all.mpr fun f _ =>
        (Metric.tendsto_nhds.mp (zero_at_infty f)) _ (half_pos he)
    filter_upwards [hsmall] with x hx
    obtain ⟨f, hf, hvf, _⟩ := hm x
    have hf' := hcov hf
    simp only [mem_iUnion] at hf'
    obtain ⟨t, ht, hft⟩ := hf'
    have hdist : dist (f x) (t x) ≤ dist f t :=
      BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := t.toBCF) x
    rw [hvf, Real.dist_eq, sub_zero, abs_abs]
    have ht' := hx t ht
    rw [mem_ball] at hft
    rw [Real.dist_eq, sub_zero] at ht'
    have htri := dist_triangle (f x) (t x) 0
    rw [Real.dist_eq (f x) 0, Real.dist_eq (t x) 0, sub_zero, sub_zero] at htri
    linarith
  let g : Functions X := ⟨⟨v, hv⟩, hz⟩
  refine ⟨g, ?_, ?_⟩
  · change ‖g.toBCF‖ ≤ r
    apply (BoundedContinuousFunction.norm_le hr).2
    intro x
    obtain ⟨f, hf, hvf, _⟩ := hm x
    change ‖v x‖ ≤ r
    rw [hvf, Real.norm_eq_abs, abs_abs]
    exact (BoundedContinuousFunction.norm_coe_le_norm f.toBCF x).trans (hb f hf)
  · intro f hf x
    change |f x| ≤ v x
    obtain ⟨t, ht, hvt, hmax⟩ := hm x
    rw [hvt]
    exact hmax f hf

private theorem positive_bound {X : Type*} [TopologicalSpace X]
    (μ : PositiveDual X) (f g : Functions X) (h : ∀ x, |f x| ≤ g x) :
    |μ.val f| ≤ μ.val g := by
  have h₁ := μ.property (g - f) (fun x => by
    change 0 ≤ g x - f x
    linarith [(abs_le.mp (h x)).2])
  have h₂ := μ.property (g + f) (fun x => by
    change 0 ≤ g x + f x
    linarith [(abs_le.mp (h x)).1])
  rw [map_sub] at h₁
  rw [map_add] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem compact_convergence {X : Type*} [TopologicalSpace X]
    {ι : Type*} {l : Filter ι} {F : ι → PositiveDual X} {μ : PositiveDual X}
    (h : ∀ f : Functions X, Tendsto (fun i => (F i).val f) l (𝓝 (μ.val f))) :
    Tendsto (fun i => asMap (F i)) l (𝓝 (asMap μ)) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
    Metric.tendstoLocallyUniformlyOn_iff]
  intro e he f hf
  let r : ℝ := e / (8 * (‖μ.val‖ + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hmr : ‖μ.val‖ * r < e / 8 := by
    dsimp [r]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 8 * (‖μ.val‖ + 1))]
    nlinarith
  let S := K ∩ closedBall f r
  let D := (fun t : Functions X => t - f) '' S
  have hD : IsCompact D := (hK.inter_right isClosed_closedBall).image
    (continuous_id.sub continuous_const)
  have hfS : f ∈ S := ⟨hf, mem_closedBall_self hr.le⟩
  obtain ⟨g, hg, hdom⟩ := envelope D hD ⟨f-f, f, hfS, rfl⟩ r hr.le (by
    rintro _ ⟨t, ht, rfl⟩
    exact (mem_closedBall.mp ht.2).trans_eq' (dist_eq_norm _ _))
  have hmg : μ.val g < e / 8 := calc
    μ.val g ≤ ‖μ.val g‖ := le_abs_self _
    _ ≤ ‖μ.val‖ * ‖g‖ := μ.val.le_opNorm g
    _ ≤ ‖μ.val‖ * r := mul_le_mul_of_nonneg_left hg μ.val.opNorm_nonneg
    _ < e / 8 := hmr
  refine ⟨S, inter_mem_nhdsWithin _ (closedBall_mem_nhds _ hr), ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp (h f)) (e/4) (by positivity),
    (Metric.tendsto_nhds.mp (h g)) (e/4) (by positivity)] with i hi hj t ht
  have hd : ∀ x, |(t-f) x| ≤ g x := hdom _ ⟨t, ht, rfl⟩
  have h₁ := positive_bound μ (t-f) g hd
  have h₂ := positive_bound (F i) (t-f) g hd
  rw [map_sub] at h₁ h₂
  rw [Real.dist_eq] at hi hj
  change dist (μ.val t) ((F i).val t) < e
  rw [Real.dist_eq]
  have a := abs_le.mp h₁
  have b := abs_le.mp h₂
  have c := abs_lt.mp hi
  have d := abs_lt.mp hj
  exact abs_lt.mpr ⟨by linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2],
    by linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]⟩

theorem OMA.solution : type_of% @OMA.S_mo_352704.main := by
  intro X _ _ _
  apply le_antisymm
  · letI : TopologicalSpace (PositiveDual X) :=
      TopologicalSpace.induced (fun μ : PositiveDual X => fun f : Functions X => μ.val f)
        inferInstance
    have hp : Continuous (fun μ : PositiveDual X => fun f : Functions X => μ.val f) :=
      continuous_induced_dom
    apply Continuous.le_induced
    rw [continuous_iff_continuousAt]
    intro μ
    exact compact_convergence fun f => ((continuous_apply f).comp hp).continuousAt
  · letI : TopologicalSpace (PositiveDual X) :=
      TopologicalSpace.induced (asMap (X := X)) inferInstance
    have hp : Continuous (asMap (X := X)) := continuous_induced_dom
    apply Continuous.le_induced
    apply continuous_pi
    intro f
    have he : Continuous (fun m : ContinuousMap (Functions X) ℝ => m f) := continuous_eval_const f
    exact he.comp hp
