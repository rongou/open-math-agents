import OMAStatements.S_mo_437862

/- Crux: boundary_strip.
For every Hausdorff, second-countable, compact smooth two-dimensional manifold
M modeled on 𝓡∂ 2, every smooth Riemannian metric g on M, and a nonempty
boundary, there exist real constants ε₀ > 0, c > 0 and D ≥ 0 such that for
every real ε with 0 < ε ≤ ε₀ there is a smooth real-valued ψ on M with
ψ x ≥ 0 for every x and c * ε ≤ riemannianIntegral g ψ. For every smooth
u : M → ℝ that vanishes at every boundary point, the integral of ψ * u²
against g is at most D * ε² times the integral of differentialNormSq g u.
-/

open Set MeasureTheory intervalIntegral

private theorem interval_difference_sq_le
    (f d : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hd : ContinuousOn d (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x) :
    (f b - f a) ^ 2 ≤ (b - a) * ∫ x in a..b, (d x) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  have hi : IntervalIntegrable d volume a b := hd.intervalIntegrable_of_Icc hab
  have hi₂ : IntervalIntegrable (fun x => (d x) ^ 2) volume a b :=
    (hd.pow 2).intervalIntegrable_of_Icc hab
  have hfund : (∫ x in a..b, d x) = f b - f a :=
    integral_eq_sub_of_hasDerivAt_of_le hab hf hderiv hi
  let c := (f b - f a) / (b - a)
  have hc : c * (b - a) = f b - f a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab'.ne')
  have hint : 0 ≤ ∫ x in a..b, ((d x) ^ 2 - (2 * c) * d x) + c ^ 2 := by
    apply integral_nonneg hab
    intro x _
    nlinarith [sq_nonneg (d x - c)]
  rw [integral_add (hi₂.sub (hi.const_mul _)) intervalIntegrable_const,
    integral_sub hi₂ (hi.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    hfund] at hint
  calc
    (f b - f a)^2 = (b - a) * (2 * c * (f b - f a) - (b - a) * c^2) := by
      rw [← hc]
      ring
    _ ≤ (b - a) * ∫ x in a..b, (d x) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab)
      linarith


private theorem interval_anchored_poincare
    (f d : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hd : ContinuousOn d (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x) :
    (∫ x in a..b, (f x - f a)^2) ≤ (b - a)^2 * ∫ x in a..b, (d x)^2 := by
  have hdi : IntervalIntegrable (fun x => (d x)^2) volume a b := (hd.pow 2).intervalIntegrable_of_Icc hab
  have hfi : IntervalIntegrable (fun x => (f x - f a)^2) volume a b := ((hf.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc hab
  have hE : 0 ≤ ∫ x in a..b, (d x)^2 :=
    integral_nonneg hab (fun x _ => sq_nonneg (d x))
  calc
    (∫ x in a..b, (f x - f a)^2) ≤ ∫ _ in a..b, (b - a) * ∫ x in a..b, (d x)^2 := by
      apply integral_mono_on hab hfi intervalIntegrable_const
      intro t ht
      have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
      have he : (∫ x in a..t, (d x)^2) ≤ ∫ x in a..b, (d x)^2 :=
        integral_mono_interval le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall fun x => sq_nonneg (d x)) hdi
      calc
        (f t - f a)^2 ≤ (t - a) * ∫ x in a..t, (d x)^2 :=
          interval_difference_sq_le f d a t ht.1 (hf.mono hsub) (hd.mono hsub)
            (fun x hx => hderiv x ⟨hx.1, hx.2.trans_le ht.2⟩)
        _ ≤ (t - a) * ∫ x in a..b, (d x)^2 := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht.1)
        _ ≤ (b - a) * ∫ x in a..b, (d x)^2 :=
          mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) hE
    _ = (b - a)^2 * ∫ x in a..b, (d x)^2 := by rw [intervalIntegral.integral_const, smul_eq_mul, pow_two, mul_assoc]


open Set MeasureTheory

private theorem interval_overlap_sq_le
    (f d : ℝ → ℝ) {a b c e : ℝ} (hac : a ≤ c) (hce : c < e) (heb : e ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hd : ContinuousOn d (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x) :
    (∫ x in Icc a b, (f x)^2) ≤
      2 * (b-a)^2 * (∫ x in Icc a b, (d x)^2) +
        (2 * (b-a) / (e-c)) * ∫ x in Icc c e, (f x)^2 := by
  have hab : a ≤ b := hac.trans (hce.le.trans heb)
  let E := ∫ x in a..b, (d x)^2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg (d x))
  have hdint : IntervalIntegrable (fun x => (d x)^2) volume a b := (hd.pow 2).intervalIntegrable_of_Icc hab
  have hbound {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      (f y - f x)^2 ≤ (b-a) * E := by
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have he : (∫ z in x..y, (d z)^2) ≤ E :=
      intervalIntegral.integral_mono_interval hx.1 hxy hy.2
        (Filter.Eventually.of_forall fun z => sq_nonneg (d z)) hdint
    calc
      (f y - f x)^2 ≤ (y-x) * ∫ z in x..y, (d z)^2 :=
        interval_difference_sq_le f d x y hxy (hf.mono hsub) (hd.mono hsub)
          (fun z hz => hderiv z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩)
      _ ≤ (y-x) * E := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hxy)
      _ ≤ (b-a) * E := mul_le_mul_of_nonneg_right (sub_le_sub hy.2 hx.1) hE
  have hpair (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      (f x)^2 ≤ 2 * (b-a) * E + 2 * (f y)^2 := by
    have hxy : (f x - f y)^2 ≤ (b-a) * E := by
      rcases le_total x y with h | h
      · rw [← neg_sub, neg_sq]
        exact hbound hx hy h
      · exact hbound hy hx h
    nlinarith [sq_nonneg (f x - 2 * f y)]
  let F := ∫ y in c..e, (f y)^2
  have hfi : IntervalIntegrable (fun x => (f x)^2) volume a b := (hf.pow 2).intervalIntegrable_of_Icc hab
  have hfsmall : IntervalIntegrable (fun y => (f y)^2) volume c e :=
    ((hf.pow 2).mono (Icc_subset_Icc hac heb)).intervalIntegrable_of_Icc hce.le
  have hp (x : ℝ) (hx : x ∈ Icc a b) : (f x)^2 ≤ 2 * (b-a) * E + (2 * F) / (e-c) := by
    have hi : (∫ _ in c..e, (f x)^2) ≤ ∫ y in c..e, 2 * (b-a) * E + 2 * (f y)^2 :=
      intervalIntegral.integral_mono_on hce.le intervalIntegrable_const
        (intervalIntegrable_const.add (hfsmall.const_mul _))
        (fun y hy => hpair x y hx (Icc_subset_Icc hac heb hy))
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add
      intervalIntegrable_const (hfsmall.const_mul _), intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_const_mul] at hi
    change (e-c) * (f x)^2 ≤ (e-c) * (2 * (b-a) * E) + 2 * F at hi
    have h' : (f x)^2 - 2 * (b-a) * E ≤ (2 * F) / (e-c) := by
      apply (le_div_iff₀ (sub_pos.mpr hce)).2
      linarith only [hi]
    linarith only [h']
  have hfin := intervalIntegral.integral_mono_on hab hfi intervalIntegrable_const hp
  rw [intervalIntegral.integral_const, smul_eq_mul] at hfin
  have hI (j k : ℝ) (hj : j ≤ k) (φ : ℝ → ℝ) :
      (∫ x in Icc j k, φ x) = ∫ x in j..k, φ x := by
    rw [intervalIntegral.integral_of_le hj, integral_Icc_eq_integral_Ioc]
  rw [hI _ _ hab, hI _ _ hab, hI _ _ hce.le]
  refine hfin.trans_eq ?_
  change (b-a) * (2 * (b-a) * E + 2 * F / (e-c)) =
    2 * (b-a)^2 * E + 2 * (b-a) / (e-c) * F
  ring

private theorem anchored_rectangle_sq_le
    (f d : ℝ × ℝ → ℝ) {a b ε : ℝ} (hε : 0 ≤ ε)
    (hf : ContinuousOn f (Icc a b ×ˢ Icc 0 ε))
    (hd : ContinuousOn d (Icc a b ×ˢ Icc 0 ε))
    (hzero : ∀ x ∈ Icc a b, f (x, 0) = 0)
    (hderiv : ∀ x ∈ Icc a b, ∀ t ∈ Ioo 0 ε, HasDerivAt (fun y => f (x,y)) (d (x,t)) t) :
    (∫ z in Icc a b ×ˢ Icc 0 ε, (f z)^2) ≤
      ε^2 * ∫ z in Icc a b ×ˢ Icc 0 ε, (d z)^2 := by
  let A := Icc a b
  let B := Icc (0 : ℝ) ε
  have hi : IntegrableOn (fun z => (f z)^2) (A ×ˢ B) :=
    (hf.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hj : IntegrableOn (fun z => (d z)^2) (A ×ˢ B) :=
    (hd.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod] at hi hj
  rw [Measure.volume_eq_prod, setIntegral_prod _ hi, setIntegral_prod _ hj, ← MeasureTheory.integral_const_mul]
  have hm : MeasurableSet A := measurableSet_Icc
  rw [IntegrableOn, ← Measure.prod_restrict] at hi hj
  apply setIntegral_mono_on hi.integral_prod_left (hj.integral_prod_left.const_mul _) hm
  intro x hx
  have hline : ContinuousOn (fun y : ℝ => (x,y)) B :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hmap : MapsTo (fun y : ℝ => (x,y)) B (A ×ˢ B) := fun y hy => ⟨hx, hy⟩
  have hr := interval_anchored_poincare (fun y => f (x,y)) (fun y => d (x,y)) 0 ε hε
    (hf.comp hline hmap) (hd.comp hline hmap) (hderiv x hx)
  simpa only [hzero x hx, sub_zero, sub_zero, intervalIntegral.integral_of_le hε,
    ← integral_Icc_eq_integral_Ioc] using hr

private theorem rectangle_overlap_snd (f d : ℝ × ℝ → ℝ)
    {x₀ x₁ a b c e : ℝ} (hac : a ≤ c) (hce : c < e) (heb : e ≤ b)
    (hf : ContinuousOn f (Icc x₀ x₁ ×ˢ Icc a b))
    (hd : ContinuousOn d (Icc x₀ x₁ ×ˢ Icc a b))
    (hderiv : ∀ x ∈ Icc x₀ x₁, ∀ t ∈ Ioo a b,
        HasDerivAt (fun y => f (x, y)) (d (x, t)) t) :
    (∫ z in Icc x₀ x₁ ×ˢ Icc a b, (f z)^2) ≤
      2 * (b-a)^2 * (∫ z in Icc x₀ x₁ ×ˢ Icc a b, (d z)^2) +
        (2 * (b-a) / (e-c)) * ∫ z in Icc x₀ x₁ ×ˢ Icc c e, (f z)^2 := by
  let A := Icc x₀ x₁
  let B := Icc a b
  let C := Icc c e
  have hAC : A ×ˢ C ⊆ A ×ˢ B := prod_mono_right (Icc_subset_Icc hac heb)
  have hi : IntegrableOn (fun z => (f z)^2) (A ×ˢ B) :=
    (hf.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hj : IntegrableOn (fun z => (d z)^2) (A ×ˢ B) :=
    (hd.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hk : IntegrableOn (fun z => (f z)^2) (A ×ˢ C) := hi.mono_set hAC
  rw [Measure.volume_eq_prod] at hi hj hk
  rw [Measure.volume_eq_prod, setIntegral_prod _ hi, setIntegral_prod _ hj, setIntegral_prod _ hk]
  rw [IntegrableOn, ← Measure.prod_restrict] at hi hj hk
  have hleft := hj.integral_prod_left.const_mul (2 * (b-a)^2)
  have hright := hk.integral_prod_left.const_mul (2 * (b-a) / (e-c))
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add hleft hright]
  refine setIntegral_mono_on hi.integral_prod_left (hleft.add hright) measurableSet_Icc ?_
  intro x hx
  have hline : ContinuousOn (fun y : ℝ => (x, y)) B :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hmap : MapsTo (fun y : ℝ => (x, y)) B (A ×ˢ B) := fun _ hy => ⟨hx, hy⟩
  exact interval_overlap_sq_le (fun y => f (x, y)) (fun y => d (x, y)) hac hce heb
    (hf.comp hline hmap) (hd.comp hline hmap) (hderiv x hx)

private theorem rectangle_overlap_fst (f d : ℝ × ℝ → ℝ)
    {y₀ y₁ a b c e : ℝ} (hac : a ≤ c) (hce : c < e) (heb : e ≤ b)
    (hf : ContinuousOn f (Icc a b ×ˢ Icc y₀ y₁))
    (hd : ContinuousOn d (Icc a b ×ˢ Icc y₀ y₁))
    (hderiv : ∀ y ∈ Icc y₀ y₁, ∀ t ∈ Ioo a b,
        HasDerivAt (fun x => f (x, y)) (d (t, y)) t) :
    (∫ z in Icc a b ×ˢ Icc y₀ y₁, (f z)^2) ≤
      2 * (b-a)^2 * (∫ z in Icc a b ×ˢ Icc y₀ y₁, (d z)^2) +
        (2 * (b-a) / (e-c)) * ∫ z in Icc c e ×ˢ Icc y₀ y₁, (f z)^2 := by
  have hs : MapsTo Prod.swap (Icc y₀ y₁ ×ˢ Icc a b) (Icc a b ×ˢ Icc y₀ y₁) :=
    fun _ hz => ⟨hz.2, hz.1⟩
  have h := rectangle_overlap_snd (f ∘ Prod.swap) (d ∘ Prod.swap) hac hce heb
    (hf.comp continuous_swap.continuousOn hs) (hd.comp continuous_swap.continuousOn hs) hderiv
  simp only [Function.comp_apply, Measure.volume_eq_prod] at h ⊢
  rw [setIntegral_prod_swap _ _ (fun z => (f z)^2),
    setIntegral_prod_swap _ _ (fun z => (d z)^2),
    setIntegral_prod_swap _ _ (fun z => (f z)^2)] at h
  exact h

private theorem poincare_of_local_bounds
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [PreconnectedSpace X] (μ : Measure X)
    (test : (X → ℝ) → Prop) (energy : (X → ℝ) → ℝ)
    (hInt : ∀ u, test u → Integrable (fun x => (u x)^2) μ)
    (hAnchor : ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∃ C ≥ 0,
      ∀ u, test u → (∫ x in U, (u x)^2 ∂μ) ≤ C * energy u)
    (hLocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ U → ∃ C ≥ 0,
        ∀ u, test u →
          (∫ x in U, (u x)^2 ∂μ) ≤ C * (energy u + ∫ x in V, (u x)^2 ∂μ)) :
    ∃ C ≥ 0, ∀ u, test u → (∫ x, (u x)^2 ∂μ) ≤ C * energy u := by
  classical
  let controlled (U : Set X) :=
    ∃ C ≥ 0, ∀ u, test u → (∫ x in U, (u x)^2 ∂μ) ≤ C * energy u
  have hMon (u : X → ℝ) (hu : test u) {U V : Set X} (hUV : U ⊆ V) :
      (∫ x in U, (u x)^2 ∂μ) ≤ ∫ x in V, (u x)^2 ∂μ :=
    setIntegral_mono_set (hInt u hu).integrableOn
      (Filter.Eventually.of_forall fun x => sq_nonneg (u x)) hUV.eventuallyLE
  have hUnion {U V : Set X} (hU : IsOpen U) (hUc : controlled U) (hVc : controlled V) :
      controlled (U ∪ V) := by
    obtain ⟨C, hC, hCu⟩ := hUc
    obtain ⟨D, hD, hDu⟩ := hVc
    refine ⟨C+D, add_nonneg hC hD, fun u hu => ?_⟩
    rw [union_comm U V, ← sdiff_union_self, setIntegral_union disjoint_sdiff_left hU.measurableSet
      (hInt u hu).integrableOn (hInt u hu).integrableOn]
    rw [add_mul]
    linarith only [hCu u hu, hDu u hu, hMon u hu (sdiff_subset : V \ U ⊆ V)]
  let good : Set X := {x | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ controlled U}
  have hgoodOpen : IsOpen good := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨U, hU, hx, hc⟩
    exact Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => ⟨U, hU, hy, hc⟩)
  have hgoodClosed : IsClosed good := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨U, hU, hxU, hUT⟩ := hLocal x
    obtain ⟨y, hyU, hyg⟩ := mem_closure_iff.mp hx U hU hxU
    obtain ⟨V, hV, hyV, hVc⟩ := hyg
    obtain ⟨C, hC, hCu⟩ := hUT (U ∩ V) (hU.inter hV) ⟨y, hyU, hyV⟩ inter_subset_left
    obtain ⟨D, hD, hDu⟩ := hVc
    refine ⟨U, hU, hxU, C * (1 + D), mul_nonneg hC (by positivity), fun u hu => ?_⟩
    calc
      (∫ x in U, (u x)^2 ∂μ) ≤ C * (energy u + ∫ x in U ∩ V, (u x)^2 ∂μ) := hCu u hu
      _ ≤ C * (energy u + D * energy u) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact add_le_add_right ((hMon u hu inter_subset_right).trans (hDu u hu)) _
      _ = C * (1 + D) * energy u := by ring
  have hgoodNE : good.Nonempty := by
    obtain ⟨U, hU, ⟨x, hx⟩, hc⟩ := hAnchor
    exact ⟨x, U, hU, hx, hc⟩
  have hgood : good = univ := IsClopen.eq_univ ⟨hgoodClosed, hgoodOpen⟩ hgoodNE
  have hf : ∀ x : X, x ∈ good := fun x => hgood.symm ▸ (mem_univ x)
  choose U ho hm hc using hf
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho (fun x _ => mem_iUnion.mpr ⟨x, hm x⟩)
  have hi (s : Finset X) : controlled (⋃ i ∈ s, U i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, le_rfl, by simp⟩
    | @insert i s his ih =>
        simpa only [Finset.set_biUnion_insert] using hUnion (ho i) (hc i) ih
  obtain ⟨C, hC, hCu⟩ := hi t
  have he : (⋃ i ∈ t, U i) = univ := eq_univ_of_univ_subset ht
  refine ⟨C, hC, fun u hu => ?_⟩
  simpa [he] using hCu u hu


open Set MeasureTheory Bundle Manifold Bornology
open scoped Manifold ContDiff

namespace OMA.S_mo_437862

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

private lemma inner_nonneg (g : SmoothMetric M) (x : M) (v : TangentSpace (𝓡∂ 2) x) :
    0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos x v hv).le

set_option synthInstance.maxHeartbeats 80000 in
private noncomputable def conformal (g : SmoothMetric M) (w : M → ℝ)
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w) (hp : ∀ x, 0 < w x) : SmoothMetric M where
  inner x := w x • g.inner x
  symm x v z := by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, g.symm x v z]
  pos x v hv := by
    simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul] using
      mul_pos (hp x) (g.pos x v hv)
  isVonNBounded x := by
    let c := (Real.sqrt (w x))⁻¹
    have hs : 0 < Real.sqrt (w x) := Real.sqrt_pos.2 (hp x)
    let L := c • ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 2) x)
    refine (g.isVonNBounded x |>.image L).subset ?_
    intro v hv
    have hv' : w x * g.inner x v v < 1 := by
      simpa only [mem_setOf_eq, ContinuousLinearMap.smul_apply, smul_eq_mul] using hv
    refine ⟨Real.sqrt (w x) • v, ?_, ?_⟩
    · change g.inner x (Real.sqrt (w x) • v) (Real.sqrt (w x) • v) < 1
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [← mul_assoc, Real.mul_self_sqrt (hp x).le]
      exact hv'
    · simp [L, c, smul_smul, hs.ne']
  contMDiff := by
    let E := EuclideanSpace ℝ (Fin 2)
    let V : M → Type := fun x => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ
    exact hw.smul_section (F := E →L[ℝ] E →L[ℝ] ℝ) (V := V) g.contMDiff

private theorem areaDensity_conformal (g : SmoothMetric M) (w : M → ℝ)
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w) (hp : ∀ x, 0 < w x)
    (p : M) (y : EuclideanSpace ℝ (Fin 2)) :
    areaDensity (conformal g w hw hp) p y =
      w ((extChartAt (𝓡∂ 2) p).symm y) * areaDensity g p y := by
  simp only [areaDensity, conformal, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [show ∀ a b c d : ℝ, (a*b)*(a*c) - (a*d)^2 = (a*a)*(b*c-d^2) from
    fun a b c d => by ring]
  rw [Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (hp _).le]

private theorem integral_conformal [CompactSpace M] (g : SmoothMetric M) (w : M → ℝ)
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w) (hp : ∀ x, 0 < w x) (f : M → ℝ) :
    riemannianIntegral (conformal g w hw hp) f = riemannianIntegral g (fun x => w x * f x) := by
  suffices aux : ∀ (ps : List M) (s : Set M),
      integrateOnCharts (conformal g w hw hp) f ps s =
        integrateOnCharts g (fun x => w x * f x) ps s by
    exact aux _ _
  intro ps
  induction ps with
  | nil => intro s; rfl
  | cons p ps ih =>
    intro s
    simp only [integrateOnCharts, ih]
    congr 1
    unfold chartIntegral
    simp only [areaDensity_conformal]
    congr 1
    ext y
    ring

private theorem dualRiesz (g : SmoothMetric M) (x : M)
    (D : TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ) :
    ∃ v : TangentSpace (𝓡∂ 2) x, ∀ z, g.inner x v z = D z := by
  let E := TangentSpace (𝓡∂ 2) x
  letI : T2Space E := inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 2)))
  letI : FiniteDimensional ℝ E := inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  let L : E →ₗ[ℝ] Module.Dual ℝ E :=
    LinearMap.toContinuousLinearMap.symm.toLinearMap.comp (g.inner x).toLinearMap
  have hL : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    by_contra hn
    have he := congrArg (fun F : Module.Dual ℝ E => F v) hv
    change g.inner x v v = 0 at he
    exact (g.pos x v hn).ne' he
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L) (Subspace.dual_finrank_eq.symm)).mp hL
  obtain ⟨v, hv⟩ := hs D.toLinearMap
  exact ⟨v, fun z => congrArg (fun F : Module.Dual ℝ E => F z) hv⟩

private theorem dualQuadratic_max_of_riesz (g : SmoothMetric M) (x : M)
    (D : TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ) (v : TangentSpace (𝓡∂ 2) x)
    (hv' : ∀ z, g.inner x v z = D z) (z : TangentSpace (𝓡∂ 2) x) :
    2 * D z - g.inner x z z ≤ 2 * D v - g.inner x v v := by
  have hn := inner_nonneg g x (z - v)
  simp only [map_sub, ContinuousLinearMap.sub_apply] at hn
  rw [g.symm x z v, hv' z, hv' v] at hn
  rw [hv' v]
  linarith

private theorem dualQuadratic_hasMax (g : SmoothMetric M) (x : M)
    (D : TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ) :
    ∃ v : TangentSpace (𝓡∂ 2) x,
      ∀ z : TangentSpace (𝓡∂ 2) x,
        2 * D z - g.inner x z z ≤ 2 * D v - g.inner x v v := by
  obtain ⟨v, hv⟩ := dualRiesz g x D
  exact ⟨v, dualQuadratic_max_of_riesz g x D v hv⟩

private theorem differentialNormSq_of_riesz (g : SmoothMetric M) (u : M → ℝ) (x : M)
    (v : TangentSpace (𝓡∂ 2) x)
    (hv : ∀ z, g.inner x v z = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) u x z) :
    differentialNormSq g u x = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) u x v := by
  let D : TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) u x
  let Q (z : TangentSpace (𝓡∂ 2) x) := 2 * D z - g.inner x z z
  have h : IsGreatest (range Q) (Q v) :=
    ⟨mem_range_self v, by rintro _ ⟨z, rfl⟩; exact dualQuadratic_max_of_riesz g x D v hv z⟩
  change sSup (range Q) = D v
  rw [h.csSup_eq]
  dsimp [Q]
  rw [show g.inner x v v = D v from hv v]
  ring

private theorem differentialNormSq_conformal (g : SmoothMetric M) (w : M → ℝ)
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w) (hp : ∀ x, 0 < w x)
    (u : M → ℝ) (x : M) :
    differentialNormSq (conformal g w hw hp) u x =
      (w x)⁻¹ * differentialNormSq g u x := by
  let D : TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) u x
  let Q : TangentSpace (𝓡∂ 2) x → ℝ := fun v => 2 * D v - g.inner x v v
  have hQ : BddAbove (range Q) := by
    obtain ⟨v, hv⟩ := dualQuadratic_hasMax g x D
    exact ⟨Q v, by rintro _ ⟨z, rfl⟩; exact hv z⟩
  let e := OrderIso.mulLeft₀ (w x)⁻¹ (inv_pos.mpr (hp x))
  have hr : range (fun v : TangentSpace (𝓡∂ 2) x =>
      2 * D v - (conformal g w hw hp).inner x v v) = e '' range Q := by
    have hscale (v : TangentSpace (𝓡∂ 2) x) :
        2 * D v - (conformal g w hw hp).inner x v v = e (Q (w x • v)) := by
      change 2 * D v - ((w x) • g.inner x) v v = (w x)⁻¹ * (2 * D (w x • v) - g.inner x (w x • v) (w x • v))
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      field_simp [(hp x).ne']
    ext t
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨Q (w x • v), mem_range_self _, (hscale v).symm⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨(w x)⁻¹ • v, (hscale _).trans ?_⟩
      rw [smul_smul, mul_inv_cancel₀ (hp x).ne', one_smul]
  change sSup (range (fun v => 2 * D v - (conformal g w hw hp).inner x v v)) = e (sSup (range Q))
  rw [hr, ← e.map_csSup' (range_nonempty Q) hQ]

private theorem energy_conformal [CompactSpace M] (g : SmoothMetric M) (w : M → ℝ)
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w) (hp : ∀ x, 0 < w x) (u : M → ℝ) :
    riemannianIntegral (conformal g w hw hp) (differentialNormSq (conformal g w hw hp) u) =
      riemannianIntegral g (differentialNormSq g u) := by
  rw [integral_conformal]
  congr 1
  ext x
  rw [differentialNormSq_conformal (g := g) (u := u), ← mul_assoc, mul_inv_cancel₀ (hp x).ne', one_mul]

end OMA.S_mo_437862


open Set MeasureTheory Bundle Manifold Bornology
open scoped Manifold ContDiff Topology

private theorem bilinear_coercive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ∀ v ≠ 0, 0 < A v v) :
    ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ A v v := by
  have hcont : Continuous (fun v : E => A v v) := A.continuous.clm_apply continuous_id
  obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
  have hz' : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz'
  refine ⟨A z z, hA z hz0, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hnu : ‖u‖ = 1 := by
    rw [show u = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have hu : u ∈ Metric.sphere (0 : E) 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hnu
  have hvu : ‖v‖ • u = v := by simp [u, smul_smul, hn.ne']
  calc
    A z z * ‖v‖^2 ≤ A u u * ‖v‖^2 := mul_le_mul_of_nonneg_right (hmin hu) (sq_nonneg _)
    _ = A (‖v‖ • u) (‖v‖ • u) := by simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
    _ = A v v := by rw [hvu]

namespace OMA.S_mo_437862

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 700000 in
private theorem metric_exists [T2Space M] [CompactSpace M] : Nonempty (SmoothMetric M) := by
  let T : M → Type := TangentSpace (𝓡∂ 2)
  let V : M → Type := fun x => T x →L[ℝ] T x →L[ℝ] ℝ
  let F := E₂ →L[ℝ] E₂ →L[ℝ] ℝ
  let P (x : M) : Set (V x) := {A | (∀ v w, A v w = A w v) ∧ (∀ v ≠ 0, 0 < A v v)}
  have hP (x : M) : Convex ℝ (P x) := by
    intro A hA B hB a b ha hb hab
    change (∀ v w, (a • A + b • B) v w = (a • A + b • B) w v) ∧
      (∀ v ≠ 0, 0 < (a • A + b • B) v v)
    refine ⟨fun v w => ?_, fun v hv => ?_⟩
    · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        hA.1 v w, hB.1 v w]
    · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb' : b = 1 := by simpa using hab
        simpa [hb'] using hB.2 v hv
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hA.2 v hv)) (mul_nonneg hb (hB.2 v hv).le)
  have hloc (p : M) : ∃ U ∈ 𝓝 p, ∃ s : (x : M) → V x,
      ContMDiffOn (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, F)) ∞
        (fun x => TotalSpace.mk' F x (s x)) U ∧ ∀ x ∈ U, s x ∈ P x := by
    let e := trivializationAt E₂ T p
    let A : F := innerSL ℝ
    let s (x : M) : V x := by
      let L : E₂ →L[ℝ] E₂ := e.continuousLinearMapAt ℝ x
      exact A.bilinearComp (σ₁' := RingHom.id ℝ) (σ₂' := RingHom.id ℝ) L L
    have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
    refine ⟨e.baseSet, e.open_baseSet.mem_nhds hp, s, ?_, ?_⟩
    · intro x hx
      let k := trivializationAt F V p
      have hk : x ∈ k.baseSet := by simpa [k, F, V, e] using hx
      apply (k.contMDiffWithinAt_section (IB := 𝓡∂ 2) e.baseSet hk).2
      apply (contMDiffWithinAt_const (c := A)).congr
      · intro y hy
        have hinv (v : E₂) : e.continuousLinearMapAt ℝ y (e.symm y v) = v := by
          rw [← e.coe_continuousLinearEquivAt_eq hy]
          exact (e.continuousLinearEquivAt ℝ y hy).apply_symm_apply v
        ext v w
        rw [hom_trivializationAt_apply]
        change ContinuousLinearMap.inCoordinates E₂ T (E₂ →L[ℝ] ℝ)
          (fun y => T y →L[ℝ] ℝ) p y p y (s y) v w = A v w
        rw [inCoordinates_apply_eq₂ hy hy (mem_univ _)]
        change ((Bundle.Trivial.trivialization M ℝ).linearMapAt ℝ y)
          (s y (e.symm y v) (e.symm y w)) = A v w
        rw [Bundle.Trivial.linearMapAt_trivialization]
        change A (e.continuousLinearMapAt ℝ y (e.symm y v))
          (e.continuousLinearMapAt ℝ y (e.symm y w)) = A v w
        rw [hinv, hinv]
      · have hinv (v : E₂) : e.continuousLinearMapAt ℝ x (e.symm x v) = v := by
          rw [← e.coe_continuousLinearEquivAt_eq hx]
          exact (e.continuousLinearEquivAt ℝ x hx).apply_symm_apply v
        ext v w
        rw [hom_trivializationAt_apply]
        change ContinuousLinearMap.inCoordinates E₂ T (E₂ →L[ℝ] ℝ)
          (fun y => T y →L[ℝ] ℝ) p x p x (s x) v w = A v w
        rw [inCoordinates_apply_eq₂ hx hx (mem_univ _)]
        change ((Bundle.Trivial.trivialization M ℝ).linearMapAt ℝ x)
          (s x (e.symm x v) (e.symm x w)) = A v w
        rw [Bundle.Trivial.linearMapAt_trivialization]
        change A (e.continuousLinearMapAt ℝ x (e.symm x v))
          (e.continuousLinearMapAt ℝ x (e.symm x w)) = A v w
        rw [hinv, hinv]
    · intro x hx
      have hj : Function.Injective (e.continuousLinearMapAt ℝ x) := by
        rw [← e.coe_continuousLinearEquivAt_eq hx]
        exact (e.continuousLinearEquivAt ℝ x hx).injective
      change (∀ v w, s x v w = s x w v) ∧ (∀ v ≠ 0, 0 < s x v v)
      constructor
      · intro v w
        change inner ℝ (e.continuousLinearMapAt ℝ x v) (e.continuousLinearMapAt ℝ x w) =
          inner ℝ (e.continuousLinearMapAt ℝ x w) (e.continuousLinearMapAt ℝ x v)
        exact real_inner_comm _ _
      · intro v hv
        have hz : e.continuousLinearMapAt ℝ x v ≠ 0 := (map_ne_zero_iff _ hj).2 hv
        change 0 < inner ℝ (e.continuousLinearMapAt ℝ x v) (e.continuousLinearMapAt ℝ x v)
        rw [real_inner_self_eq_norm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (𝓡∂ 2) (F_fiber := F) V P hP hloc
  refine ⟨⟨s, fun x => (hs x).1, fun x => (hs x).2, ?_, s.contMDiff⟩⟩
  intro x
  let A : E₂ →L[ℝ] E₂ →L[ℝ] ℝ := s x
  have hA : ∀ v : E₂, v ≠ 0 → 0 < A v v := (hs x).2
  obtain ⟨c, hc, hbound⟩ := bilinear_coercive A hA
  change IsVonNBounded ℝ {v : E₂ | A v v < 1}
  rw [NormedSpace.isVonNBounded_iff']
  refine ⟨(Real.sqrt c)⁻¹, fun v hv => ?_⟩
  have hle : c * ‖v‖^2 < 1 := (hbound v).trans_lt hv
  have hroot := Real.sqrt_pos.mpr hc
  have hc' := Real.sq_sqrt hc.le
  have hq : Real.sqrt c * ‖v‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, hc']
    simpa using hle.le
  simpa using (le_inv_mul_iff₀ hroot).2 hq

end OMA.S_mo_437862


open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace OMA.S_mo_437862

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

private abbrev EChart := EuclideanSpace ℝ (Fin 2)

private noncomputable def chartVector (p : M) (i : Fin 2) (y : EChart) :
    TangentSpace (𝓡∂ 2) ((extChartAt (𝓡∂ 2) p).symm y) :=
  mfderivWithin (𝓡 2) (𝓡∂ 2) (extChartAt (𝓡∂ 2) p).symm
    (extChartAt (𝓡∂ 2) p).target y (EuclideanSpace.single i 1)

private theorem chartVector_continuousOn (p : M) (i : Fin 2) :
    ContinuousOn (fun y : EChart => TotalSpace.mk' EChart _ (chartVector p i y))
      (extChartAt (𝓡∂ 2) p).target := by
  let c := extChartAt (𝓡∂ 2) p
  let e := tangentBundleModelSpaceHomeomorph (𝓡 2)
  let v : EChart → TangentBundle (𝓡 2) EChart :=
    fun y => ⟨y, EuclideanSpace.single i 1⟩
  have hv : Continuous v := by
    have h : Continuous (fun y : EChart => (y, EuclideanSpace.single i (1 : ℝ))) :=
      continuous_id.prodMk continuous_const
    change Continuous (e.symm ∘ fun y : EChart => (y, EuclideanSpace.single i (1 : ℝ)))
    exact e.symm.continuous.comp h
  have hf : ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ c.symm c.target :=
    contMDiffOn_extChartAt_symm p
  have hd : UniqueMDiffOn (𝓡 2) c.target :=
    (uniqueMDiffOn_iff_uniqueDiffOn).mpr (uniqueDiffOn_extChartAt_target p)
  exact (hf.continuousOn_tangentMapWithin (by simp) hd).comp hv.continuousOn (fun _ hy => hy)

private noncomputable def gramEntry (g : SmoothMetric M) (p : M) (i j : Fin 2) (y : EChart) : ℝ :=
  g.inner ((extChartAt (𝓡∂ 2) p).symm y) (chartVector p i y) (chartVector p j y)

set_option synthInstance.maxHeartbeats 80000 in
private theorem gramEntry_continuousOn (g : SmoothMetric M) (p : M) (i j : Fin 2) :
    ContinuousOn (gramEntry g p i j) (extChartAt (𝓡∂ 2) p).target := by
  letI : RiemannianBundle (TangentSpace (𝓡∂ 2) : M → Type) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle EChart (TangentSpace (𝓡∂ 2) : M → Type) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  exact (chartVector_continuousOn p i).inner_bundle (chartVector_continuousOn p j)

private theorem density_continuousOn (g : SmoothMetric M) (p : M) :
    ContinuousOn (areaDensity g p) (extChartAt (𝓡∂ 2) p).target := by
  exact (((gramEntry_continuousOn g p 0 0).mul (gramEntry_continuousOn g p 1 1)).sub
    ((gramEntry_continuousOn g p 0 1).pow 2)).sqrt

private theorem chartDerivative_invertible (p : M) {y : EChart}
    (hy : y ∈ (extChartAt (𝓡∂ 2) p).target) :
    (mfderivWithin (𝓡 2) (𝓡∂ 2) (extChartAt (𝓡∂ 2) p).symm
      (extChartAt (𝓡∂ 2) p).target y).IsInvertible := by
  let c := extChartAt (𝓡∂ 2) p
  have hu : UniqueMDiffWithinAt (𝓡 2) c.target y :=
    (uniqueMDiffOn_iff_uniqueDiffOn.mpr (uniqueDiffOn_extChartAt_target p)) y hy
  rw [mfderivWithin_subset (extChartAt_target_subset_range p) hu
    (mdifferentiableWithinAt_extChartAt_symm hy)]
  exact isInvertible_mfderivWithin_extChartAt_symm hy

private theorem gram_det_pos (g : SmoothMetric M) (x : M)
    (v w : TangentSpace (𝓡∂ 2) x)
    (hv : v ≠ 0) (hw : ∀ t : ℝ, w ≠ t • v) :
    0 < g.inner x v v * g.inner x w w - (g.inner x v w)^2 := by
  let A := g.inner x v v
  let D := g.inner x v w
  have hA : 0 < A := g.pos x v hv
  have hp := g.pos x (w - (D / A) • v) (sub_ne_zero.mpr (hw _))
  simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, g.symm x w v] at hp
  change 0 < g.inner x w w - D / A * D - D / A * (D - D / A * A) at hp
  rw [div_mul_cancel₀ _ hA.ne', sub_self, mul_zero, sub_zero] at hp
  have hh := mul_pos hA hp
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hA.ne'] at hh
  simpa [A, D, pow_two] using hh

private theorem density_pos (g : SmoothMetric M) (p : M) {y : EChart}
    (hy : y ∈ (extChartAt (𝓡∂ 2) p).target) : 0 < areaDensity g p y := by
  let c := extChartAt (𝓡∂ 2) p
  let L : EChart →L[ℝ] TangentSpace (𝓡∂ 2) (c.symm y) :=
    mfderivWithin (𝓡 2) (𝓡∂ 2) c.symm c.target y
  have hL : Function.Injective L := (chartDerivative_invertible p hy).injective
  apply Real.sqrt_pos.mpr
  apply gram_det_pos
  · change L (EuclideanSpace.single 0 1) ≠ 0
    intro hz
    have h := hL (hz.trans L.map_zero.symm)
    have h₀ := congrArg (fun z : EChart => z 0) h
    simpa using h₀
  · intro t ht
    change L (EuclideanSpace.single 1 1) = t • L (EuclideanSpace.single 0 1) at ht
    rw [← map_smul] at ht
    have h := hL ht
    have h₁ := congrArg (fun z : EChart => z 1) h
    simpa using h₁

private theorem chartDeriv_continuousOn (u : M → ℝ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (p : M) (i : Fin 2) :
    ContinuousOn (fun y : EChart => mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) u
      ((extChartAt (𝓡∂ 2) p).symm y) (chartVector p i y))
      (extChartAt (𝓡∂ 2) p).target := by
  let e := tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)
  have h : Continuous (fun v : TangentBundle 𝓘(ℝ, ℝ) ℝ => (e v).2) :=
    continuous_snd.comp e.continuous
  exact (h.comp (hu.continuous_tangentMap (by simp))).comp_continuousOn
    (chartVector_continuousOn p i)

private theorem chart_dual_formula (g : SmoothMetric M) (u : M → ℝ) (p : M)
    (y : EChart) (hy : y ∈ (extChartAt (𝓡∂ 2) p).target) :
    let x := (extChartAt (𝓡∂ 2) p).symm y
    let A := gramEntry g p 0 0 y
    let B := gramEntry g p 1 1 y
    let G01 := gramEntry g p 0 1 y
    let D : TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) u x
    let a := D (chartVector p 0 y)
    let b := D (chartVector p 1 y)
    differentialNormSq g u x = (B * a^2 - 2 * G01 * a * b + A * b^2) / (A * B - G01^2) := by
  intro x A B G01 D a b
  let e₀ := chartVector p 0 y
  let e₁ := chartVector p 1 y
  have hd : 0 < A * B - G01^2 := Real.sqrt_pos.mp (density_pos g p hy)
  let t := (B * a - G01 * b) / (A * B - G01^2)
  let s := (A * b - G01 * a) / (A * B - G01^2)
  let v := t • e₀ + s • e₁
  have ht : t * A + s * G01 = a := by
    dsimp only [t, s]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    exact (div_eq_iff hd.ne').2 (by ring)
  have hs : t * G01 + s * B = b := by
    dsimp only [t, s]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    exact (div_eq_iff hd.ne').2 (by ring)
  have hc : g.inner x e₁ e₀ = G01 := (g.symm x _ _).trans rfl
  have ha' : g.inner x v e₀ = D e₀ := by
    simpa only [v, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hc] using (show t * g.inner x e₀ e₀ + s * G01 = D e₀ from ht)
  have hb' : g.inner x v e₁ = D e₁ := by
    simpa only [v, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul] using (show t * g.inner x e₀ e₁ + s * g.inner x e₁ e₁ = D e₁ from hs)
  have hv (z : TangentSpace (𝓡∂ 2) x) : g.inner x v z = D z := by
    let c := extChartAt (𝓡∂ 2) p
    let L : EChart →L[ℝ] TangentSpace (𝓡∂ 2) x :=
      mfderivWithin (𝓡 2) (𝓡∂ 2) c.symm c.target y
    have hSurj : Function.Surjective L := (chartDerivative_invertible p hy).surjective
    obtain ⟨r, hr⟩ := hSurj z
    have hre : (r 0) • EuclideanSpace.single 0 1 + (r 1) • EuclideanSpace.single 1 1 = r := by
      ext i
      fin_cases i <;> simp
    have hz : z = (r 0) • e₀ + (r 1) • e₁ := by
      calc
        z = L r := hr.symm
        _ = L ((r 0) • EuclideanSpace.single 0 1 + (r 1) • EuclideanSpace.single 1 1) :=
          congrArg L hre.symm
        _ = _ := by rw [map_add, map_smul, map_smul]; rfl
    rw [hz, (g.inner x v).map_add, D.map_add, (g.inner x v).map_smul,
      (g.inner x v).map_smul, D.map_smul, D.map_smul, ha', hb']
  rw [differentialNormSq_of_riesz g u x v hv]
  change D v = _
  rw [show v = t • e₀ + s • e₁ from rfl, map_add, map_smul, map_smul]
  change t * a + s * b = _
  dsimp only [t,s]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  congr 1
  ring

private theorem energy_continuous (g : SmoothMetric M) (u : M → ℝ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) :
    Continuous (differentialNormSq g u) := by
  rw [continuous_iff_continuousAt]
  intro p
  let c := extChartAt (𝓡∂ 2) p
  have cA := gramEntry_continuousOn g p 0 0
  have cB := gramEntry_continuousOn g p 1 1
  have cC := gramEntry_continuousOn g p 0 1
  have ca := chartDeriv_continuousOn u hu p 0
  have cb := chartDeriv_continuousOn u hu p 1
  have hd : ∀ y ∈ c.target, gramEntry g p 0 0 y * gramEntry g p 1 1 y -
      (gramEntry g p 0 1 y)^2 ≠ 0 :=
    fun y hy => (Real.sqrt_pos.mp (density_pos g p hy)).ne'
  have hlocal : ContinuousOn (differentialNormSq g u ∘ c.symm) c.target := by
    have hnum := ((cB.mul (ca.pow 2)).sub
      (((continuousOn_const (c := (2 : ℝ))).mul cC |>.mul ca).mul cb)).add (cA.mul (cb.pow 2))
    exact (hnum.div ((cA.mul cB).sub (cC.pow 2)) hd).congr (chart_dual_formula g u p)
  have hcomp := hlocal.comp (continuousOn_extChartAt p) c.mapsTo
  have hs : ContinuousOn (differentialNormSq g u) c.source :=
    hcomp.congr (fun z hz => congrArg (differentialNormSq g u) (c.left_inv hz).symm)
  exact (hs p (mem_extChartAt_source p)).continuousAt (extChartAt_source_mem_nhds p)

end OMA.S_mo_437862


open Set MeasureTheory

section Patch

variable {X ι : Type*} [MeasurableSpace X]

private def coverUnion (U : ι → Set X) (ps : List ι) : Set X :=
  ⋃ p ∈ ps, U p

private noncomputable def patchMeasure (μ : ι → Measure X) (U : ι → Set X) :
    List ι → Set X → Measure X
  | [], _ => 0
  | p :: ps, s => (μ p).restrict (s ∩ U p) + patchMeasure μ U ps (s \ U p)

private lemma coverUnion_cons (U : ι → Set X) (p : ι) (ps : List ι) :
    coverUnion U (p :: ps) = U p ∪ coverUnion U ps := by
  ext x
  simp [coverUnion, or_and_right, exists_or]

private theorem patchMeasure_apply
    (μ : ι → Measure X) (U : ι → Set X) (hU : ∀ p, MeasurableSet (U p))
    (hcompatible : ∀ i j (A : Set X), MeasurableSet A → A ⊆ U i → A ⊆ U j → μ i A = μ j A)
    (ps : List ι) (s A : Set X) (hs : MeasurableSet s) (hA : MeasurableSet A)
    (i : ι) (hi : A ⊆ U i) :
    patchMeasure μ U ps s A = μ i (A ∩ s ∩ coverUnion U ps) := by
  induction ps generalizing s with
  | nil => simp [patchMeasure, coverUnion]
  | cons p ps ih =>
    rw [patchMeasure, Measure.add_apply, Measure.restrict_apply hA,
      ih _ (hs.diff (hU p)), coverUnion_cons]
    have hleft : A ∩ (s ∩ U p) ⊆ U i := fun _ hx => hi hx.1
    rw [hcompatible p i _ (hA.inter (hs.inter (hU p))) (fun _ hx => hx.2.2) hleft]
    have hr : MeasurableSet (A ∩ (s \ U p) ∩ coverUnion U ps) := by
      apply (hA.inter (hs.diff (hU p))).inter
      classical
      exact MeasurableSet.biUnion (ps.toFinset.countable_toSet) (fun j _ => hU j)
        |>.congr (by simp [coverUnion])
    rw [← measure_union (s₁ := A ∩ (s ∩ U p)) (s₂ := A ∩ (s \ U p) ∩ coverUnion U ps)
      (by rw [Set.disjoint_left]; exact fun _ h₁ h₂ => h₂.1.2.2 h₁.2.2) hr]
    congr 1
    ext x
    by_cases hx : x ∈ U p <;> simp [hx, and_assoc]

end Patch


open Set MeasureTheory Bundle Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace OMA.S_mo_437862

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [MeasurableSpace M] [BorelSpace M]

private theorem chartTarget_measurable (p : M) :
    MeasurableSet (extChartAt (𝓡∂ 2) p).target := by
  rw [extChartAt_target]
  exact (((chartAt (EuclideanHalfSpace 2) p).open_target).preimage
    (𝓡∂ 2).continuous_symm).measurableSet.inter (𝓡∂ 2).isClosed_range.measurableSet

private theorem chartPreimage_measurable (p : M) {s : Set M} (hs : MeasurableSet s) :
    MeasurableSet ((extChartAt (𝓡∂ 2) p).target ∩ (extChartAt (𝓡∂ 2) p).symm ⁻¹' s) := by
  classical
  let c := extChartAt (𝓡∂ 2) p
  let F := c.target.piecewise c.symm (fun _ => p)
  have hF : Measurable F := (continuousOn_extChartAt_symm p).measurable_piecewise
    continuousOn_const (chartTarget_measurable p)
  have he : c.target ∩ c.symm ⁻¹' s = c.target ∩ F ⁻¹' s := by
    ext y
    change (y ∈ c.target ∧ c.symm y ∈ s) ↔ (y ∈ c.target ∧ F y ∈ s)
    constructor <;> rintro ⟨hy, hys⟩ <;> exact ⟨hy, by simpa only [F, piecewise_eq_of_mem _ _ _ hy] using hys⟩
  rw [he]
  exact (chartTarget_measurable p).inter (hF hs)

private noncomputable def chartVolume (g : SmoothMetric M) (p : M) : Measure M :=
  let c := extChartAt (𝓡∂ 2) p
  Measure.map c.symm ((volume.withDensity (fun y => ENNReal.ofReal (areaDensity g p y))).restrict c.target)

private theorem chartSymm_aemeasurable (g : SmoothMetric M) (p : M) :
    let c := extChartAt (𝓡∂ 2) p
    AEMeasurable c.symm
      ((volume.withDensity (fun y => ENNReal.ofReal (areaDensity g p y))).restrict c.target) := by
  dsimp only
  rw [restrict_withDensity (chartTarget_measurable p)]
  exact ((continuousOn_extChartAt_symm p).aemeasurable (chartTarget_measurable p)).mono'
    (withDensity_absolutelyContinuous _ _)

private theorem chartVolume_apply (g : SmoothMetric M) (p : M) {s : Set M} (hs : MeasurableSet s) :
    chartVolume g p s = ∫⁻ y in (extChartAt (𝓡∂ 2) p).target ∩
      (extChartAt (𝓡∂ 2) p).symm ⁻¹' s, ENNReal.ofReal (areaDensity g p y) := by
  rw [chartVolume, Measure.map_apply_of_aemeasurable (chartSymm_aemeasurable g p) hs,
    Measure.restrict_apply' (chartTarget_measurable p), inter_comm, withDensity_apply _
      (chartPreimage_measurable p hs)]

private theorem chartVolume_integral (g : SmoothMetric M) (p : M) (f : M → ℝ)
    (hf : Continuous f) {s : Set M} (hs : MeasurableSet s) :
    (∫ x in s, f x ∂chartVolume g p) = chartIntegral g p f s := by
  let c := extChartAt (𝓡∂ 2) p
  let t := c.target ∩ c.symm ⁻¹' s
  have ht : MeasurableSet t := chartPreimage_measurable p hs
  have hd : AEMeasurable (fun y => ENNReal.ofReal (areaDensity g p y))
      (volume.restrict t) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (density_continuousOn g p)).aemeasurable
      (chartTarget_measurable p) |>.mono_set inter_subset_left
  rw [chartVolume, setIntegral_map hs hf.aestronglyMeasurable (chartSymm_aemeasurable g p)]
  change (∫ y, (f ∘ c.symm) y ∂((volume.withDensity _).restrict c.target).restrict (c.symm ⁻¹' s))
    = chartIntegral g p f s
  rw [Measure.restrict_restrict' (chartTarget_measurable p), inter_comm]
  change (∫ y in t, (f ∘ c.symm) y ∂volume.withDensity _) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hd
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ ht, chartIntegral]
  congr 1
  funext y
  have hn : 0 ≤ areaDensity g p y := Real.sqrt_nonneg _
  rw [ENNReal.toReal_ofReal hn, smul_eq_mul, mul_comm]
  rfl


private theorem chartVolume_pos_open (g : SmoothMetric M) (p : M) (s : Set M)
    (hs : IsOpen s) (hp : p ∈ s) : 0 < chartVolume g p s := by
  let c := extChartAt (𝓡∂ 2) p
  let t := c.target ∩ c.symm ⁻¹' s
  have ht : MeasurableSet t := chartPreimage_measurable p hs.measurableSet
  have hnonempty : (interior t).Nonempty := by
    have h := extChartAt_mem_closure_interior (I := 𝓡∂ 2)
      (x₀ := p) (x := p) (s := s) (subset_closure (show p ∈ interior s by simpa only [hs.interior_eq] using hp))
      (mem_extChartAt_source p)
    rw [inter_comm] at h
    change c p ∈ closure (interior t) at h
    by_contra! hn
    simp [hn] at h
  have hvol : 0 < (volume : Measure EChart) (interior t) :=
    isOpen_interior.measure_pos _ hnonempty
  rw [chartVolume_apply g p hs.measurableSet, pos_iff_ne_zero]
  intro hz
  have hd : AEMeasurable (fun y => ENNReal.ofReal (areaDensity g p y)) (volume.restrict t) :=
    ((ENNReal.continuous_ofReal.comp_continuousOn (density_continuousOn g p)).aemeasurable
      (chartTarget_measurable p)).mono_set inter_subset_left
  have hzero := (setLIntegral_eq_zero_iff' ht hd).mp hz
  have htzero : (volume : Measure EChart) t = 0 := by
    have hfalse : ∀ᵐ y ∂(volume : Measure EChart), y ∉ t := by
      filter_upwards [hzero] with y hy hy'
      exact (ENNReal.ofReal_pos.mpr (density_pos g p hy'.1)).ne' (hy hy')
    simpa only [not_not, setOf_mem_eq] using ae_iff.mp hfalse
  exact hvol.ne' (measure_mono_null interior_subset htzero)

private theorem chartVolume_locally_finite (g : SmoothMetric M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (extChartAt (𝓡∂ 2) p).source ∧ chartVolume g p U < ⊤ := by
  let c := extChartAt (𝓡∂ 2) p
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) p)
  let K := Metric.closedBall (c p) (r / 2) ∩ range (𝓡∂ 2)
  have hKt : K ⊆ c.target := by
    intro y hy
    exact hsub ⟨Metric.closedBall_subset_ball (half_lt_self hr) hy.1, hy.2⟩
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (𝓡∂ 2).isClosed_range
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  let U := c.source ∩ c ⁻¹' Metric.ball (c p) (r / 2)
  have hU : IsOpen U := isOpen_extChartAt_preimage' p Metric.isOpen_ball
  refine ⟨U, hU, ⟨mem_extChartAt_source p, Metric.mem_ball_self (half_pos hr)⟩, inter_subset_left, ?_⟩
  have hpre : c.target ∩ c.symm ⁻¹' U ⊆ K := by
    rintro y ⟨hy, hUy⟩
    exact ⟨Metric.ball_subset_closedBall ((c.right_inv hy) ▸ hUy.2),
      extChartAt_target_subset_range p hy⟩
  rw [chartVolume_apply g p hU.measurableSet]
  apply (lintegral_mono_set hpre).trans_lt
  have h : IntegrableOn (areaDensity g p) K :=
    ((density_continuousOn g p).mono hKt).integrableOn_compact hK
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)).mp
    h.hasFiniteIntegral

end OMA.S_mo_437862


open Set MeasureTheory Bundle Manifold
open scoped Manifold ContDiff Topology

namespace OMA.S_mo_437862

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

private theorem chartDensity_change (g : SmoothMetric M) (p q : M) {y : EChart}
    (hy : y ∈ (extChartAt (𝓡∂ 2) p).target)
    (hx : (extChartAt (𝓡∂ 2) p).symm y ∈ (extChartAt (𝓡∂ 2) q).source) :
    let c := extChartAt (𝓡∂ 2) p
    let e := extChartAt (𝓡∂ 2) q
    let x := c.symm y
    let z := e x
    let P : EChart →L[ℝ] EChart := mfderivWithin (𝓡 2) (𝓡∂ 2) c.symm c.target y
    let F : EChart →L[ℝ] EChart := mfderiv (𝓡∂ 2) (𝓡 2) e x ∘L P
    areaDensity g p y = |F.det| * areaDensity g q z := by
  intro c e x z P F
  have hz : z ∈ e.target := e.map_source hx
  let Q : EChart →L[ℝ] EChart := mfderivWithin (𝓡 2) (𝓡∂ 2) e.symm e.target z
  have hQ : Q = mfderivWithin (𝓡 2) (𝓡∂ 2) e.symm (range (𝓡∂ 2)) z := by
    exact mfderivWithin_subset (extChartAt_target_subset_range q)
      ((uniqueMDiffOn_iff_uniqueDiffOn.mpr (uniqueDiffOn_extChartAt_target q)) z hz)
      (mdifferentiableWithinAt_extChartAt_symm hz)
  have hQF : Q ∘L F = P := by
    have hcomp : Q ∘L (mfderiv (𝓡∂ 2) (𝓡 2) e x : EChart →L[ℝ] EChart) =
        ContinuousLinearMap.id ℝ EChart := by
      rw [hQ]
      exact mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx
    apply ContinuousLinearMap.ext
    intro a
    exact congrArg (fun K : EChart →L[ℝ] EChart => K (P a)) hcomp
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let J : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix b b F.toLinearMap
  let v := Q (EuclideanSpace.single 0 1)
  let w := Q (EuclideanSpace.single 1 1)
  have hlin (j : Fin 2) :
      P (EuclideanSpace.single j 1) = J 0 j • v + J 1 j • w := by
    have hsum : ∑ i, J i j • b i = F (EuclideanSpace.single j 1) := by
      simp only [J, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
      rw [b.sum_repr]
      simp [b, EuclideanSpace.basisFun_apply]
    have htwo : _ = F (EuclideanSpace.single j 1) := hsum
    rw [Fin.sum_univ_two] at htwo
    have hl := congrArg Q htwo
    simp only [map_add, map_smul, b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at hl
    rw [← hQF]
    exact hl.symm
  let ip : EChart →L[ℝ] EChart →L[ℝ] ℝ := g.inner x
  have hip : (g.inner (e.symm z) : EChart →L[ℝ] EChart →L[ℝ] ℝ) = ip := by
    let φ (a : M) : EChart →L[ℝ] EChart →L[ℝ] ℝ := g.inner a
    change φ (e.symm (e x)) = φ x
    exact congrArg φ (e.left_inv hx)
  have hsq : (areaDensity g p y)^2 = (|F.det| * areaDensity g q z)^2 := by
    have ha := Real.sq_sqrt (Real.sqrt_pos.mp (density_pos g p hy)).le
    have hb := Real.sq_sqrt (Real.sqrt_pos.mp (density_pos g q hz)).le
    change (areaDensity g p y)^2 = ip (P (EuclideanSpace.single 0 1)) (P (EuclideanSpace.single 0 1)) *
      ip (P (EuclideanSpace.single 1 1)) (P (EuclideanSpace.single 1 1)) -
      (ip (P (EuclideanSpace.single 0 1)) (P (EuclideanSpace.single 1 1)))^2 at ha
    change (areaDensity g q z)^2 =
      g.inner (e.symm z) v v * g.inner (e.symm z) w w - (g.inner (e.symm z) v w)^2 at hb
    have hsym : ip w v = ip v w := g.symm x w v
    rw [mul_pow, sq_abs, ha, hb, hip, hlin 0, hlin 1,
      show F.det = J.det from (LinearMap.det_toMatrix b F.toLinearMap).symm, Matrix.det_fin_two]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hsym]
    generalize J 0 0 = j₀₀, J 0 1 = j₀₁, J 1 0 = j₁₀, J 1 1 = j₁₁
    generalize ip v v = a, ip v w = b, ip w w = d
    ring
  exact le_antisymm (le_of_sq_le_sq hsq.le (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
    (le_of_sq_le_sq hsq.ge (Real.sqrt_nonneg _))

variable [MeasurableSpace M] [BorelSpace M]

private theorem chartVolume_compatible (g : SmoothMetric M) (p q : M) (s : Set M)
    (hs : MeasurableSet s) (hp : s ⊆ (extChartAt (𝓡∂ 2) p).source)
    (hq : s ⊆ (extChartAt (𝓡∂ 2) q).source) :
    chartVolume g p s = chartVolume g q s := by
  let c := extChartAt (𝓡∂ 2) p
  let e := extChartAt (𝓡∂ 2) q
  let A := c.target ∩ c.symm ⁻¹' s
  let B := e.target ∩ e.symm ⁻¹' s
  let F : EChart → EChart := e ∘ c.symm
  let J (y : EChart) : EChart →L[ℝ] EChart :=
    mfderiv (𝓡∂ 2) (𝓡 2) e (c.symm y) ∘L
      mfderivWithin (𝓡 2) (𝓡∂ 2) c.symm c.target y
  have hA : MeasurableSet A := chartPreimage_measurable p hs
  have hF : ∀ y ∈ A, HasFDerivWithinAt F (J y) A y := by
    rintro y ⟨hy, hys⟩
    apply hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp
    apply HasMFDerivWithinAt.mono _ (show A ⊆ c.target from inter_subset_left)
    exact (mdifferentiableAt_extChartAt (x := q) ((extChartAt_source (I := 𝓡∂ 2) q) ▸ hq hys)).hasMFDerivAt.comp_hasMFDerivWithinAt y
      ((contMDiffOn_extChartAt_symm (n := ∞) p).mdifferentiableOn (by simp) y hy).hasMFDerivWithinAt
  have hInj : InjOn F A := fun y hy z hz h =>
    c.symm.injOn hy.1 hz.1 (e.injOn (hq hy.2) (hq hz.2) h)
  have hI : F '' A = B := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨e.map_source (hq hy.2), ?_⟩
      change e.symm (e (c.symm y)) ∈ s
      rw [e.left_inv (hq hy.2)]
      exact hy.2
    · rintro ⟨hz, hzs⟩
      refine ⟨c (e.symm z), ⟨c.map_source (hp hzs), ?_⟩, ?_⟩
      · change c.symm (c (e.symm z)) ∈ s
        rwa [c.left_inv (hp hzs)]
      · change e (c.symm (c (e.symm z))) = z
        rw [c.left_inv (hp hzs), e.right_inv hz]
  rw [chartVolume_apply g p hs, chartVolume_apply g q hs]
  change (∫⁻ y in A, ENNReal.ofReal (areaDensity g p y)) =
    ∫⁻ y in B, ENNReal.ofReal (areaDensity g q y)
  rw [← hI, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA hF hInj]
  apply setLIntegral_congr_fun hA
  intro y hy
  change ENNReal.ofReal (areaDensity g p y) =
    ENNReal.ofReal |(J y).det| * ENNReal.ofReal (areaDensity g q (F y))
  have he : areaDensity g p y = |(J y).det| * areaDensity g q (F y) :=
    chartDensity_change g p q hy.1 (hq hy.2)
  rw [he, ENNReal.ofReal_mul (abs_nonneg _)]

end OMA.S_mo_437862


open Set MeasureTheory Bundle Manifold
open scoped Manifold ContDiff Topology

namespace OMA.S_mo_437862

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M]

private theorem chartCenters_cover :
    coverUnion (fun p : M => (extChartAt (𝓡∂ 2) p).source) (chartCenters M) = univ := by
  classical
  simp only [chartCenters, coverUnion, Finset.mem_toList]
  exact univ_subset_iff.mp (Classical.choose_spec (isCompact_univ.elim_finite_subcover
    (fun p : M => (extChartAt (𝓡∂ 2) p).source)
    (fun p => isOpen_extChartAt_source (I := 𝓡∂ 2) p)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_extChartAt_source (I := 𝓡∂ 2) x⟩)))

variable [MeasurableSpace M] [BorelSpace M]

private theorem patchMeasure_chart_integral (g : SmoothMetric M) (f : M → ℝ)
    (hf : Continuous f) (ps : List M) (s : Set M) (hs : MeasurableSet s)
    (hi : Integrable f (patchMeasure (chartVolume g) (fun p => (extChartAt (𝓡∂ 2) p).source) ps s)) :
    (∫ x, f x ∂patchMeasure (chartVolume g) (fun p => (extChartAt (𝓡∂ 2) p).source) ps s) =
      integrateOnCharts g f ps s := by
  induction ps generalizing s with
  | nil => simp [patchMeasure, integrateOnCharts]
  | cons p ps ih =>
    let U := (extChartAt (𝓡∂ 2) p).source
    have hm : MeasurableSet U := (isOpen_extChartAt_source p).measurableSet
    let c := extChartAt (𝓡∂ 2) p
    have hset : c.target ∩ c.symm ⁻¹' (s ∩ U) = c.target ∩ c.symm ⁻¹' s := by
      ext y
      change (y ∈ c.target ∧ c.symm y ∈ s ∩ U) ↔
        (y ∈ c.target ∧ c.symm y ∈ s)
      exact ⟨fun ⟨hy, hx⟩ => ⟨hy, hx.1⟩, fun ⟨hy, hx⟩ => ⟨hy, hx, c.map_target hy⟩⟩
    have he : chartIntegral g p f (s ∩ U) = chartIntegral g p f s := by
      unfold chartIntegral
      change (∫ y in c.target ∩ c.symm ⁻¹' (s ∩ U), f (c.symm y) * areaDensity g p y) =
        ∫ y in c.target ∩ c.symm ⁻¹' s, f (c.symm y) * areaDensity g p y
      rw [hset]
    rw [patchMeasure] at hi ⊢
    rw [integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,
      chartVolume_integral g p f hf (hs.inter hm), he, ih _ (hs.diff hm) hi.right_of_add_measure,
      integrateOnCharts]

omit [MeasurableSpace M] [BorelSpace M] in
private theorem baseline_volume (g : SmoothMetric M) :
    ∃ μ : @Measure M (borel M),
      letI : MeasurableSpace M := borel M
      IsFiniteMeasure μ ∧ Measure.IsOpenPosMeasure μ ∧
      (∀ (p : M) (s : Set M), MeasurableSet s →
        s ⊆ (extChartAt (𝓡∂ 2) p).source →
        ∀ f : M → ℝ, Continuous f → ∫ x in s, f x ∂μ = chartIntegral g p f s) ∧
      (∀ f : M → ℝ, Continuous f → ∫ x, f x ∂μ = riemannianIntegral g f) := by
  classical
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  let U (p : M) := (extChartAt (𝓡∂ 2) p).source
  let μ := patchMeasure (chartVolume g) U (chartCenters M) univ
  have hmeas (p : M) : MeasurableSet (U p) := (isOpen_extChartAt_source p).measurableSet
  have hμ (p : M) (s : Set M) (hm : MeasurableSet s) (hs : s ⊆ U p) :
      μ s = chartVolume g p s := by
    dsimp only [μ]
    rw [patchMeasure_apply _ _ hmeas (chartVolume_compatible g) _ _ _ MeasurableSet.univ hm p hs,
      chartCenters_cover, inter_univ, inter_univ]
  choose V hVo hVp hVs hVf using chartVolume_locally_finite g
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun p _ => mem_iUnion.mpr ⟨p, hVp p⟩)
  haveI : IsFiniteMeasure μ := by
    refine ⟨(measure_mono ht).trans_lt ((measure_biUnion_finset_le t V).trans_lt ?_)⟩
    apply ENNReal.sum_lt_top.mpr
    intro p _
    rw [hμ p _ (hVo p).measurableSet (hVs p)]
    exact hVf p
  haveI : Measure.IsOpenPosMeasure μ := by
    refine ⟨fun s hs ⟨p, hp⟩ => ?_⟩
    have hOpen : IsOpen (s ∩ U p) := hs.inter (isOpen_extChartAt_source p)
    have hpos := chartVolume_pos_open g p (s ∩ U p) hOpen ⟨hp, mem_extChartAt_source p⟩
    rw [← hμ p _ hOpen.measurableSet inter_subset_right] at hpos
    exact (hpos.trans_le (measure_mono inter_subset_left)).ne'
  refine ⟨μ, inferInstance, inferInstance, ?_, ?_⟩
  · intro p s hs hp f hf
    have hr : μ.restrict s = (chartVolume g p).restrict s := by
      ext A hA
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
      exact hμ p _ (hA.inter hs) (inter_subset_right.trans hp)
    rw [hr]
    exact chartVolume_integral g p f hf hs
  · intro f hf
    exact patchMeasure_chart_integral g f hf _ _ MeasurableSet.univ
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end OMA.S_mo_437862


open Set MeasureTheory Bundle Manifold
open scoped Manifold ContDiff Topology

namespace OMA.S_mo_437862

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

private def Dirichlet (u : M → ℝ) : Prop :=
  ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u ∧ ∀ x ∈ (𝓡∂ 2).boundary M, u x = 0

private theorem differentialNormSq_nonneg (g : SmoothMetric M) (u : M → ℝ) (x : M) :
    0 ≤ differentialNormSq g u x := by
  let D : TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) u x
  obtain ⟨v, hv⟩ := dualRiesz g x D
  rw [differentialNormSq_of_riesz g u x v hv]
  change 0 ≤ D v
  rw [← hv v]
  exact inner_nonneg g x v

private theorem directionalDerivative_sq_le (g : SmoothMetric M) (u : M → ℝ) (x : M)
    (w : TangentSpace (𝓡∂ 2) x) :
    let D : TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) u x
    (D w)^2 ≤ g.inner x w w * differentialNormSq g u x := by
  intro D
  by_cases hw : w = 0
  · simp [hw]
  let A := g.inner x w w
  have hA : 0 < A := g.pos x w hw
  let t := D w / A
  obtain ⟨v, hv⟩ := dualRiesz g x D
  have hmax := dualQuadratic_max_of_riesz g x D v hv (t • w)
  rw [hv v] at hmax
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at hmax
  change 2 * (t * D w) - t * (t * A) ≤ 2 * D v - D v at hmax
  have ht : t * A = D w := div_mul_cancel₀ _ hA.ne'
  rw [ht] at hmax
  have hle : (D w)^2 / A ≤ D v := by
    have h := show t * D w ≤ D v by linarith only [hmax]
    simpa only [t, div_mul_eq_mul_div, ← pow_two] using h
  rw [differentialNormSq_of_riesz g u x v hv]
  change (D w)^2 ≤ A * D v
  rw [mul_comm A]
  exact (div_le_iff₀ hA).mp hle

private theorem chart_partial_sq_le (g : SmoothMetric M) (u : M → ℝ)
    (p : M) (i : Fin 2) (y : EChart) :
    let x := (extChartAt (𝓡∂ 2) p).symm y
    let D : TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) u x
    (D (chartVector p i y))^2 ≤ gramEntry g p i i y * differentialNormSq g u x :=
  directionalDerivative_sq_le g u _ _

private def pairToPlane : (ℝ × ℝ) ≃ᵐ EChart :=
  (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)).trans
    ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private theorem pairToPlane_zero (z : ℝ × ℝ) : pairToPlane z 0 = z.2 := rfl

private theorem pairToPlane_one (z : ℝ × ℝ) : pairToPlane z 1 = z.1 := rfl

private theorem continuous_pairToPlane : Continuous pairToPlane := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_snd
  · exact continuous_fst

private theorem continuous_pairToPlane_symm : Continuous pairToPlane.symm :=
  (PiLp.continuous_apply 2 _ (1 : Fin 2)).prodMk (PiLp.continuous_apply 2 _ (0 : Fin 2))

private theorem pairToPlane_volume : MeasurePreserving pairToPlane :=
  ((PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm).comp
    Measure.measurePreserving_swap

private theorem pairToPlane_integral (s : Set (ℝ × ℝ)) (f : EChart → ℝ) :
    (∫ y in pairToPlane '' s, f y) = ∫ z in s, f (pairToPlane z) := by
  rw [← pairToPlane_volume.setIntegral_preimage_emb pairToPlane.measurableEmbedding,
    Set.preimage_image_eq _ pairToPlane.injective]

private def upperHalf : Set (ℝ × ℝ) := {z | 0 ≤ z.2}

private theorem pairToPlane_mem_range {z : ℝ × ℝ} :
    pairToPlane z ∈ range (𝓡∂ 2) ↔ z ∈ upperHalf := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  rfl

private theorem inverse_chart_boundary (p : M) (y : EChart)
    (hy : y ∈ (extChartAt (𝓡∂ 2) p).target) (hy0 : y 0 = 0) :
    (extChartAt (𝓡∂ 2) p).symm y ∈ (𝓡∂ 2).boundary M := by
  let c := extChartAt (𝓡∂ 2) p
  have hx : c.symm y ∈ (chartAt (EuclideanHalfSpace 2) p).source :=
    (extChartAt_source (I := 𝓡∂ 2) p) ▸ c.map_target hy
  apply ((𝓡∂ 2).isBoundaryPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace 2) p) hx).mpr
  change c (c.symm y) ∈ frontier c.target
  rw [c.right_inv hy]
  change y ∈ closure c.target \ interior c.target
  refine ⟨subset_closure hy, fun hi => ?_⟩
  have hr := interior_mono (extChartAt_target_subset_range (I := 𝓡∂ 2) p) hi
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at hr
  change 0 < y 0 at hr
  exact (lt_irrefl (0 : ℝ)) (hy0 ▸ hr)

private theorem chart_boundary_zero (p : M) (hp : p ∈ (𝓡∂ 2).boundary M) :
    extChartAt (𝓡∂ 2) p p 0 = 0 := by
  have h := ((𝓡∂ 2).isBoundaryPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace 2) p) (mem_chart_source _ _)).mp hp
  change extChartAt (𝓡∂ 2) p p ∈ frontier (extChartAt (𝓡∂ 2) p).target at h
  have h' := extChartAt_target_subset_range (I := 𝓡∂ 2) p
    ((extChartAt (𝓡∂ 2) p).map_source (mem_extChartAt_source p))
  rw [range_modelWithCornersEuclideanHalfSpace] at h'
  apply le_antisymm _ h'
  by_contra! hr
  apply h.2
  apply mem_interior_iff_mem_nhds.mpr
  have hi : extChartAt (𝓡∂ 2) p p ∈ interior (range (𝓡∂ 2)) := by
    rwa [interior_range_modelWithCornersEuclideanHalfSpace]
  simpa only [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] using
    (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) p)

private noncomputable def chartPoint (p : M) (z : ℝ × ℝ) : M :=
  (extChartAt (𝓡∂ 2) p).symm (pairToPlane z)

private theorem chartPoint_continuousOn (p : M) {s : Set (ℝ × ℝ)}
    (hs : MapsTo pairToPlane s (extChartAt (𝓡∂ 2) p).target) :
    ContinuousOn (chartPoint p) s :=
  (continuousOn_extChartAt_symm p).comp continuous_pairToPlane.continuousOn hs

private theorem chartPoint_image_subset (p : M) {s : Set (ℝ × ℝ)}
    (hs : MapsTo pairToPlane s (extChartAt (𝓡∂ 2) p).target) :
    chartPoint p '' s ⊆ (extChartAt (𝓡∂ 2) p).source := by
  rintro x ⟨z, hz, rfl⟩
  exact (extChartAt (𝓡∂ 2) p).map_target (hs hz)

private theorem chartPoint_image_open (p : M) {s : Set (ℝ × ℝ)} (ho : IsOpen s)
    (hs : MapsTo pairToPlane (s ∩ upperHalf) (extChartAt (𝓡∂ 2) p).target) :
    IsOpen (chartPoint p '' (s ∩ upperHalf)) := by
  let c := extChartAt (𝓡∂ 2) p
  have he : chartPoint p '' (s ∩ upperHalf) = c.source ∩ c ⁻¹' (pairToPlane.symm ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨c.map_target (hs hz), ?_⟩
      change pairToPlane.symm (c (c.symm (pairToPlane z))) ∈ s
      rw [c.right_inv (hs hz), pairToPlane.symm_apply_apply]
      exact hz.1
    · rintro ⟨hx, hx'⟩
      let z := pairToPlane.symm (c x)
      have heq : pairToPlane z = c x := pairToPlane.apply_symm_apply _
      have hz : z ∈ upperHalf := pairToPlane_mem_range.mp
        (heq ▸ extChartAt_target_subset_range p (c.map_source hx))
      refine ⟨z, ⟨hx', hz⟩, ?_⟩
      change c.symm (pairToPlane z) = x
      rw [heq, c.left_inv hx]
  rw [he]
  exact isOpen_extChartAt_preimage' p (ho.preimage continuous_pairToPlane_symm)

private theorem chartPoint_integral (g : SmoothMetric M) (p : M)
    (f : M → ℝ) (s : Set (ℝ × ℝ)) (hs : MapsTo pairToPlane s (extChartAt (𝓡∂ 2) p).target) :
    chartIntegral g p f (chartPoint p '' s) =
      ∫ z in s, f (chartPoint p z) * areaDensity g p (pairToPlane z) := by
  let c := extChartAt (𝓡∂ 2) p
  rw [chartIntegral]
  have he : c.target ∩ c.symm ⁻¹' (chartPoint p '' s) = pairToPlane '' s := by
    ext y
    constructor
    · rintro ⟨hy, z, hz, heq⟩
      refine ⟨z, hz, ?_⟩
      change c.symm (pairToPlane z) = c.symm y at heq
      rw [← c.right_inv (hs hz), heq, c.right_inv hy]
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hs hz, z, hz, rfl⟩
  rw [he, pairToPlane_integral]
  rfl

private theorem chartPoint_ball (p : M) {z : ℝ × ℝ} {V : Set M} (hV : IsOpen V)
    (hz : pairToPlane z ∈ (extChartAt (𝓡∂ 2) p).target) (hzV : chartPoint p z ∈ V) :
    ∃ r > 0, ∀ w ∈ Metric.ball z r ∩ upperHalf,
      pairToPlane w ∈ (extChartAt (𝓡∂ 2) p).target ∧ chartPoint p w ∈ V := by
  let c := extChartAt (𝓡∂ 2) p
  have htarget : c.target ∈ 𝓝[range (𝓡∂ 2)] pairToPlane z :=
    extChartAt_target_mem_nhdsWithin_of_mem hz
  have hpre := (continuousOn_extChartAt_symm p (pairToPlane z) hz)
    (hV.mem_nhds hzV)
  have hboth : c.target ∩ c.symm ⁻¹' V ∈ 𝓝[range (𝓡∂ 2)] pairToPlane z := by
    obtain ⟨t, ht, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
    exact Filter.mem_of_superset (Filter.inter_mem htarget (mem_nhdsWithin_of_mem_nhds ht))
      (fun _ hw => ⟨hw.1, hsub ⟨hw.2, hw.1⟩⟩)
  obtain ⟨t, ht, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hboth
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (continuous_pairToPlane.continuousAt.preimage_mem_nhds ht)
  exact ⟨r, hr, fun w hw => hsub ⟨hrsub hw.1, pairToPlane_mem_range.mpr hw.2⟩⟩

private theorem box_subset_chartBall (z : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    Icc (z.1 - r / 2) (z.1 + r / 2) ×ˢ Icc (max 0 (z.2 - r / 2)) (z.2 + r / 2) ⊆
      Metric.ball z r ∩ upperHalf := by
  intro w hw
  refine ⟨?_, (le_max_left _ _).trans hw.2.1⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  have h₁ := hw.1.1
  have h₂ := hw.1.2
  have h₃ := (le_max_right 0 (z.2 - r / 2)).trans hw.2.1
  have h₄ := hw.2.2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem ball_half_subset_box (z : ℝ × ℝ) (r : ℝ) :
    Metric.ball z (r / 2) ∩ upperHalf ⊆
      Icc (z.1 - r / 2) (z.1 + r / 2) ×ˢ Icc (max 0 (z.2 - r / 2)) (z.2 + r / 2) := by
  intro w hw
  have hb := hw.1
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hb
  have h₁ := hb.1.1
  have h₂ := hb.1.2
  have h₃ := hb.2.1
  have h₄ := hb.2.2
  exact ⟨⟨by linarith, by linarith⟩, ⟨max_le hw.2 (by linarith), by linarith⟩⟩

private noncomputable def coordPartial (u : M → ℝ) (p : M) (i : Fin 2) (z : ℝ × ℝ) : ℝ :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) u (chartPoint p z) (chartVector p i (pairToPlane z))

private theorem coordPartial_continuousOn (u : M → ℝ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (p : M) (i : Fin 2) {s : Set (ℝ × ℝ)}
    (hs : MapsTo pairToPlane s (extChartAt (𝓡∂ 2) p).target) :
    ContinuousOn (coordPartial u p i) s :=
  (chartDeriv_continuousOn u hu p i).comp continuous_pairToPlane.continuousOn hs

private theorem chartLine_hasDeriv (u : M → ℝ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (p : M) (i : Fin 2)
    {f : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ} (ht : s ∈ 𝓝 t)
    (hmap : MapsTo (pairToPlane ∘ f) s (extChartAt (𝓡∂ 2) p).target)
    (hf : HasDerivAt (pairToPlane ∘ f) (EuclideanSpace.single i 1) t) :
    HasDerivAt (fun v => u (chartPoint p (f v))) (coordPartial u p i (f t)) t := by
  let c := extChartAt (𝓡∂ 2) p
  let y := pairToPlane (f t)
  have hy : y ∈ c.target := hmap (mem_of_mem_nhds ht)
  have hInv := (mdifferentiableOn_extChartAt_symm (I := 𝓡∂ 2) (x := p) y hy).hasMFDerivWithinAt
  have hU := (hu.mdifferentiable (by simp) (c.symm y)).hasMFDerivAt
  have hc := (HasMFDerivAt.comp_hasMFDerivWithinAt y hU hInv).hasFDerivWithinAt
  exact hc.comp_hasDerivAt t hf (Filter.mem_of_superset ht hmap)

private theorem pairToPlane_hasDeriv_snd (x t : ℝ) :
    HasDerivAt (fun y => pairToPlane (x, y)) (EuclideanSpace.single 0 1) t := by
  have he (y : ℝ) : pairToPlane (x, y) =
      pairToPlane (x, 0) + y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [pairToPlane_zero, pairToPlane_one]
  rw [show (fun y => pairToPlane (x, y)) = _ from funext he]
  simpa using (((hasDerivAt_id t).smul_const
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add (pairToPlane (x, 0)))

private theorem pairToPlane_hasDeriv_fst (x t : ℝ) :
    HasDerivAt (fun y => pairToPlane (y, x)) (EuclideanSpace.single 1 1) t := by
  have he (y : ℝ) : pairToPlane (y, x) =
      pairToPlane (0, x) + y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [pairToPlane_zero, pairToPlane_one]
  rw [show (fun y => pairToPlane (y, x)) = _ from funext he]
  simpa using (((hasDerivAt_id t).smul_const
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add (pairToPlane (0, x)))

private theorem rectangle_metric_bounds (g : SmoothMetric M) (p : M) {s : Set (ℝ × ℝ)}
    (hs : IsCompact s) (hn : s.Nonempty)
    (ht : MapsTo pairToPlane s (extChartAt (𝓡∂ 2) p).target) :
    ∃ m > 0, ∃ H ≥ 0, ∃ G ≥ 0, ∀ z ∈ s,
      m ≤ areaDensity g p (pairToPlane z) ∧ areaDensity g p (pairToPlane z) ≤ H ∧
      ∀ i : Fin 2, gramEntry g p i i (pairToPlane z) ≤ G := by
  let ρ := fun z => areaDensity g p (pairToPlane z)
  have hρ : ContinuousOn ρ s :=
    (density_continuousOn g p).comp continuous_pairToPlane.continuousOn ht
  obtain ⟨a, ha, hmin⟩ := hs.exists_isMinOn hn hρ
  obtain ⟨b, hb, hmax⟩ := hs.exists_isMaxOn hn hρ
  let B (i : Fin 2) := fun z => gramEntry g p i i (pairToPlane z)
  have hB (i : Fin 2) : ContinuousOn (B i) s :=
    (gramEntry_continuousOn g p i i).comp continuous_pairToPlane.continuousOn ht
  obtain ⟨b₀, _, hmax₀⟩ := hs.exists_isMaxOn hn (hB 0)
  obtain ⟨b₁, _, hmax₁⟩ := hs.exists_isMaxOn hn (hB 1)
  refine ⟨ρ a, density_pos g p (ht ha), ρ b, (density_pos g p (ht hb)).le,
    max 0 (max (B 0 b₀) (B 1 b₁)), le_max_left _ _, fun z hz => ⟨hmin hz, hmax hz, ?_⟩⟩
  intro i
  fin_cases i
  · exact (hmax₀ hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hmax₁ hz).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem chartPoint_partial_integral_le [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric M) (p : M) (μ : Measure M) (u : M → ℝ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (i : Fin 2)
    {s : Set (ℝ × ℝ)} (hs : IsCompact s)
    (ht : MapsTo pairToPlane s (extChartAt (𝓡∂ 2) p).target)
    {m G : ℝ} (hm : 0 < m) (hG : 0 ≤ G)
    (hb : ∀ z ∈ s, m ≤ areaDensity g p (pairToPlane z) ∧
      gramEntry g p i i (pairToPlane z) ≤ G)
    (hc : (∫ x in chartPoint p '' s, differentialNormSq g u x ∂μ) =
      chartIntegral g p (differentialNormSq g u) (chartPoint p '' s))
    (hi : Integrable (differentialNormSq g u) μ) :
    (∫ z in s, (coordPartial u p i z)^2) ≤ (G / m) * ∫ x, differentialNormSq g u x ∂μ := by
  let E := differentialNormSq g u
  let ρ := fun z => areaDensity g p (pairToPlane z)
  have hcont : ContinuousOn (fun z => E (chartPoint p z) * ρ z) s :=
    ((energy_continuous g u hu).comp_continuousOn (chartPoint_continuousOn p ht)).mul
      ((density_continuousOn g p).comp continuous_pairToPlane.continuousOn ht)
  have hbound : (∫ z in s, (coordPartial u p i z)^2) ≤
      ∫ z in s, (G / m) * (E (chartPoint p z) * ρ z) := by
    refine setIntegral_mono_on ((coordPartial_continuousOn u hu p i ht).pow 2 |>.integrableOn_compact hs)
      (hcont.const_mul _ |>.integrableOn_compact hs) hs.measurableSet ?_
    intro z hz
    have hn := differentialNormSq_nonneg g u (chartPoint p z)
    have hG' := mul_le_mul_of_nonneg_right (hb z hz).2 hn
    have hρ : G ≤ (G / m) * ρ z := by
      calc
        G = (G / m) * m := (div_mul_cancel₀ _ hm.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hb z hz).1 (div_nonneg hG hm.le)
    calc
      _ ≤ gramEntry g p i i (pairToPlane z) * E (chartPoint p z) :=
        chart_partial_sq_le g u p i (pairToPlane z)
      _ ≤ G * E (chartPoint p z) := hG'
      _ ≤ ((G / m) * ρ z) * E (chartPoint p z) := mul_le_mul_of_nonneg_right hρ hn
      _ = _ := by ring
  rw [MeasureTheory.integral_const_mul, ← chartPoint_integral g p _ _ ht, ← hc] at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hG hm.le))
  calc
    _ ≤ ∫ x in (univ : Set M), E x ∂μ := setIntegral_mono_set hi.integrableOn
      (Filter.Eventually.of_forall (differentialNormSq_nonneg g u)) (subset_univ _).eventuallyLE
    _ = _ := setIntegral_univ

private theorem chartPoint_sq_integral_bounds [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric M) (p : M) (μ : Measure M) (u : M → ℝ) (hu : Continuous u)
    {s : Set (ℝ × ℝ)} (hs : IsCompact s)
    (ht : MapsTo pairToPlane s (extChartAt (𝓡∂ 2) p).target)
    {m H : ℝ} (hb : ∀ z ∈ s, m ≤ areaDensity g p (pairToPlane z) ∧
      areaDensity g p (pairToPlane z) ≤ H)
    (hc : (∫ x in chartPoint p '' s, (u x)^2 ∂μ) =
      chartIntegral g p (fun x => (u x)^2) (chartPoint p '' s)) :
    m * (∫ z in s, (u (chartPoint p z))^2) ≤ (∫ x in chartPoint p '' s, (u x)^2 ∂μ) ∧
      (∫ x in chartPoint p '' s, (u x)^2 ∂μ) ≤ H * ∫ z in s, (u (chartPoint p z))^2 := by
  rw [hc, chartPoint_integral g p _ s ht, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_const_mul]
  have hu' := (hu.comp_continuousOn (chartPoint_continuousOn p ht)).pow 2
  have hρ := (density_continuousOn g p).comp continuous_pairToPlane.continuousOn ht
  have hI := (hu'.mul hρ).integrableOn_compact (μ := volume) hs
  constructor
  · refine setIntegral_mono_on ((hu'.const_mul m).integrableOn_compact hs)
      hI hs.measurableSet ?_
    exact fun z hz => (mul_le_mul_of_nonneg_right (hb z hz).1 (sq_nonneg _)).trans_eq (mul_comm _ _)
  · refine setIntegral_mono_on hI ((hu'.const_mul H).integrableOn_compact hs)
      hs.measurableSet ?_
    exact fun z hz => (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (hb z hz).2 (sq_nonneg _))

variable [T2Space M] [SecondCountableTopology M] [CompactSpace M]

private theorem boundary_strip (g : SmoothMetric M)
    (hb : ((𝓡∂ 2).boundary M).Nonempty) :
    ∃ ε₀ > 0, ∃ c > 0, ∃ D ≥ 0,
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ ψ : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ψ ∧
          (∀ x, 0 ≤ ψ x) ∧ c * ε ≤ riemannianIntegral g ψ ∧
          ∀ u : M → ℝ, Dirichlet u →
            riemannianIntegral g (fun x => ψ x * (u x)^2) ≤
              D * ε^2 * riemannianIntegral g (differentialNormSq g u) := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, _, _, hchart, hμ⟩ := baseline_volume g
  obtain ⟨p, hp⟩ := hb
  let c := extChartAt (𝓡∂ 2) p
  let z := pairToPlane.symm (c p)
  have hz : pairToPlane z = c p := pairToPlane.apply_symm_apply _
  have hz₀ : z.2 = 0 := by
    rw [← pairToPlane_zero z, hz]
    exact chart_boundary_zero p hp
  have hzt : pairToPlane z ∈ c.target := hz ▸ c.map_source (mem_extChartAt_source p)
  obtain ⟨r, hr, hball⟩ := chartPoint_ball p isOpen_univ hzt (mem_univ _)
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  let A := Icc (z.1 - δ) (z.1 + δ)
  let R (ε : ℝ) := A ×ˢ Icc 0 ε
  have hR (ε : ℝ) : IsCompact (R ε) := isCompact_Icc.prod isCompact_Icc
  have hRt : MapsTo pairToPlane (R δ) c.target := by
    intro w hw
    apply (hball w ?_).1
    apply box_subset_chartBall z hr
    rw [hz₀, zero_sub, zero_add, max_eq_left (by linarith : -(r / 2) ≤ 0)]
    exact hw
  have hzR : z ∈ R δ := ⟨⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩, by
    change z.2 ∈ Icc 0 δ
    rw [hz₀]
    exact ⟨le_rfl, hδ.le⟩⟩
  obtain ⟨m, hm, H, hH, G, hG, hbounds⟩ :=
    rectangle_metric_bounds g p (hR δ) ⟨z, hzR⟩ hRt
  refine ⟨δ, hδ, m * δ / 2, by positivity, H * (G / m), by positivity, ?_⟩
  intro ε hε hεδ
  have hsub : R ε ⊆ R δ := prod_mono_right (Icc_subset_Icc_right hεδ)
  have hεt : MapsTo pairToPlane (R ε) c.target := hRt.mono hsub (Subset.rfl)
  let S := Icc (z.1 - δ / 2) (z.1 + δ / 2) ×ˢ Icc 0 (ε / 2)
  let O := Ioo (z.1 - δ) (z.1 + δ) ×ˢ Iio ε
  have hOS : O ∩ upperHalf ⊆ R ε :=
    fun _ hw => ⟨Ioo_subset_Icc_self hw.1.1, hw.2, hw.1.2.le⟩
  have hSO : S ⊆ O ∩ upperHalf := by
    intro w hw
    have h₁ : z.1 - δ / 2 ≤ w.1 := hw.1.1
    have h₂ : w.1 ≤ z.1 + δ / 2 := hw.1.2
    have h₃ : w.2 ≤ ε / 2 := hw.2.2
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hw.2.1⟩
    · linarith
    · linarith
    · exact lt_of_le_of_lt h₃ (half_lt_self hε)
  have hSt : MapsTo pairToPlane S c.target := hεt.mono (hSO.trans hOS) Subset.rfl
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  let K := chartPoint p '' S
  let L := chartPoint p '' R ε
  let U := chartPoint p '' (O ∩ upperHalf)
  have hK : IsClosed K := (hSc.image_of_continuousOn (chartPoint_continuousOn p hSt)).isClosed
  have hL : IsClosed L := ((hR ε).image_of_continuousOn (chartPoint_continuousOn p hεt)).isClosed
  have hU : IsOpen U := chartPoint_image_open p (isOpen_Ioo.prod isOpen_Iio)
    (hεt.mono hOS Subset.rfl)
  have hKU : K ⊆ U := image_mono hSO
  have hUL : U ⊆ L := image_mono hOS
  have hd : Disjoint Uᶜ K := disjoint_left.2 (fun _ hx hy => hx (hKU hy))
  obtain ⟨ψ, hψzero, hψone, hψbounds⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡∂ 2) hU.isClosed_compl hK hd
  have hψ0 (x : M) : 0 ≤ ψ x := (hψbounds x).1
  have hInt (f : M → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKchart (f : M → ℝ) (hf : Continuous f) :
      (∫ x in K, f x ∂μ) = ∫ w in S, f (chartPoint p w) * areaDensity g p (pairToPlane w) :=
    (hchart p K hK.measurableSet (chartPoint_image_subset p hSt) f hf).trans
      (chartPoint_integral g p f S hSt)
  have hLchart (f : M → ℝ) (hf : Continuous f) :
      (∫ x in L, f x ∂μ) = ∫ w in R ε, f (chartPoint p w) * areaDensity g p (pairToPlane w) :=
    (hchart p L hL.measurableSet (chartPoint_image_subset p hεt) f hf).trans
      (chartPoint_integral g p f (R ε) hεt)
  have hρ {T : Set (ℝ × ℝ)} (ht : MapsTo pairToPlane T c.target) :
      ContinuousOn (fun w => areaDensity g p (pairToPlane w)) T :=
    (density_continuousOn g p).comp continuous_pairToPlane.continuousOn ht
  refine ⟨ψ, ψ.contMDiff, hψ0, ?_, ?_⟩
  · rw [← hμ _ ψ.contMDiff.continuous]
    have hmS : (∫ _ in S, m) = m * δ / 2 * ε := by
      rw [setIntegral_const, Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ (z.1 + δ / 2) - (z.1 - δ / 2)),
        ENNReal.toReal_ofReal (by linarith : 0 ≤ ε / 2 - 0), smul_eq_mul]
      ring
    rw [← hmS]
    calc
      _ ≤ ∫ w in S, ψ (chartPoint p w) * areaDensity g p (pairToPlane w) := by
        refine setIntegral_mono_on (continuousOn_const.integrableOn_compact hSc)
          (((ψ.contMDiff.continuous.comp_continuousOn (chartPoint_continuousOn p hSt)).mul
            (hρ hSt)).integrableOn_compact hSc) hSc.measurableSet ?_
        intro w hw
        have hone : ψ (chartPoint p w) = 1 := hψone (mem_image_of_mem _ hw)
        rw [hone, one_mul]
        exact (hbounds w (hsub (hOS (hSO hw)))).1
      _ = ∫ x in K, ψ x ∂μ := (hKchart _ ψ.contMDiff.continuous).symm
      _ ≤ ∫ x in (univ : Set M), ψ x ∂μ :=
        setIntegral_mono_set (hInt _ ψ.contMDiff.continuous).integrableOn
          (Filter.Eventually.of_forall hψ0) (subset_univ K).eventuallyLE
      _ = _ := setIntegral_univ
  · intro u hu
    let f := fun w => u (chartPoint p w)
    let d := coordPartial u p 0
    have hf : ContinuousOn f (R ε) := hu.1.continuous.comp_continuousOn
      (chartPoint_continuousOn p hεt)
    have hd' : ContinuousOn d (R ε) := coordPartial_continuousOn u hu.1 p 0 hεt
    have hzero (x : ℝ) (hx : x ∈ A) : f (x, 0) = 0 :=
      hu.2 _ (inverse_chart_boundary p _ (hεt (show (x, 0) ∈ R ε from ⟨hx, le_rfl, hε.le⟩)) rfl)
    have hder (x : ℝ) (hx : x ∈ A) (t : ℝ) (ht : t ∈ Ioo 0 ε) :
        HasDerivAt (fun y => f (x, y)) (d (x, t)) t :=
      chartLine_hasDeriv u hu.1 p 0 (Icc_mem_nhds ht.1 ht.2)
        (fun _ hw => hεt ⟨hx, hw⟩) (pairToPlane_hasDeriv_snd x t)
    have hanch := anchored_rectangle_sq_le f d hε.le hf hd' hzero hder
    have hce := energy_continuous g u hu.1
    have he := chartPoint_partial_integral_le g p μ u hu.1 0 (hR ε) hεt hm hG
      (fun w hw => ⟨(hbounds w (hsub hw)).1, (hbounds w (hsub hw)).2.2 0⟩)
      (hchart p L hL.measurableSet (chartPoint_image_subset p hεt) _ hce) (hInt _ hce)
    have hcu : Continuous (fun x => ψ x * (u x)^2) :=
      ψ.contMDiff.continuous.mul (hu.1.continuous.pow 2)
    have hLzero : ∀ x ∉ L, ψ x * (u x)^2 = 0 := by
      intro x hx
      have hzero : ψ x = 0 := hψzero (fun hxU => hx (hUL hxU))
      rw [hzero, zero_mul]
    rw [← hμ _ hcu, ← hμ _ hce,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hLzero, hLchart _ hcu]
    calc
      _ ≤ ∫ w in R ε, H * (f w)^2 := by
        refine setIntegral_mono_on
          (((hcu.comp_continuousOn (chartPoint_continuousOn p hεt)).mul (hρ hεt)).integrableOn_compact (hR ε))
          (((hf.pow 2).const_mul H).integrableOn_compact (hR ε)) (hR ε).measurableSet ?_
        intro w hw
        have hrho := density_pos g p (hεt hw)
        have hh := (hbounds w (hsub hw)).2.1
        calc
          _ ≤ (1 * (u (chartPoint p w))^2) * areaDensity g p (pairToPlane w) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hψbounds _).2 (sq_nonneg _)) hrho.le
          _ ≤ H * (f w)^2 := by
            rw [one_mul, mul_comm _ (areaDensity g p (pairToPlane w))]
            exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
      _ = H * ∫ w in R ε, (f w)^2 := MeasureTheory.integral_const_mul _ _
      _ ≤ H * (ε^2 * ∫ w in R ε, (d w)^2) := mul_le_mul_of_nonneg_left hanch hH
      _ ≤ H * (ε^2 * ((G / m) * ∫ x, differentialNormSq g u x ∂μ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg _)) hH
      _ = _ := by ring

private theorem local_poincare (g : SmoothMetric M) (μ : @Measure M (borel M)) :
    letI : MeasurableSpace M := borel M
    IsFiniteMeasure μ → Measure.IsOpenPosMeasure μ →
    (∀ (p : M) (s : Set M), MeasurableSet s →
      s ⊆ (extChartAt (𝓡∂ 2) p).source →
      ∀ f : M → ℝ, Continuous f → ∫ x in s, f x ∂μ = chartIntegral g p f s) →
    ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ V : Set M, IsOpen V → V.Nonempty → V ⊆ U → ∃ C ≥ 0,
        ∀ u : M → ℝ, Dirichlet u →
          (∫ z in U, (u z)^2 ∂μ) ≤
            C * (riemannianIntegral g (differentialNormSq g u) + ∫ z in V, (u z)^2 ∂μ) := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  intro _ _ hchart p
  obtain ⟨ν, _, _, hνchart, hν⟩ := baseline_volume g
  let cₚ := extChartAt (𝓡∂ 2) p
  let z := pairToPlane.symm (cₚ p)
  have hz : pairToPlane z = cₚ p := pairToPlane.apply_symm_apply _
  have hzt : pairToPlane z ∈ cₚ.target := hz ▸ cₚ.map_source (mem_extChartAt_source p)
  have hzH : z ∈ upperHalf := pairToPlane_mem_range.mp (extChartAt_target_subset_range p hzt)
  have hzP : chartPoint p z = p := by
    change cₚ.symm (pairToPlane z) = p
    rw [hz, cₚ.left_inv (mem_extChartAt_source p)]
  obtain ⟨r, hr, hball⟩ := chartPoint_ball p isOpen_univ hzt (mem_univ _)
  let a := z.1 - r / 2
  let b := z.1 + r / 2
  let c := max 0 (z.2 - r / 2)
  let d := z.2 + r / 2
  let R := Icc a b ×ˢ Icc c d
  let O := Metric.ball z (r / 2)
  let U := chartPoint p '' (O ∩ upperHalf)
  have hRt : MapsTo pairToPlane R cₚ.target :=
    fun w hw => (hball w (box_subset_chartBall z hr hw)).1
  have hOR : O ∩ upperHalf ⊆ R := ball_half_subset_box z r
  have hzO : z ∈ O ∩ upperHalf := ⟨Metric.mem_ball_self (half_pos hr), hzH⟩
  have hU : IsOpen U := chartPoint_image_open p Metric.isOpen_ball (hRt.mono hOR Subset.rfl)
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨m, hm, H, hH, G, hG, hbds⟩ :=
    rectangle_metric_bounds g p hR ⟨z, hOR hzO⟩ hRt
  refine ⟨U, hU, ⟨z, hzO, hzP⟩, ?_⟩
  rintro V hV ⟨v, hv⟩ hVU
  obtain ⟨w, hw, rfl⟩ := hVU hv
  obtain ⟨s, hs, hsV⟩ := chartPoint_ball p hV (hRt (hOR hw)) hv
  obtain ⟨t, ht, htO⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hw.1)
  let q := min s t
  have hq : 0 < q := lt_min hs ht
  have hqs : q ≤ s := min_le_left _ _
  have hqt : q ≤ t := min_le_right _ _
  let a' := w.1 - q / 2
  let b' := w.1 + q / 2
  let c' := max 0 (w.2 - q / 2)
  let d' := w.2 + q / 2
  let S := Icc a' b' ×ˢ Icc c' d'
  have hSB : S ⊆ Metric.ball w q ∩ upperHalf := box_subset_chartBall w hq
  have hSR : S ⊆ R :=
    fun x hx => hOR ⟨htO (Metric.ball_subset_ball hqt (hSB hx).1), (hSB hx).2⟩
  have hSV : chartPoint p '' S ⊆ V := by
    rintro x ⟨y, hy, rfl⟩
    exact (hsV y ⟨Metric.ball_subset_ball hqs (hSB hy).1, (hSB hy).2⟩).2
  have hab' : a' < b' := by dsimp [a', b']; linarith
  have hcd' : c' < d' := by
    have h := show 0 ≤ w.2 from hw.2
    dsimp [c', d']
    exact max_lt (by linarith) (by linarith)
  have hlow : (a', c') ∈ R := hSR ⟨⟨le_rfl, hab'.le⟩, ⟨le_rfl, hcd'.le⟩⟩
  have hhigh : (b', d') ∈ R := hSR ⟨⟨hab'.le, le_rfl⟩, ⟨hcd'.le, le_rfl⟩⟩
  have haa : a ≤ a' := hlow.1.1
  have hbb : b' ≤ b := hhigh.1.2
  have hcc : c ≤ c' := hlow.2.1
  have hdd : d' ≤ d := hhigh.2.2
  let T := Icc a b ×ˢ Icc c' d'
  have hTR : T ⊆ R := prod_mono_right (Icc_subset_Icc hcc hdd)
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hTc : IsCompact T := isCompact_Icc.prod isCompact_Icc
  let A := 2 * (b - a)^2
  let B := 2 * (d - c)^2
  let L := 2 * (b - a) / (b' - a')
  let K := 2 * (d - c) / (d' - c')
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : 0 ≤ L := div_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (haa.trans (hab'.le.trans hbb)))) (sub_nonneg.mpr hab'.le)
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (hcc.trans (hcd'.le.trans hdd)))) (sub_nonneg.mpr hcd'.le)
  let eCoef := (B + K * A) * (G / m)
  let vCoef := K * L / m
  have heCoef : 0 ≤ eCoef := by dsimp [eCoef]; positivity
  have hvCoef : 0 ≤ vCoef := by dsimp [vCoef]; positivity
  refine ⟨H * (eCoef + vCoef), by positivity, fun u hu => ?_⟩
  let E := riemannianIntegral g (differentialNormSq g u)
  let F := ∫ x in V, (u x)^2 ∂μ
  let f := fun x => u (chartPoint p x)
  let d₀ := coordPartial u p 0
  let d₁ := coordPartial u p 1
  have hEcont := energy_continuous g u hu.1
  have heμ : (∫ x, differentialNormSq g u x ∂ν) = E := hν _ hEcont
  have hE : 0 ≤ E := heμ ▸ integral_nonneg (differentialNormSq_nonneg g u)
  have hF : 0 ≤ F := integral_nonneg (fun x => sq_nonneg (u x))
  have hInt (f : M → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hNu (f : M → ℝ) (hf : Continuous f) : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsqInt : Integrable (fun x => (u x)^2) μ := hInt _ (hu.1.continuous.pow 2)
  have hch (η : Measure M)
      (hη : ∀ p s, MeasurableSet s → s ⊆ (extChartAt (𝓡∂ 2) p).source →
        ∀ f : M → ℝ, Continuous f → (∫ x in s, f x ∂η) = chartIntegral g p f s)
      {J : Set (ℝ × ℝ)} (hJ : IsCompact J) (hJR : J ⊆ R) (k : M → ℝ) (hk : Continuous k) :
      (∫ x in chartPoint p '' J, k x ∂η) = chartIntegral g p k (chartPoint p '' J) := by
    have hJt := hRt.mono hJR Subset.rfl
    exact hη p _ (hJ.image_of_continuousOn (chartPoint_continuousOn p hJt)).isClosed.measurableSet
      (chartPoint_image_subset p hJt) k hk
  have hpartial (i : Fin 2) {J : Set (ℝ × ℝ)} (hJ : IsCompact J) (hJR : J ⊆ R) :
      (∫ x in J, (coordPartial u p i x)^2) ≤ (G / m) * E := by
    rw [← heμ]
    exact chartPoint_partial_integral_le g p ν u hu.1 i hJ (hRt.mono hJR Subset.rfl)
      hm hG (fun x hx => ⟨(hbds x (hJR hx)).1, (hbds x (hJR hx)).2.2 i⟩)
      (hch ν hνchart hJ hJR _ hEcont) (hNu _ hEcont)
  have hcoord : ContinuousOn f R := hu.1.continuous.comp_continuousOn
    (chartPoint_continuousOn p hRt)
  have hnorm (i : Fin 2) : ContinuousOn (coordPartial u p i) R :=
    coordPartial_continuousOn u hu.1 p i hRt
  have hsnd (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Ioo c d) :
      HasDerivAt (fun t => f (x, t)) (d₀ (x, y)) y :=
    chartLine_hasDeriv u hu.1 p 0 (Icc_mem_nhds hy.1 hy.2)
      (fun _ hx' => hRt ⟨hx, hx'⟩) (pairToPlane_hasDeriv_snd x y)
  have hfst (y : ℝ) (hy : y ∈ Icc c' d') (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun t => f (t, y)) (d₁ (x, y)) x :=
    chartLine_hasDeriv u hu.1 p 1 (Icc_mem_nhds hx.1 hx.2)
      (fun _ hx' => hRt (hTR ⟨hx', hy⟩)) (pairToPlane_hasDeriv_fst y x)
  have hstep₀ :
      (∫ x in R, (f x)^2) ≤ B * (∫ x in R, (d₀ x)^2) + K * ∫ x in T, (f x)^2 :=
    rectangle_overlap_snd f d₀ hcc hcd' hdd hcoord (hnorm 0) hsnd
  have hstep₁ :
      (∫ x in T, (f x)^2) ≤ A * (∫ x in T, (d₁ x)^2) + L * ∫ x in S, (f x)^2 :=
    rectangle_overlap_fst f d₁ haa hab' hbb (hcoord.mono hTR) ((hnorm 1).mono hTR) hfst
  have hmass {J : Set (ℝ × ℝ)} (hJ : IsCompact J) (hJR : J ⊆ R) :=
    chartPoint_sq_integral_bounds g p μ u hu.1.continuous hJ (hRt.mono hJR Subset.rfl)
      (fun x hx => ⟨(hbds x (hJR hx)).1, (hbds x (hJR hx)).2.1⟩)
      (hch μ hchart hJ hJR _ (hu.1.continuous.pow 2))
  have hsmall : (∫ x in S, (f x)^2) ≤ F / m := by
    refine (le_div_iff₀ hm).2 ?_
    rw [mul_comm]
    refine (hmass hSc hSR).1.trans ?_
    exact setIntegral_mono_set hsqInt.integrableOn (Filter.Eventually.of_forall fun x => sq_nonneg (u x))
      hSV.eventuallyLE
  have hbig : (∫ x in R, (f x)^2) ≤ eCoef * E + vCoef * F := by
    calc
      _ ≤ B * (∫ x in R, (d₀ x)^2) + K * ∫ x in T, (f x)^2 := hstep₀
      _ ≤ B * ((G / m) * E) + K * (A * ((G / m) * E) + L * (F / m)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hpartial 0 hR Subset.rfl) hB)
          (mul_le_mul_of_nonneg_left (hstep₁.trans (add_le_add
            (mul_le_mul_of_nonneg_left (hpartial 1 hTc hTR) hA)
            (mul_le_mul_of_nonneg_left hsmall hL))) hK)
      _ = _ := by dsimp [eCoef, vCoef]; ring
  calc
    _ ≤ ∫ x in chartPoint p '' R, (u x)^2 ∂μ :=
      setIntegral_mono_set hsqInt.integrableOn (Filter.Eventually.of_forall fun x => sq_nonneg (u x))
        (image_mono hOR).eventuallyLE
    _ ≤ H * (∫ x in R, (f x)^2) := (hmass hR Subset.rfl).2
    _ ≤ H * (eCoef * E + vCoef * F) := mul_le_mul_of_nonneg_left hbig hH
    _ ≤ H * (eCoef + vCoef) * (E + F) := by
      have h₁ := mul_nonneg heCoef hF
      have h₂ := mul_nonneg hvCoef hE
      rw [mul_assoc H (eCoef + vCoef) (E + F)]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [h₁, h₂]) hH

private theorem dirichlet_poincare [ConnectedSpace M] (g : SmoothMetric M)
    (hb : ((𝓡∂ 2).boundary M).Nonempty) :
    ∃ C ≥ 0, ∀ u : M → ℝ, Dirichlet u →
      riemannianIntegral g (fun x => (u x)^2) ≤
        C * riemannianIntegral g (differentialNormSq g u) := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hf, hpos, hchart, hμ⟩ := baseline_volume g
  letI : IsFiniteMeasure μ := hf
  letI : Measure.IsOpenPosMeasure μ := hpos
  obtain ⟨δ, hδ, c, hc, D, hD, hs⟩ := boundary_strip g hb
  obtain ⟨ψ, hψ, hψnonneg, hψmass, hψbound⟩ := hs δ hδ le_rfl
  let energy (u : M → ℝ) := riemannianIntegral g (differentialNormSq g u)
  have hInt (f : M → ℝ) (hf' : Continuous f) : Integrable f μ :=
    hf'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hψpos : ∃ p, 0 < ψ p := by
    by_contra! hn
    have hz : ψ = 0 := funext fun x => (hn x).antisymm (hψnonneg x)
    have he : 0 < (∫ x, ψ x ∂μ) := by
      rw [hμ _ hψ.continuous]
      exact (mul_pos hc hδ).trans_le hψmass
    simp [hz] at he
  obtain ⟨p, hp⟩ := hψpos
  let k := ψ p / 2
  have hk : 0 < k := half_pos hp
  let U : Set M := {x | k < ψ x}
  have hU : IsOpen U := isOpen_lt continuous_const hψ.continuous
  have hUne : U.Nonempty := ⟨p, half_lt_self hp⟩
  have hAnchor : ∃ W : Set M, IsOpen W ∧ W.Nonempty ∧ ∃ C ≥ 0,
        ∀ u, Dirichlet u → (∫ x in W, (u x)^2 ∂μ) ≤ C * energy u := by
    refine ⟨U, hU, hUne, D * δ^2 / k, div_nonneg (mul_nonneg hD (sq_nonneg _)) hk.le,
      fun u hu => ?_⟩
    have hsmooth : Continuous (fun x => (u x)^2) := hu.1.continuous.pow 2
    have hmul : Continuous (fun x => ψ x * (u x)^2) := hψ.continuous.mul hsmooth
    have hn : ∀ x, 0 ≤ ψ x * (u x)^2 := fun x => mul_nonneg (hψnonneg x) (sq_nonneg _)
    have hi : k * (∫ x in U, (u x)^2 ∂μ) ≤ D * δ^2 * energy u := by
      rw [← MeasureTheory.integral_const_mul]
      calc
        _ ≤ ∫ x in U, ψ x * (u x)^2 ∂μ :=
          setIntegral_mono_on ((hInt _ hsmooth).const_mul _).integrableOn
            (hInt _ hmul).integrableOn hU.measurableSet
            (fun x hx => mul_le_mul_of_nonneg_right hx.le (sq_nonneg _))
        _ ≤ ∫ x in (univ : Set M), ψ x * (u x)^2 ∂μ :=
          setIntegral_mono_set (hInt _ hmul).integrableOn
            (Filter.Eventually.of_forall hn) (subset_univ U).eventuallyLE
        _ = ∫ x, ψ x * (u x)^2 ∂μ := setIntegral_univ
        _ ≤ _ := (hμ _ hmul).trans_le (hψbound u hu)
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    exact (mul_comm _ k).trans_le hi
  obtain ⟨K, hK, hKu⟩ :=
    poincare_of_local_bounds μ Dirichlet energy (fun u hu => hInt _ (hu.1.continuous.pow 2))
      hAnchor (local_poincare g μ hf hpos hchart)
  exact ⟨K, hK, fun u hu => (hμ _ (hu.1.continuous.pow 2)).symm.trans_le (hKu u hu)⟩

private theorem dirichlet_nonzero (hb : ((𝓡∂ 2).boundary M).Nonempty) :
    ∃ u : M → ℝ, Dirichlet u ∧ u ≠ 0 := by
  obtain ⟨p, _⟩ := hb
  obtain ⟨y, hy⟩ := interior_extChartAt_target_nonempty (𝓡∂ 2) p
  let c := extChartAt (𝓡∂ 2) p
  let x := c.symm y
  have hy' : y ∈ c.target := interior_subset hy
  have hx : x ∈ c.source := c.map_target hy'
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hxchart : x ∈ (chartAt (EuclideanHalfSpace 2) p).source :=
    (extChartAt_source (I := 𝓡∂ 2) p) ▸ hx
  have hxint : (𝓡∂ 2).IsInteriorPoint x := by
    apply ((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas hne
      (chart_mem_atlas (EuclideanHalfSpace 2) p) hxchart).2
    change c x ∈ interior c.target
    rwa [c.right_inv hy']
  have hxnb : x ∉ (𝓡∂ 2).boundary M :=
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).mp hxint
  have hd : Disjoint ((𝓡∂ 2).boundary M) ({x} : Set M) :=
    disjoint_singleton_right.mpr hxnb
  obtain ⟨u, hu, hux, _⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (n := ⊤) (𝓡∂ 2) ((𝓡∂ 2).isClosed_boundary hne) isClosed_singleton hd
  refine ⟨u, ⟨u.contMDiff, hu⟩, ?_⟩
  intro he
  have hx' : u x = 1 := hux (mem_singleton x)
  rw [congrFun he x] at hx'
  exact zero_ne_one hx' 

private theorem unbounded_eigenvalue_area [ConnectedSpace M]
    (hb : ((𝓡∂ 2).boundary M).Nonempty) (bound : ℝ) :
    ∃ g : SmoothMetric M, bound < firstDirichletEigenvalue g * area g := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  obtain ⟨g⟩ := metric_exists (M := M)
  obtain ⟨μ, hf, hpos, _, hμ⟩ := baseline_volume g
  letI : IsFiniteMeasure μ := hf
  letI : Measure.IsOpenPosMeasure μ := hpos
  obtain ⟨ε₀, hε₀, c, hc, D, hD, hs⟩ := boundary_strip g hb
  obtain ⟨C, hC, hg⟩ := dirichlet_poincare g hb
  obtain ⟨u₀, hu₀, hu₀ne⟩ := dirichlet_nonzero hb
  let K := C + D + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let B := max bound 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let ε := min ε₀ (c / (K * B))
  have hε : 0 < ε := lt_min hε₀ (div_pos hc (mul_pos hK hB))
  have hεB : ε * (K * B) ≤ c :=
    (le_div_iff₀ (mul_pos hK hB)).mp (min_le_right _ _)
  obtain ⟨ψ, hψ, hψnn, hψarea, hm⟩ := hs ε hε (min_le_left _ _)
  let w (x : M) := ε^2 + ψ x
  have hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w := contMDiff_const.add hψ
  have hwn (x : M) : 0 < w x := add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (hψnn x)
  let g' := conformal g w hw hwn
  have harea : c * ε ≤ area g' := by
    change c * ε ≤ riemannianIntegral (conformal g w hw hwn) (fun _ => 1)
    rw [integral_conformal]
    simp only [mul_one]
    rw [← hμ w hw.continuous, ← hμ ψ hψ.continuous] at *
    exact hψarea.trans (integral_mono (hψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hw.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun x => le_add_of_nonneg_left (sq_nonneg ε)))
  have ha : 0 < area g' := (mul_pos hc hε).trans_le harea
  have he : (K * ε^2)⁻¹ ≤ firstDirichletEigenvalue g' := by
    apply le_csInf
    · exact ⟨_, u₀, hu₀.1, hu₀ne, hu₀.2, rfl⟩
    rintro q ⟨u, hu, hune, hub, rfl⟩
    let U (x : M) := (u x)^2
    have hU : Continuous U := hu.continuous.pow 2
    have hwU : Continuous (fun x => w x * U x) := hw.continuous.mul hU
    have hψU : Continuous (fun x => ψ x * U x) := hψ.continuous.mul hU
    have hint (f : M → ℝ) (hf : Continuous f) : Integrable f μ :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (K * ε^2)⁻¹ ≤
      riemannianIntegral (conformal g w hw hwn) (differentialNormSq (conformal g w hw hwn) u) /
        riemannianIntegral (conformal g w hw hwn) U
    rw [energy_conformal, integral_conformal]
    have hmass : 0 < riemannianIntegral g (fun x => w x * U x) := by
      rw [← hμ _ hwU]
      rw [integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (hwn x).le (sq_nonneg _)) (hint _ hwU)]
      obtain ⟨x, hx⟩ : ∃ x, u x ≠ 0 := by
        by_contra! h
        exact hune (funext h)
      apply hwU.isOpen_support.measure_pos μ
      exact ⟨x, mul_ne_zero (hwn x).ne' (pow_ne_zero 2 hx)⟩
    have hbase := hg u ⟨hu, hub⟩
    have hstrip := hm u ⟨hu, hub⟩
    have henergy : 0 ≤ riemannianIntegral g (differentialNormSq g u) := by
      rw [← hμ _ (energy_continuous g u hu)]
      apply MeasureTheory.integral_nonneg
      intro x
      let F : TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) u x
      obtain ⟨v, hv⟩ := dualRiesz g x F
      rw [differentialNormSq_of_riesz g u x v hv]
      exact (show 0 ≤ g.inner x v v from inner_nonneg g x v).trans_eq (hv v)
    have hadd : riemannianIntegral g (fun x => w x * U x) =
        ε^2 * riemannianIntegral g U + riemannianIntegral g (fun x => ψ x * U x) := by
      rw [← hμ _ hwU, ← hμ _ hU, ← hμ _ hψU]
      simp only [w, add_mul]
      rw [integral_add ((hint _ hU).const_mul _) (hint _ hψU), MeasureTheory.integral_const_mul]
    apply (le_div_iff₀ hmass).2
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (mul_pos hK (sq_pos_of_pos hε))).2
    rw [hadd]
    have hbase' := mul_le_mul_of_nonneg_left hbase (sq_nonneg ε)
    change ε^2 * riemannianIntegral g U ≤ _ at hbase'
    change riemannianIntegral g (fun x => ψ x * U x) ≤ _ at hstrip
    calc
      _ ≤ ε^2 * (C * riemannianIntegral g (differentialNormSq g u)) +
          D * ε^2 * riemannianIntegral g (differentialNormSq g u) := add_le_add hbase' hstrip
      _ ≤ _ := by dsimp [K]; nlinarith [mul_nonneg (sq_nonneg ε) henergy]
  refine ⟨g', ?_⟩
  have hBlt : bound < B := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  apply hBlt.trans_le
  have hcoeff : 0 < K * ε^2 := mul_pos hK (sq_pos_of_pos hε)
  calc
    B ≤ (K * ε^2)⁻¹ * (c * ε) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hcoeff]
      calc
        B * (K * ε^2) = (ε * (K * B)) * ε := by ring
        _ ≤ c * ε := mul_le_mul_of_nonneg_right hεB hε.le
    _ ≤ (K * ε^2)⁻¹ * area g' := mul_le_mul_of_nonneg_left harea (inv_nonneg.mpr hcoeff.le)
    _ ≤ firstDirichletEigenvalue g' * area g' := mul_le_mul_of_nonneg_right he ha.le

end OMA.S_mo_437862

theorem OMA.solution : type_of% @OMA.S_mo_437862.main := by
  intro M _ _ _ _ _ _ _ hb bound
  exact OMA.S_mo_437862.unbounded_eigenvalue_area hb bound
