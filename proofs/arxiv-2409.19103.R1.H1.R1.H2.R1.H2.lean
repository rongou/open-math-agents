import OMAReductions.R_arxiv_2409_19103_R1_H1_R1_H2_R1
import Mathlib
/- Adapted from OpenAI openai/math, Apache-2.0, commit 3344da59991ed94f9ba711217b29c1d760badfa6. Uses TraceCompression, NullImage, LocalNullImage, TraceIntervalPayment and TraceIntegralNull. -/
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace H2Port


theorem q0
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [LocallyConnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.OuterRegular] {F : Set X} (hF : μ F = 0) (v : X → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hosc : ∀ U : Set X, IsOpen U → IsConnected U →
      ∀ x ∈ F ∩ U, ∀ y ∈ F ∩ U, |v x - v y| ≤ A * μ.real U) :
    volume (v '' F) = 0 := by
  classical
  have hbound (O : Set X) (hFO : F ⊆ O) (hO : IsOpen O) :
      volume (v '' F) ≤ ENNReal.ofReal A * μ O := by
    let C : Set (Set X) := {U | ∃ x ∈ O, U = connectedComponentIn O x}
    have hC (U : Set X) (hU : U ∈ C) : IsOpen U ∧ IsConnected U ∧ U ⊆ O := by
      obtain ⟨x, hx, rfl⟩ := hU
      exact ⟨hO.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr hx,
        connectedComponentIn_subset O x⟩
    have hd : C.PairwiseDisjoint id := by
      rintro U ⟨x, hx, rfl⟩ V ⟨y, hy, rfl⟩ hne
      apply Set.disjoint_left.mpr
      intro z hzx hzy
      exact hne ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)
    have hcount : C.Countable := hd.countable_of_nonempty_interior (fun U hU => by
      change (interior U).Nonempty
      rw [(hC U hU).1.interior_eq]
      exact (hC U hU).2.1.nonempty)
    let : Countable C := hcount.to_subtype
    have hcover : v '' F ⊆ ⋃ U : C, v '' (F ∩ U.val) := by
      rintro _ ⟨x, hx, rfl⟩
      let U : C := ⟨connectedComponentIn O x, x, hFO hx, rfl⟩
      exact mem_iUnion.mpr ⟨U, x, ⟨hx, mem_connectedComponentIn (hFO hx)⟩, rfl⟩
    have hpiece (U : C) : volume (v '' (F ∩ U.val)) ≤ ENNReal.ofReal A * μ U.val := by
      calc
        _ ≤ ediam (v '' (F ∩ U.val)) := Real.volume_le_diam _
        _ ≤ ENNReal.ofReal (A * μ.real U.val) := by
          apply Metric.ediam_le
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          rw [edist_dist, Real.dist_eq]
          exact ENNReal.ofReal_le_ofReal (hosc U.val (hC _ U.property).1
            (hC _ U.property).2.1 x hx y hy)
        _ = ENNReal.ofReal A * μ U.val := by
          rw [ENNReal.ofReal_mul hA, ofReal_measureReal]
    have hdc : Pairwise (Disjoint on fun U : C => U.val) := by
      intro U V hne
      exact hd U.property V.property (fun heq => hne (Subtype.ext heq))
    have hunion : (⋃ U : C, U.val) = O := by
      apply Subset.antisymm
      · exact iUnion_subset (fun U => (hC _ U.property).2.2)
      · intro x hx
        exact mem_iUnion.mpr ⟨⟨connectedComponentIn O x, x, hx, rfl⟩,
          mem_connectedComponentIn hx⟩
    calc
      volume (v '' F) ≤ volume (⋃ U : C, v '' (F ∩ U.val)) := measure_mono hcover
      _ ≤ ∑' U : C, volume (v '' (F ∩ U.val)) := measure_iUnion_le _
      _ ≤ ∑' U : C, ENNReal.ofReal A * μ U.val := ENNReal.tsum_le_tsum hpiece
      _ = ENNReal.ofReal A * ∑' U : C, μ U.val := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal A * μ O := by
        rw [← measure_iUnion hdc (fun U => (hC _ U.property).1.measurableSet), hunion]
  have hzero : volume (v '' F) ≤ ENNReal.ofReal A * μ F := by
    by_cases hAz : ENNReal.ofReal A = 0
    · simpa only [hAz, zero_mul] using hbound univ (subset_univ _) isOpen_univ
    · rw [F.measure_eq_iInf_isOpen μ]
      simp_rw [ENNReal.mul_iInf_of_ne hAz ENNReal.ofReal_ne_top]
      exact le_iInf (fun U => le_iInf (fun hFU => le_iInf (fun hU => hbound U hFU hU)))
  rw [hF, mul_zero] at hzero
  exact le_antisymm hzero bot_le



theorem q1
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [LocallyConnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.OuterRegular] {F V : Set X} (hV : IsOpen V) (hF : μ (F ∩ V) = 0)
    (v : X → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hosc : ∀ U : Set X, U ⊆ V → IsOpen U → IsConnected U →
      ∀ x ∈ F ∩ U, ∀ y ∈ F ∩ U, |v x - v y| ≤ A * μ.real U) :
    volume (v '' (F ∩ V)) = 0 := by
  let ν : Measure V := μ.comap Subtype.val
  let : LocallyConnectedSpace V := hV.locallyConnectedSpace
  have hemb : MeasurableEmbedding (Subtype.val : V → X) :=
    MeasurableEmbedding.subtype_coe hV.measurableSet
  let : ν.OuterRegular := Measure.OuterRegular.comap' μ continuous_subtype_val hemb
  let Fv : Set V := Subtype.val ⁻¹' F
  have hnull : ν Fv = 0 := by
    rw [show ν Fv = μ (Subtype.val '' Fv) from hemb.comap_apply μ Fv]
    simpa only [Fv, Subtype.image_preimage_coe, inter_comm] using hF
  have hoscV : ∀ U : Set V, IsOpen U → IsConnected U →
      ∀ x ∈ Fv ∩ U, ∀ y ∈ Fv ∩ U,
        |v x.val - v y.val| ≤ A * ν.real U := by
    intro U hU hconn x hx y hy
    have hsub : Subtype.val '' U ⊆ V := by
      rintro _ ⟨z, _, rfl⟩
      exact z.property
    have hopen : IsOpen (Subtype.val '' U) := hV.isOpenMap_subtype_val U hU
    have hconnected : IsConnected (Subtype.val '' U) :=
      hconn.image Subtype.val continuous_subtype_val.continuousOn
    have hb := hosc _ hsub hopen hconnected x.val
      ⟨hx.1, x, hx.2, rfl⟩ y.val ⟨hy.1, y, hy.2, rfl⟩
    have hmeasure : ν.real U = μ.real (Subtype.val '' U) := by
      simp only [measureReal_def, ν, hemb.comap_apply]
    rwa [hmeasure]
  have hz := q0 hnull
    (fun x : V => v x.val) hA hoscV
  have himage : (fun x : V => v x.val) '' Fv = v '' (F ∩ V) := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, ⟨hx, x.property⟩, rfl⟩
    · rintro ⟨x, ⟨hxF, hxV⟩, rfl⟩
      exact ⟨⟨x, hxV⟩, hxF, rfl⟩
  rwa [himage] at hz



 theorem q2
    {H : ℝ → ℝ} (hH : Continuous H) (hmono : Monotone H)
    {E S : Set ℝ} (hE : MeasurableSet E)
    (hd : ∀ᵐ x ∂volume, x ∉ E → HasDerivAt H 1 x)
    (hnull : volume (H '' S) = 0) : volume (S \ E) = 0 := by
  let N := toMeasurable volume (H '' S)
  let D := toMeasurable volume {x | x ∉ E ∧ ¬HasDerivAt H 1 x}
  have hN : volume N = 0 := by simpa only [N,measure_toMeasurable] using hnull
  have hD : volume D = 0 := by
    rw [show D = toMeasurable volume {x | x ∉ E ∧ ¬HasDerivAt H 1 x} from rfl,
      measure_toMeasurable]
    simpa only [not_forall,_root_.not_imp,exists_prop] using (ae_iff.mp hd)
  let T := (Eᶜ ∩ H ⁻¹' N) \ D
  have hT : MeasurableSet T :=
    (hE.compl.inter (hH.measurable (measurableSet_toMeasurable _ _))).diff
      (measurableSet_toMeasurable _ _)
  have hder (x : ℝ) (hx : x ∈ T) : HasDerivWithinAt H 1 T x := by
    apply HasDerivAt.hasDerivWithinAt
    by_contra hn
    exact hx.2 (subset_toMeasurable volume _ ⟨hx.1.1,hn⟩)
  have ht0 : volume T = 0 := by
    have he := lintegral_deriv_eq_volume_image_of_monotoneOn hT hder (hmono.monotoneOn T)
    have hi : H '' T ⊆ N := by rintro _ ⟨x,hx,rfl⟩; exact hx.1.2
    have hz := measure_mono_null hi hN
    simpa only [ENNReal.ofReal_one,lintegral_const,one_mul,hz,Measure.restrict_apply_univ] using he
  apply measure_mono_null (t := T ∪ D) _ (measure_union_null ht0 hD)
  intro x hx
  by_cases hxD : x ∈ D
  · exact Or.inr hxD
  · exact Or.inl ⟨⟨hx.2,subset_toMeasurable volume _ (mem_image_of_mem H hx.1)⟩,hxD⟩

 def q3 (E : Set ℝ) (a t : ℝ) : ℝ :=
  ∫ s in a..t, Eᶜ.indicator (fun _ => (1 : ℝ)) s

 theorem q4 {E : Set ℝ} (hE : MeasurableSet E)
    (a b : ℝ) : IntervalIntegrable (Eᶜ.indicator (fun _ => (1 : ℝ))) volume a b :=
  intervalIntegrable_iff.mpr
    ((((locallyIntegrable_const (μ := (volume : Measure ℝ)) (1 : ℝ)).indicator hE.compl).integrableOn_isCompact
      isCompact_uIcc).mono_set uIoc_subset_uIcc)

 theorem q5 {E : Set ℝ} (hE : MeasurableSet E) (a x y : ℝ) :
    q3 E a y-q3 E a x =
      ∫ s in x..y, Eᶜ.indicator (fun _ => (1 : ℝ)) s := by
  exact intervalIntegral.integral_interval_sub_left
    (q4 hE a y) (q4 hE a x)

 theorem q6 {E : Set ℝ} (hE : MeasurableSet E) (a : ℝ) :
    Monotone (q3 E a) := by
  intro x y hxy
  apply sub_nonneg.mp
  rw [q5 hE]
  exact intervalIntegral.integral_nonneg_of_forall hxy
    (fun s => indicator_nonneg (fun _ _ => zero_le_one) s)

 theorem q7 {E : Set ℝ} (hE : MeasurableSet E) (a : ℝ) :
    LipschitzWith 1 (q3 E a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,← Real.norm_eq_abs,q5 hE]
  simpa only [NNReal.coe_one,one_mul] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
      (f := Eᶜ.indicator (fun _ => (1 : ℝ)))
      (fun s _ => by simpa using (norm_indicator_le_norm_self (s := Eᶜ) (fun _ => (1 : ℝ)) s))

 theorem q8 {E : Set ℝ} (hE : MeasurableSet E) (a : ℝ) :
    ∀ᵐ x ∂volume, x ∉ E → HasDerivAt (q3 E a) 1 x := by
  have hli : LocallyIntegrable (Eᶜ.indicator (fun _ => (1 : ℝ))) volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator hE.compl
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hli] with x hx hxe
  have hx' := hx a
  rw [indicator_of_mem (show x ∈ Eᶜ from hxe)] at hx'
  exact hx'

 theorem q9 {E S : Set ℝ} (hE : MeasurableSet E) (a : ℝ)
    (hn : volume (q3 E a '' S) = 0) : volume (S \ E) = 0 :=
  q2 (q7 hE a).continuous
    (q6 hE a) hE (q8 hE a) hn

 theorem q10 {E : ℕ → Set ℝ} {S : Set ℝ}
    (hE : ∀ n, MeasurableSet (E n)) (a : ℝ)
    (hnull : ∀ n, volume (q3 (E n) a '' S) = 0)
    (htail : Tendsto (fun n => volume (E n)) atTop (𝓝 0)) : volume S = 0 := by
  have hle (n : ℕ) : volume S ≤ volume (E n) := by
    calc
      volume S ≤ volume ((S \ E n) ∪ E n) := measure_mono (by intro x hx; by_cases he : x ∈ E n; exact Or.inr he; exact Or.inl ⟨hx,he⟩)
      _ ≤ volume (S \ E n) + volume (E n) := measure_union_le _ _
      _ = volume (E n) := by rw [q9 (hE n) a (hnull n),zero_add]
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htail hle) bot_le



 theorem q11
    (κ : Measure ℝ) [IsFiniteMeasure κ] [κ.OuterRegular]
    {C V : Set ℝ} (hV : IsOpen V) (hC : κ (C ∩ V) = 0) (v : ℝ → ℝ)
    (hpay : ∀ x ∈ C ∩ V, ∀ y ∈ C ∩ V, x ≤ y → Icc x y ⊆ V →
      |v y-v x| ≤ κ.real (Icc x y)) : volume (v '' (C ∩ V)) = 0 := by
  apply q1 hV hC v zero_le_one
  intro U hUV _ hU x hx y hy
  have hforward (x : ℝ) (hx : x ∈ C ∩ U) (y : ℝ) (hy : y ∈ C ∩ U) (hxy : x ≤ y) :
      |v y-v x| ≤ κ.real U := by
    have hi : Icc x y ⊆ U := hU.isPreconnected.ordConnected.out hx.2 hy.2
    exact (hpay x ⟨hx.1,hUV hx.2⟩ y ⟨hy.1,hUV hy.2⟩ hxy (hi.trans hUV)).trans
      (measureReal_mono hi)
  rw [one_mul]
  rcases le_total x y with h | h
  · simpa only [abs_sub_comm] using hforward x hx y hy h
  · exact hforward y hy x hx h

 theorem q12
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {C : Set X} {v : X → ℝ}
    (hlocal : ∀ x ∈ C, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ volume (v '' (C ∩ V)) = 0) :
    volume (v '' C) = 0 := by
  classical
  choose V hV hxV hn using (fun x : C => hlocal x x.property)
  obtain ⟨S,hSc,hS⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
  let : Countable S := hSc.to_subtype
  have hc : v '' C ⊆ ⋃ x : S, v '' (C ∩ V x.val) := by
    rintro _ ⟨x,hx,rfl⟩
    have hxc : x ∈ ⋃ i ∈ S, V i := by rw [hS]; exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hxc
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,x,⟨hx,hxi⟩,rfl⟩
  exact measure_mono_null hc (measure_iUnion_null (fun x : S => hn x.val))



 theorem q13 {C V : Set ℝ}
    (hV : IsOpen V) (hC : volume C = 0) (v : ℝ → ℝ)
    {g : ℝ → ℝ} (hg : Integrable g volume) (hgn : ∀ᵐ x ∂volume, 0 ≤ g x)
    (hpay : ∀ x ∈ C ∩ V, ∀ y ∈ C ∩ V, x ≤ y → Icc x y ⊆ V →
      |v y-v x| ≤ ∫ t in Icc x y, g t) : volume (v '' (C ∩ V)) = 0 := by
  let κ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (g x))
  let : IsFiniteMeasure κ := ⟨by
    change volume.withDensity (fun x => ENNReal.ofReal (g x)) univ < ∞
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg hgn]
    exact ENNReal.ofReal_lt_top⟩
  have hκ : κ (C ∩ V) = 0 :=
    withDensity_absolutelyContinuous volume _ (measure_mono_null inter_subset_left hC)
  apply q11 κ hV hκ v
  intro x hx y hy hxy hi
  apply (hpay x hx y hy hxy hi).trans_eq
  change (∫ t in Icc x y, g t) = (volume.withDensity (fun x => ENNReal.ofReal (g x)) (Icc x y)).toReal
  rw [withDensity_apply _ measurableSet_Icc]
  exact integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hgn) hg.restrict.aestronglyMeasurable

 theorem q14 {C : Set ℝ}
    (hC : volume C = 0) (b : ℝ → ℝ) {E : ℕ → Set ℝ}
    (hE : ∀ n, MeasurableSet (E n)) (a : ℝ)
    (htail : Tendsto (fun n => volume (E n)) atTop (𝓝 0))
    (hlocal : ∀ n x, x ∈ C → ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧
      ∃ g : ℝ → ℝ, Integrable g volume ∧ (∀ᵐ t ∂volume, 0 ≤ g t) ∧
        ∀ y ∈ C ∩ V, ∀ z ∈ C ∩ V, y ≤ z → Icc y z ⊆ V →
          |q3 (E n) a (b z)-q3 (E n) a (b y)| ≤
            ∫ t in Icc y z, g t) : volume (b '' C) = 0 := by
  apply q10 hE a _ htail
  intro n
  rw [image_image]
  apply q12
  intro x hx
  obtain ⟨V,hV,hxV,g,hg,hgn,hpay⟩ := hlocal n x hx
  exact ⟨V,hV,hxV,q13 hV hC
    (fun y => q3 (E n) a (b y)) hg hgn hpay⟩


end H2Port
open H2Port
theorem OMA.solution : OMA.R_arxiv_2409_19103_R1_H1_R1_H2_R1.H2 := by
  intro C b E hC hE ht hp
  exact q14 hC b hE 0 ht hp
end
