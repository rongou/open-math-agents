import OMAStatements.S_mo_431661

/- Crux. For all real vector spaces X, real normed spaces Y and every nonempty convex
S ⊆ X, if F is any proper filter on S, then there is a proper filter G
on S such that for every A : X → Y preserving convex combinations,
if for every continuous linear φ : Y → ℝ the values φ (A x) converge
to zero along F, then A x converges in norm to zero along G.
We use this simultaneously for the linear equations, evaluations,
and differences from independent witnesses in the positive cone. -/

open Filter Topology OMA.S_mo_431661
noncomputable section
universe u v w

namespace LatticeApprox

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma finite_dual {ι : Type v} (L : (ι → E) →L[ℝ] ℝ) :
    ∃ (s : Finset ι) (p : ι → StrongDual ℝ E), ∀ z, L z = ∑ i ∈ s, p i (z i) := by
  classical
  have h : L ⁻¹' Set.Iio 1 ∈ 𝓝 (0 : ι → E) :=
    L.continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp))
  rw [nhds_pi, Filter.mem_pi'] at h
  obtain ⟨s, t, ht, hsub⟩ := h
  have ker : ∀ z : ι → E, (∀ i ∈ s, z i = 0) → L z = 0 := by
    intro z hz
    by_contra hn
    have hm : (L z)⁻¹ • z ∈ (↑s : Set ι).pi t := by
      intro i hi
      rw [Pi.smul_apply, hz i hi, smul_zero]
      exact mem_of_mem_nhds (ht i)
    have hb : L ((L z)⁻¹ • z) < 1 := hsub hm
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hn] at hb
    exact lt_irrefl _ hb
  refine ⟨s, fun i => L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => E) i), ?_⟩
  intro z
  have hz : L (z - ∑ i ∈ s, Pi.single i (z i)) = 0 := by
    apply ker
    intro i hi
    simp [Finset.sum_apply, Pi.single_apply, hi]
  rw [map_sub, map_sum, sub_eq_zero] at hz
  exact hz

lemma proper_comap {α : Type u} {Y : Type v} [TopologicalSpace Y]
    {f : α → Y} {y : Y} (h : y ∈ closure (Set.range f)) :
    (comap f (𝓝 y)).NeBot := by
  apply Filter.comap_neBot
  intro s hs
  obtain ⟨_, hs', x, rfl⟩ := mem_closure_iff_nhds.mp h s hs
  exact ⟨x, hs'⟩

variable {X : Type v} [AddCommGroup X] [Module ℝ X]

def Aff (A : X → E) : Prop :=
  ∀ (x y : X) (a b : ℝ), a + b = 1 → A (a • x + b • y) = a • A x + b • A y

lemma upgrade (Y : Type w) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set X} (hc : Convex ℝ S) (F : Filter S) [F.NeBot] :
    ∃ G : Filter S, G.NeBot ∧ ∀ A : X → Y, Aff A →
      (∀ p : StrongDual ℝ Y, Tendsto (fun x : S => p (A x)) F (𝓝 0)) →
      Tendsto (fun x : S => A x) G (𝓝 0) := by
  let ι := {A : X → Y // Aff A ∧
    ∀ p : StrongDual ℝ Y, Tendsto (fun x : S => p (A x)) F (𝓝 0)}
  let f : S → ι → Y := fun x A => A.val x
  have cv : Convex ℝ (Set.range f) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
    refine ⟨⟨_, hc x.property y.property ha hb hab⟩, ?_⟩
    funext A
    exact A.property.1 x y a b hab
  have hz : (0 : ι → Y) ∈ closure (Set.range f) := by
    by_contra hn
    obtain ⟨L, r, hr, h0⟩ := geometric_hahn_banach_closed_point cv.closure isClosed_closure hn
    obtain ⟨s, p, hp⟩ := finite_dual L
    have lim : Tendsto (fun x => L (f x)) F (𝓝 0) := by
      simp only [hp]
      simpa using (tendsto_finsetSum (f := fun i x => p i (f x i))
        (a := fun _ => (0 : ℝ)) s (fun i _ => i.property.2 (p i)))
    rw [map_zero] at h0
    obtain ⟨x, hx⟩ := (lim.eventually (Ioi_mem_nhds h0)).exists
    exact (lt_asymm hx (hr _ (subset_closure (Set.mem_range_self x))))
  refine ⟨comap f (𝓝 0), proper_comap hz, ?_⟩
  intro A ha h
  exact tendsto_pi_nhds.mp (tendsto_comap (f := f) (x := 𝓝 0)) ⟨A, ha, h⟩

abbrev DD (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  StrongDual ℝ (StrongDual ℝ E)

def Supports (S : Set E) (ξ : DD E) : Prop :=
  ∀ (p : StrongDual ℝ E) (r : ℝ), (∀ x ∈ S, p x ≤ r) → ξ p ≤ r

lemma weak_filter {S : Set E} (hc : Convex ℝ S) {ξ : DD E} (hξ : Supports S ξ) :
    ∃ F : Filter S, F.NeBot ∧ ∀ p : StrongDual ℝ E,
      Tendsto (fun x : S => p x) F (𝓝 (ξ p)) := by
  let f : S → StrongDual ℝ E → ℝ := fun x p => p x
  have cv : Convex ℝ (Set.range f) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
    refine ⟨⟨_, hc x.property y.property ha hb hab⟩, ?_⟩
    funext p
    exact (map_add p _ _).trans (congrArg₂ (· + ·) (map_smul p a x.val) (map_smul p b y.val))
  have hz : (fun p => ξ p) ∈ closure (Set.range f) := by
    by_contra hn
    obtain ⟨L, r, hr, h0⟩ := geometric_hahn_banach_closed_point cv.closure isClosed_closure hn
    obtain ⟨s, q, hq⟩ := finite_dual L
    have eq (z : StrongDual ℝ E → ℝ) : L z = ∑ p ∈ s, q p 1 * z p := by
      rw [hq]
      refine Finset.sum_congr rfl fun p _ => ?_
      simpa [smul_eq_mul, mul_comm] using (map_smul (q p) (z p) (1 : ℝ))
    let p : StrongDual ℝ E := ∑ i ∈ s, q i 1 • i
    have hb : ξ p ≤ r := by
      apply hξ
      intro x hx
      have hh := (hr (f ⟨x, hx⟩) (subset_closure (Set.mem_range_self _))).le
      rw [eq] at hh
      simpa [p, f, ContinuousLinearMap.sum_apply, smul_eq_mul] using hh
    apply (not_lt_of_ge hb)
    rw [eq] at h0
    simpa [p, map_sum, smul_eq_mul] using h0
  refine ⟨comap f (𝓝 (fun p => ξ p)), proper_comap hz, ?_⟩
  exact tendsto_pi_nhds.mp tendsto_comap

lemma upgrade_two (Y : Type w) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set X} (hc : Convex ℝ S) (F : Filter S) [F.NeBot] :
    ∃ G : Filter S, G.NeBot ∧
      (∀ A : X → Y, Aff A →
        (∀ p : StrongDual ℝ Y, Tendsto (fun x : S => p (A x)) F (𝓝 0)) →
        Tendsto (fun x : S => A x) G (𝓝 0)) ∧
      ∀ A : X → ℝ, Aff A → Tendsto (fun x : S => A x) F (𝓝 0) →
        Tendsto (fun x : S => A x) G (𝓝 0) := by
  obtain ⟨G, hG, hg⟩ := upgrade (Y × ℝ) hc F
  refine ⟨G, hG, ?_, ?_⟩
  · intro A ha h
    let i := ContinuousLinearMap.inl ℝ Y ℝ
    have ht := hg (fun x => i (A x)) (by
      intro x y a b hab
      simp only [ha x y a b hab, map_add, map_smul]) (fun p => h (p.comp i))
    exact (continuous_fst.tendsto (0 : Y × ℝ)).comp ht
  · intro A ha h
    let i := ContinuousLinearMap.inr ℝ Y ℝ
    have ht := hg (fun x => i (A x)) (by
      intro x y a b hab
      simp only [ha x y a b hab, map_add, map_smul]) (by
        intro p
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, map_zero] using
          (p.comp i).continuous.continuousAt.tendsto.comp h)
    exact (continuous_snd.tendsto (0 : Y × ℝ)).comp ht

section QuotientFacts

variable {I : Type u} {U : Ultrafilter I}
  {f g k : BoundedFamily I E}

def Near (U : Ultrafilter I) (f g : BoundedFamily I E) : Prop :=
  Tendsto (fun i => f i - g i) (U : Filter I) (𝓝 0)

lemma Near.symm (h : Near U f g) : Near U g f := by
  unfold Near at *
  simpa only [neg_zero, neg_sub] using h.neg

lemma Near.trans (h : Near U f g) (h' : Near U g k) : Near U f k := by
  unfold Near at *
  simpa only [zero_add, sub_add_sub_cancel] using h.add h'

lemma near_eq (h : Near U f g) : classOf U f = classOf U g :=
  Quot.sound (show NormNull U (f - g) from tendsto_zero_iff_norm_tendsto_zero.mp h)

lemma eq_near (h : classOf U f = classOf U g) : Near U f g := by
  let P : Ultrapower U E → Prop := Quot.lift (Near U f) (by
    intro a b hab
    have hh : Near U a b := tendsto_zero_iff_norm_tendsto_zero.mpr hab
    exact propext ⟨fun ha => ha.trans hh, fun hb => hb.trans hh.symm⟩)
  change P (classOf U g)
  rw [← h]
  change Near U f f
  simp [Near, tendsto_const_nhds]

lemma Near.add {f' g' : BoundedFamily I E} (h : Near U f g) (h' : Near U f' g') :
    Near U (f + f') (g + g') := by
  unfold Near at *
  have hsum := h.add h'
  rw [zero_add] at hsum
  apply hsum.congr'
  exact Eventually.of_forall fun i => by
    change f i - g i + (f' i - g' i) = f i + f' i - (g i + g' i)
    abel

lemma Near.smul (a : ℝ) (h : Near U f g) : Near U (a • f) (a • g) := by
  unfold Near at *
  have hs := h.const_smul a
  rw [smul_zero] at hs
  exact hs.congr' (Eventually.of_forall fun i => smul_sub a (f i) (g i))

lemma Near.eval (h : Near U f g) {p : StrongDual ℝ E} {r : ℝ}
    (hf : Tendsto (fun i => p (f i)) (U : Filter I) (𝓝 r)) :
    Tendsto (fun i => p (g i)) (U : Filter I) (𝓝 r) := by
  have hd : Tendsto (fun i => p (f i - g i)) (U : Filter I) (𝓝 (p 0)) :=
    (p.continuous.tendsto _).comp h
  simpa only [map_zero, map_sub, sub_zero, sub_sub_cancel] using hf.sub hd

end QuotientFacts

section Limits

variable {I : Type u} {U : Ultrafilter I}

lemma norm_limit (ξ : DD E) (f : BoundedFamily I E)
    (h : ∀ i, ‖f i‖ ≤ ‖ξ‖)
    (hv : ∀ p : StrongDual ℝ E, Tendsto (fun i => p (f i)) (U : Filter I) (𝓝 (ξ p))) :
    HasUltrapowerNorm U (classOf U f) ‖ξ‖ := by
  let m := fun i => ‖f i‖
  have hm : (Ultrafilter.map m U : Filter ℝ) ≤ 𝓟 (Set.Icc 0 ‖ξ‖) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact Eventually.of_forall fun i => ⟨norm_nonneg (f i), h i⟩
  obtain ⟨r, hr, ht⟩ := isCompact_Icc.ultrafilter_le_nhds _ hm
  rw [Ultrafilter.coe_map] at ht
  have ht' : Tendsto m (U : Filter I) (𝓝 r) := ht
  have hr' : ‖ξ‖ ≤ r := by
    apply ξ.opNorm_le_bound hr.1
    intro p
    rw [mul_comm]
    exact le_of_tendsto_of_tendsto (hv p).norm (ht'.const_mul ‖p‖)
      (Eventually.of_forall fun i => p.le_opNorm (f i))
  refine ⟨f, rfl, ?_⟩
  rw [le_antisymm hr' hr.2]
  exact ht'

lemma free_extension {A : Type u} (F : Filter A) [F.NeBot] :
    ∃ U : Ultrafilter (A × ℕ), (∀ i, ({i} : Set (A × ℕ)) ∉ (U : Filter (A × ℕ))) ∧
      Tendsto Prod.fst (U : Filter (A × ℕ)) F := by
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (F ×ˢ (atTop : Filter ℕ))
  refine ⟨U, ?_, tendsto_fst.mono_left hU⟩
  intro i hi
  have h : Tendsto Prod.snd (U : Filter (A × ℕ)) atTop := tendsto_snd.mono_left hU
  have hi' : ∀ᶠ j in (U : Filter (A × ℕ)), j = i := hi
  obtain ⟨j, rfl, hn⟩ := (hi'.and (h.eventually_ne_atTop i.2)).exists
  exact hn rfl

def bounded (f : I → E) (r : ℝ) (hf : ∀ i, ‖f i‖ ≤ r) : BoundedFamily I E := by
  letI : TopologicalSpace I := ⊥
  letI : DiscreteTopology I := ⟨rfl⟩
  exact BoundedContinuousFunction.mkOfBound ⟨f, continuous_of_discreteTopology⟩ (r + r)
    (fun i j => (dist_le_norm_add_norm (f i) (f j)).trans (add_le_add (hf i) (hf j)))

end Limits

lemma ball_support (ξ : DD E) : Supports (Metric.closedBall 0 ‖ξ‖) ξ := by
  intro p r h
  have hr : 0 ≤ r := by
    simpa using h 0 (by rw [Metric.mem_closedBall, dist_self]; exact norm_nonneg ξ)
  by_cases hn : ‖ξ‖ = 0
  · exact (le_abs_self (ξ p)).trans ((ξ.le_opNorm p).trans (by simpa [hn] using hr))
  have hpos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hn)
  have hp : ‖p‖ ≤ r / ‖ξ‖ := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hr (norm_nonneg ξ)) ?_
    intro x hx
    have aux (y : E) (hy : ‖y‖ = 1) : p y ≤ r / ‖ξ‖ := by
      rw [le_div_iff₀ hpos, mul_comm]
      simpa only [map_smul, smul_eq_mul] using
        (h (‖ξ‖ • y) (by simp [Metric.mem_closedBall, norm_smul, hy, abs_of_pos hpos]))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨neg_le.mp (by simpa using aux (-x) (by simpa using hx)), aux x hx⟩
  calc
    ξ p ≤ ‖ξ p‖ := le_abs_self _
    _ ≤ ‖ξ‖ * ‖p‖ := ξ.le_opNorm p
    _ ≤ r := by
      rw [mul_comm]
      exact (le_div_iff₀ hpos).mp hp

variable [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]

lemma cone_support {ξ η : DD E} (h : BidualLE ξ η) :
    Supports (Set.Ici 0) (η - ξ) := by
  intro p r hp
  have hr : 0 ≤ r := by simpa using hp 0 le_rfl
  have hn : ∀ x : E, 0 ≤ x → 0 ≤ (-p) x := by
    intro x hx
    rw [ContinuousLinearMap.neg_apply, neg_nonneg]
    by_contra! hpos
    have hb := hp (((r + 1) / p x) • x) (smul_nonneg (by positivity) hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hb
    linarith
  have h' := h (-p) hn
  rw [map_neg, map_neg, neg_le_neg_iff] at h'
  exact (sub_nonpos.mpr h').trans hr

abbrev PairPos (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] :=
  {t : DD E × DD E // BidualLE t.1 t.2}

abbrev Points (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] :=
  (DD E → E) × (PairPos E → E)

def pool (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] :
    Set (Points E) :=
  {x | (∀ ξ, x.1 ξ ∈ Metric.closedBall 0 ‖ξ‖) ∧ ∀ t, 0 ≤ x.2 t}

lemma pool_convex : Convex ℝ (pool E) := by
  intro x hx y hy a b ha hb hab
  exact ⟨fun ξ => convex_closedBall (0 : E) ‖ξ‖ (hx.1 ξ) (hy.1 ξ) ha hb hab,
    fun t => add_nonneg (smul_nonneg ha (hx.2 t)) (smul_nonneg hb (hy.2 t))⟩

lemma pool_weak :
    ∃ F : Filter (pool E), F.NeBot ∧
      (∀ (ξ : DD E) (p : StrongDual ℝ E),
        Tendsto (fun x : pool E => p (x.val.1 ξ)) F (𝓝 (ξ p))) ∧
      ∀ (t : PairPos E) (p : StrongDual ℝ E),
        Tendsto (fun x : pool E => p (x.val.2 t)) F (𝓝 ((t.val.2 - t.val.1) p)) := by
  choose F hF hf using fun ξ : DD E =>
    weak_filter (convex_closedBall 0 ‖ξ‖) (ball_support ξ)
  choose G hG hg using fun t : PairPos E =>
    weak_filter (convex_Ici (𝕜 := ℝ) 0) (cone_support t.property)
  let v : ((∀ ξ : DD E, ↥(Metric.closedBall (0 : E) ‖ξ‖)) ×
      (PairPos E → ↥(Set.Ici (0 : E)))) → pool E := fun w =>
    ⟨(fun ξ => (w.1 ξ).val, fun t => (w.2 t).val),
      fun ξ => (w.1 ξ).property, fun t => (w.2 t).property⟩
  haveI h : (Filter.pi F ×ˢ Filter.pi G).NeBot :=
    prod_neBot.mpr ⟨pi_neBot.mpr hF, pi_neBot.mpr hG⟩
  refine ⟨map v (Filter.pi F ×ˢ Filter.pi G), inferInstance, ?_, ?_⟩
  · intro ξ p
    rw [tendsto_map'_iff]
    exact (hf ξ p).comp ((tendsto_eval_pi F ξ).comp tendsto_fst)
  · intro t p
    rw [tendsto_map'_iff]
    exact (hg t p).comp ((tendsto_eval_pi G t).comp tendsto_snd)

structure Good (F : Filter (pool E)) : Prop where
  ev (ξ : DD E) (p : StrongDual ℝ E) :
    Tendsto (fun x : pool E => p (x.val.1 ξ)) F (𝓝 (ξ p))
  fix (z : E) :
    Tendsto (fun x : pool E => x.val.1 (NormedSpace.inclusionInDoubleDual ℝ E z) - z)
      F (𝓝 0)
  add (ξ η : DD E) :
    Tendsto (fun x : pool E => x.val.1 (ξ + η) - (x.val.1 ξ + x.val.1 η)) F (𝓝 0)
  smul (a : ℝ) (ξ : DD E) :
    Tendsto (fun x : pool E => x.val.1 (a • ξ) - a • x.val.1 ξ) F (𝓝 0)
  pos (t : PairPos E) :
    Tendsto (fun x : pool E => x.val.1 t.val.2 - x.val.1 t.val.1 - x.val.2 t) F (𝓝 0)

lemma aff_sub_const {A : X → E} (hA : Aff A) (z : E) : Aff (fun x => A x - z) := by
  intro x y a b hab
  simp only [hA x y a b hab, smul_sub]
  have h : a • z + b • z = z := by rw [← add_smul, hab, one_smul]
  calc
    _ = (a • A x + b • A y) - (a • z + b • z) := by rw [h]
    _ = _ := by abel

lemma good_filter : ∃ F : Filter (pool E), F.NeBot ∧ Good F := by
  obtain ⟨F, hF, hf, hp⟩ := pool_weak (E := E)
  obtain ⟨G, hG, hg, hr⟩ := upgrade_two E pool_convex F
  refine ⟨G, hG, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ p
    have ht := hr (fun x => p (x.1 ξ) - ξ p) (aff_sub_const
      (A := fun x : Points E => p (x.1 ξ)) (by
        intro x y a b hab
        change p (a • x.1 ξ + b • y.1 ξ) = a • p (x.1 ξ) + b • p (y.1 ξ)
        rw [map_add, map_smul, map_smul]) _) (by
          simpa only [sub_self] using (hf ξ p).sub (tendsto_const_nhds (x := ξ p)))
    simpa only [sub_add_cancel, zero_add] using ht.add (tendsto_const_nhds (x := ξ p))
  · intro z
    let ξ := NormedSpace.inclusionInDoubleDual ℝ E z
    apply hg (fun x => x.1 ξ - z) (aff_sub_const (A := fun x : Points E => x.1 ξ)
      (by intro x y a b hab; rfl) z)
    intro p
    have he : ξ p = p z := rfl
    simpa only [map_sub, he, sub_self] using (hf ξ p).sub (tendsto_const_nhds (x := p z))
  · intro ξ η
    apply hg (fun x => x.1 (ξ + η) - (x.1 ξ + x.1 η))
    · intro x y a b hab
      simp [smul_sub, smul_add]
      <;> abel
    · intro p
      simpa only [map_sub, map_add, ContinuousLinearMap.add_apply, sub_self] using
        (hf (ξ + η) p).sub ((hf ξ p).add (hf η p))
  · intro a ξ
    apply hg (fun x => x.1 (a • ξ) - a • x.1 ξ)
    · intro x y c d hcd
      simp [smul_sub, smul_add, smul_comm a c, smul_comm a d]
      <;> abel
    · intro p
      simpa only [map_sub, map_smul, ContinuousLinearMap.smul_apply, sub_self] using
        (hf (a • ξ) p).sub ((hf ξ p).const_smul a)
  · intro t
    apply hg (fun x => x.1 t.val.2 - x.1 t.val.1 - x.2 t)
    · intro x y a b hab
      simp [smul_sub]
      <;> abel
    · intro p
      simpa only [map_sub, ContinuousLinearMap.sub_apply, sub_self] using
        ((hf t.val.2 p).sub (hf t.val.1 p)).sub (hp t p)

section OrderFacts

variable {I : Type u} {U : Ultrafilter I} {f g : BoundedFamily I E}

lemma reflect_order {ξ η : DD E}
    (hf : ∀ p : StrongDual ℝ E, Tendsto (fun i => p (f i)) (U : Filter I) (𝓝 (ξ p)))
    (hg : ∀ p : StrongDual ℝ E, Tendsto (fun i => p (g i)) (U : Filter I) (𝓝 (η p)))
    (h : UltrapowerLE U (classOf U f) (classOf U g)) : BidualLE ξ η := by
  obtain ⟨a, b, ha, hb, hlim⟩ := h
  intro p hp
  have hsub := ((eq_near ha).eval (hf p)).sub ((eq_near hb).eval (hg p))
  have ht : Tendsto (fun i => (a i - b i) ⊔ 0) (U : Filter I) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hlim
  have ht' : Tendsto (fun i => p ((a i - b i) ⊔ 0)) (U : Filter I) (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (p.continuous.tendsto 0).comp ht
  apply sub_nonpos.mp
  apply le_of_tendsto_of_tendsto hsub ht'
  refine Eventually.of_forall fun i => ?_
  change p (a i) - p (b i) ≤ p ((a i - b i) ⊔ 0)
  rw [← map_sub, ← sub_nonneg, ← map_sub]
  exact hp _ (sub_nonneg.mpr le_sup_left)

variable [HasSolidNorm E]

lemma preserve_order (w : I → E) (hw : ∀ i, 0 ≤ w i)
    (ht : Tendsto (fun i => g i - f i - w i) (U : Filter I) (𝓝 0)) :
    UltrapowerLE U (classOf U f) (classOf U g) := by
  refine ⟨f, g, rfl, rfl, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_zero_iff_norm_tendsto_zero.mp ht)
  · intro i
    exact norm_nonneg _
  · intro i
    apply norm_le_norm_of_abs_le_abs
    rw [abs_of_nonneg (show 0 ≤ (f i - g i) ⊔ 0 from le_sup_right)]
    apply sup_le _ (abs_nonneg _)
    have h : g i - f i - w i ≤ g i - f i := sub_le_self _ (hw i)
    exact (show f i - g i ≤ -(g i - f i - w i) by
      simpa only [neg_sub] using neg_le_neg h).trans (neg_le_abs _)

end OrderFacts

end LatticeApprox

open LatticeApprox

theorem OMA.solution : type_of% @OMA.S_mo_431661.main := by
  intro E _ _ _ _ _ _ _
  obtain ⟨F, hF, h⟩ := good_filter (E := E)
  obtain ⟨U, hU, hu⟩ := free_extension F
  let I := ↥(pool E) × ℕ
  let v : DD E → I → E := fun ξ i => i.1.val.1 ξ
  have hv (ξ : DD E) (i : I) : ‖v ξ i‖ ≤ ‖ξ‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using i.1.property.1 ξ
  let f : DD E → BoundedFamily I E := fun ξ => bounded (v ξ) ‖ξ‖ (hv ξ)
  have he (ξ : DD E) (p : StrongDual ℝ E) :
      Tendsto (fun i => p (f ξ i)) (U : Filter I) (𝓝 (ξ p)) :=
    (h.ev ξ p).comp hu
  refine ⟨I, U, hU, fun ξ => classOf U (f ξ), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    apply near_eq
    exact (h.fix x).comp hu
  · rintro ξ η a b ⟨ha, hb⟩
    have ht : Near U (f (ξ + η)) (f ξ + f η) := (h.add ξ η).comp hu
    exact near_eq (ht.trans ((eq_near ha).add (eq_near hb)))
  · intro a ξ b hb
    have ht : Near U (f (a • ξ)) (a • f ξ) := (h.smul a ξ).comp hu
    exact near_eq (ht.trans ((eq_near hb).smul a))
  · refine ⟨1, 1, one_pos, one_pos, fun ξ => ⟨‖ξ‖, norm_limit ξ (f ξ) (hv ξ) (he ξ),
      ?_, ?_⟩⟩ <;> rw [one_mul]
  · intro ξ η
    refine ⟨reflect_order (he ξ) (he η), ?_⟩
    intro hle
    let t : PairPos E := ⟨(ξ, η), hle⟩
    exact preserve_order (fun i : I => i.1.val.2 t) (fun i => i.1.property.2 t)
      ((h.pos t).comp hu)

