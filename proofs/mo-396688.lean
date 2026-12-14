import OMAStatements.S_mo_396688

/-
Crux.
Nonempty (UnitAddTorus (Fin 2) ≃ₜ ↥(frontier (RegionWithHoles 1 ×ˢ Icc (0 : ℝ) 1)))
The torus is the product of two copies of ℝ ⧸ ℤ. The target is the frontier
in (ℝ × ℝ) × ℝ of the rectangle [0, 4] × [0, 3] with (1, 2) × (1, 2)
removed, crossed with [0, 1].
-/

namespace OMA.S_mo_396688

open Filter Set Topology
open scoped BigOperators ContDiff Manifold Topology

private theorem atHeight_horizontal (y : Coordinates 3) :
    atHeight (horizontal y) (height y) = y := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact Fin.lastCases_last
  · simp [atHeight, horizontal]

private theorem approximants_of_graphs {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates 3) M] {L : ℕ → Set M} {S : Set M}
    (h : SurfacesConverge L S) {p : M} (hp : p ∈ S) :
    ∃ f : ℕ → M, Tendsto f atTop (𝓝 p) ∧ ∀ᶠ n in atTop, f n ∈ L n := by
  obtain ⟨_, m, hm, hcharts⟩ := h
  obtain ⟨e, U, r, he, hpe, _, _, htarget, hgraphs⟩ := hcharts p hp
  obtain ⟨sheets, hsheets, hlocal⟩ := hgraphs
  let i : Fin m := ⟨0, hm⟩
  have hpet := e.map_source hpe
  have hz : height (e p) = 0 := by
    have hmem : e p ∈ e '' (S ∩ e.source) := ⟨p, ⟨hp, hpe⟩, rfl⟩
    rw [he.2] at hmem
    exact hmem.2
  let x := horizontal (e p)
  have hx : x ∈ U := by
    rw [htarget] at hpet
    exact hpet.1
  have hzero : atHeight x 0 = e p := by
    simpa [x, hz] using atHeight_horizontal (e p)
  have ht : Tendsto (fun n => sheets n i x) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hsheets i 0 {x} isCompact_singleton (singleton_subset_iff.2 hx) ε hε]
      with n hn
    have hdist := hn x (mem_singleton x)
    rw [← dist_eq_norm, dist_iteratedFDerivWithin_zero] at hdist
    exact hdist
  let y := fun n => atHeight x (sheets n i x)
  have hy : Tendsto y atTop (𝓝 (e p)) := by
    rw [← hzero]
    refine tendsto_pi_nhds.2 fun j => ?_
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [y, atHeight, Fin.lastCases_last] using ht
    · simpa [y, atHeight] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x k) atTop (𝓝 (x k)))
  have hpre : ∀ᶠ n in atTop, ∃ q ∈ L n ∩ e.source, e q = y n := by
    filter_upwards [hlocal] with n hn
    have hmem : y n ∈ {z | ∃ a ∈ U, ∃ j, z = atHeight a (sheets n j a)} :=
      ⟨x, hx, i, rfl⟩
    have hmem' : y n ∈ e '' (L n ∩ e.source) := by
      rw [hn.2.2]
      exact hmem
    exact hmem'
  refine ⟨fun n => e.symm (y n), ?_, ?_⟩
  · have hyt : Tendsto y atTop (𝓝[e.target] (e p)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hy, ?_⟩
      filter_upwards [hpre] with n hn
      obtain ⟨q, hq, heq⟩ := hn
      rw [← heq]
      exact e.map_source hq.2
    have hcomp := (e.continuousOn_symm (e p) (e.map_source hpe)).tendsto.comp hyt
    simpa only [Function.comp_def, e.left_inv hpe] using hcomp
  · filter_upwards [hpre] with n hn
    obtain ⟨q, hq, heq⟩ := hn
    rw [← heq, e.left_inv hq.2]
    exact hq.1

private theorem mem_of_approximants {M : Type*} [TopologicalSpace M] [T2Space M]
    {L : ℕ → Set M} {K : Set M} (hK : IsCompact K)
    (hnear : ∀ V : Set M, IsOpen V → K ⊆ V → ∀ᶠ n in atTop, L n ⊆ V)
    {p : M} {f : ℕ → M} (hf : Tendsto f atTop (𝓝 p))
    (hfL : ∀ᶠ n in atTop, f n ∈ L n) : p ∈ K := by
  by_contra hp
  obtain ⟨V, U, hV, hU, hKV, hpU, hVU⟩ := hK.separation_of_notMem hp
  have hIn : ∀ᶠ n : ℕ in atTop, f n ∈ U := hf (hU.mem_nhds hpU)
  have hOut := hnear V hV hKV
  have hfalse : ∀ᶠ (_ : ℕ) in atTop, False := by
    filter_upwards [hIn, hOut, hfL] with n hnU hnV hnL
    exact Set.disjoint_left.1 hVU (hnV hnL) hnU
  exact hfalse.exists.choose_spec

private theorem limit_eq {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 3) M] {L : ℕ → Set M} {K S : Set M}
    (hK : IsCompact K) (hS : IsCompact S)
    (hnear : ∀ V : Set M, IsOpen V → K ⊆ V → ∀ᶠ n in atTop, L n ⊆ V)
    (hpoints : ∀ p ∈ K, ∃ f : ℕ → M, Tendsto f atTop (𝓝 p) ∧
      ∀ᶠ n in atTop, f n ∈ L n) (hconv : SurfacesConverge L S) :
    S = K := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨f, hf, hmem⟩ := approximants_of_graphs hconv hp
    exact mem_of_approximants hK hnear hf hmem
  · intro p hp
    obtain ⟨f, hf, hmem⟩ := hpoints p hp
    exact mem_of_approximants hS hconv.1 hf hmem

universe w

private abbrev E := Coordinates 3

private noncomputable def halfShift (b : Bool) : ℝ := if b then 1 / 2 else 0

private def reflection (b : Bool) : ℝ := if b then -1 else 1

private noncomputable def deck (b : Bool) (a c d : ℤ) (x : E) : E :=
  ![x 0 + a + halfShift b, reflection b * x 1 + c, reflection b * x 2 + d]

private theorem deck_zero (x : E) : deck false 0 0 0 x = x := by
  ext i
  fin_cases i <;> simp [deck, halfShift, reflection]

private theorem deck_inverse (b : Bool) (a c d : ℤ) (x : E) :
    deck b (if b then -a - 1 else -a) (if b then c else -c)
      (if b then d else -d) (deck b a c d x) = x := by
  ext i
  cases b <;> fin_cases i <;> simp [deck, halfShift, reflection] <;> ring

private theorem deck_comp (b b' : Bool) (a c d a' c' d' : ℤ) (x : E) :
    deck b' a' c' d' (deck b a c d x) =
      deck (b != b') (a + a' + if b && b' then 1 else 0)
        ((if b' then -c else c) + c') ((if b' then -d else d) + d') x := by
  ext i
  cases b <;> cases b' <;> fin_cases i <;>
    simp [deck, halfShift, reflection] <;> ring

private theorem deck_smooth (b : Bool) (a c d : ℤ) :
    ContDiff ℝ ∞ (deck b a c d) := by
  apply contDiff_pi.2
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun x : E => x 0 + a + halfShift b)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : E => reflection b * x 1 + c)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : E => reflection b * x 2 + d)
    fun_prop

private def affineOrbit : Setoid E where
  r x y := ∃ (b : Bool) (a c d : ℤ), deck b a c d x = y
  iseqv := by
    refine ⟨fun x => ⟨false, 0, 0, 0, deck_zero x⟩, ?_, ?_⟩
    · rintro x y ⟨b, a, c, d, rfl⟩
      exact ⟨b, _, _, _, deck_inverse b a c d x⟩
    · rintro x y z ⟨b, a, c, d, rfl⟩ ⟨b', a', c', d', rfl⟩
      exact ⟨_, _, _, _, (deck_comp b b' a c d a' c' d' x).symm⟩

private abbrev FlatAmbient := ULift.{w} (Quotient affineOrbit)

private def q (x : E) : FlatAmbient.{w} := ULift.up (Quotient.mk affineOrbit x)

private theorem q_surj : Function.Surjective (q : E → FlatAmbient.{w}) :=
  fun ⟨p⟩ => Quotient.inductionOn p fun x => ⟨x, rfl⟩

private theorem q_eq {x y : E} :
    (q x : FlatAmbient.{w}) = q y ↔ ∃ (b : Bool) (a c d : ℤ), deck b a c d x = y := by
  change ULift.up (Quotient.mk affineOrbit x) = ULift.up (Quotient.mk affineOrbit y) ↔ _
  rw [ULift.up.injEq, Quotient.eq]
  rfl

private theorem q_deck (b : Bool) (a c d : ℤ) (x : E) :
    (q (deck b a c d x) : FlatAmbient.{w}) = q x :=
  (q_eq.2 ⟨b, a, c, d, rfl⟩).symm

private theorem q_quotient : IsQuotientMap (q : E → FlatAmbient.{w}) :=
  Homeomorph.ulift.symm.isQuotientMap.comp (isQuotientMap_quotient_mk' (s := affineOrbit))

private theorem q_cont : Continuous (q : E → FlatAmbient.{w}) := q_quotient.continuous

private theorem q_open : IsOpenMap (q : E → FlatAmbient.{w}) := by
  intro U hU
  apply (isCoinducing_iff.mp q_quotient.isCoinducing _).mp
  have heq : (q : E → FlatAmbient.{w}) ⁻¹' (q '' U) =
      ⋃ b : Bool, ⋃ a : ℤ, ⋃ c : ℤ, ⋃ d : ℤ, deck b a c d ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_image]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨b, a, c, d, rfl⟩ := q_eq.1 h.symm
      exact ⟨b, a, c, d, hy⟩
    · rintro ⟨b, a, c, d, h⟩
      exact ⟨_, h, q_deck b a c d x⟩
  rw [heq]
  exact isOpen_iUnion fun b => isOpen_iUnion fun a => isOpen_iUnion fun c =>
    isOpen_iUnion fun d => hU.preimage (deck_smooth b a c d).continuous

private theorem q_openQuotient : IsOpenQuotientMap (q : E → FlatAmbient.{w}) :=
  IsOpenQuotientMap.of_isOpenMap_isQuotientMap q_open q_quotient

private theorem q_closed_rel (b : Bool) :
    IsClosed {p : E × E | ∃ (a c d : ℤ), deck b a c d p.1 = p.2} := by
  let Z := range ((↑) : ℤ → ℝ)
  have hZ : IsClosed Z := Int.isClosedEmbedding_coe_real.isClosed_range
  let X : E × E → ℝ := fun p => p.2 0 - p.1 0 - halfShift b
  let Y : E × E → ℝ := fun p => p.2 1 - reflection b * p.1 1
  let W : E × E → ℝ := fun p => p.2 2 - reflection b * p.1 2
  have hX : Continuous X := by dsimp [X]; fun_prop
  have hY : Continuous Y := by dsimp [Y]; fun_prop
  have hW : Continuous W := by dsimp [W]; fun_prop
  have heq : {p : E × E | ∃ (a c d : ℤ), deck b a c d p.1 = p.2} =
      (X ⁻¹' Z ∩ Y ⁻¹' Z) ∩ W ⁻¹' Z := by
    ext ⟨x, y⟩
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, Z, mem_range]
    constructor
    · rintro ⟨a, c, d, rfl⟩
      refine ⟨⟨⟨a, ?_⟩, ⟨c, ?_⟩⟩, ⟨d, ?_⟩⟩ <;>
        simp [X, Y, W, deck] <;> ring
    · rintro ⟨⟨⟨a, ha⟩, ⟨c, hc⟩⟩, ⟨d, hd⟩⟩
      simp [X, Y, W] at ha hc hd
      refine ⟨a, c, d, ?_⟩
      ext i
      fin_cases i <;> simp [deck] <;> linarith
  rw [heq]
  exact ((hZ.preimage hX).inter (hZ.preimage hY)).inter (hZ.preimage hW)

private instance : T2Space FlatAmbient.{w} := by
  apply t2_iff_isClosed_diagonal.2
  apply (isCoinducing_iff_isClosed.mp
    (q_openQuotient.prodMap q_openQuotient).isQuotientMap.isCoinducing _).mp
  have heq : Prod.map (q : E → FlatAmbient.{w}) q ⁻¹' diagonal FlatAmbient.{w} =
      {p : E × E | ∃ (a c d : ℤ), deck false a c d p.1 = p.2} ∪
      {p : E × E | ∃ (a c d : ℤ), deck true a c d p.1 = p.2} := by
    ext ⟨x, y⟩
    change q x = q y ↔ _
    rw [q_eq]
    constructor
    · rintro ⟨b, a, c, d, h⟩
      cases b
      · exact Or.inl ⟨a, c, d, h⟩
      · exact Or.inr ⟨a, c, d, h⟩
    · rintro (⟨a, c, d, h⟩ | ⟨a, c, d, h⟩)
      · exact ⟨false, a, c, d, h⟩
      · exact ⟨true, a, c, d, h⟩
  rw [heq]
  exact (q_closed_rel false).union (q_closed_rel true)

private instance : SecondCountableTopology FlatAmbient.{w} := by
  have h : IsOpenMap (Quotient.mk affineOrbit) := by
    change IsOpenMap ((Homeomorph.ulift : FlatAmbient.{w} ≃ₜ Quotient affineOrbit) ∘ q)
    exact Homeomorph.ulift.isOpenMap.comp q_open
  letI : SecondCountableTopology (Quotient affineOrbit) :=
    TopologicalSpace.Quotient.secondCountableTopology h
  exact Homeomorph.ulift.secondCountableTopology

private theorem unit_box_covers :
    (q : E → FlatAmbient.{w}) '' Icc (0 : E) 1 = univ := by
  apply eq_univ_of_forall
  intro p
  obtain ⟨x, rfl⟩ := q_surj p
  refine ⟨deck false (-⌊x 0⌋) (-⌊x 1⌋) (-⌊x 2⌋) x, ?_, q_deck _ _ _ _ _⟩
  constructor <;> intro i <;> fin_cases i <;> simp [deck, halfShift, reflection] <;>
    linarith [Int.floor_le (x 0), Int.floor_le (x 1), Int.floor_le (x 2),
      Int.lt_floor_add_one (x 0), Int.lt_floor_add_one (x 1), Int.lt_floor_add_one (x 2)]

private instance : CompactSpace FlatAmbient.{w} :=
  isCompact_univ_iff.mp (unit_box_covers.{w} ▸ isCompact_Icc.image q_cont)

open scoped Topology

private theorem integer_near_zero (a : ℤ) (hl : -(1 : ℝ) < a) (hr : (a : ℝ) < 1) :
    a = 0 := by
  have hl' : -1 < a := by exact_mod_cast hl
  have hr' : a < 1 := by exact_mod_cast hr
  omega

private def smallBox (r : ℝ) : Set E := {x | ∀ i, |x i| < r}

private theorem box_open (r : ℝ) : IsOpen (smallBox r) := by
  have heq : smallBox r = ⋂ i : Fin 3, {x : E | |x i| < r} := by
    ext x
    simp [smallBox]
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).abs) continuous_const

private theorem q_add_inj {r : ℝ} (hr : r ≤ 1 / 8) (u : E) :
    InjOn (fun x => (q (x + u) : FlatAmbient.{w})) (smallBox r) := by
  intro x hx y hy h
  obtain ⟨b, a, c, d, heq⟩ := q_eq.1 h
  have dif (i : Fin 3) : -(1 / 4 : ℝ) < y i - x i ∧ y i - x i < 1 / 4 := by
    have Hx := abs_lt.1 (hx i)
    have Hy := abs_lt.1 (hy i)
    constructor <;> linarith [Hx.1, Hx.2, Hy.1, Hy.2]
  have ea := congrFun heq 0
  have ec := congrFun heq 1
  have ed := congrFun heq 2
  cases b
  · simp [deck, halfShift, reflection, Pi.add_apply] at ea ec ed
    have h0 := dif 0
    have h1 := dif 1
    have h2 := dif 2
    have ha : a = 0 := integer_near_zero a (by linarith [h0.1]) (by linarith [h0.2])
    have hc : c = 0 := integer_near_zero c (by linarith [h1.1]) (by linarith [h1.2])
    have hd : d = 0 := integer_near_zero d (by linarith [h2.1]) (by linarith [h2.2])
    subst a
    subst c
    subst d
    push_cast at ea ec ed
    ext i
    fin_cases i
    · change x 0 = y 0; linarith
    · change x 1 = y 1; linarith
    · change x 2 = y 2; linarith
  · simp [deck, halfShift, Pi.add_apply] at ea
    have h0 := dif 0
    have he : 2 * a + 1 = 0 := integer_near_zero (2 * a + 1)
      (by push_cast; linarith [h0.1]) (by push_cast; linarith [h0.2])
    omega

private noncomputable def boxPartial (u : E) (r : ℝ) (hr : r ≤ 1 / 8) :
    PartialEquiv E FlatAmbient.{w} := by
  classical
  let f : E → FlatAmbient.{w} := fun x => q (x + u)
  let g : FlatAmbient.{w} → E := fun p =>
    if hp : p ∈ f '' smallBox r then Classical.choose hp else 0
  refine ⟨f, g, smallBox r, f '' smallBox r, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨x, hx, rfl⟩
  · intro p hp
    simp only [g, dif_pos hp]
    exact (Classical.choose_spec hp).1
  · intro x hx
    have h : f x ∈ f '' smallBox r := ⟨x, hx, rfl⟩
    simp only [g, dif_pos h]
    exact q_add_inj hr u (Classical.choose_spec h).1 hx (Classical.choose_spec h).2
  · intro p hp
    simp only [g, dif_pos hp]
    exact (Classical.choose_spec hp).2

private noncomputable def boxProj (u : E) (r : ℝ) (hr : r ≤ 1 / 8) :
    OpenPartialHomeomorph E FlatAmbient.{w} :=
  OpenPartialHomeomorph.ofContinuousOpen (boxPartial u r hr)
    ((q_cont.comp (continuous_id.add continuous_const)).continuousOn)
    (q_open.comp (Homeomorph.addRight u).isOpenMap) (box_open r)

private noncomputable def flatChart (u : E) (r : ℝ) (hr : r ≤ 1 / 8) :
    Chart FlatAmbient.{w} 3 := (boxProj u r hr).symm

private theorem flatChart_target (u : E) (r : ℝ) (hr : r ≤ 1 / 8) :
    (flatChart.{w} u r hr).target = smallBox r := rfl

private theorem flatChart_source (u : E) (r : ℝ) (hr : r ≤ 1 / 8) :
    (flatChart.{w} u r hr).source = (fun x => q (x + u)) '' smallBox r := rfl

private theorem flatChart_symm_apply (u : E) (r : ℝ) (hr : r ≤ 1 / 8) (x : E) :
    ((flatChart.{w} u r hr).symm x) = q (x + u) := rfl

private theorem flatChart_center (u : E) {r : ℝ} (hpos : 0 < r) (hr : r ≤ 1 / 8) :
    (q u : FlatAmbient.{w}) ∈ (flatChart u r hr).source := by
  rw [flatChart_source]
  exact ⟨0, fun i => by simpa using hpos, by simp⟩

private noncomputable def chosenLift (p : FlatAmbient.{w}) : E :=
  Classical.choose (q_surj p)

private theorem chosenLift_spec (p : FlatAmbient.{w}) : q (chosenLift p) = p :=
  Classical.choose_spec (q_surj p)

private noncomputable instance : ChartedSpace E FlatAmbient.{w} where
  atlas := {e | ∃ (u : E) (r : ℝ) (hr : r ≤ 1 / 8), e = flatChart u r hr}
  chartAt p := flatChart (chosenLift p) (1 / 8) le_rfl
  mem_chart_source p := by
    have h := flatChart_center (chosenLift p) (r := 1 / 8) (by norm_num) le_rfl
    rwa [chosenLift_spec] at h
  chart_mem_atlas p := ⟨chosenLift p, 1 / 8, le_rfl, rfl⟩

private theorem transition_germ (u v : E) {r s : ℝ} (hr : r ≤ 1 / 8) (hs : s ≤ 1 / 8)
    {x : E} (hx : x ∈ ((flatChart.{w} u r hr).symm.trans (flatChart v s hs)).source) :
    ∃ (b : Bool) (a c d : ℤ),
      (fun z => (flatChart.{w} v s hs) ((flatChart u r hr).symm z)) =ᶠ[𝓝 x]
        (fun z => deck b a c d (z + u) - v) := by
  let e := flatChart.{w} u r hr
  let f := flatChart.{w} v s hs
  have hxf : q (x + u) ∈ f.source := hx.2
  let y := f (q (x + u))
  have hy : y ∈ smallBox s := f.map_source hxf
  have hyq : q (y + v) = q (x + u) := f.left_inv hxf
  obtain ⟨b, a, c, d, hdeck⟩ := q_eq.1 hyq.symm
  have hAt : deck b a c d (x + u) - v = y := by rw [hdeck, add_sub_cancel_right]
  have hct : Continuous (fun z : E => deck b a c d (z + u) - v) :=
    ((deck_smooth b a c d).continuous.comp (continuous_id.add continuous_const)).sub continuous_const
  refine ⟨b, a, c, d, ?_⟩
  have heng : ∀ᶠ z in 𝓝 x, deck b a c d (z + u) - v ∈ smallBox s :=
    hct.continuousAt ((box_open s).mem_nhds (by rw [hAt]; exact hy))
  filter_upwards [heng] with z hz
  have heq := f.right_inv (show deck b a c d (z + u) - v ∈ f.target from hz)
  change f (q (deck b a c d (z + u) - v + v)) = _ at heq
  rw [sub_add_cancel, q_deck] at heq
  exact heq

private theorem transition_smooth (u v : E) {r s : ℝ} (hr : r ≤ 1 / 8) (hs : s ≤ 1 / 8) :
    ContDiffOn ℝ ∞ ((flatChart.{w} u r hr).symm.trans (flatChart v s hs))
      ((flatChart.{w} u r hr).symm.trans (flatChart v s hs)).source := by
  apply ((flatChart.{w} u r hr).symm.trans (flatChart v s hs)).open_source.contDiffOn_iff.2
  intro x hx
  obtain ⟨b, a, c, d, hg⟩ := transition_germ u v hr hs hx
  have hd : ContDiff ℝ ∞ (fun z : E => deck b a c d (z + u) - v) :=
    ((deck_smooth b a c d).comp (contDiff_id.add contDiff_const)).sub contDiff_const
  exact hd.contDiffAt.congr_of_eventuallyEq hg

private instance : HasGroupoid FlatAmbient.{w} (contDiffGroupoid ∞ (𝓘(ℝ, E))) := by
  constructor
  rintro _ _ ⟨u, r, hr, rfl⟩ ⟨v, s, hs, rfl⟩
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.inter_univ, Set.preimage_id_eq, Function.comp_id, Function.id_comp,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  exact ⟨transition_smooth u v hr hs, transition_smooth v u hs hr⟩

private instance : IsManifold (𝓘(ℝ, E)) ∞ FlatAmbient.{w} := IsManifold.mk

private theorem flatChart_smooth (u : E) {r : ℝ} (hr : r ≤ 1 / 8) :
    InSmoothAtlas (flatChart.{w} u r hr) :=
  (contDiffGroupoid ∞ (𝓘(ℝ, E))).subset_maximalAtlas ⟨u, r, hr, rfl⟩

private theorem atHeight_continuous :
    Continuous (fun p : Coordinates 2 × ℝ => atHeight p.1 p.2) := by
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [atHeight, Fin.lastCases_last] using
      (continuous_snd : Continuous (Prod.snd : Coordinates 2 × ℝ → ℝ))
  · simp only [atHeight, Fin.lastCases_castSucc]
    exact (continuous_apply j).comp continuous_fst

private theorem atHeight_zero (x : Coordinates 2) (t : ℝ) : atHeight x t 0 = x 0 := rfl

private theorem atHeight_one (x : Coordinates 2) (t : ℝ) : atHeight x t 1 = x 1 := rfl

private theorem atHeight_two (x : Coordinates 2) (t : ℝ) : atHeight x t 2 = t := rfl

private def level (t : ℝ) : Set FlatAmbient.{w} :=
  range (fun x : Coordinates 2 => q (atHeight x t))

private theorem level_param_cont (t : ℝ) :
    Continuous (fun x : Coordinates 2 => (q (atHeight x t) : FlatAmbient.{w})) :=
  q_cont.comp (atHeight_continuous.comp (continuous_id.prodMk continuous_const))

private theorem box_level_image (t : ℝ) :
    level.{w} t = (fun x : Coordinates 2 => q (atHeight x t)) '' Icc 0 1 := by
  apply Subset.antisymm
  · rintro p ⟨x, rfl⟩
    let y : Coordinates 2 := fun i => x i - ⌊x i⌋
    have hy : y ∈ Icc 0 1 := by
      constructor <;> intro i
      · simpa [y] using sub_nonneg.mpr (Int.floor_le (x i))
      · exact (Int.fract_lt_one (x i)).le
    refine ⟨y, hy, q_eq.2 ⟨false, ⌊x 0⌋, ⌊x 1⌋, 0, ?_⟩⟩
    ext i
    fin_cases i <;> simp [deck, halfShift, reflection, y, atHeight_zero, atHeight_one, atHeight_two]
  · rintro p ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩

private theorem level_compact (t : ℝ) : IsCompact (level.{w} t) := by
  rw [box_level_image]
  exact isCompact_Icc.image (level_param_cont t)

private theorem level_connected (t : ℝ) : IsConnected (level.{w} t) :=
  isConnected_range (level_param_cont t)

private theorem q_mem_level {z : E} {t : ℝ} :
    (q z : FlatAmbient.{w}) ∈ level t ↔ ∃ (b : Bool) (d : ℤ), z 2 = reflection b * t + d := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨b, a, c, d, he⟩ := q_eq.1 hx
    exact ⟨b, d, by simpa [deck, atHeight_two] using (congrFun he 2).symm⟩
  · rintro ⟨b, d, hz⟩
    let x : Coordinates 2 := ![z 0 - halfShift b, reflection b * z 1]
    refine ⟨x, q_eq.2 ⟨b, 0, 0, d, ?_⟩⟩
    ext i
    cases b <;> fin_cases i <;>
      simp_all [deck, x, halfShift, reflection, atHeight_zero, atHeight_one, atHeight_two] <;> ring

private theorem flatChart_flattens {t r : ℝ} (u : E) (hu : u 2 = t) (ht : 0 ≤ t)
    (ht' : t ≤ 1 / 8) (hr : r ≤ 1 / 8) (hsep : t = 0 ∨ r ≤ 2 * t) :
    Flattens (level.{w} t) (flatChart u r hr) := by
  let e := flatChart.{w} u r hr
  refine ⟨flatChart_smooth u hr, ?_⟩
  ext x
  have hmem : x ∈ e '' (level t ∩ e.source) ↔
      x ∈ smallBox r ∧ q (x + u) ∈ level t := by
    constructor
    · rintro ⟨p, ⟨hp, hpe⟩, rfl⟩
      have hq : q (e p + u) = p := e.left_inv hpe
      exact ⟨e.map_source hpe, by rw [hq]; exact hp⟩
    · rintro ⟨hx, hp⟩
      exact ⟨e.symm x, ⟨hp, e.map_target hx⟩, e.right_inv hx⟩
  change x ∈ e '' (level t ∩ e.source) ↔ x ∈ e.target ∧ height x = 0
  rw [hmem, flatChart_target]
  constructor
  · rintro ⟨hx, hp⟩
    refine ⟨hx, ?_⟩
    obtain ⟨b, d, hd⟩ := q_mem_level.1 hp
    change x 2 + u 2 = reflection b * t + d at hd
    rw [hu] at hd
    have hx2 := abs_lt.1 (hx 2)
    change x 2 = 0
    cases b
    · simp [reflection] at hd
      have hd0 := integer_near_zero d (by linarith [hx2.1]) (by linarith [hx2.2])
      simp [hd0] at hd
      linarith
    · simp [reflection] at hd
      have hd0 := integer_near_zero d (by linarith [hx2.1]) (by linarith [hx2.2])
      simp [hd0] at hd
      rcases hsep with hzero | hbound <;> linarith [hx2.1]
  · rintro ⟨hx, hz⟩
    refine ⟨hx, q_mem_level.2 ⟨false, 0, ?_⟩⟩
    change x 2 = 0 at hz
    change x 2 + u 2 = _
    simp [hz, hu, reflection]

private theorem level_closedEmbedded {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 8) :
    ClosedEmbeddedSurface (level.{w} t) := by
  refine ⟨level_compact t, level_connected t, ?_⟩
  rintro p ⟨x, rfl⟩
  let u := atHeight x t
  by_cases hz : t = 0
  · exact ⟨flatChart u (1 / 8) le_rfl,
      flatChart_flattens u (atHeight_two x t) ht ht' le_rfl (Or.inl hz),
      flatChart_center u (by norm_num) le_rfl⟩
  · exact ⟨flatChart u t ht',
      flatChart_flattens u (atHeight_two x t) ht ht' ht' (Or.inr (by linarith)),
      flatChart_center u (lt_of_le_of_ne ht (Ne.symm hz)) ht'⟩

private noncomputable def levelHeight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 8)

private theorem levelHeight_pos (n : ℕ) : 0 < levelHeight n := by
  unfold levelHeight
  positivity

private theorem levelHeight_le (n : ℕ) : levelHeight n ≤ 1 / 8 := by
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem levelHeight_tendsto : Tendsto levelHeight atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (show Tendsto (fun n : ℕ => n + 7) atTop atTop from
      (strictMono_id.add_const 7).tendsto_atTop)
  convert h using 1
  funext n
  simp only [levelHeight, Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
  ring_nf

private theorem level_approximants (p : FlatAmbient.{w}) (hp : p ∈ level 0) :
    ∃ f : ℕ → FlatAmbient.{w}, Tendsto f atTop (𝓝 p) ∧
      ∀ᶠ n in atTop, f n ∈ level (levelHeight n) := by
  obtain ⟨x, rfl⟩ := hp
  have hc : Continuous (fun t : ℝ => (q (atHeight x t) : FlatAmbient.{w})) :=
    q_cont.comp (atHeight_continuous.comp (continuous_const.prodMk continuous_id))
  exact ⟨fun n => q (atHeight x (levelHeight n)),
    hc.continuousAt.tendsto.comp levelHeight_tendsto,
    Eventually.of_forall fun n => ⟨x, rfl⟩⟩

private theorem level_near (V : Set FlatAmbient.{w}) (hV : IsOpen V) (h0 : level 0 ⊆ V) :
    ∀ᶠ n in atTop, level (levelHeight n) ⊆ V := by
  have hc : Continuous (fun p : ℝ × Coordinates 2 => (q (atHeight p.2 p.1) : FlatAmbient.{w})) :=
    q_cont.comp (atHeight_continuous.comp (continuous_snd.prodMk continuous_fst))
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : Coordinates 2) 1, q (atHeight x t) ∈ V :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x hx =>
      (hc.isOpen_preimage V hV).mem_nhds (h0 ⟨x, rfl⟩)
  filter_upwards [levelHeight_tendsto.eventually ht] with n hn
  rw [box_level_image]
  rintro p ⟨x, hx, rfl⟩
  exact hn x hx

private noncomputable def signedDiagonal {d : ℕ} (s : Coordinates d) :
    Coordinates d →L[ℝ] Coordinates d :=
  ContinuousLinearMap.pi (fun i => s i • ContinuousLinearMap.proj i)

private theorem signedDiagonal_apply {d : ℕ} (s x : Coordinates d) (i : Fin d) :
    signedDiagonal s x i = s i * x i := rfl

private theorem signedDiagonal_det {d : ℕ} (s : Coordinates d) :
    (signedDiagonal s).det = ∏ i, s i := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin d))]
  have heq :
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
          (signedDiagonal s).toLinearMap = Matrix.diagonal s := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    by_cases h : i = j
    · subst j
      simp [signedDiagonal_apply]
    · simp [signedDiagonal_apply, Matrix.diagonal_apply_ne _ h, Pi.single_eq_of_ne h]
  rw [heq, Matrix.det_diagonal]

private noncomputable def ambientSigns (b : Bool) : E :=
  ![1, reflection b, reflection b]

private theorem deck_affine (b : Bool) (a c d : ℤ) (u v : E) :
    (fun x => deck b a c d (x + u) - v) =
      fun x => signedDiagonal (ambientSigns b) x + (deck b a c d u - v) := by
  funext x i
  fin_cases i
  · change x 0 + u 0 + a + halfShift b - v 0 =
      1 * x 0 + (u 0 + a + halfShift b - v 0)
    ring
  · change reflection b * (x 1 + u 1) + c - v 1 =
      reflection b * x 1 + (reflection b * u 1 + c - v 1)
    ring
  · change reflection b * (x 2 + u 2) + d - v 2 =
      reflection b * x 2 + (reflection b * u 2 + d - v 2)
    ring

private theorem deck_hasDeriv (b : Bool) (a c d : ℤ) (u v x : E) :
    HasFDerivAt (fun z => deck b a c d (z + u) - v) (signedDiagonal (ambientSigns b)) x := by
  rw [deck_affine]
  exact (signedDiagonal (ambientSigns b)).hasFDerivAt.add_const _

private theorem ambientSigns_det (b : Bool) : (signedDiagonal (ambientSigns b)).det = 1 := by
  rw [signedDiagonal_det, Fin.prod_univ_three]
  change 1 * reflection b * reflection b = 1
  cases b <;> norm_num [reflection]

private theorem flat_orientable : OrientableManifold (M := FlatAmbient.{w}) (d := 3) := by
  refine ⟨atlas E FlatAmbient.{w}, ?_, ?_, ?_⟩
  · rintro e ⟨u, r, hr, rfl⟩
    exact flatChart_smooth u hr
  · intro p
    exact ⟨chartAt E p, chart_mem_atlas E p, mem_chart_source E p⟩
  · rintro e ⟨u, r, hr, rfl⟩ f ⟨v, s, hs, rfl⟩ p ⟨hp, hp'⟩
    let e := flatChart.{w} u r hr
    let f := flatChart.{w} v s hs
    have hx : e p ∈ (e.symm.trans f).source :=
      ⟨e.map_source hp, by change e.symm (e p) ∈ f.source; rwa [e.left_inv hp]⟩
    obtain ⟨b, a, c, d, hg⟩ := transition_germ u v hr hs hx
    have he := (deck_hasDeriv b a c d u v (e p)).congr_of_eventuallyEq hg
    change 0 < (fderiv ℝ (fun x => f (e.symm x)) (e p)).det
    rw [he.fderiv, ambientSigns_det]
    norm_num

private theorem horizontal_continuous : Continuous horizontal := by
  exact continuous_pi fun i => continuous_apply i.castSucc

private theorem horizontal_smooth : ContDiff ℝ ∞ horizontal := by
  apply contDiff_pi.2
  intro i
  change ContDiff ℝ ∞ (fun x : E => x i.castSucc)
  fun_prop

private theorem plane_smooth : ContDiff ℝ ∞ (plane : Coordinates 2 → E) := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change ContDiff ℝ ∞ (fun _ : Coordinates 2 => (0 : ℝ))
    exact contDiff_const
  · simp only [atHeight, Fin.lastCases_castSucc]
    fun_prop

private theorem plane_of_flattening {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {S : Set M} {e : Chart M 3} (he : Flattens S e) {p : M} (hp : p ∈ S)
    (hp' : p ∈ e.source) : plane (horizontal (e p)) = e p := by
  have hz : height (e p) = 0 := by
    have hmem : e p ∈ e '' (S ∩ e.source) := ⟨p, ⟨hp, hp'⟩, rfl⟩
    rw [he.2] at hmem
    exact hmem.2
  simpa only [hz] using atHeight_horizontal (e p)

private theorem horizontal_plane (x : Coordinates 2) : horizontal (plane x) = x := by
  funext i
  simp [horizontal, atHeight]

private theorem level_orientable {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 8) :
    OrientableSurface (level.{w} t) := by
  let A : Set (Chart FlatAmbient.{w} 3) :=
    {e | ∃ u : E, u 2 = t ∧ e = flatChart u t ht'}
  have fl (u : E) (hu : u 2 = t) : Flattens (level t) (flatChart.{w} u t ht') :=
    flatChart_flattens u hu ht.le ht' ht' (Or.inr (by linarith))
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · rintro e ⟨u, hu, rfl⟩
    exact fl u hu
  · rintro p ⟨x, rfl⟩
    exact ⟨flatChart (atHeight x t) t ht', ⟨_, atHeight_two x t, rfl⟩,
      flatChart_center _ ht ht'⟩
  · rintro e ⟨u, hu, rfl⟩ f ⟨v, hv, rfl⟩ p ⟨hp, hp', hp''⟩
    let e := flatChart.{w} u t ht'
    let f := flatChart.{w} v t ht'
    have hx : e p ∈ (e.symm.trans f).source :=
      ⟨e.map_source hp', by change e.symm (e p) ∈ f.source; rwa [e.left_inv hp']⟩
    obtain ⟨b, a, c, d, hg⟩ := transition_germ u v ht' ht' hx
    have he := plane_of_flattening (fl u hu) hp hp'
    have hf := plane_of_flattening (fl v hv) hp hp''
    have hb : b = false := by
      have H := congrFun hg.eq_of_nhds 2
      change f (e.symm (e p)) 2 = (deck b a c d (e p + u) - v) 2 at H
      rw [e.left_inv hp', ← he, ← hf] at H
      change 0 = (deck b a c d (plane (horizontal (e p)) + u) - v) 2 at H
      simp [deck, Pi.sub_apply, Pi.add_apply, atHeight_two, hu, hv] at H
      cases b
      · rfl
      · simp [reflection] at H
        have hd := integer_near_zero d (by linarith) (by linarith)
        simp [hd] at H
        linarith
    subst b
    let x := horizontal (e p)
    have hcomp : (fun z => f (e.symm (plane z))) =ᶠ[𝓝 x]
        (fun z => deck false a c d (plane z + u) - v) := by
      have htp : Tendsto (plane : Coordinates 2 → E) (𝓝 x) (𝓝 (e p)) := by
        rw [← he]
        exact plane_smooth.continuous.continuousAt
      exact htp.eventually hg
    have hlin : (fun z => horizontal (deck false a c d (plane z + u) - v)) =
        (fun z => z + horizontal (deck false a c d u - v)) := by
      funext z i
      rw [congrFun (deck_affine false a c d u v) (plane z)]
      fin_cases i
      · change 1 * z 0 + (deck false a c d u 0 - v 0) = z 0 + (deck false a c d u 0 - v 0)
        ring
      · change 1 * z 1 + (deck false a c d u 1 - v 1) = z 1 + (deck false a c d u 1 - v 1)
        ring
    have hder : HasFDerivAt (fun z => horizontal (f (e.symm (plane z))))
        (ContinuousLinearMap.id ℝ (Coordinates 2)) x := by
      apply ((hasFDerivAt_id x).add_const (horizontal (deck false a c d u - v))).congr_of_eventuallyEq
      change _ =ᶠ[𝓝 x] (fun z => z + horizontal (deck false a c d u - v))
      rw [← hlin]
      filter_upwards [hcomp] with z hz
      rw [hz]
    change 0 < (fderiv ℝ _ x).det
    rw [hder.fderiv]
    simp [ContinuousLinearMap.det]

private noncomputable abbrev flatModel := 𝓘(ℝ, E)

private theorem q_smooth : ContMDiff flatModel flatModel ∞ (q : E → FlatAmbient.{w}) := by
  intro x
  let e := flatChart.{w} x (1 / 8) le_rfl
  have h0 : x - x ∈ e.target := by
    rw [sub_self]
    intro i
    norm_num
  have he : ContMDiffAt flatModel flatModel ∞ e.symm (x - x) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (flatChart_smooth.{w} x le_rfl)).contMDiffAt
      (e.open_target.mem_nhds h0)
  have ht : ContMDiffAt flatModel flatModel ∞ (fun z : E => z - x) x :=
    contMDiffAt_iff_contDiffAt.2 (contDiff_id.sub contDiff_const).contDiffAt
  have hcomp : ContMDiffAt flatModel flatModel ∞ (e.symm ∘ fun z : E => z - x) x :=
    he.comp (f := fun z : E => z - x) x ht
  convert hcomp using 1
  funext z
  change q z = q ((z - x) + x)
  rw [sub_add_cancel]

private noncomputable def liftCoord (e : Chart FlatAmbient.{w} 3) (x : Coordinates 2) :
    Coordinates 2 := horizontal (e (q (plane x)))

private noncomputable def jac {d : ℕ} (f : Coordinates d → Coordinates d)
    (x : Coordinates d) : ℝ := (fderiv ℝ f x).det

private theorem coord_open (e : Chart FlatAmbient.{w} 3) :
    IsOpen ((fun x : Coordinates 2 => q (plane x)) ⁻¹' e.source) :=
  e.open_source.preimage (q_cont.comp plane_smooth.continuous)

private theorem liftCoord_smooth (e : Chart FlatAmbient.{w} 3) (he : InSmoothAtlas e) :
    ContDiffOn ℝ ∞ (liftCoord e) ((fun x : Coordinates 2 => q (plane x)) ⁻¹' e.source) := by
  apply (coord_open e).contDiffOn_iff.2
  intro x hx
  have ce := (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hx)
  apply contMDiffAt_iff_contDiffAt.1
  exact (contMDiffAt_iff_contDiffAt.2 horizontal_smooth.contDiffAt).comp x
    (ce.comp x (q_smooth.contMDiffAt.comp x (contMDiffAt_iff_contDiffAt.2 plane_smooth.contDiffAt)))

private noncomputable def horizTrans (e f : Chart FlatAmbient.{w} 3) (x : Coordinates 2) :
    Coordinates 2 := horizontal (f (e.symm (plane x)))

private theorem horizTrans_smooth {e f : Chart FlatAmbient.{w} 3}
    (he : Flattens (level 0) e) (hf : InSmoothAtlas f)
    {p : FlatAmbient.{w}} (hp : p ∈ level 0) (hpe : p ∈ e.source) (hpf : p ∈ f.source) :
    ContDiffAt ℝ ∞ (horizTrans e f) (horizontal (e p)) := by
  let x := horizontal (e p)
  have hplane : plane x = e p := plane_of_flattening he hp hpe
  have ha : plane x ∈ e.target := hplane.symm ▸ e.map_source hpe
  have hinv : e.symm (plane x) = p := by rw [hplane, e.left_inv hpe]
  have ce := (contMDiffOn_symm_of_mem_maximalAtlas he.1).contMDiffAt (e.open_target.mem_nhds ha)
  have cf := (contMDiffOn_of_mem_maximalAtlas hf).contMDiffAt
    (f.open_source.mem_nhds (hinv.symm ▸ hpf))
  apply contMDiffAt_iff_contDiffAt.1
  exact (contMDiffAt_iff_contDiffAt.2 horizontal_smooth.contDiffAt).comp x
    (cf.comp x (ce.comp x (contMDiffAt_iff_contDiffAt.2 plane_smooth.contDiffAt)))

private theorem liftCoord_chain {e f : Chart FlatAmbient.{w} 3}
    (he : Flattens (level 0) e) (hf : InSmoothAtlas f) (x : Coordinates 2)
    (hxe : (q (plane x) : FlatAmbient.{w}) ∈ e.source)
    (hxf : (q (plane x) : FlatAmbient.{w}) ∈ f.source) :
    jac (liftCoord f) x =
      jac (horizTrans e f) (liftCoord e x) * jac (liftCoord e) x := by
  have hLocal : liftCoord f =ᶠ[𝓝 x] (horizTrans e f ∘ liftCoord e) := by
    filter_upwards [(coord_open e).mem_nhds hxe] with z hz
    have hxz : (q (plane z) : FlatAmbient.{w}) ∈ e.source := hz
    have hh := plane_of_flattening he (show q (plane z) ∈ level 0 from ⟨z, rfl⟩) hxz
    simp only [horizTrans, liftCoord, Function.comp_apply]
    rw [hh, e.left_inv hxz]
  have hg := ((coord_open e).contDiffOn_iff.1 (liftCoord_smooth e he.1) hxe).differentiableAt
    (by simp)
  have hf' := (horizTrans_smooth he hf ⟨x, rfl⟩ hxe hxf).differentiableAt (by simp)
  have hD := (hf'.hasFDerivAt.comp x hg.hasFDerivAt).congr_of_eventuallyEq hLocal
  simp only [jac, hD.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp]
  rfl

private theorem liftCoord_nonzero {e : Chart FlatAmbient.{w} 3}
    (he : Flattens (level 0) e) (x : Coordinates 2)
    (hx : (q (plane x) : FlatAmbient.{w}) ∈ e.source) : jac (liftCoord e) x ≠ 0 := by
  let f := flatChart.{w} (plane x) (1 / 8) le_rfl
  have hxf : (q (plane x) : FlatAmbient.{w}) ∈ f.source := flatChart_center _ (by norm_num) le_rfl
  have hchain := liftCoord_chain he (flatChart_smooth (plane x) le_rfl) x hx hxf
  have htrans : liftCoord f =ᶠ[𝓝 x] (fun z => z - x) := by
    have hc : Continuous (fun z : Coordinates 2 => plane z - plane x) :=
      plane_smooth.continuous.sub continuous_const
    have hz : plane x - plane x ∈ f.target := by
      rw [sub_self]
      intro i
      norm_num
    filter_upwards [hc.continuousAt (f.open_target.mem_nhds hz)] with z hz'
    have hh := f.right_inv hz'
    change f (q (plane z - plane x + plane x)) = _ at hh
    rw [sub_add_cancel] at hh
    change horizontal (f (q (plane z))) = z - x
    rw [hh]
    ext i
    change (plane z) i.castSucc - (plane x) i.castSucc = z i - x i
    simp only [atHeight, Fin.lastCases_castSucc]
  have hid : HasFDerivAt (fun z : Coordinates 2 => z)
      (ContinuousLinearMap.id ℝ (Coordinates 2)) x := hasFDerivAt_id x
  have hder := (hid.sub_const x).congr_of_eventuallyEq htrans
  have hJ : jac (liftCoord f) x = 1 := by simp [jac, hder.fderiv, ContinuousLinearMap.det]
  intro hzero
  change jac (liftCoord f) x = _ at hchain
  rw [hJ, hzero, mul_zero] at hchain
  exact one_ne_zero hchain

private noncomputable def reflectedBase (x : Coordinates 2) : Coordinates 2 :=
  ![x 0 + 1 / 2, -x 1]

private theorem reflectedBase_eq (x : Coordinates 2) :
    (q (plane (reflectedBase x)) : FlatAmbient.{w}) = q (plane x) := by
  refine (q_eq.2 ⟨true, 0, 0, 0, ?_⟩).symm
  ext i
  fin_cases i <;>
    simp [deck, halfShift, reflection, reflectedBase, atHeight_zero, atHeight_one, atHeight_two]

private theorem reflectedBase_deriv (x : Coordinates 2) :
    HasFDerivAt reflectedBase (signedDiagonal ![1, -1]) x := by
  have heq : reflectedBase =
      fun z => signedDiagonal (![1, -1] : Coordinates 2) z + ![1 / 2, 0] := by
    funext z i
    fin_cases i <;> simp [reflectedBase, signedDiagonal_apply]
  rw [heq]
  exact (signedDiagonal ![1, -1]).hasFDerivAt.add_const _

private theorem liftCoord_reflect {e : Chart FlatAmbient.{w} 3}
    (he : InSmoothAtlas e) (x : Coordinates 2)
    (hx : (q (plane x) : FlatAmbient.{w}) ∈ e.source) :
    jac (liftCoord e) x = -jac (liftCoord e) (reflectedBase x) := by
  have hx' : (q (plane (reflectedBase x)) : FlatAmbient.{w}) ∈ e.source := by
    rwa [reflectedBase_eq]
  have hdiff := ((coord_open e).contDiffOn_iff.1 (liftCoord_smooth e he) hx').differentiableAt
    (by simp)
  have heq : liftCoord e = liftCoord e ∘ reflectedBase := by
    funext z
    simp [liftCoord, reflectedBase_eq]
  have hder := hdiff.hasFDerivAt.comp x (reflectedBase_deriv x)
  have hder' : HasFDerivAt (liftCoord e)
      (fderiv ℝ (liftCoord e) (reflectedBase x) ∘SL signedDiagonal (![1, -1] : Coordinates 2)) x :=
    hder.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun heq))
  simp only [jac, hder'.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp]
  change _ * (signedDiagonal (![1, -1] : Coordinates 2)).det = _
  rw [signedDiagonal_det, Fin.prod_univ_two]
  simp

private theorem central_nonorientable : ¬ OrientableSurface (level.{w} 0) := by
  rintro ⟨A, hA, hpos⟩
  let P : Set (Coordinates 2) := {x | ∃ e ∈ A, (q (plane x) : FlatAmbient.{w}) ∈ e.source ∧
    0 < jac (liftCoord e) x}
  let N : Set (Coordinates 2) := {x | ∃ e ∈ A, (q (plane x) : FlatAmbient.{w}) ∈ e.source ∧
    jac (liftCoord e) x < 0}
  have hcont (e : Chart FlatAmbient.{w} 3) (he : e ∈ A) :
      ContinuousOn (jac (liftCoord e)) ((fun x : Coordinates 2 => q (plane x)) ⁻¹' e.source) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (((liftCoord_smooth e (hA.1 e he).1).fderiv_of_isOpen (coord_open e)
        (m := 0) (by simp)).continuousOn)
  have hP : IsOpen P := by
    apply isOpen_iff_mem_nhds.2
    rintro x ⟨e, he, hx, hJ⟩
    have hcont' := (hcont e he x hx).continuousAt ((coord_open e).mem_nhds hx)
    filter_upwards [(coord_open e).mem_nhds hx, hcont'.eventually (eventually_gt_nhds hJ)] with y hy hJy
    exact ⟨e, he, hy, hJy⟩
  have hN : IsOpen N := by
    apply isOpen_iff_mem_nhds.2
    rintro x ⟨e, he, hx, hJ⟩
    have hcont' := (hcont e he x hx).continuousAt ((coord_open e).mem_nhds hx)
    filter_upwards [(coord_open e).mem_nhds hx, hcont'.eventually (eventually_lt_nhds hJ)] with y hy hJy
    exact ⟨e, he, hy, hJy⟩
  have hd : Disjoint P N := Set.disjoint_left.2 (by
    rintro x ⟨e, he, hxe, heJ⟩ ⟨f, hf, hxf, hfJ⟩
    have hp : q (plane x) ∈ level 0 := ⟨x, rfl⟩
    have hJ : 0 < jac (horizTrans e f) (liftCoord e x) :=
      hpos e he f hf _ ⟨hp, hxe, hxf⟩
    rw [liftCoord_chain (hA.1 e he) (hA.1 f hf).1 x hxe hxf] at hfJ
    exact (not_lt_of_ge (mul_pos hJ heJ).le) hfJ)
  have hcover (x : Coordinates 2) : x ∈ P ∨ x ∈ N := by
    obtain ⟨e, he, hx⟩ := hA.2 _ (show q (plane x) ∈ level 0 from ⟨x, rfl⟩)
    rcases lt_or_gt_of_ne (liftCoord_nonzero (hA.1 e he) x hx) with hn | hp
    · exact Or.inr ⟨e, he, hx, hn⟩
    · exact Or.inl ⟨e, he, hx, hp⟩
  have hcompl : Pᶜ = N := by
    ext x
    constructor
    · intro hx
      exact (hcover x).resolve_left hx
    · intro hx hn
      exact Set.disjoint_left.1 hd hn hx
  have hex : P.Nonempty ∧ N.Nonempty := by
    rcases hcover 0 with ⟨e, he, hx, hJ⟩ | ⟨e, he, hx, hJ⟩
    · have hJ' := liftCoord_reflect (hA.1 e he).1 0 hx
      exact ⟨⟨0, e, he, hx, hJ⟩,
        ⟨reflectedBase 0, e, he, by rwa [reflectedBase_eq], by linarith⟩⟩
    · have hJ' := liftCoord_reflect (hA.1 e he).1 0 hx
      exact ⟨⟨reflectedBase 0, e, he, by rwa [reflectedBase_eq], by linarith⟩,
        ⟨0, e, he, hx, hJ⟩⟩
  have hall : P = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp (hcompl.symm ▸ hN), hP⟩ hex.1
  obtain ⟨x, hx⟩ := hex.2
  exact Set.disjoint_left.1 hd (hall.symm ▸ mem_univ x) hx


open Bundle

private noncomputable def dotForm : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i : E →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj i : E →L[ℝ] ℝ)

private theorem dotForm_apply (v z : E) : dotForm v z = ∑ i : Fin 3, v i * z i := by
  simp [dotForm, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]

private theorem dotForm_diagonal (b : Bool) (v z : E) :
    dotForm (signedDiagonal (ambientSigns b) v) (signedDiagonal (ambientSigns b) z) =
      dotForm v z := by
  simp only [dotForm_apply, signedDiagonal_apply]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i <;> cases b <;> simp [ambientSigns, reflection]

private theorem flat_tangent_change {p x : FlatAmbient.{w}} (hx : x ∈ (chartAt E p).source) :
    ∃ b : Bool, tangentCoordChange flatModel p x x = signedDiagonal (ambientSigns b) := by
  let u := chosenLift p
  let v := chosenLift x
  let e := flatChart.{w} u (1 / 8) le_rfl
  let f := flatChart.{w} v (1 / 8) le_rfl
  have hxe : x ∈ e.source := hx
  have hxf : x ∈ f.source := mem_chart_source E x
  have ht : e x ∈ (e.symm.trans f).source := ⟨e.map_source hxe, by
    change e.symm (e x) ∈ f.source
    rwa [e.left_inv hxe]⟩
  obtain ⟨b, a, c, d, hg⟩ := transition_germ u v le_rfl le_rfl ht
  refine ⟨b, ?_⟩
  rw [tangentCoordChange_def]
  simp only [mfld_simps, fderivWithin_univ]
  exact ((deck_hasDeriv b a c d u v (e x)).congr_of_eventuallyEq hg).fderiv

private noncomputable def flatInner (b : FlatAmbient.{w}) :
    TangentSpace flatModel b →L[ℝ] TangentSpace flatModel b →L[ℝ] ℝ := dotForm

private theorem dotForm_symm (v z : E) : dotForm v z = dotForm z v := by
  simp only [dotForm_apply, mul_comm]

private theorem dotForm_pos (v : E) (hv : v ≠ 0) : 0 < dotForm v v := by
  rw [dotForm_apply]
  have he : ∃ i : Fin 3, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := he
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

private noncomputable def flatMetric : SmoothMetric FlatAmbient.{w} where
  inner := flatInner
  symm _ v z := dotForm_symm v z
  pos _ v hv := dotForm_pos v hv
  isVonNBounded _ := by
    apply (NormedSpace.isVonNBounded_ball ℝ E 1).subset
    intro v hv
    change dotForm v v < 1 at hv
    rw [dotForm_apply] at hv
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)]
    intro i
    have hs : (v : E) i * (v : E) i ≤ ∑ j : Fin 3, (v : E) j * (v : E) j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg ((v : E) j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> nlinarith
  contMDiff := by
    intro p
    refine (contMDiffAt_section (s := @flatInner.{w}) p).2 ?_
    apply (contMDiffAt_const (c := dotForm)).congr_of_eventuallyEq
    filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with x hx
    rw [hom_trivializationAt_apply]
    ext v z
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    have hbase : x ∈ (trivializationAt (E →L[ℝ] ℝ)
        (fun b : FlatAmbient.{w} => TangentSpace flatModel b →L[ℝ] ℝ) p).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hx
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hbase, hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_apply]
    simp only [TangentBundle.symmL_trivializationAt_eq_core hx]
    obtain ⟨b, hb⟩ := flat_tangent_change hx
    change dotForm ((tangentCoordChange flatModel p x x) v)
      ((tangentCoordChange flatModel p x x) z) = dotForm v z
    rw [hb, dotForm_diagonal]

private theorem flat_coefficients (u : E) {r : ℝ} (hr : r ≤ 1 / 8) {y : E}
    (hy : y ∈ (flatChart.{w} u r hr).target) :
    metricCoefficients flatMetric (flatChart.{w} u r hr) y = 1 := by
  let e := flatChart.{w} u r hr
  let x := e.symm y
  let f := chartAt E x
  have hx : x ∈ f.source := mem_chart_source E x
  let v := chosenLift x
  have ht : y ∈ (e.symm.trans f).source := ⟨hy, hx⟩
  obtain ⟨b, a, c, d, hg⟩ := transition_germ u v hr le_rfl ht
  have hm : MDifferentiableAt flatModel flatModel e.symm y :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (flatChart_smooth u hr)).contMDiffAt
      (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hder : mfderiv flatModel flatModel e.symm y = signedDiagonal (ambientSigns b) := by
    rw [hm.mfderiv]
    simp only [writtenInExtChartAt, mfld_simps, chartAt_self_eq,
      OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
      Function.comp_id, id_eq, fderivWithin_univ]
    exact ((deck_hasDeriv b a c d u v y).congr_of_eventuallyEq hg).fderiv
  ext i j
  change dotForm ((mfderiv flatModel flatModel e.symm y) (coordinateVector i))
    ((mfderiv flatModel flatModel e.symm y) (coordinateVector j)) = (1 : Matrix _ _ ℝ) i j
  rw [hder]
  change dotForm (signedDiagonal (ambientSigns b) (coordinateVector i))
    (signedDiagonal (ambientSigns b) (coordinateVector j)) = _
  rw [dotForm_diagonal, dotForm_apply]
  by_cases hij : i = j
  · subst j
    simp [coordinateVector, Matrix.one_apply, Pi.single_apply]
  · simp [coordinateVector, Matrix.one_apply, Pi.single_apply, hij, Ne.symm hij, mul_ite]

private theorem flat_shape (u : E) {r : ℝ} (hr : r ≤ 1 / 8) {y : E}
    (hy : y ∈ (flatChart.{w} u r hr).target) (ν : E) :
    shapeOperator (metricCoefficients flatMetric (flatChart.{w} u r hr)) y ν = 0 := by
  let e := flatChart.{w} u r hr
  let G := metricCoefficients flatMetric e
  have hz (i j k : Fin 3) : metricPartial G y i j k = 0 := by
    have heq : (fun z => G z i j) =ᶠ[𝓝 y] fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      filter_upwards [e.open_target.mem_nhds hy] with z hz
      exact congrFun (congrFun (flat_coefficients u hr hz) i) j
    rw [metricPartial, ((hasFDerivAt_const _ _).congr_of_eventuallyEq heq).fderiv]
    rfl
  have hs : secondFundamentalForm G y ν = 0 := by
    ext i j
    simp [secondFundamentalForm, hz]
  change (inducedMetric (G y))⁻¹ * secondFundamentalForm G y ν = 0
  rw [hs, mul_zero]

private theorem level_flat (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 8) :
    IsMinimal flatMetric.{w} (level.{w} t) ∧ SecondFundamentalFormBound flatMetric.{w} (level.{w} t) 0 := by
  have h (p : FlatAmbient.{w}) (hp : p ∈ level t) :
      ∃ e : Chart FlatAmbient.{w} 3, Flattens (level t) e ∧ p ∈ e.source ∧
        ∀ ν, shapeOperator (metricCoefficients flatMetric e) (e p) ν = 0 := by
    obtain ⟨x, rfl⟩ := hp
    let u := atHeight x t
    let e := flatChart.{w} u t ht'
    have hs : q u ∈ e.source := flatChart_center u ht ht'
    refine ⟨e, flatChart_flattens u (atHeight_two x t) ht.le ht' ht' (Or.inr (by linarith)), hs, ?_⟩
    exact flat_shape u ht' (e.map_source hs)
  constructor
  · intro p hp
    obtain ⟨e, he, hs, hz⟩ := h p hp
    exact ⟨e, he, hs, fun ν _ => by rw [hz]; simp⟩
  · intro p hp
    obtain ⟨e, he, hs, hz⟩ := h p hp
    exact ⟨e, he, hs, fun ν _ => by rw [hz]; simp⟩

private def torusQuot (x : Coordinates 2) : UnitAddTorus (Fin 2) := fun i => x i

private theorem torusQuot_open : IsOpenQuotientMap torusQuot :=
  IsOpenQuotientMap.piMap (fun _ : Fin 2 => QuotientAddGroup.isOpenQuotientMap_mk)

private theorem circle_eq_int (x y : ℝ) :
    (x : UnitAddCircle) = (y : UnitAddCircle) ↔ ∃ a : ℤ, y = x + a := by
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    change a • (1 : ℝ) = y - x at ha
    rw [zsmul_one] at ha
    linarith
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    change a • (1 : ℝ) = y - x
    rw [zsmul_one]
    linarith

private def levelParam (t : ℝ) (x : Coordinates 2) : level.{w} t :=
  ⟨q (atHeight x t), ⟨x, rfl⟩⟩

private theorem levelParam_cont (t : ℝ) : Continuous (levelParam.{w} t) :=
  (level_param_cont t).subtype_mk _

private theorem levelParam_surj (t : ℝ) : Function.Surjective (levelParam.{w} t) := by
  rintro ⟨p, x, rfl⟩
  exact ⟨x, rfl⟩

private theorem levelParam_fiber {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 8)
    (x y : Coordinates 2) :
    levelParam.{w} t x = levelParam t y ↔ torusQuot x = torusQuot y := by
  constructor
  · intro h
    obtain ⟨b, a, c, d, hd⟩ := q_eq.1 (congrArg Subtype.val h)
    have hd2 := congrFun hd 2
    have hb : b = false := by
      cases b
      · rfl
      · simp [deck, reflection, atHeight_two] at hd2
        have hz := integer_near_zero d (by linarith) (by linarith)
        simp [hz] at hd2
        linarith
    subst b
    apply funext
    intro i
    apply (circle_eq_int _ _).2
    fin_cases i
    · refine ⟨a, ?_⟩
      simpa [deck, halfShift, atHeight_zero] using (congrFun hd 0).symm
    · refine ⟨c, ?_⟩
      simpa [deck, reflection, atHeight_one] using (congrFun hd 1).symm
  · intro h
    obtain ⟨a, ha⟩ := (circle_eq_int _ _).1 (congrFun h 0)
    obtain ⟨c, hc⟩ := (circle_eq_int _ _).1 (congrFun h 1)
    apply Subtype.ext
    refine q_eq.2 ⟨false, a, c, 0, ?_⟩
    ext i
    fin_cases i <;> simp [deck, halfShift, reflection, atHeight_zero, atHeight_one,
      atHeight_two, ha, hc]

private noncomputable def torusLevel (t : ℝ) (z : UnitAddTorus (Fin 2)) : level.{w} t :=
  levelParam t (Classical.choose (torusQuot_open.surjective z))

private theorem torusLevel_mk {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 8)
    (x : Coordinates 2) : torusLevel.{w} t (torusQuot x) = levelParam t x :=
  (levelParam_fiber ht ht' _ _).2 (Classical.choose_spec (torusQuot_open.surjective _))

private theorem torusLevel_cont {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 8) :
    Continuous (torusLevel.{w} t) := by
  apply torusQuot_open.continuous_comp_iff.mp
  have heq : torusLevel.{w} t ∘ torusQuot = levelParam t :=
    funext (torusLevel_mk ht ht')
  rw [heq]
  exact levelParam_cont t

private noncomputable def torusLevelHomeomorph {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 8) :
    UnitAddTorus (Fin 2) ≃ₜ level.{w} t := by
  have hinj : Function.Injective (torusLevel.{w} t) := by
    intro z z' hz
    obtain ⟨x, rfl⟩ := torusQuot_open.surjective z
    obtain ⟨y, rfl⟩ := torusQuot_open.surjective z'
    rw [torusLevel_mk ht ht', torusLevel_mk ht ht'] at hz
    exact (levelParam_fiber ht ht' _ _).1 hz
  have hsurj : Function.Surjective (torusLevel.{w} t) := by
    intro p
    obtain ⟨x, rfl⟩ := levelParam_surj t p
    exact ⟨torusQuot x, torusLevel_mk ht ht' x⟩
  exact (Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed
    (torusLevel_cont ht ht') (torusLevel_cont ht ht').isClosedMap

open MeasureTheory
open scoped ENNReal

private def areaCube : Set (Coordinates 2) :=
  Set.univ.pi (fun _ => Ioc (-(1 / 2) : ℝ) (1 / 2))

private theorem torusQuot_measure (v : Coordinates 2) :
    MeasurePreserving (fun x => torusQuot (x + v)) (volume.restrict areaCube)
      (volume : Measure (UnitAddTorus (Fin 2))) := by
  have hm := measurePreserving_pi (ι := Fin 2)
    (fun _ => volume.restrict (Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1)))
    (fun _ => volume) (fun _ => UnitAddCircle.measurePreserving_mk (-(1 / 2)))
  have he : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by norm_num
  rw [he, ← Measure.restrict_pi_pi] at hm
  have h := (measurePreserving_add_right (volume : Measure (UnitAddTorus (Fin 2)))
    (torusQuot v)).comp hm
  have heq : (fun x => torusQuot (x + v)) = (fun x => x + torusQuot v) ∘ torusQuot := by
    funext x i
    exact AddCircle.coe_add 1 (x i) (v i)
  rw [heq]
  exact h

private theorem atHeight_add_plane (u : E) (x : Coordinates 2) (t : ℝ) (hu : u 2 = t) :
    atHeight (x + horizontal u) t = plane x + u := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change t = 0 + u 2
    simp [hu]
  · simp [atHeight, horizontal]

private theorem flat_area {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 8) :
    AreaBound flatMetric.{w} (level t) 1 := by
  letI : MeasurableSpace (level.{w} t) := borel (level.{w} t)
  letI : BorelSpace (level.{w} t) := ⟨rfl⟩
  let A : Set (Chart FlatAmbient.{w} 3) :=
    {e | ∃ u : E, u 2 = t ∧ e = flatChart u t ht'}
  have fl (u : E) (hu : u 2 = t) : Flattens (level t) (flatChart.{w} u t ht') :=
    flatChart_flattens u hu ht.le ht' ht' (Or.inr (by linarith))
  have hm := (torusLevel_cont.{w} ht ht').measurable
  refine ⟨Measure.map (torusLevel.{w} t) volume, A, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
    change Measure.pi (fun _ : Fin 2 => (volume : Measure UnitAddCircle)) univ ≤ _
    simp [Measure.pi_univ, UnitAddCircle.measure_univ]
  · rintro e ⟨u, hu, rfl⟩
    exact fl u hu
  · rintro p ⟨x, rfl⟩
    exact ⟨flatChart (atHeight x t) t ht', ⟨_, atHeight_two x t, rfl⟩,
      flatChart_center _ ht ht'⟩
  · rintro e ⟨u, hu, rfl⟩ B hB
    let e := flatChart.{w} u t ht'
    let U := B ∩ plane ⁻¹' e.target
    let D : Set (level.{w} t) := {p | p.val ∈ e.source ∧ horizontal (e p.val) ∈ B}
    have hU : MeasurableSet U := hB.inter (plane_smooth.continuous.measurable e.open_target.measurableSet)
    have hD : MeasurableSet D := by
      classical
      let R : Set (level.{w} t) := Subtype.val ⁻¹' e.source
      have hR : MeasurableSet R :=
        (e.open_source.preimage continuous_subtype_val).measurableSet
      let f : level.{w} t → Coordinates 2 := fun p => horizontal (e p.val)
      have hf : ContinuousOn f R :=
        horizontal_continuous.comp_continuousOn
          (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hp => hp))
      have hmeas : Measurable (R.piecewise f (fun _ => 0)) :=
        hf.measurable_piecewise continuous_const.continuousOn hR
      have heq : D = R ∩ (R.piecewise f (fun _ => 0)) ⁻¹' B := by
        ext p
        change (p ∈ R ∧ f p ∈ B) ↔ p ∈ R ∧ R.piecewise f (fun _ => 0) p ∈ B
        by_cases hp : p ∈ R <;> simp [hp, Set.piecewise]
      rw [heq]
      exact hR.inter (hmeas hB)
    have hsub : U ⊆ areaCube := by
      intro x hx
      intro i _
      have h := (abs_lt.mp (hx.2 i.castSucc))
      simp only [atHeight, Fin.lastCases_castSucc] at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hpre : (fun x => torusLevel.{w} t (torusQuot (x + horizontal u))) ⁻¹' D ∩ areaCube = U := by
      ext x
      change (torusLevel.{w} t (torusQuot (x + horizontal u)) ∈ D ∧ x ∈ areaCube) ↔ x ∈ U
      rw [torusLevel_mk ht ht']
      constructor
      · rintro ⟨hp, hc⟩
        let p := levelParam.{w} t (x + horizontal u)
        let y := horizontal (e p)
        have he := plane_of_flattening (fl u hu) p.property hp.1
        have hyv : plane y ∈ e.target := he.symm ▸ e.map_source hp.1
        have hpy : levelParam.{w} t (y + horizontal u) = p := by
          apply Subtype.ext
          change q (atHeight _ t) = p.val
          rw [atHeight_add_plane u y t hu]
          change e.symm (plane y) = p.val
          rw [he, e.left_inv hp.1]
        have hq := (levelParam_fiber ht ht' _ _).1 hpy
        have hyx : y = x := by
          funext i
          obtain ⟨a, ha⟩ := (circle_eq_int _ _).1 (congrFun hq i)
          change x i + horizontal u i = y i + horizontal u i + (a : ℝ) at ha
          have hci := hc i (mem_univ i)
          have hyi := abs_lt.mp (hyv i.castSucc)
          simp only [atHeight, Fin.lastCases_castSucc] at hyi
          have hz := integer_near_zero a (by linarith [hci.1, hyi.2])
            (by linarith [hci.2, hyi.1])
          simp [hz] at ha
          exact ha.symm
        exact hyx ▸ (show y ∈ U from ⟨hp.2, hyv⟩)
      · intro hx
        refine ⟨?_, hsub hx⟩
        have he : (levelParam.{w} t (x + horizontal u)).val = e.symm (plane x) := by
          change q (atHeight _ t) = q (plane x + u)
          rw [atHeight_add_plane u x t hu]
        change (levelParam.{w} t (x + horizontal u)).val ∈ e.source ∧
          horizontal (e (levelParam.{w} t (x + horizontal u)).val) ∈ B
        rw [he]
        exact ⟨e.map_target hx.2, by rw [e.right_inv hx.2, horizontal_plane]; exact hx.1⟩
    change (Measure.map (torusLevel.{w} t) volume) D =
      ∫⁻ x in U, ENNReal.ofReal (Real.sqrt (inducedMetric (metricCoefficients flatMetric e (plane x))).det)
    rw [Measure.map_apply hm hD, ← (torusQuot_measure (horizontal u)).map_eq,
      Measure.map_apply (torusQuot_measure (horizontal u)).measurable (hm hD),
      Measure.restrict_apply ((torusQuot_measure (horizontal u)).measurable (hm hD))]
    change volume ((fun x => torusLevel.{w} t (torusQuot (x + horizontal u))) ⁻¹' D ∩ areaCube) = _
    rw [hpre]
    have hind : inducedMetric (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
      ext i j
      simp [inducedMetric, Matrix.one_apply, Fin.castSucc_inj]
    rw [setLIntegral_congr_fun hU (g := fun _ => 1) (fun x hx => by
      rw [flat_coefficients u ht' hx.2, hind, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one])]
    simp

private structure FlatExample (M : Type w) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Coordinates 3) M]
    [IsManifold (𝓘(ℝ, Coordinates 3)) ∞ M] where
  oriented : OrientableManifold (M := M) (d := 3)
  metric : SmoothMetric M
  genus : ℕ
  area : ℝ
  leaves : ℕ → Set M
  central : Set M
  compact : IsCompact central
  nonorientable : ¬ OrientableSurface central
  embedded : ∀ n, ClosedEmbeddedSurface (leaves n) ∧ OrientableSurface (leaves n) ∧
    HasGenus (leaves n) genus ∧ IsMinimal metric (leaves n)
  curvature : ∀ n, SecondFundamentalFormBound metric (leaves n) 0
  area_bound : ∀ n, AreaBound metric (leaves n) area
  near : ∀ V : Set M, IsOpen V → central ⊆ V → ∀ᶠ n in atTop, leaves n ⊆ V
  points : ∀ p ∈ central, ∃ f : ℕ → M, Tendsto f atTop (𝓝 p) ∧
    ∀ᶠ n in atTop, f n ∈ leaves n

private noncomputable def straightenX : ℝ ≃ₜ ℝ where
  toFun x := min x ((x + 2) / 2)
  invFun x := max x (2 * x - 2)
  left_inv x := by
    change max (min x ((x + 2) / 2)) (2 * min x ((x + 2) / 2) - 2) = x
    by_cases h : x ≤ 2
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  right_inv x := by
    change min (max x (2 * x - 2)) ((max x (2 * x - 2) + 2) / 2) = x
    by_cases h : x ≤ 2
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private noncomputable def centerRegion : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (straightenX.prodCongr (Homeomorph.refl ℝ)).trans (Homeomorph.addRight (-(3 / 2), -(3 / 2)))

private def squareAnnulus : Set (ℝ × ℝ) :=
  Metric.closedBall 0 (3 / 2) \ Metric.ball 0 (1 / 2)

private theorem region_one :
    RegionWithHoles 1 = centerRegion ⁻¹' squareAnnulus := by
  have hh : (⋃ i : Fin 1, Ioo (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ×ˢ Ioo (1 : ℝ) 2) =
      Ioo (1 : ℝ) 2 ×ˢ Ioo (1 : ℝ) 2 := by
    ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      simpa using hi
    · intro hp
      exact ⟨0, by simpa using hp⟩
  unfold RegionWithHoles
  rw [hh]
  ext x
  rcases x with ⟨x, y⟩
  have hh4 : (3 * ((1 : ℕ) : ℝ) + 1) = 4 := by norm_num
  rw [hh4]
  change ((x ∈ Icc (0 : ℝ) 4 ∧ y ∈ Icc (0 : ℝ) 3) ∧
    ¬ (x ∈ Ioo (1 : ℝ) 2 ∧ y ∈ Ioo (1 : ℝ) 2)) ↔
      (min x ((x + 2) / 2) - 3 / 2, y - 3 / 2) ∈ squareAnnulus
  simp only [squareAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
    Prod.norm_def, Real.norm_eq_abs, max_le_iff, max_lt_iff, abs_le, abs_lt, mem_Icc, mem_Ioo]
  by_cases hx : x ≤ 2
  · rw [min_eq_left (by linarith)]
    constructor <;> intro h
    · exact ⟨⟨⟨by linarith [h.1.1.1], by linarith [h.1.1.2]⟩,
        ⟨by linarith [h.1.2.1], by linarith [h.1.2.2]⟩⟩,
        fun q => h.2 ⟨⟨by linarith [q.1.1], by linarith [q.1.2]⟩,
          ⟨by linarith [q.2.1], by linarith [q.2.2]⟩⟩⟩
    · exact ⟨⟨⟨by linarith [h.1.1.1], by linarith [h.1.1.2]⟩,
        ⟨by linarith [h.1.2.1], by linarith [h.1.2.2]⟩⟩,
        fun q => h.2 ⟨⟨by linarith [q.1.1], by linarith [q.1.2]⟩,
          ⟨by linarith [q.2.1], by linarith [q.2.2]⟩⟩⟩
  · rw [min_eq_right (by linarith)]
    constructor <;> intro h
    · exact ⟨⟨⟨by linarith, by linarith [h.1.1.2]⟩,
        ⟨by linarith [h.1.2.1], by linarith [h.1.2.2]⟩⟩,
        fun q => by linarith [q.1.2]⟩
    · exact ⟨⟨⟨by linarith, by linarith [h.1.1.2]⟩,
        ⟨by linarith [h.1.2.1], by linarith [h.1.2.2]⟩⟩,
        fun q => by linarith [q.1.2]⟩

private theorem square_boundary_circle {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Nonempty (↥(frontier (Icc a b ×ˢ Icc c d)) ≃ₜ UnitAddCircle) := by
  let e := Complex.equivRealProdCLM.symm
  let K := e '' (Icc a b ×ˢ Icc c d)
  have hc : Convex ℝ K := ((convex_Icc a b).prod (convex_Icc c d)).linear_image e.toLinearMap
  have hb : Bornology.IsBounded K := ((isCompact_Icc.prod isCompact_Icc).image e.continuous).isBounded
  have hi : (interior K).Nonempty := by
    change (interior (e.toHomeomorph '' _)).Nonempty
    rw [← e.toHomeomorph.image_interior, interior_prod_eq, interior_Icc, interior_Icc]
    exact ((nonempty_Ioo.mpr hab).prod (nonempty_Ioo.mpr hcd)).image _
  obtain ⟨h, _, _, hh⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hb
  have hK : e.toHomeomorph '' frontier (Icc a b ×ˢ Icc c d) = frontier K :=
    e.toHomeomorph.image_frontier _
  let f := e.toHomeomorph.trans h
  have hf : f '' frontier (Icc a b ×ˢ Icc c d) = Metric.sphere (0 : ℂ) 1 := by
    calc
      f '' frontier (Icc a b ×ˢ Icc c d) =
          h '' (e.toHomeomorph '' frontier (Icc a b ×ˢ Icc c d)) :=
        (image_image h e.toHomeomorph _).symm
      _ = _ := by rw [hK, hh]
  have hf' : frontier (Icc a b ×ˢ Icc c d) = f ⁻¹' Metric.sphere (0 : ℂ) 1 := by
    rw [← hf, preimage_image_eq _ f.injective]
  exact ⟨(f.sets hf').trans (AddCircle.homeomorphCircle one_ne_zero).symm⟩

private abbrev SquareSphere := Metric.sphere (0 : ℝ × ℝ) 1

private noncomputable def logPolar :
    SquareSphere × (ℝ × ℝ) ≃ₜ (({0}ᶜ : Set (ℝ × ℝ)) × ℝ) :=
  (Homeomorph.prodAssoc _ _ _).symm.trans
    ((((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph).prodCongr
      (Homeomorph.refl ℝ)).trans
      ((homeomorphUnitSphereProd (ℝ × ℝ)).symm.prodCongr (Homeomorph.refl ℝ)))

private noncomputable def polarMap (p : SquareSphere × (ℝ × ℝ)) : (ℝ × ℝ) × ℝ :=
  ((logPolar p).1.val, (logPolar p).2)

private theorem polarMap_open : IsOpenEmbedding polarMap := by
  exact (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.prodMap
    (Homeomorph.refl ℝ).isOpenEmbedding).comp logPolar.isOpenEmbedding

private def radialRectangle : Set (ℝ × ℝ) :=
  Icc (Real.log (1 / 2)) (Real.log (3 / 2)) ×ˢ Icc 0 1

private theorem preimage_annulus :
    polarMap ⁻¹' (squareAnnulus ×ˢ Icc 0 1) = univ ×ˢ radialRectangle := by
  ext p
  obtain ⟨u, r, z⟩ := p
  have hu := mem_sphere_zero_iff_norm.1 u.property
  change ((Real.exp r • u.val, z) ∈ squareAnnulus ×ˢ Icc (0 : ℝ) 1) ↔
    (u, r, z) ∈ univ ×ˢ radialRectangle
  simp only [radialRectangle, mem_prod, mem_univ, true_and, squareAnnulus, Set.mem_sdiff,
    Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), hu, mul_one, not_lt, mem_Icc]
  rw [Real.log_le_iff_le_exp (by norm_num), Real.le_log_iff_exp_le (by norm_num)]
  tauto

private theorem annulus_boundary_homeomorph :
    Nonempty ((SquareSphere × ↥(frontier radialRectangle)) ≃ₜ
      ↥(frontier (squareAnnulus ×ˢ Icc (0 : ℝ) 1))) := by
  let K := frontier (squareAnnulus ×ˢ Icc (0 : ℝ) 1)
  have heq : polarMap ⁻¹' K = univ ×ˢ frontier radialRectangle := by
    rw [polarMap_open.isOpenMap.preimage_frontier_eq_frontier_preimage polarMap_open.continuous,
      preimage_annulus, frontier_univ_prod_eq]
  have hrange : K ⊆ range polarMap := by
    intro p hp
    have hcl : IsClosed (squareAnnulus ×ˢ Icc (0 : ℝ) 1) :=
      (Metric.isClosed_closedBall.sdiff Metric.isOpen_ball).prod isClosed_Icc
    have hm : p ∈ squareAnnulus ×ˢ Icc (0 : ℝ) 1 :=
      hcl.closure_eq ▸ frontier_subset_closure hp
    have h0 : p.1 ∈ ({0}ᶜ : Set (ℝ × ℝ)) := by
      intro hz
      have hn := hm.1.2
      exact hn (by simpa [mem_singleton_iff.1 hz] using
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2) : (0 : ℝ × ℝ) ∈ _))
    exact ⟨logPolar.symm (⟨p.1, h0⟩, p.2), by
      simp [polarMap]⟩
  have hsurj : Function.Surjective (K.restrictPreimage polarMap) := by
    rintro ⟨p, hp⟩
    obtain ⟨x, hx⟩ := hrange hp
    have hex : x ∈ polarMap ⁻¹' K := by
      change polarMap x ∈ K
      rwa [hx]
    exact ⟨⟨x, hex⟩, Subtype.ext hx⟩
  let e := (polarMap_open.isEmbedding.restrictPreimage K).toHomeomorphOfSurjective hsurj
  let f : SquareSphere × ↥(frontier radialRectangle) ≃ₜ ↥(univ ×ˢ frontier radialRectangle) := {
    toFun := fun p => ⟨(p.1, p.2.val), mem_univ _, p.2.property⟩
    invFun := fun p => (p.val.1, ⟨p.val.2, p.property.2⟩)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact ⟨f.trans ((Homeomorph.setCongr heq.symm).trans e)⟩

private theorem pin_genus_one :
    Nonempty (UnitAddTorus (Fin 2) ≃ₜ ↥(frontier (RegionWithHoles 1 ×ˢ Icc (0 : ℝ) 1))) := by
  obtain ⟨er⟩ := square_boundary_circle
    (Real.log_lt_log (by norm_num) (by norm_num : (1 / 2 : ℝ) < 3 / 2))
    (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨es⟩ := square_boundary_circle (by norm_num : (-1 : ℝ) < 1)
    (by norm_num : (-1 : ℝ) < 1)
  have hbox : Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 =
      Metric.closedBall (0 : ℝ × ℝ) 1 := by
    ext ⟨x, y⟩
    simp [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      max_le_iff, abs_le]
    tauto
  rw [hbox, frontier_closedBall _ one_ne_zero] at es
  obtain ⟨ep⟩ := annulus_boundary_homeomorph
  let ec := centerRegion.prodCongr (Homeomorph.refl ℝ)
  have hc : frontier (RegionWithHoles 1 ×ˢ Icc (0 : ℝ) 1) =
      ec ⁻¹' frontier (squareAnnulus ×ˢ Icc (0 : ℝ) 1) := by
    rw [ec.preimage_frontier, region_one]
    rfl
  exact ⟨(Homeomorph.piFinTwo (fun _ => UnitAddCircle)).trans
    ((es.symm.prodCongr er.symm).trans (ep.trans (ec.sets hc).symm))⟩

private theorem level_hasGenus {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 8) :
    HasGenus (level.{w} t) 1 := by
  obtain ⟨e⟩ := pin_genus_one
  simp only [HasGenus, Nat.one_ne_zero, if_false]
  exact ⟨(torusLevelHomeomorph ht ht').symm.trans e⟩

private theorem flat_example :
    ∃ (M : Type w) (t : TopologicalSpace M) (h : T2Space M) (s : SecondCountableTopology M)
      (k : CompactSpace M) (a : ChartedSpace (Coordinates 3) M)
      (m : IsManifold (𝓘(ℝ, Coordinates 3)) ∞ M), Nonempty (FlatExample M) := by
  refine ⟨FlatAmbient.{w}, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨?_⟩⟩
  exact {
    oriented := flat_orientable
    metric := flatMetric
    genus := 1
    area := 1
    leaves := fun n => level (levelHeight n)
    central := level 0
    compact := level_compact 0
    nonorientable := central_nonorientable
    embedded := fun n => ⟨level_closedEmbedded (levelHeight_pos n).le (levelHeight_le n),
      level_orientable (levelHeight_pos n) (levelHeight_le n), level_hasGenus (levelHeight_pos n) (levelHeight_le n),
      (level_flat _ (levelHeight_pos n) (levelHeight_le n)).1⟩
    curvature := fun n => (level_flat _ (levelHeight_pos n) (levelHeight_le n)).2
    area_bound := fun n => flat_area (levelHeight_pos n) (levelHeight_le n)
    near := level_near
    points := level_approximants }

end OMA.S_mo_396688

open Filter OMA.S_mo_396688

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_396688.main) := by
  intro h
  obtain ⟨M, t, hT2, hsc, hc, charted, smooth, ⟨ex⟩⟩ := flat_example
  have hg : MetricsConverge (fun _ => ex.metric) ex.metric := by
    intro e he i j k K hK hKU ε hε
    exact Eventually.of_forall fun n x hx => by simpa using hε
  obtain ⟨φ, S, hφ, hS, hOrient, _, _, hconv⟩ :=
    @h M t hT2 hsc hc charted smooth ex.oriented ex.genus
      (fun _ => ex.metric) ex.metric hg ex.leaves ex.embedded
      ⟨0, le_rfl, ex.curvature⟩ ⟨ex.area, ex.area_bound⟩
  have heq := limit_eq ex.compact hS.1
    (fun V hV hKV => hφ.tendsto_atTop.eventually (ex.near V hV hKV))
    (fun p hp => by
      obtain ⟨f, hf, hmem⟩ := ex.points p hp
      exact ⟨f ∘ φ, hf.comp hφ.tendsto_atTop, hφ.tendsto_atTop.eventually hmem⟩)
    hconv
  exact ex.nonorientable (heq ▸ hOrient)
