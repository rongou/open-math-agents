import OMAStatements.S_mo_393070

/-
Crux. For every topological space S charted over ℂ, every g : S → Sphere
holomorphic on univ, every x : S and y : Sphere with g x = y, and every open
neighborhood W of x, either g w = y for all w sufficiently near x, or there
exist a natural number k and an open neighborhood U of x contained in W such
that U ∩ g ⁻¹' {y} = {x}, and (U ∩ g ⁻¹' {b}).ncard = k for all b
sufficiently near y in the punctured neighborhood of y. Here k is the
analytic order at chartAt ℂ x x of the function
  z ↦ c (g ((chartAt ℂ x).symm z)) - c y,
where c is reciprocalCoordinate if y = OnePoint.infty and finiteCoordinate otherwise.
-/

open scoped Manifold ContDiff ENat
open Set Topology Filter Function
open OMA.S_mo_393070

/-- Take a local kth root of the nonvanishing analytic factor. The resulting
coordinate has a nonzero derivative at the center. -/
private theorem q0 {g : ℂ → ℂ} {a : ℂ} {k : ℕ}
    (hg : AnalyticAt ℂ g a) (hk : 0 < k) (ho : analyticOrderAt g a = k) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, a ∈ e.source ∧ e a = 0 ∧
      ∀ᶠ z in 𝓝 a, g z = e z ^ k := by
  obtain ⟨u, hu, hu0, hgu⟩ := hg.analyticOrderAt_eq_natCast.mp ho
  let c : ℂ := u a ^ ((k : ℂ)⁻¹)
  have hc : c ^ k = u a := Complex.cpow_nat_inv_pow _ hk.ne'
  have hc0 : c ≠ 0 := by
    intro h
    apply hu0
    rw [← hc, h, zero_pow hk.ne']
  let v (z : ℂ) := c * (u z / u a) ^ ((k : ℂ)⁻¹)
  have hva : v a = c := by simp [v, hu0]
  have hvpow (z : ℂ) : v z ^ k = u z := by
    simp only [v, mul_pow, hc, Complex.cpow_nat_inv_pow _ hk.ne']
    field_simp
  have hu' := hu.hasStrictDerivAt.div_const (u a)
  have hslit : u a / u a ∈ Complex.slitPlane := by simp [hu0]
  obtain ⟨v', hv'⟩ : ∃ v', HasStrictDerivAt v v' a :=
    ⟨_, (hu'.cpow_const (c := (k : ℂ)⁻¹) hslit).const_mul c⟩
  let p (z : ℂ) := (z - a) * v z
  have hd : HasStrictDerivAt (fun z : ℂ => z - a) 1 a := (hasStrictDerivAt_id a).sub_const a
  have hp : HasStrictDerivAt p c a := by
    simpa [p, hva, Pi.mul_def] using hd.mul hv'
  let H := hp.hasStrictFDerivAt_equiv hc0
  let e := H.toOpenPartialHomeomorph p
  refine ⟨e, H.mem_toOpenPartialHomeomorph_source, ?_, ?_⟩
  · change p a = 0
    simp [p]
  · filter_upwards [hgu] with z hz
    change g z = p z ^ k
    simpa [p, mul_pow, hvpow, smul_eq_mul] using hz

private theorem q1 {k : ℕ} (hk : 0 < k) {w : ℂ} (hw : w ≠ 0) :
    {z : ℂ | z ^ k = w}.ncard = k := by
  classical
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ k := ⟨_, Complex.isPrimitiveRoot_exp k hk.ne'⟩
  have hroot : ∃ z : ℂ, z ^ k = w := ⟨_, Complex.cpow_nat_inv_pow _ hk.ne'⟩
  rw [← Polynomial.nthRootsFinset_toSet hk, Set.ncard_coe_finset, Polynomial.nthRootsFinset,
    ← Multiset.toFinset_eq (hζ.nthRoots_nodup hw), Finset.card_mk, hζ.card_nthRoots,
    if_pos hroot]

private theorem q2 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {g : S → ℂ} {x : S} (hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω g x) :
    AnalyticAt ℂ (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  have h := (contMDiffAt_iff_source.mp hg)
  have h' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    simpa [extChartAt, OpenPartialHomeomorph.extend, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ] using h
  exact h'.contDiffAt.analyticAt

private noncomputable def q3 (y : Sphere) : Sphere → ℂ := by
  classical
  exact if y = OnePoint.infty then reciprocalCoordinate else finiteCoordinate

private noncomputable def q4 (y : Sphere) : Sphere := by
  classical
  exact if y = OnePoint.infty then ((0 : ℂ) : Sphere) else OnePoint.infty

private theorem q5 (y : Sphere) : y ≠ q4 y := by
  classical
  by_cases hy : y = OnePoint.infty
  · simp [q4, hy, OnePoint.infty_ne_coe]
  · simp [q4, hy]

private theorem q6 (y : Sphere) :
    InjOn (q3 y) {z | z ≠ q4 y} := by
  classical
  by_cases hy : y = OnePoint.infty
  · subst y
    intro a ha b hb h
    simp only [mem_ofPred_eq, q4] at ha hb
    simp only [q3] at h
    cases a using OnePoint.rec <;> cases b using OnePoint.rec
    · rfl
    · rename_i b
      exfalso
      apply hb
      exact congrArg OnePoint.some (inv_eq_zero.mp h.symm)
    · rename_i a
      exfalso
      apply ha
      exact congrArg OnePoint.some (inv_eq_zero.mp h)
    · exact congrArg OnePoint.some (inv_injective h)
  · intro a ha b hb h
    simp [q4, hy] at ha hb
    obtain ⟨a, rfl⟩ := OnePoint.ne_infty_iff_exists.mp ha
    obtain ⟨b, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hb
    exact congrArg OnePoint.some (by simpa [q3, hy, finiteCoordinate] using h)

private theorem q7 (y : Sphere) : ContinuousAt (q3 y) y := by
  classical
  cases y using OnePoint.rec
  · simp only [q3, ContinuousAt]
    change Tendsto reciprocalCoordinate (𝓝 OnePoint.infty) (𝓝 0)
    rw [OnePoint.nhds_infty_eq, tendsto_sup, tendsto_map'_iff]
    refine ⟨?_, pure_le_nhds _⟩
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  · rename_i y
    change Tendsto (q3 (y : Sphere)) (𝓝 (y : Sphere)) _
    simp only [q3, OnePoint.coe_ne_infty, if_false, OnePoint.nhds_coe_eq, tendsto_map'_iff]
    exact tendsto_id

private theorem q8 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {g : S → Sphere} (hg : IsHolomorphicToSphere (E := ℂ) g univ)
    {x : S} {y : Sphere} (hxy : g x = y) :
    AnalyticAt ℂ (fun z => q3 y (g ((chartAt ℂ x).symm z)) - q3 y y)
      (chartAt ℂ x x) := by
  classical
  have hcont := continuousOn_univ.mp hg.1
  have hAt (c : Sphere → ℂ) (b : Sphere)
      (h : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (c ∘ g) (univ ∩ {w | g w ≠ b})) (hby : y ≠ b) :
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (c ∘ g) x :=
    h.contMDiffAt <| (isOpen_univ.inter (isClosed_singleton.isOpen_compl.preimage hcont)).mem_nhds
      ⟨mem_univ x, show g x ≠ b from fun he => hby (hxy.symm.trans he)⟩
  apply AnalyticAt.sub _ analyticAt_const
  by_cases hy : y = OnePoint.infty
  · simpa [q3, hy, Function.comp_def] using
      q2 (hAt _ _ hg.2.2 (hy ▸ OnePoint.infty_ne_coe 0))
  · simpa [q3, hy, Function.comp_def] using q2 (hAt _ _ hg.2.1 hy)

private noncomputable def q9 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    (g : S → Sphere) (x : S) (y : Sphere) (z : ℂ) : ℂ :=
  q3 y (g ((chartAt ℂ x).symm z)) - q3 y y

private theorem q10 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {g : S → Sphere} (hg : IsHolomorphicToSphere (E := ℂ) g univ)
    {x : S} {y : Sphere} (hxy : g x = y) {W : Set S} (hWo : IsOpen W) (hxW : x ∈ W) :
    (∀ᶠ w in 𝓝 x, g w = y) ∨
      ∃ k : ℕ, analyticOrderAt (q9 g x y) (chartAt ℂ x x) = k ∧
        ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ U ∩ g ⁻¹' {y} = {x} ∧
          ∀ᶠ b in 𝓝[≠] y, (U ∩ g ⁻¹' {b}).ncard = k := by
  classical
  let a := chartAt ℂ x x
  let chart := chartAt ℂ x
  have hxchart : x ∈ chart.source := mem_chart_source ℂ x
  have hc := continuousOn_univ.mp hg.1
  have hdom : ∀ᶠ w in 𝓝 x, g w ≠ q4 y :=
    hc.continuousAt.eventually <| isClosed_singleton.isOpen_compl.mem_nhds (hxy ▸ q5 y)
  have hgerm : ∀ᶠ w in 𝓝 x, q9 g x y (chart w) =
      q3 y (g w) - q3 y y := by
    filter_upwards [chart.open_source.mem_nhds hxchart] with w hw
    change q3 y (g (chart.symm (chart w))) - _ = _
    rw [chart.left_inv hw]
  have ha : AnalyticAt ℂ (q9 g x y) a := q8 hg hxy
  have ha0 : q9 g x y a = 0 := by
    rw [show q9 g x y a = q3 y (g (chart.symm (chart x))) - q3 y y
      from rfl, chart.left_inv hxchart, hxy, sub_self]
  have ht : Tendsto chart (𝓝 x) (𝓝 a) := chart.continuousAt hxchart
  by_cases htop : analyticOrderAt (q9 g x y) a = ⊤
  · left
    filter_upwards [ht.eventually (analyticOrderAt_eq_top.mp htop), hgerm, hdom] with w hw hw' hwd
    exact q6 y hwd (q5 y) (sub_eq_zero.mp (hw' ▸ hw))
  · right
    let k := analyticOrderNatAt (q9 g x y) a
    have hk : analyticOrderAt (q9 g x y) a = k := (Nat.cast_analyticOrderNatAt htop).symm
    have hk0 : k ≠ 0 := by
      intro h
      rw [h, Nat.cast_zero, ha.analyticOrderAt_eq_zero] at hk
      exact hk ha0
    obtain ⟨e, hae, h0, heq⟩ := q0 ha (Nat.pos_of_ne_zero hk0) hk
    let E := chart.trans e
    have hxE : x ∈ E.source := ⟨hxchart, hae⟩
    have hE0 : E x = 0 := h0
    have hloc : ∀ᶠ w in 𝓝 x, w ∈ W ∧ w ∈ E.source ∧ g w ≠ q4 y ∧
        q3 y (g w) - q3 y y = E w ^ k := by
      filter_upwards [hWo.mem_nhds hxW, E.open_source.mem_nhds hxE, hdom, hgerm,
        ht.eventually heq] with w hw₁ hw₂ hw₃ hw₄ hw₅
      exact ⟨hw₁, hw₂, hw₃, hw₄.symm.trans hw₅⟩
    obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.mp hloc
    refine ⟨k, hk, U, hUo, hxU, fun w hw => (hU hw).1, ?_, ?_⟩
    · apply Subset.antisymm
      · rintro w ⟨hw, hwg⟩
        change g w = y at hwg
        have hpow := (hU hw).2.2.2
        rw [hwg, sub_self] at hpow
        have hw0 : E w = 0 := by
          by_contra h
          exact pow_ne_zero k h hpow.symm
        exact mem_singleton_iff.mpr <| E.injOn (hU hw).2.1 hxE (hw0.trans hE0.symm)
      · rintro w rfl
        exact ⟨hxU, hxy⟩
    have hEUo : IsOpen (E.target ∩ E.symm ⁻¹' U) := E.symm.isOpen_inter_preimage hUo
    have h0U : 0 ∈ E.target ∩ E.symm ⁻¹' U := by
      rw [← hE0]
      refine ⟨E.map_source hxE, ?_⟩
      change E.symm (E x) ∈ U
      rwa [E.left_inv hxE]
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hEUo 0 h0U
    have hrad : ∀ᶠ b in 𝓝 y, ‖q3 y b - q3 y y‖ < r ^ k := by
      have h := (q7 y).eventually (Metric.ball_mem_nhds (q3 y y)
        (pow_pos hr k))
      simpa only [Metric.mem_ball, dist_eq_norm] using h
    have hyD : ∀ᶠ b in 𝓝 y, b ≠ q4 y :=
      isClosed_singleton.isOpen_compl.mem_nhds (q5 y)
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [hrad, hyD] with b hbR hbD hb
    have hb' : b ≠ y := hb
    let w := q3 y b - q3 y y
    have hw : w ≠ 0 :=
      fun h => hb' (q6 y hbD (q5 y) (sub_eq_zero.mp h))
    rw [← q1 (Nat.pos_of_ne_zero hk0) hw]
    apply Set.ncard_congr (fun p _ => E p)
    · rintro p ⟨hp, hpb⟩
      change g p = b at hpb
      change E p ^ k = w
      simpa only [hpb] using (hU hp).2.2.2.symm
    · rintro p q ⟨hp, _⟩ ⟨hq, _⟩ he
      exact E.injOn (hU hp).2.1 (hU hq).2.1 he
    · intro z hz
      change z ^ k = w at hz
      have hzB : z ∈ Metric.ball 0 r := by
        rw [Metric.mem_ball, dist_zero_right]
        apply lt_of_not_ge
        intro h
        have hp : r ^ k ≤ ‖z‖ ^ k := pow_le_pow_left₀ hr.le h _
        rw [← norm_pow, hz] at hp
        exact (not_le_of_gt hbR) hp
      obtain ⟨hzE, hzU⟩ := hrU hzB
      have hzp := (hU hzU).2.2.2
      rw [E.right_inv hzE, hz, sub_left_inj] at hzp
      exact ⟨E.symm z, ⟨hzU, q6 y (hU hzU).2.2.1 hbD hzp⟩, E.right_inv hzE⟩

private noncomputable def q11 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    (g : S → Sphere) (x : S) (y : Sphere) : ℕ :=
  analyticOrderNatAt (q9 g x y) (chartAt ℂ x x)

private noncomputable def q12 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    (g : S → Sphere) (y : Sphere) : ℕ :=
  ∑ᶠ x : g ⁻¹' {y}, q11 g x y

/-- A fiber can have interior only if it is the entire connected source. -/
private theorem q13 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [ConnectedSpace S] {g : S → Sphere} (hg : IsHolomorphicToSphere (E := ℂ) g univ)
    (y : Sphere) (hn : ¬ ∀ x, g x = y) :
    interior (g ⁻¹' {y}) = ∅ := by
  let A := g ⁻¹' {y}
  have hA : IsClosed A := isClosed_singleton.preimage (continuousOn_univ.mp hg.1)
  have hI : IsClosed (interior A) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    by_cases hxA : x ∈ A
    · rcases q10 hg (show g x = y from hxA) isOpen_univ (mem_univ x) with h | h
      · exact False.elim (hx (mem_interior_iff_mem_nhds.mpr h))
      · obtain ⟨k, hk, U, hUo, hxU, _, hUA, _⟩ := h
        refine mem_of_superset (hUo.mem_nhds hxU) ?_
        intro z hz hzi
        have he : z ∈ ({x} : Set S) := hUA ▸ ⟨hz, interior_subset hzi⟩
        exact hx ((mem_singleton_iff.mp he) ▸ hzi)
    · exact mem_of_superset (hA.isOpen_compl.mem_nhds hxA) (compl_subset_compl.mpr interior_subset)
  rcases isClopen_iff.mp ⟨hI, isOpen_interior⟩ with h | h
  · exact h
  · apply False.elim
    apply hn
    intro x
    have hx : x ∈ interior A := h.symm ▸ mem_univ x
    have hmem : x ∈ A := interior_subset hx
    exact hmem

private theorem q14 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [ConnectedSpace S] {g : S → Sphere} (hg : IsHolomorphicToSphere (E := ℂ) g univ)
    {y : Sphere} (hn : ¬ ∀ x, g x = y) {x : S} (hx : x ∈ g ⁻¹' {y})
    {W : Set S} (hWo : IsOpen W) (hxW : x ∈ W) :
    ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ U ∩ g ⁻¹' {y} = {x} ∧
      ∀ᶠ b in 𝓝[≠] y, (U ∩ g ⁻¹' {b}).ncard = q11 g x y := by
  rcases q10 hg (show g x = y from hx) hWo hxW with h | ⟨k, hk, U, hUo, hxU, hUW, hUy, hU⟩
  · have h' : x ∈ interior (g ⁻¹' {y}) := mem_interior_iff_mem_nhds.mpr h
    rw [q13 hg y hn] at h'
    exact False.elim h'
  · have hm : q11 g x y = k := by
      change (analyticOrderAt (q9 g x y) (chartAt ℂ x x)).toNat = k
      rw [hk, ENat.toNat_natCast]
    exact ⟨U, hUo, hxU, hUW, hUy, hm.symm ▸ hU⟩

private theorem q15 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [CompactSpace S]
    [ConnectedSpace S] {g : S → Sphere} (hg : IsHolomorphicToSphere (E := ℂ) g univ)
    (y : Sphere) (hn : ¬ ∀ x, g x = y) : (g ⁻¹' {y}).Finite := by
  have hcl : IsClosed (g ⁻¹' {y}) := isClosed_singleton.preimage (continuousOn_univ.mp hg.1)
  apply hcl.isCompact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨U, hUo, _, _, he, _⟩ := q14 hg hn hx isOpen_univ (mem_univ x)
  exact ⟨U, hUo, he⟩

/-- Disjoint neighborhoods of the center fiber account for every point of a
nearby fiber, by compactness of their complement. -/
private theorem q16 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] {g : S → Sphere}
    (hg : IsHolomorphicToSphere (E := ℂ) g univ) (hn : ∀ y, ¬ ∀ x, g x = y)
    (y : Sphere) :
    ∀ᶠ b in 𝓝[≠] y, (g ⁻¹' {b}).ncard = q12 g y := by
  let A := g ⁻¹' {y}
  have : Finite A := (q15 hg y (hn y)).to_subtype
  have hd : Pairwise (fun a b : A => Disjoint (𝓝 (a : S)) (𝓝 (b : S))) :=
    fun a b hab => pairwise_disjoint_nhds (fun h => hab (Subtype.ext h))
  obtain ⟨W, hW, hWd⟩ := hd.exists_mem_filter_basis_of_disjoint (fun a => nhds_basis_opens a.val)
  choose U hUo haU hUW _ hUN using fun a : A =>
    q14 hg (hn y) a.property (hW a).2 (hW a).1
  let T := ⋃ a, U a
  have hT : IsOpen T := isOpen_iUnion hUo
  have hyT : y ∉ g '' Tᶜ := by
    rintro ⟨a, ha, hay⟩
    exact ha (mem_iUnion.mpr ⟨⟨a, hay⟩, haU ⟨a, hay⟩⟩)
  have hC : IsClosed (g '' Tᶜ) :=
    (hT.isClosed_compl.isCompact.image (continuousOn_univ.mp hg.1)).isClosed
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hC.isOpen_compl.mem_nhds hyT),
    eventually_all.mpr hUN] with b hb hcount
  have hcover : (⋃ a, U a ∩ g ⁻¹' {b}) = g ⁻¹' {b} := by
    rw [← iUnion_inter]
    apply inter_eq_right.mpr
    intro a hab
    by_contra h
    exact hb ⟨a, h, hab⟩
  rw [← hcover, ncard_iUnion_of_finite (fun _ => (q15 hg b (hn b)).subset inter_subset_right)]
  · exact finsum_congr hcount
  · intro a b hab
    exact (hWd hab).mono (inter_subset_left.trans (hUW a)) (inter_subset_left.trans (hUW b))

/-- Punctured limits of fiber cardinalities give a locally constant degree. -/
private theorem q17 {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [∀ y : Y, NeBot (𝓝[≠] y)] {F D : Y → ℕ}
    (h : ∀ y, ∀ᶠ b in 𝓝[≠] y, F b = D y) : IsLocallyConstant D := by
  refine (IsLocallyConstant.iff_eventually_eq D).mpr fun y => ?_
  obtain ⟨U, hU, hUo, hyU⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h y))
  filter_upwards [hUo.mem_nhds hyU] with z hzU
  by_cases hzy : z = y
  · rw [hzy]
  · have hz : ∀ᶠ b in 𝓝[≠] z, F b = D y := by
      have hz' : z ∈ ({y} : Set Y)ᶜ := hzy
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hzU),
        mem_nhdsWithin_of_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hz')] with b hb hb'
      exact hU hb hb'
    obtain ⟨b, hb₁, hb₂⟩ := ((h z).and hz).exists
    exact hb₁.symm.trans hb₂

private theorem q18 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {g : S → Sphere} {x : S} {n : ℤ} (hx : g x = ((0 : ℂ) : Sphere))
    (ho : HasOrder g x n) : n = (q11 g x ((0 : ℂ) : Sphere) : ℤ) := by
  classical
  have hx' : g x ≠ OnePoint.infty := hx.symm ▸ OnePoint.coe_ne_infty 0
  unfold HasOrder at ho
  rw [if_neg hx'] at ho
  obtain ⟨k, hk, rfl⟩ := ho
  have he : q9 g x ((0 : ℂ) : Sphere) = finiteCoordinate ∘ g ∘ (chartAt ℂ x).symm := by
    funext z
    simp [q9, q3, finiteCoordinate, Function.comp_def]
  simp [q11, analyticOrderNatAt, he, hk]

private theorem q19 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {g : S → Sphere} {x : S} {n : ℤ} (hx : g x = OnePoint.infty)
    (ho : HasOrder g x n) : n = -(q11 g x OnePoint.infty : ℤ) := by
  classical
  unfold HasOrder at ho
  rw [if_pos hx] at ho
  obtain ⟨k, hk, rfl⟩ := ho
  have he : q9 g x OnePoint.infty = reciprocalCoordinate ∘ g ∘ (chartAt ℂ x).symm := by
    funext z
    simp [q9, q3, reciprocalCoordinate, Function.comp_def]
  simp [q11, analyticOrderNatAt, he, hk]

private theorem q20 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {g : S → Sphere} {x : S} {n : ℤ} (hxi : g x ≠ OnePoint.infty)
    (hx0 : g x ≠ ((0 : ℂ) : Sphere)) (ho : HasOrder g x n) : n = 0 := by
  classical
  unfold HasOrder at ho
  rw [if_neg hxi] at ho
  obtain ⟨k, hk, rfl⟩ := ho
  have hchart := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have hf : (finiteCoordinate ∘ g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
    simp only [Function.comp_apply, hchart]
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hxi
    rw [← hw]
    exact fun he : w = 0 => hx0 (hw.symm.trans (congrArg OnePoint.some he))
  have hk0 : (k : ℕ∞) = 0 := hk.symm.trans (analyticOrderAt_eq_zero.mpr (Or.inr hf))
  exact_mod_cast hk0

private theorem q21 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {g : S → Sphere} {y : Sphere} (hy : ∀ x, g x = y)
    {x : S} {n : ℤ} (ho : HasOrder g x n) : n = 0 := by
  classical
  by_cases hi : y = OnePoint.infty
  · have hxi : g x = OnePoint.infty := (hy x).trans hi
    unfold HasOrder at ho
    rw [if_pos hxi] at ho
    obtain ⟨k, hk, _⟩ := ho
    have hz : analyticOrderAt (reciprocalCoordinate ∘ g ∘ (chartAt ℂ x).symm)
        (chartAt ℂ x x) = ⊤ := analyticOrderAt_eq_top.mpr <| Eventually.of_forall fun z => by
      simp [reciprocalCoordinate, hy, hi]
    exact False.elim (ENat.top_ne_natCast k (hz.symm.trans hk))
  · have hxi : g x ≠ OnePoint.infty := fun h => hi ((hy x).symm.trans h)
    by_cases h0 : y = ((0 : ℂ) : Sphere)
    · unfold HasOrder at ho
      rw [if_neg hxi] at ho
      obtain ⟨k, hk, _⟩ := ho
      have hz : analyticOrderAt (finiteCoordinate ∘ g ∘ (chartAt ℂ x).symm)
          (chartAt ℂ x x) = ⊤ := analyticOrderAt_eq_top.mpr <| Eventually.of_forall fun z => by
        simp [finiteCoordinate, hy, h0]
      exact False.elim (ENat.top_ne_natCast k (hz.symm.trans hk))
    · exact q20 hxi (fun h => h0 ((hy x).symm.trans h)) ho

private theorem q22 {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] [ConnectedSpace S] [CompactSpace S]
    (g : S → Sphere) (hg : IsHolomorphicToSphere (E := ℂ) g univ)
    (orders : S → ℤ) (ho : ∀ x, HasOrder g x (orders x)) :
    ∑ᶠ x, orders x = 0 := by
  classical
  by_cases hc : ∃ y, ∀ x, g x = y
  · obtain ⟨y, hy⟩ := hc
    have he : orders = (fun _ => 0) := funext fun x => q21 hy (ho x)
    simp [he]
  have hn (y : Sphere) : ¬ ∀ x, g x = y := fun h => hc ⟨y, h⟩
  have hd : IsLocallyConstant (q12 g) := q17 (q16 hg hn)
  let z : Sphere := ((0 : ℂ) : Sphere)
  let p : Sphere := OnePoint.infty
  let M (y : Sphere) : S → ℤ := (g ⁻¹' {y}).indicator (fun x => (q11 g x y : ℤ))
  have hs (y : Sphere) : (Function.support (M y)).Finite :=
    (q15 hg y (hn y)).subset support_indicator_subset
  have he (x : S) : orders x = M z x - M p x := by
    have hzero (y : Sphere) (h : g x ≠ y) : M y x = 0 :=
      Set.indicator_of_notMem (show x ∉ g ⁻¹' {y} from h) _
    have hvalue (y : Sphere) (h : g x = y) : M y x = (q11 g x y : ℤ) :=
      Set.indicator_of_mem (show x ∈ g ⁻¹' {y} from h) _
    by_cases hp : g x = p
    · have hz : g x ≠ z := hp.symm ▸ OnePoint.infty_ne_coe 0
      rw [hzero z hz, hvalue p hp, zero_sub]
      exact q19 hp (ho x)
    · by_cases hz : g x = z
      · rw [hvalue z hz, hzero p hp, sub_zero]
        exact q18 hz (ho x)
      · rw [hzero z hz, hzero p hp, sub_zero]
        exact q20 hp hz (ho x)
  have hcast (y : Sphere) : (∑ᶠ x, M y x) = (q12 g y : ℤ) := by
    have : Finite (g ⁻¹' {y}) := (q15 hg y (hn y)).to_subtype
    dsimp only [M]
    rw [← finsum_mem_def, ← finsum_set_coe_eq_finsum_mem, q12, Nat.cast_finsum]
  calc
    ∑ᶠ x, orders x = ∑ᶠ x, (M z x - M p x) := finsum_congr he
    _ = (∑ᶠ x, M z x) - (∑ᶠ x, M p x) := finsum_sub_distrib (hs z) (hs p)
    _ = 0 := by rw [hcast, hcast, hd.apply_eq_of_preconnectedSpace z p, sub_self]

private theorem q23 (z : Sphere)
    (hi : z ≠ OnePoint.infty) (hz : z ≠ ((0 : ℂ) : Sphere)) :
    finiteCoordinate z * reciprocalCoordinate z = 1 := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hi
  exact mul_inv_cancel₀ (fun hw : w = 0 => hz (congrArg OnePoint.some hw))

private theorem q24 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    (U : Set S) :
    IsHolomorphicToSphere (E := ℂ) (fun _ : S => ((1 : ℂ) : Sphere)) U := by
  exact ⟨continuousOn_const, contMDiffOn_const, contMDiffOn_const⟩

private theorem q25 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (x : S) :
    HasOrder (fun _ : S => ((1 : ℂ) : Sphere)) x 0 := by
  simp only [HasOrder, OnePoint.coe_ne_infty, if_false]
  exact ⟨0, analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero), rfl⟩

private theorem q26 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {g h : S → Sphere} {x : S} {n : ℤ} (hgh : g =ᶠ[𝓝 x] h)
    (hg : HasOrder g x n) : HasOrder h x n := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have h' : g ∘ e.symm =ᶠ[𝓝 (e x)] h ∘ e.symm :=
    hgh.comp_tendsto (e.tendsto_symm hx)
  unfold HasOrder at hg ⊢
  rw [← hgh.self_of_nhds]
  split_ifs at hg ⊢ with hp
  · obtain ⟨k, hk, hkn⟩ := hg
    exact ⟨k, (analyticOrderAt_congr (h'.fun_comp reciprocalCoordinate)).symm.trans hk, hkn⟩
  · obtain ⟨k, hk, hkn⟩ := hg
    exact ⟨k, (analyticOrderAt_congr (h'.fun_comp finiteCoordinate)).symm.trans hk, hkn⟩

private theorem q27 {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {U V : Set S} (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    {s t : S → Sphere} (hs : IsHolomorphicToSphere (E := ℂ) s U)
    (ht : IsHolomorphicToSphere (E := ℂ) t V) (heq : EqOn s t (U ∩ V))
    (orders : S → ℤ) (hsOrd : ∀ x ∈ U, HasOrder s x (orders x))
    (htOrd : ∀ x ∈ V, HasOrder t x (orders x)) :
    ∃ g : S → Sphere, IsHolomorphicToSphere (E := ℂ) g univ ∧
      ∀ x, HasOrder g x (orders x) := by
  classical
  let g (x : S) := if x ∈ U then s x else t x
  have hgs : EqOn g s U := fun x hx => if_pos hx
  have hgt : EqOn g t V := by
    intro x hx
    by_cases hx' : x ∈ U
    · exact (hgs hx').trans (heq ⟨hx', hx⟩)
    · exact if_neg hx'
  have hgu := hs.1.congr hgs
  have hgv := ht.1.congr hgt
  have hg : Continuous g := continuousOn_univ.mp (hcover ▸ hgu.union_of_isOpen hgv hU hV)
  have hcoord (c : Sphere → ℂ) (b : Sphere)
      (hs' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (c ∘ s) (U ∩ {x | s x ≠ b}))
      (ht' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (c ∘ t) (V ∩ {x | t x ≠ b})) :
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (c ∘ g) (univ ∩ {x | g x ≠ b}) := by
    have hW : IsOpen {x | g x ≠ b} := isClosed_singleton.isOpen_compl.preimage hg
    have h₁ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (c ∘ g) (U ∩ {x | g x ≠ b}) :=
      hs'.congr_mono (fun x hx => congrArg c (hgs hx.1)) (fun x hx => ⟨hx.1, by
        exact fun he : s x = b => hx.2 ((hgs hx.1).trans he)⟩)
    have h₂ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (c ∘ g) (V ∩ {x | g x ≠ b}) :=
      ht'.congr_mono (fun x hx => congrArg c (hgt hx.1)) (fun x hx => ⟨hx.1, by
        exact fun he : t x = b => hx.2 ((hgt hx.1).trans he)⟩)
    rw [← hcover, union_inter_distrib_right]
    exact h₁.union_of_isOpen h₂ (hU.inter hW) (hV.inter hW)
  refine ⟨g, ⟨hg.continuousOn, hcoord _ _ hs.2.1 ht.2.1, hcoord _ _ hs.2.2 ht.2.2⟩, ?_⟩
  intro x
  have hx : x ∈ U ∪ V := hcover.symm ▸ mem_univ _
  rcases hx with hx | hx
  · exact q26 (g := s) (h := g)
      (Filter.Eventually.mono (hU.mem_nhds hx) fun _ hy => (hgs hy).symm) (hsOrd x hx)
  · exact q26 (g := t) (h := g)
      (Filter.Eventually.mono (hV.mem_nhds hx) fun _ hy => (hgt hy).symm) (htOrd x hx)

theorem OMA.solution : type_of% @OMA.S_mo_393070.main := by
  classical
  intro X S _ _ _ _ _ _ _ _ _ _ _ _ _ hNoncompact hNonprojective hNonalgebraic i hi f hf hDivisor
  let U : Set S := {x | f (i x) ≠ OnePoint.infty}
  let V : Set S := {x | f (i x) ≠ ((0 : ℂ) : Sphere)}
  have hfi : Continuous (f ∘ i) := (continuousOn_univ.mp hf.1).comp hi.contMDiff.continuous
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage hfi
  have hV : IsOpen V := isClosed_singleton.isOpen_compl.preimage hfi
  have hcover : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ U
    · exact Or.inl hx
    · apply Or.inr
      have h : f (i x) = OnePoint.infty := not_ne_iff.mp hx
      change f (i x) ≠ ((0 : ℂ) : Sphere)
      rw [h]
      exact OnePoint.infty_ne_coe 0
  ext d
  change (∃ (s t : S → Sphere) (orders : S → ℤ), _) ↔ d ∈ ({0} : Set ℤ)
  constructor
  · rintro ⟨s, t, orders, hs, ht, hst, hos, hot, _, hd⟩
    have hst' : EqOn s t (U ∩ V) := by
      intro x hx
      rw [hst x hx, q23 _ hx.1 hx.2]
      cases t x using OnePoint.rec <;> simp
    obtain ⟨g, hg, ho⟩ := q27 hU hV hcover hs ht hst' orders hos hot
    simpa only [mem_singleton_iff, ← hd] using q22 g hg orders ho
  · rintro rfl
    refine ⟨fun _ => ((1 : ℂ) : Sphere), fun _ => ((1 : ℂ) : Sphere), fun _ => 0,
      q24 U, q24 V, ?_, fun x _ => q25 x, fun x _ => q25 x,
      by simp, by simp⟩
    intro x hx
    rw [q23 _ hx.1 hx.2]
    simp
