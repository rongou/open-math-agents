import OMAStatements.S_mo_248482

open OMA.S_mo_248482 Set Filter
open scoped Topology BigOperators

namespace OMATile

lemma mul_apply (e d : DirectMotion) (z : ℂ) : (e * d) z = e (d z) := rfl
lemma inv_apply_apply (e : DirectMotion) (z : ℂ) : e⁻¹ (e z) = z := e.symm_apply_apply z

noncomputable def translation (p : ℂ) : DirectMotion := AffineIsometryEquiv.constVAdd ℂ ℂ p
lemma translation_apply (p z : ℂ) : translation p z = z + p := by
  simp [translation, vadd_eq_add, add_comm]

noncomputable def slope (e : DirectMotion) : ℂ := e 1 - e 0

lemma affine (e : DirectMotion) (z : ℂ) : e z = slope e * z + e 0 := by
  have h := e.toAffineEquiv.map_vadd (0 : ℂ) z
  have h1 := e.toAffineEquiv.map_vadd (0 : ℂ) (1 : ℂ)
  simp only [vadd_eq_add, add_zero, AffineIsometryEquiv.coe_toAffineEquiv] at h h1
  have hl : e.toAffineEquiv.linear z = z * e.toAffineEquiv.linear 1 := by
    simpa [smul_eq_mul] using e.toAffineEquiv.linear.map_smul z (1 : ℂ)
  unfold slope
  rw [h, hl, h1]
  ring

lemma slope_mul (e d : DirectMotion) : slope (e*d) = slope e * slope d := by
  change e (d 1) - e (d 0) = _
  rw [affine e (d 1), affine e (d 0)]
  unfold slope
  ring

lemma slope_norm (e : DirectMotion) : ‖slope e‖ = 1 := by
  rw [slope, ← dist_eq_norm, e.isometry.dist_eq]
  simp

lemma slope_ne_zero (e : DirectMotion) : slope e ≠ 0 := by
  intro h
  simpa [h] using slope_norm e

lemma analytic (e : DirectMotion) (z : ℂ) : AnalyticAt ℂ (e : ℂ → ℂ) z := by
  rw [show (e : ℂ → ℂ) = fun w => slope e * w + e 0 from funext (affine e)]
  exact (analyticAt_const.mul analyticAt_id).add analyticAt_const

lemma deriv_ne (e : DirectMotion) (z : ℂ) : deriv (e : ℂ → ℂ) z ≠ 0 := by
  have hd : HasDerivAt (fun w : ℂ => slope e * w + e 0) (slope e) z := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul (slope e)).add_const (e 0)
  rw [show (e : ℂ → ℂ) = fun w => slope e * w + e 0 from funext (affine e), hd.deriv]
  exact slope_ne_zero e

lemma comp_nf (f : ℂ → ℂ) (hf : MeromorphicNFOn f univ) (e : DirectMotion) :
    MeromorphicNFOn (fun z => f (e z)) univ := by
  intro z _
  exact (hf (mem_univ (e z))).comp_analyticAt (analytic e z)

lemma same (f g : ℂ → ℂ) (hf : MeromorphicNFOn f univ)
    (hg : MeromorphicNFOn g univ) {x : ℂ}
    (h : f =ᶠ[𝓝[≠] x] g) : f = g := by
  have hm := hf.meromorphicOn.sub hg.meromorphicOn
  have hh : (f - g) =ᶠ[𝓝[≠] x] 0 := h.mono (fun z hz => sub_eq_zero.mpr hz)
  have ho := meromorphicOrderAt_eq_top_iff.mpr hh
  funext y
  have hy : meromorphicOrderAt (f - g) y = ⊤ := by
    by_contra hy
    exact (MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall hm isConnected_univ).mp
      ⟨⟨y, mem_univ y⟩, hy⟩ ⟨x, mem_univ x⟩ ho
  have hY : f =ᶠ[𝓝[≠] y] g :=
    (meromorphicOrderAt_eq_top_iff.mp hy).mono (fun z hz => sub_eq_zero.mp hz)
  exact ((hf (mem_univ y)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (hg (mem_univ y))).mp hY |>.eq_of_nhds

lemma fiber (f : ℂ → ℂ) (hf : MeromorphicNFOn f univ)
    (hn : ∃ z w, f z ≠ f w) (x : ℂ) :
    ∀ᶠ y in 𝓝 x, f y = f x → y = x := by
  have hg : MeromorphicNFOn (fun _ : ℂ => f x) univ := fun _ _ => analyticAt_const.meromorphicNFAt
  have hm := (hf.meromorphicOn.sub hg.meromorphicOn) x (mem_univ x)
  have hnt : meromorphicOrderAt (f - fun _ => f x) x ≠ ⊤ := by
    intro he
    have hh : f =ᶠ[𝓝[≠] x] fun _ => f x :=
      (meromorphicOrderAt_eq_top_iff.mp he).mono (fun y hy => sub_eq_zero.mp hy)
    have heq := same f _ hf hg hh
    obtain ⟨z, w, hzw⟩ := hn
    exact hzw (by rw [heq])
  have hev : ∀ᶠ y in 𝓝[≠] x, f y ≠ f x :=
    ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp hnt).mono
      (fun y hy he => hy (sub_eq_zero.mpr he))
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with y hy heq
  by_contra hne
  exact hy (by simpa using hne) heq

def symmetries (f : ℂ → ℂ) : Subgroup DirectMotion where
  carrier := {e | ∀ z, f (e z) = f z}
  one_mem' := fun _ => rfl
  mul_mem' := fun ha hb z => (ha _).trans (hb z)
  inv_mem' := by
    intro e ha z
    have h := ha (e⁻¹ z)
    rw [show e (e⁻¹ z) = z from e.apply_symm_apply z] at h
    exact h.symm

lemma discrete_symmetries (f : ℂ → ℂ) (hf : MeromorphicNFOn f univ) (hn : ∃ z w, f z ≠ f w) :
    DiscreteTopology ↥((fun e : DirectMotion => (e 0, e 1)) '' (symmetries f : Set DirectMotion)) := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨_, e, he, rfl⟩
  rw [Metric.isOpen_singleton_iff]
  obtain ⟨r, hr, h0⟩ := Metric.eventually_nhds_iff.mp (fiber f hf hn (e 0))
  obtain ⟨s, hs, h1⟩ := Metric.eventually_nhds_iff.mp (fiber f hf hn (e 1))
  refine ⟨min r s, lt_min hr hs, ?_⟩
  rintro ⟨_, d, hd, rfl⟩ h
  change max (dist (d 0) (e 0)) (dist (d 1) (e 1)) < min r s at h
  have hd0 := h0 (lt_of_le_of_lt (le_max_left _ _) (h.trans_le (min_le_left _ _)))
    ((hd 0).trans (he 0).symm)
  have hd1 := h1 (lt_of_le_of_lt (le_max_right _ _) (h.trans_le (min_le_right _ _)))
    ((hd 1).trans (he 1).symm)
  exact Subtype.ext (Prod.ext hd0 hd1)

lemma forward (T : Set (Set ℂ)) (hT : IsPlaneTiling T)
    (f : ℂ → ℂ) (hf : MeromorphicNFOn f univ)
    (hn : ∃ z w, f z ≠ f w) (hp : HasTwoDirections (Function.Periodic f))
    (hm : MatchesTiles T f) :
    ∃ G : Subgroup DirectMotion, IsDirectWallpaperGroup G ∧
      ∀ A ∈ T, ∀ B ∈ T, A ≠ B → DirectlyCongruent A B →
        ∃ e ∈ G, (e : ℂ → ℂ) '' A = B := by
  refine ⟨symmetries f, ⟨discrete_symmetries f hf hn, ?_⟩, ?_⟩
  · obtain ⟨p, q, hi, hp, hq⟩ := hp
    have htr (t : ℂ) (ht : Function.Periodic f t) :
        ∃ e ∈ symmetries f, ∀ z : ℂ, e z = z + t := by
      refine ⟨translation t, ?_, translation_apply t⟩
      intro z
      rw [translation_apply]
      exact ht z
    exact ⟨p, q, hi, htr p hp, htr q hq⟩
  · intro A hA B hB hab hc
    obtain ⟨e, he, heq⟩ := hm A hA B hB hab hc
    obtain ⟨x, hx⟩ := hT.2.1 A hA
    have hE : f =ᶠ[𝓝 x] fun z => f (e z) :=
      Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) heq
    have hfE := same f _ hf (comp_nf f hf e) (hE.filter_mono nhdsWithin_le_nhds)
    exact ⟨e, fun z => (congrFun hfE z).symm, he⟩

lemma translation_mul (p q : ℂ) : translation (p + q) = translation p * translation q := by
  ext z
  simp only [mul_apply, translation_apply]
  abel

lemma translation_neg (p : ℂ) : translation (-p) = (translation p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← translation_mul, neg_add_cancel]
  ext z
  simp [translation_apply]

def translationGroup (G : Subgroup DirectMotion) : AddSubgroup ℂ where
  carrier := {p | translation p ∈ G}
  zero_mem' := by
    change translation 0 ∈ G
    have h : translation 0 = 1 := by ext z; simp [translation_apply]
    rw [h]
    exact G.one_mem
  add_mem' := fun {p q} hp hq => by
    change translation (p + q) ∈ G
    rw [translation_mul]
    exact G.mul_mem hp hq
  neg_mem' := fun {p} hp => by
    change translation (-p) ∈ G
    rw [translation_neg]
    exact G.inv_mem hp

abbrev lattice (G : Subgroup DirectMotion) : Submodule ℤ ℂ := (translationGroup G).toIntSubmodule

lemma lattice_mem (G : Subgroup DirectMotion) (p : ℂ) :
    p ∈ lattice G ↔ ∃ e ∈ G, ∀ z : ℂ, e z = z + p := by
  change translation p ∈ G ↔ _
  constructor
  · exact fun hp => ⟨_, hp, translation_apply p⟩
  · rintro ⟨e, he, h⟩
    have hE : translation p = e := by ext z; rw [translation_apply, h]
    exact hE ▸ he

lemma lattice_disc (G : Subgroup DirectMotion) (hG : IsDirectWallpaperGroup G) :
    DiscreteTopology ↥(lattice G) := by
  let S : Set (ℂ × ℂ) := (fun e : DirectMotion => (e 0, e 1)) '' (G : Set DirectMotion)
  have : DiscreteTopology S := hG.1
  let j : lattice G → S := fun p => ⟨(p, 1 + p), translation p, p.property, by simp [translation_apply]⟩
  have hc : Continuous j := (continuous_subtype_val.prodMk (continuous_const.add continuous_subtype_val)).subtype_mk _
  have hi : Function.Injective j := fun a b h => Subtype.ext (congrArg (fun u : S => u.val.1) h)
  exact DiscreteTopology.of_continuous_injective hc hi

lemma lattice_basis (G : Subgroup DirectMotion) (hG : IsDirectWallpaperGroup G) :
    ∃ L : PeriodPair, L.lattice = lattice G := by
  classical
  let M := lattice G
  have : DiscreteTopology M := lattice_disc G hG
  obtain ⟨p, q, hi, hp, hq⟩ := hG.2
  let R : PeriodPair := ⟨p, q, hi⟩
  have hp' := (lattice_mem G p).mpr hp
  have hq' := (lattice_mem G q).mpr hq
  have hsub : R.lattice ≤ M := by
    apply Submodule.span_le.mpr
    intro z hz
    change z ∈ ({p, q} : Set ℂ) at hz
    change z ∈ lattice G
    rcases (Set.mem_insert_iff.mp hz) with h | h
    · simpa only [h] using hp'
    · simpa only [Set.mem_singleton_iff.mp h] using hq'
  have : IsZLattice ℝ M := ⟨top_unique (by
    rw [← (inferInstance : IsZLattice ℝ R.lattice).span_top]
    exact Submodule.span_mono hsub)⟩
  let B := Module.Free.chooseBasis ℤ M
  let C := B.ofZLatticeBasis ℝ M
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = 2 :=
    (Module.finrank_eq_card_basis C).symm.trans Complex.finrank_real_complex
  let D := B.reindex (Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin 2).symm))
  let E := D.ofZLatticeBasis ℝ M
  have hvec : ![E 0, E 1] = E := by funext i; fin_cases i <;> rfl
  refine ⟨⟨E 0, E 1, hvec ▸ E.linearIndependent⟩, ?_⟩
  change Submodule.span ℤ {E 0, E 1} = M
  have hr : range (E : Fin 2 → ℂ) = {E 0, E 1} := by
    ext z
    simp [Fin.exists_fin_two, eq_comm]
  rw [← hr]
  exact D.ofZLatticeBasis_span ℝ M

lemma conjugate_translation (G : Subgroup DirectMotion) {e : DirectMotion} (he : e ∈ G)
    {p : ℂ} (hp : p ∈ lattice G) : slope e * p ∈ lattice G := by
  apply (lattice_mem G _).mpr
  refine ⟨e * translation p * e⁻¹, G.mul_mem (G.mul_mem he hp) (G.inv_mem he), ?_⟩
  intro z
  obtain ⟨y, rfl⟩ := e.surjective z
  simp only [mul_apply, inv_apply_apply, translation_apply]
  rw [affine e (y + p), affine e y]
  ring

lemma slopes_finite (G : Subgroup DirectMotion) (L : PeriodPair) (hL : L.lattice = lattice G) :
    (slope '' (G : Set DirectMotion)).Finite := by
  have hp : L.ω₁ ≠ 0 := L.indep.ne_zero 0
  let S := (L.lattice : Set ℂ) ∩ Metric.sphere 0 ‖L.ω₁‖
  have hcomp : IsCompact S := (isCompact_sphere _ _).inter_left L.isClosed_lattice
  have : DiscreteTopology S := by
    let j : S → L.lattice := fun x => ⟨x, x.property.1⟩
    exact DiscreteTopology.of_continuous_injective (continuous_subtype_val.subtype_mk _ : Continuous j)
      (fun a b hab => Subtype.ext (congrArg (fun u : L.lattice => (u : ℂ)) hab))
  have : CompactSpace S := isCompact_iff_compactSpace.mp hcomp
  have hfin : S.Finite := Set.finite_univ_iff.mp (isCompact_univ.finite_of_discrete (X := S))
  apply hfin.of_injOn (f := fun a : ℂ => a * L.ω₁) _ (fun a _ b _ h => mul_right_cancel₀ hp h)
  rintro a ⟨e, he, rfl⟩
  refine ⟨?_, ?_⟩
  · change slope e * L.ω₁ ∈ L.lattice
    rw [hL]
    exact conjugate_translation G he (hL ▸ L.ω₁_mem_lattice)
  · change dist (slope e * L.ω₁) 0 = ‖L.ω₁‖
    rw [dist_zero_right, norm_mul, slope_norm, one_mul]

lemma agree_slope (G : Subgroup DirectMotion) (L : PeriodPair) (hL : L.lattice = lattice G)
    {e d : DirectMotion} (he : e ∈ G) (hd : d ∈ G) (h : slope e = slope d) (z : ℂ) :
    L.weierstrassP (e z) = L.weierstrassP (d z) := by
  let p := e 0 - d 0
  have hdiff (w : ℂ) : e w = d w + p := by
    rw [affine e w, affine d w, h]
    dsimp [p]
    ring
  have hp : p ∈ L.lattice := by
    rw [hL, lattice_mem]
    refine ⟨e * d⁻¹, G.mul_mem he (G.inv_mem hd), ?_⟩
    intro w
    obtain ⟨u, rfl⟩ := d.surjective w
    simpa only [mul_apply, inv_apply_apply] using hdiff u
  rw [hdiff z]
  exact L.periodic_weierstrassP ⟨p, hp⟩ (d z)

lemma punctured (e : DirectMotion) (x : ℂ) :
    Tendsto (e : ℂ → ℂ) (𝓝[≠] x) (𝓝[≠] (e x)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨e.isometry.continuous.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin (a := x) (s := ({x} : Set ℂ)ᶜ)] with z hz
  exact fun h => hz (mem_singleton_iff.mpr (e.injective (mem_singleton_iff.mp h)))

lemma norm_invariant {F : ℂ → ℂ} (hF : MeromorphicOn F univ)
    (e : DirectMotion) (he : ∀ z, F (e z) = F z) (x : ℂ) :
    toMeromorphicNFOn F univ (e x) = toMeromorphicNFOn F univ x := by
  let f := toMeromorphicNFOn F univ
  have hf := meromorphicNFOn_toMeromorphicNFOn F univ
  have ha := (hF.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ (e x))).comp_tendsto (punctured e x)
  have hb := hF.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ x)
  have h : (fun z => f (e z)) =ᶠ[𝓝[≠] x] f := by
    filter_upwards [ha, hb] with z hz hw
    exact hz.trans ((he z).trans hw.symm)
  exact (((hf (mem_univ (e x))).comp_analyticAt (analytic e x)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (hf (mem_univ x))).mp h |>.eq_of_nhds

lemma const_order (c x : ℂ) : 0 ≤ meromorphicOrderAt (fun _ : ℂ => c) x :=
  analyticAt_const.meromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt.mpr analyticAt_const

lemma pole_order (L : PeriodPair) (c x : ℂ) (hx : x ∈ L.lattice) :
    meromorphicOrderAt (fun z => L.weierstrassP z - c) x = -2 := by
  change meromorphicOrderAt (L.weierstrassP + fun _ => -c) x = _
  have hO := L.order_weierstrassP x hx
  have hc : MeromorphicAt (fun _ : ℂ => -c) x := analyticAt_const.meromorphicAt
  rw [meromorphicOrderAt_add_eq_left_of_lt hc]
  · exact hO
  · rw [hO]
    refine lt_of_lt_of_le ?_ (const_order (-c) x)
    change ((-2 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ)
    exact WithTop.coe_lt_coe.mpr (by norm_num)

lemma product_pole {ι : Type} [Fintype ι] (L : PeriodPair) (r : ι → DirectMotion)
    (x : ℂ) (i₀ : ι) (hi₀ : r i₀ x ∈ L.lattice) :
    ∃ c : ℂ, MeromorphicOn (fun z => ∏ i, (L.weierstrassP (r i z) - c)) univ ∧
      meromorphicOrderAt (fun z => ∏ i, (L.weierstrassP (r i z) - c)) x < 0 := by
  classical
  obtain ⟨c, hc⟩ := (Set.finite_range (fun i => L.weierstrassP (r i x))).exists_notMem
  let F : ι → ℂ → ℂ := fun i z => L.weierstrassP (r i z) - c
  have hF (i : ι) (z : ℂ) : MeromorphicAt (F i) z :=
    (MeromorphicAt.comp_analyticAt (L.meromorphic_weierstrassP (r i z)) (analytic (r i) z)).sub analyticAt_const.meromorphicAt
  have hp : (fun z => ∏ i, F i z) = ∏ i, F i := by ext z; simp
  refine ⟨c, ?_, ?_⟩
  · change MeromorphicOn (fun z => ∏ i, F i z) univ
    rw [hp]
    intro z _
    exact MeromorphicAt.prod (fun i _ => hF i z)
  · change meromorphicOrderAt (fun z => ∏ i, F i z) x < 0
    rw [hp, meromorphicOrderAt_prod (fun i _ => hF i x)]
    let k (i : ι) : ℤ := if r i x ∈ L.lattice then -2 else 0
    have hk (i : ι) : meromorphicOrderAt (F i) x = (k i : WithTop ℤ) := by
      change meromorphicOrderAt ((fun z => L.weierstrassP z - c) ∘ (r i : ℂ → ℂ)) x = _
      rw [meromorphicOrderAt_comp_of_deriv_ne_zero (analytic (r i) x) (deriv_ne (r i) x)]
      by_cases hi : r i x ∈ L.lattice
      · simpa [k, hi] using pole_order L c (r i x) hi
      · have hc' : L.weierstrassP (r i x) ≠ c := fun h => hc ⟨i, h⟩
        rw [show k i = 0 from if_neg hi]
        change meromorphicOrderAt (L.weierstrassP - fun _ => c) (r i x) = 0
        have ha := (L.analyticOnNhd_weierstrassP (r i x) hi).sub (analyticAt_const (v := c))
        exact ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (sub_ne_zero.mpr hc')
    simp_rw [hk]
    rw [← WithTop.coe_sum]
    change (↑(∑ i, k i) : WithTop ℤ) < ↑(0 : ℤ)
    rw [WithTop.coe_lt_coe]
    have hlt : ∑ i : ι, k i < ∑ _i : ι, (0 : ℤ) := by
      apply Finset.sum_lt_sum
      · intro i _
        dsimp [k]
        split_ifs <;> norm_num
      · exact ⟨i₀, Finset.mem_univ _, by simp [k, hi₀]⟩
    simpa using hlt

lemma backward (G : Subgroup DirectMotion) (hG : IsDirectWallpaperGroup G) :
    ∃ f : ℂ → ℂ, MeromorphicNFOn f univ ∧
      (∃ z w, f z ≠ f w) ∧ HasTwoDirections (Function.Periodic f) ∧
      ∀ e ∈ G, ∀ z, f (e z) = f z := by
  classical
  obtain ⟨L, hL⟩ := lattice_basis G hG
  let S := slope '' (G : Set DirectMotion)
  let inst : Fintype S := (slopes_finite G L hL).fintype
  have ex (a : S) : ∃ e ∈ G, slope e = (a : ℂ) := a.property
  choose r hr hs using ex
  let i₀ : S := ⟨slope 1, 1, G.one_mem, rfl⟩
  let x : ℂ := (r i₀)⁻¹ 0
  have hx : r i₀ x ∈ L.lattice := by
    change r i₀ ((r i₀)⁻¹ 0) ∈ L.lattice
    rw [show r i₀ ((r i₀)⁻¹ 0) = 0 from (r i₀).apply_symm_apply 0]
    exact L.lattice.zero_mem
  obtain ⟨c, hF, ho⟩ := product_pole L r x i₀ hx
  let F (z : ℂ) := ∏ i : S, (L.weierstrassP (r i z) - c)
  let f := toMeromorphicNFOn F univ
  have hf : MeromorphicNFOn f univ := meromorphicNFOn_toMeromorphicNFOn F univ
  have hi (e : DirectMotion) (he : e ∈ G) (z : ℂ) : F (e z) = F z := by
    let j : S → S := fun a => ⟨(a : ℂ) * slope e, r a * e, G.mul_mem (hr a) he, by rw [slope_mul, hs]⟩
    have hj : Function.Injective j := by
      intro a b hab
      exact Subtype.ext (mul_right_cancel₀ (slope_ne_zero e) (congrArg (fun u : S => (u : ℂ)) hab))
    let π := Equiv.ofBijective j ⟨hj, Finite.surjective_of_injective hj⟩
    calc
      F (e z) = ∏ a : S, (L.weierstrassP (r (π a) z) - c) := by
        apply Finset.prod_congr rfl
        intro a _
        congr 1
        have heq : slope (r a * e) = slope (r (π a)) := by
          rw [hs, slope_mul, hs]
          rfl
        exact agree_slope G L hL (G.mul_mem (hr a) he) (hr (π a)) heq z
      _ = F z := π.prod_comp (fun a => L.weierstrassP (r a z) - c)
  have hinv (e : DirectMotion) (he : e ∈ G) (z : ℂ) : f (e z) = f z :=
    norm_invariant hF e (hi e he) z
  refine ⟨f, hf, ?_, ?_, hinv⟩
  · by_contra hn
    push Not at hn
    have hconst : f = fun _ => f x := funext fun z => hn z x
    have hneg : meromorphicOrderAt f x < 0 := by
      change meromorphicOrderAt (toMeromorphicNFOn F univ) x < 0
      rw [meromorphicOrderAt_toMeromorphicNFOn (show MeromorphicOn F univ from hF) (mem_univ x)]
      exact ho
    rw [hconst] at hneg
    exact (not_lt_of_ge (const_order (f x) x)) hneg
  · obtain ⟨p, q, hind, ⟨e, he, ep⟩, ⟨d, hd, dq⟩⟩ := hG.2
    exact ⟨p, q, hind, fun z => ep z ▸ hinv e he z, fun z => dq z ▸ hinv d hd z⟩

end OMATile

theorem OMA.solution : type_of% @OMA.S_mo_248482.main := by
  intro T hT _
  constructor
  · rintro ⟨f, hf, hn, hp, hm⟩
    exact OMATile.forward T hT f hf hn hp hm
  · rintro ⟨G, hG, hm⟩
    obtain ⟨f, hf, hn, hp, hi⟩ := OMATile.backward G hG
    refine ⟨f, hf, hn, hp, ?_⟩
    intro A hA B hB hne hc
    obtain ⟨e, he, heq⟩ := hm A hA B hB hne hc
    exact ⟨e, heq, fun z _ => (hi e he z).symm⟩
