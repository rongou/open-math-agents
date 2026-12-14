import OMAStatements.S_mo_315502

open Filter Set
open scoped Topology ContDiff
open OMA.S_mo_315502

/-
Crux

surface_in_real_five_chart {n : ℕ} {X Y : Set (ComplexSpace n)}
    (hzero : (0 : ComplexSpace n) ∈ X) (hXY : X ⊆ Y)
    (hacc : (0 : ComplexSpace n) ∈ closure (X \ {0}))
    (hclosed : ∃ C : Set (ComplexSpace n), IsClosed C ∧
      ∀ᶠ z in 𝓝 0, z ∈ X ↔ z ∈ C)
    (hreg : ∀ᶠ z in 𝓝 (0 : ComplexSpace n), z ∈ X → z ≠ 0 → ComplexSurfaceAt X z)
    (c : SubmanifoldChart ℝ ∞ 5 Y 0) :
    ComplexSurfaceAt X 0
-/

private theorem derivative_of_chart_inverse
    {𝕜 E : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {r : ℕ∞ω} (hr : r ≠ 0) {d : ℕ} {S : Set E}
    {p : E} (c : SubmanifoldChart 𝕜 r d S p) {z : E}
    (hz : z ∈ c.coordinates.target) :
    Function.Injective (fderiv 𝕜 c.coordinates.symm z) := by
  have hx := c.coordinates.map_target hz
  have h₁ := ((c.smooth_coordinates.contDiffAt
    (c.coordinates.open_source.mem_nhds hx)).differentiableAt hr).hasFDerivAt
  have h₂ := ((c.smooth_inverse.contDiffAt
    (c.coordinates.open_target.mem_nhds hz)).differentiableAt hr).hasFDerivAt
  have hi : (c.coordinates ∘ c.coordinates.symm) =ᶠ[𝓝 z] id :=
    c.coordinates.eventually_right_inverse hz
  have he := (h₁.comp z h₂).congr_of_eventuallyEq hi.symm
  have hleft : fderiv 𝕜 c.coordinates (c.coordinates.symm z) ∘SL
      fderiv 𝕜 c.coordinates.symm z = ContinuousLinearMap.id 𝕜 E :=
    he.unique (ContinuousLinearMap.id 𝕜 E).hasFDerivAt
  intro a b hab
  change (ContinuousLinearMap.id 𝕜 E) a = (ContinuousLinearMap.id 𝕜 E) b
  rw [← hleft]
  exact congrArg (fderiv 𝕜 c.coordinates (c.coordinates.symm z)) hab


private theorem dual_eq_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} (hx : x ≠ 0) : ∃ l : E →L[ℂ] ℂ, l x = 1 := by
  obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hx
  exact ⟨(l x)⁻¹ • l, by simp [hl]⟩

private theorem exists_complex_functional {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] E) (hA : Function.Injective A) (hd : 1 < Module.finrank ℝ V) :
    ∃ l : E →L[ℂ] ℂ, Function.Surjective (fun x : V => l (A x)) := by
  obtain ⟨a, ha⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℝ V)
  have hs : (ℝ ∙ a : Submodule ℝ V) ≠ ⊤ := by
    intro he
    have he' : Module.finrank ℝ (ℝ ∙ a : Submodule ℝ V) = 1 := finrank_span_singleton ha
    rw [he, finrank_top] at he'
    omega
  obtain ⟨b, hb⟩ : ∃ b : V, b ∉ (ℝ ∙ a : Submodule ℝ V) := by
    by_contra! hh
    exact hs (eq_top_iff.mpr fun b _ => hh b)
  obtain ⟨l, hl⟩ := dual_eq_one (show A a ≠ 0 by
    intro he
    exact ha (hA (he.trans A.map_zero.symm)))
  let b' := b - (l (A b)).re • a
  have hb' : b' ≠ 0 := by
    intro hh
    apply hb
    exact Submodule.mem_span_singleton.mpr ⟨_, (sub_eq_zero.mp hh).symm⟩
  have hb're : (l (A b')).re = 0 := by
    simp [b', hl, Complex.real_smul]
  have htwo (m : E →L[ℂ] ℂ) (hm : m (A a) = 1)
      (hbim : (m (A b')).im ≠ 0) (hbre : (m (A b')).re = 0) :
      Function.Surjective (fun x : V => m (A x)) := by
    intro z
    refine ⟨z.re • a + (z.im / (m (A b')).im) • b', ?_⟩
    apply Complex.ext
    · simp [hm, Complex.real_smul, hbre]
    · simp [hm, Complex.real_smul, hbim]
  by_cases hi : (l (A b')).im = 0
  · have hb'zero : l (A b') = 0 := Complex.ext hb're hi
    obtain ⟨m, hm⟩ := dual_eq_one (show A b' ≠ 0 by
      intro he
      exact hb' (hA (he.trans A.map_zero.symm)))
    let q : E →L[ℂ] ℂ := l + Complex.I • (m - m (A a) • l)
    have hqa : q (A a) = 1 := by simp [q, hl]
    have hqb : q (A b') = Complex.I := by simp [q, hb'zero, hm]
    exact ⟨q, htwo q hqa (by simp [hqb]) (by simp [hqb])⟩
  · exact ⟨l, htwo l hl hi hb're⟩

private theorem projection_for_five_plane {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (A : (Fin 5 → ℝ) →L[ℝ] E) (hA : Function.Injective A) :
    ∃ (P : E →L[ℂ] (ℂ × ℂ)) (l : E →L[ℂ] ℂ),
      Function.Injective fun x => (P (A x), (l (A x)).re) := by
  classical
  obtain ⟨p, hp⟩ := exists_complex_functional A.toLinearMap hA (by simp)
  let q : (Fin 5 → ℝ) →ₗ[ℝ] ℂ := (p.restrictScalars ℝ).toLinearMap.comp A.toLinearMap
  have hq : Function.Surjective q := hp
  have hqker : Module.finrank ℝ q.ker = 3 := by
    have hd := q.finrank_range_add_finrank_ker
    have htop : q.range = ⊤ := LinearMap.range_eq_top.mpr hq
    rw [htop, finrank_top, Complex.finrank_real_complex] at hd
    simp at hd
    omega
  obtain ⟨p', hp'⟩ := exists_complex_functional (A.toLinearMap.comp q.ker.subtype)
    (hA.comp Subtype.val_injective) (by omega)
  let P := p.prod p'
  let Q := (P.restrictScalars ℝ).toLinearMap.comp A.toLinearMap
  have hQ : Function.Surjective Q := by
    intro z
    obtain ⟨x, hx⟩ := hp z.1
    obtain ⟨y, hy⟩ := hp' (z.2 - p' (A x))
    have hy0 : p (A y) = 0 := y.property
    refine ⟨x + y, Prod.ext ?_ ?_⟩
    · change p (A (x + (y : Fin 5 → ℝ))) = z.1
      simpa [map_add, hx, hy0]
    · change p' (A (x + (y : Fin 5 → ℝ))) = z.2
      change p' (A (y : Fin 5 → ℝ)) = _ at hy
      simp [map_add, hy]
  have hdim : Module.finrank ℝ Q.ker = 1 := by
    have hd := Q.finrank_range_add_finrank_ker
    have htop : Q.range = ⊤ := LinearMap.range_eq_top.mpr hQ
    rw [htop, finrank_top, Module.finrank_prod, Complex.finrank_real_complex] at hd
    simp at hd
    omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℝ Q.ker by omega)
  have hv' : (v : Fin 5 → ℝ) ≠ 0 := fun h => hv (Subtype.ext h)
  obtain ⟨l, hl⟩ := dual_eq_one (show A v ≠ 0 by
    intro he
    exact hv' (hA (he.trans A.map_zero.symm)))
  refine ⟨P, l, ?_⟩
  let H := ((P.restrictScalars ℝ).prod (Complex.reCLM.comp (l.restrictScalars ℝ))).comp A
  change Function.Injective H
  apply (LinearMap.ker_eq_bot (f := H.toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hxQ : x ∈ Q.ker := congrArg Prod.fst hx
  have hxL : (l (A x)).re = 0 := congrArg Prod.snd hx
  have hspan : (ℝ ∙ (v : Fin 5 → ℝ) : Submodule ℝ (Fin 5 → ℝ)) = Q.ker :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr v.property)
      (by rw [hdim, finrank_span_singleton hv'])
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hxQ)
  rw [← ha, map_smul] at hxL
  change ((l.restrictScalars ℝ) (a • A v)).re = 0 at hxL
  rw [map_smul] at hxL
  change (a • l (A v)).re = 0 at hxL
  rw [hl] at hxL
  have ha0 : a = 0 := by simpa [Complex.real_smul] using hxL
  rw [← ha, ha0, zero_smul]



private noncomputable def chartParam {𝕜 E : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {r : ℕ∞ω} {d : ℕ} {S : Set E}
    {p : E} (c : SubmanifoldChart 𝕜 r d S p) : (Fin d → 𝕜) → E :=
  c.coordinates.symm ∘ c.plane

private theorem chartParam_zero {𝕜 E : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {r : ℕ∞ω} {d : ℕ} {S : Set E}
    {p : E} (c : SubmanifoldChart 𝕜 r d S p) :
    chartParam c 0 = p := by
  simpa [chartParam, c.point_at_zero] using c.coordinates.left_inv c.point_in_source

private theorem chartParam_target {𝕜 E : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {r : ℕ∞ω} {d : ℕ} {S : Set E}
    {p : E} (c : SubmanifoldChart 𝕜 r d S p) :
    (0 : E) ∈ c.coordinates.target := by
  rw [← c.point_at_zero]
  exact c.coordinates.map_source c.point_in_source

private theorem chartParam_contDiffAt {𝕜 E : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {r : ℕ∞ω} {d : ℕ} {S : Set E}
    {p : E} (c : SubmanifoldChart 𝕜 r d S p) :
    ContDiffAt 𝕜 r (chartParam c) 0 := by
  have hh := c.smooth_inverse.contDiffAt
    (c.coordinates.open_target.mem_nhds (chartParam_target c))
  exact (show ContDiffAt 𝕜 r c.coordinates.symm (c.plane 0) by simpa using hh).comp
    0 c.plane.contDiff.contDiffAt

private theorem chartParam_eventually_mem {𝕜 E : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {r : ℕ∞ω} {d : ℕ} {S : Set E}
    {p : E} (c : SubmanifoldChart 𝕜 r d S p) :
    ∀ᶠ u in 𝓝 (0 : Fin d → 𝕜), chartParam c u ∈ S := by
  have hh : ∀ᶠ u in 𝓝 (0 : Fin d → 𝕜), c.plane u ∈ c.coordinates.target := by
    have ht : (c.plane 0) ∈ c.coordinates.target := by simpa using chartParam_target c
    exact c.plane.continuous.continuousAt.eventually (c.coordinates.open_target.mem_nhds ht)
  filter_upwards [hh] with u hu
  have h := (c.flatten _ (c.coordinates.map_target hu)).2
  exact h ⟨u, (c.coordinates.right_inv hu).symm⟩

private theorem chartParam_hasFDerivAt {𝕜 E : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {r : ℕ∞ω} (hr : r ≠ 0)
    {d : ℕ} {S : Set E} {p : E} (c : SubmanifoldChart 𝕜 r d S p) :
    HasFDerivAt (chartParam c) (fderiv 𝕜 c.coordinates.symm 0 ∘SL c.plane) 0 := by
  have hh := ((c.smooth_inverse.contDiffAt
    (c.coordinates.open_target.mem_nhds (chartParam_target c))).differentiableAt hr).hasFDerivAt
  have hh' : HasFDerivAt c.coordinates.symm (fderiv 𝕜 c.coordinates.symm 0)
      (c.plane 0) := by simpa only [map_zero] using hh
  exact hh'.comp 0 c.plane.hasFDerivAt

private theorem chartParam_eventually_left {𝕜 E : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {r : ℕ∞ω}
    {d : ℕ} {S : Set E} {p : E} (c : SubmanifoldChart 𝕜 r d S p)
    (L : E →L[𝕜] (Fin d → 𝕜)) (hL : Function.LeftInverse L c.plane) :
    ∀ᶠ x in 𝓝 p, x ∈ S → chartParam c (L (c.coordinates x)) = x := by
  filter_upwards [c.coordinates.open_source.mem_nhds c.point_in_source] with x hx hxS
  obtain ⟨u, hu⟩ := (c.flatten x hx).1 hxS
  have hlu : L (c.plane u) = u := hL u
  simp only [chartParam, Function.comp_apply, ← hu, hlu]
  rw [hu, c.coordinates.left_inv hx]

private theorem projected_chart_section {𝕜 E B : Type} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [FiniteDimensional 𝕜 B] [CompleteSpace B]
    {r : ℕ∞ω} (hr : r ≠ 0) {d : ℕ} {S : Set E} {p : E}
    (c : SubmanifoldChart 𝕜 r d S p) (P : E →L[𝕜] B)
    (hd : Module.finrank 𝕜 B = d)
    (hi : Function.Injective (P ∘SL fderiv 𝕜 c.coordinates.symm 0 ∘SL c.plane)) :
    ∃ g : B → E, g (P p) = p ∧ ContDiffAt 𝕜 r g (P p) ∧
      (∀ᶠ x in 𝓝 p, x ∈ S → g (P x) = x) ∧
      ∀ᶠ z in 𝓝 (P p), g z ∈ S ∧ P (g z) = z := by
  let D := P ∘SL fderiv 𝕜 c.coordinates.symm 0 ∘SL c.plane
  have hs : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simpa using hd.symm)).mp hi
  let e := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  let f := P ∘ chartParam c
  have hf : ContDiffAt 𝕜 r f 0 := P.contDiff.contDiffAt.comp 0 (chartParam_contDiffAt c)
  have hd' : HasFDerivAt f (e : (Fin d → 𝕜) →L[𝕜] B) 0 :=
    P.hasFDerivAt.comp 0 (chartParam_hasFDerivAt hr c)
  let i := hf.toOpenPartialHomeomorph f hd' hr
  have hsource : 0 ∈ i.source := hf.mem_toOpenPartialHomeomorph_source hd' hr
  have htarget : P p ∈ i.target := by
    simpa [i, f, chartParam_zero] using i.map_source hsource
  have hvalue : i.symm (P p) = 0 := by
    simpa [i, f, chartParam_zero] using i.left_inv hsource
  have hcont : ContDiffAt 𝕜 r i.symm (P p) := by
    have ht := hf.to_localInverse hd' hr
    have hf₀ : f 0 = P p := by simp [f, chartParam_zero]
    rw [hf₀] at ht
    exact ht
  let g := chartParam c ∘ i.symm
  refine ⟨g, by simp [g, hvalue, chartParam_zero], ?_, ?_, ?_⟩
  · have ht : ContDiffAt 𝕜 r (chartParam c) (i.symm (P p)) :=
      hvalue.symm ▸ chartParam_contDiffAt c
    exact ht.comp _ hcont
  · obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
      c.plane_injective
    have hlcont : ContinuousAt (fun x => L (c.coordinates x)) p :=
      L.continuous.continuousAt.comp (c.coordinates.continuousAt c.point_in_source)
    have hlzero : L (c.coordinates p) = 0 := by rw [c.point_at_zero, map_zero]
    have hLp : L (c.coordinates p) ∈ i.source := by simpa [hlzero] using hsource
    have hloc : ∀ᶠ x in 𝓝 p, L (c.coordinates x) ∈ i.source :=
      hlcont.eventually (i.open_source.mem_nhds hLp)
    filter_upwards [chartParam_eventually_left c L hL, hloc] with x hx hix hxS
    have he := hx hxS
    have hef : i (L (c.coordinates x)) = P x := congrArg P he
    simpa [g, ← hef, i.left_inv hix] using he
  · have hh : ∀ᶠ z in 𝓝 (P p), chartParam c (i.symm z) ∈ S :=
      hcont.continuousAt.eventually (hvalue.symm ▸ chartParam_eventually_mem c)
    filter_upwards [hh, i.open_target.mem_nhds htarget] with z hz ht
    exact ⟨hz, i.right_inv ht⟩

private theorem chart_derivative_factor {n : ℕ} {X Y : Set (ComplexSpace n)}
    {p : ComplexSpace n} (c : SubmanifoldChart ℝ ∞ 5 Y 0)
    (d : SubmanifoldChart ℂ ω 2 X p) (hp : p ∈ c.coordinates.source) (hXY : X ⊆ Y) :
    ∃ D : (Fin 2 → ℂ) →L[ℝ] (Fin 5 → ℝ),
      (fderiv ℂ d.coordinates.symm 0 ∘SL d.plane).restrictScalars ℝ =
      (fderiv ℝ c.coordinates.symm (c.coordinates p) ∘SL c.plane) ∘SL D := by
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    c.plane_injective
  let b := chartParam d
  let η := fun u => L (c.coordinates (b u))
  have hb := (chartParam_hasFDerivAt (by simp : (ω : ℕ∞ω) ≠ 0) d).restrictScalars ℝ
  have hc := ((c.smooth_coordinates.contDiffAt
    (c.coordinates.open_source.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  rw [← chartParam_zero d] at hc
  have hη : DifferentiableAt ℝ η 0 :=
    (L.hasFDerivAt.comp 0 (hc.comp 0 hb)).differentiableAt
  have heq : ∀ᶠ u in 𝓝 (0 : Fin 2 → ℂ), c.plane (η u) = c.coordinates (b u) := by
    have hp' : b 0 ∈ c.coordinates.source := by simpa [b, chartParam_zero] using hp
    filter_upwards [chartParam_eventually_mem d,
      hb.continuousAt.eventually (c.coordinates.open_source.mem_nhds hp')] with u hu hbu
    obtain ⟨v, hv⟩ := (c.flatten _ hbu).1 (hXY hu)
    have hlv : L (c.plane v) = v := hL v
    change c.plane (L (c.coordinates (chartParam d u))) = c.coordinates (chartParam d u)
    rw [← hv, hlv]
  have hf : (fun u => c.coordinates.symm (c.plane (η u))) =ᶠ[𝓝 0] b := by
    have hp' : b 0 ∈ c.coordinates.source := by simpa [b, chartParam_zero] using hp
    filter_upwards [heq, hb.continuousAt.eventually
      (c.coordinates.open_source.mem_nhds hp')] with u hu hbu
    exact hu ▸ c.coordinates.left_inv hbu
  have hη0 : c.plane (η 0) = c.coordinates p := by
    simpa [b, chartParam_zero] using heq.self_of_nhds
  have hcinv := ((c.smooth_inverse.contDiffAt
    (c.coordinates.open_target.mem_nhds (c.coordinates.map_source hp))).differentiableAt
      (by simp)).hasFDerivAt
  rw [← hη0] at hcinv
  refine ⟨fderiv ℝ η 0, hb.unique ?_⟩
  simpa only [ContinuousLinearMap.comp_assoc, hη0] using
    (hcinv.comp 0 (c.plane.hasFDerivAt.comp 0 hη.hasFDerivAt)).congr_of_eventuallyEq hf.symm


/- The real chart provides a complex projection and one real height. The pair
is injective near the origin, and the projection is invertible on each smooth
complex tangent space. -/
private theorem real_height_projection {n : ℕ} {X Y : Set (ComplexSpace n)}
    (hXY : X ⊆ Y)
    (hreg : ∀ᶠ z in 𝓝 (0 : ComplexSpace n), z ∈ X → z ≠ 0 → ComplexSurfaceAt X z)
    (c : SubmanifoldChart ℝ ∞ 5 Y 0) :
    ∃ (P : ComplexSpace n →L[ℂ] (ℂ × ℂ)) (l : ComplexSpace n →L[ℂ] ℂ)
      (O : Set (ComplexSpace n)), IsOpen O ∧ 0 ∈ O ∧
      InjOn (fun x => (P x, (l x).re)) (X ∩ O) ∧
      ∀ x ∈ X ∩ O, x ≠ 0 → ∃ g : (ℂ × ℂ) → ComplexSpace n,
        g (P x) = x ∧ ContDiffAt ℂ ω g (P x) ∧
        (∀ᶠ y in 𝓝 x, y ∈ X → g (P y) = y) ∧
        ∀ᶠ z in 𝓝 (P x), g z ∈ X ∧ P (g z) = z := by
  let A := fun p => fderiv ℝ c.coordinates.symm (c.coordinates p) ∘SL c.plane
  have ha0 : A 0 = fderiv ℝ c.coordinates.symm 0 ∘SL c.plane := by
    simp only [A, c.point_at_zero]
  have hA0 : Function.Injective (A 0) := by
    rw [ha0]
    exact (derivative_of_chart_inverse (by simp) c (chartParam_target c)).comp
      c.plane_injective
  obtain ⟨P, l, hinj⟩ := projection_for_five_plane (A 0) hA0
  let H := (P.restrictScalars ℝ).prod (Complex.reCLM.comp (l.restrictScalars ℝ))
  have hH : Function.Injective (H ∘SL A 0) := hinj
  have hs : ContinuousOn (fun p => fderiv ℝ c.coordinates.symm (c.coordinates p))
      c.coordinates.source :=
    (c.smooth_inverse.continuousOn_fderiv_of_isOpen c.coordinates.open_target
      (by simp)).comp c.coordinates.continuousOn
      (fun _ hx => c.coordinates.map_source hx)
  have hD : ContinuousAt (fun p => H ∘SL A p) (0 : ComplexSpace n) := by
    have hc := hs.continuousAt (c.coordinates.open_source.mem_nhds c.point_in_source)
    dsimp only [A]
    fun_prop
  have hinj' : ∀ᶠ p in 𝓝 (0 : ComplexSpace n), Function.Injective (H ∘SL A p) :=
    hD.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hH)
  obtain ⟨j, _, _, hj, _⟩ := projected_chart_section (by simp) c H
    (by simp [Module.finrank_prod, Complex.finrank_real_complex]) (by simpa [ha0] using hH)
  have hh : ∀ᶠ x in 𝓝 (0 : ComplexSpace n), x ∈ c.coordinates.source ∧
      (x ∈ Y → j (H x) = x) ∧ Function.Injective (H ∘SL A x) ∧
      (x ∈ X → x ≠ 0 → ComplexSurfaceAt X x) := by
    filter_upwards [c.coordinates.open_source.mem_nhds c.point_in_source, hj, hinj', hreg]
      with p hp hJ hI hR
    exact ⟨hp, hJ, hI, hR⟩
  obtain ⟨O, hsub, hopen, hmem⟩ := mem_nhds_iff.mp hh
  refine ⟨P, l, O, hopen, hmem, ?_, ?_⟩
  · intro x hx y hy he
    rw [← (hsub hx.2).2.1 (hXY hx.1), ← (hsub hy.2).2.1 (hXY hy.1)]
    exact congrArg j he
  · intro p hp hpne
    obtain ⟨hps, _, hpI, hpR⟩ := hsub hp.2
    obtain ⟨d⟩ := hpR hp.1 hpne
    let B := fderiv ℂ d.coordinates.symm 0 ∘SL d.plane
    obtain ⟨D, hD⟩ := chart_derivative_factor c d hps hXY
    have hFac (u : Fin 2 → ℂ) : B u = A p (D u) := DFunLike.congr_fun hD u
    have hBi : Function.Injective B :=
      (derivative_of_chart_inverse (by simp) d (chartParam_target d)).comp d.plane_injective
    have hPi : Function.Injective (P ∘SL B) := by
      apply (LinearMap.ker_eq_bot (f := (P ∘SL B).toLinearMap)).mp
      apply LinearMap.ker_eq_bot'.mpr
      intro u hu
      change P (B u) = 0 at hu
      let a := l (B u)
      let k := if a = 0 then 1 else Complex.I / a
      have hk : k ≠ 0 := by
        by_cases ha : a = 0
        · simp [k, ha]
        · simp [k, ha, Complex.I_ne_zero]
      have hrs : (k * a).re = 0 := by
        by_cases ha : a = 0
        · simp [ha]
        · simp [k, ha, div_mul_cancel₀]
      have hzero : (H ∘SL A p) (D (k • u)) = 0 := by
        change H (A p (D (k • u))) = 0
        rw [← hFac, map_smul]
        apply Prod.ext
        · change P (k • B u) = 0
          rw [map_smul, hu, smul_zero]
        · change (l (k • B u)).re = 0
          rw [map_smul]
          exact hrs
      have hd0 : D (k • u) = 0 := hpI (hzero.trans (map_zero _).symm)
      have hb0 : B (k • u) = 0 := by rw [hFac, hd0, map_zero]
      have hku : k • u = 0 := hBi (hb0.trans (map_zero _).symm)
      exact (smul_eq_zero.mp hku).resolve_left hk
    exact projected_chart_section (by simp) d P (by simp [Module.finrank_prod])
      (by simpa only [B] using hPi)

private theorem local_closed_zero_set {n : ℕ} {X : Set (ComplexSpace n)}
    (h : HolomorphicZeroSetAt X 0) :
    ∃ C : Set (ComplexSpace n), IsClosed C ∧ ∀ᶠ z in 𝓝 0, z ∈ X ↔ z ∈ C := by
  rcases h with ⟨k, f, ha, he⟩
  have hne : ∀ᶠ z in 𝓝 0, ∀ i, ContinuousAt (f i) z := by
    rw [Filter.eventually_all]
    intro i
    exact (ha i).eventually_analyticAt.mono fun z hz => hz.continuousAt
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hne
  have hcont (i : Fin k) : ContinuousOn (f i) (Metric.closedBall 0 (r / 2)) := by
    intro z hz
    exact (hb (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith)))
      i).continuousWithinAt
  refine ⟨Metric.closedBall 0 (r / 2) ∩
    ⋂ i, (Metric.closedBall 0 (r / 2) ∩ (f i) ⁻¹' {0}), ?_, ?_⟩
  · exact Metric.isClosed_closedBall.inter (isClosed_iInter fun i =>
      (hcont i).preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton)
  · filter_upwards [he, Metric.closedBall_mem_nhds (0 : ComplexSpace n)
      (show 0 < r / 2 by linarith)] with z hz hb'
    simpa [hb'] using hz

private def ProjectedFiber {A B : Type} (K : Set A) (P : A → B) (z : B) : Set A :=
  {x | x ∈ K ∧ P x = z}

private def LocalSection {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (K : Set A) (P : A → B) (x : A) (g : B → A) : Prop :=
  g (P x) = x ∧ ContinuousAt g (P x) ∧
    (∀ᶠ y in 𝓝 x, y ∈ K → g (P y) = y) ∧
    ∀ᶠ z in 𝓝 (P x), g z ∈ ProjectedFiber K P z

private theorem compact_fiber {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space B] {K : Set A} (hK : IsCompact K) {P : A → B} (hP : Continuous P) (z : B) :
    IsCompact (ProjectedFiber K P z) :=
  hK.inter_right (isClosed_singleton.preimage hP)

private theorem compact_finite_of_isolated {A : Type} [TopologicalSpace A]
    {K : Set A} (hK : IsCompact K) (hs : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ K → y = x) :
    K.Finite := by
  apply hK.finite
  rw [isDiscrete_iff_nhdsWithin]
  intro x hx
  refine (le_pure_iff.mpr ?_).antisymm (pure_le_nhdsWithin hx)
  exact eventually_nhdsWithin_iff.mpr (hs x hx)

private theorem fiber_finite {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space B] {K : Set A} (hK : IsCompact K) {P : A → B} (hP : Continuous P)
    {z : B} (hs : ∀ x ∈ ProjectedFiber K P z, ∃ g, LocalSection K P x g) :
    (ProjectedFiber K P z).Finite := by
  apply compact_finite_of_isolated (compact_fiber hK hP z)
  intro x hx
  obtain ⟨g, hg, _, hloc, _⟩ := hs x hx
  filter_upwards [hloc] with y hy hy'
  exact (hy hy'.1).symm.trans ((congrArg g (hy'.2.trans hx.2.symm)).trans hg)

private theorem nearby_fiber_subset {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space B] {K O : Set A} (hK : IsCompact K) {P : A → B} (hP : Continuous P)
    (hO : IsOpen O) {z : B} (hsubset : ProjectedFiber K P z ⊆ O) :
    ∀ᶠ w in 𝓝 z, ProjectedFiber K P w ⊆ O := by
  have hc : IsClosed (P '' (K \ O)) := ((hK.diff hO).image hP).isClosed
  have hz : z ∉ P '' (K \ O) := by
    rintro ⟨x, hx, rfl⟩
    exact hx.2 (hsubset ⟨hx.1, rfl⟩)
  filter_upwards [hc.isOpen_compl.mem_nhds hz] with w hw x hx
  by_contra hn
  exact hw ⟨x, ⟨hx.1, hn⟩, hx.2⟩

private theorem sections_persist_injective {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] {K T : Set A} (hf : T.Finite) {P : A → B} {z : B}
    (hT : T ⊆ ProjectedFiber K P z) {g : T → B → A}
    (hg : ∀ x : T, LocalSection K P x (g x)) :
    ∀ᶠ w in 𝓝 z, Function.Injective (fun x : T => g x w) ∧
      ∀ x : T, g x w ∈ ProjectedFiber K P w := by
  letI : Finite T := hf.to_subtype
  have hall : ∀ᶠ w in 𝓝 z, ∀ x : T, g x w ∈ ProjectedFiber K P w := by
    rw [Filter.eventually_all]
    intro x
    simpa only [(hT x.property).2] using (hg x).2.2.2
  have hinj : ∀ᶠ w in 𝓝 z, ∀ x y : T, x ≠ y → g x w ≠ g y w := by
    rw [Filter.eventually_all]
    intro x
    rw [Filter.eventually_all]
    intro y
    by_cases h : x = y
    · simp [h]
    · have hx : g x z = x := by simpa only [(hT x.property).2] using (hg x).1
      have hy : g y z = y := by simpa only [(hT y.property).2] using (hg y).1
      have hcx : ContinuousAt (g x) z := by simpa only [(hT x.property).2] using (hg x).2.1
      have hcy : ContinuousAt (g y) z := by simpa only [(hT y.property).2] using (hg y).2.1
      have hxy : g x z ≠ g y z := by rw [hx, hy]; exact fun he => h (Subtype.ext he)
      have hp : ContinuousAt (fun w => (g x w, g y w)) z := hcx.prodMk hcy
      have hh : (g x z, g y z) ∈ {p : A × A | p.1 ≠ p.2} := hxy
      have ho : IsOpen {p : A × A | p.1 ≠ p.2} :=
        (isClosed_eq continuous_fst continuous_snd).isOpen_compl
      exact (hp.eventually (ho.mem_nhds hh)).mono fun w hw _ => hw
  filter_upwards [hinj, hall] with w hw hw'
  exact ⟨fun x y he => not_ne_iff.mp (fun hn => hw x y hn he), hw'⟩

private theorem sections_exhaust_fiber {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] [T2Space A] [T2Space B]
    {K : Set A} (hK : IsCompact K) {P : A → B} (hP : Continuous P)
    {z : B} {g : ProjectedFiber K P z → B → A}
    (hg : ∀ x : ProjectedFiber K P z, LocalSection K P x (g x)) :
    ∀ᶠ w in 𝓝 z, ∀ y ∈ ProjectedFiber K P w, ∃ x : ProjectedFiber K P z, g x w = y := by
  let T := ProjectedFiber K P z
  have hO (x : T) : ∃ O : Set A, IsOpen O ∧ (x : A) ∈ O ∧
      ∀ y ∈ O, y ∈ K → g x (P y) = y := by
    obtain ⟨O, hsub, hopen, hx⟩ := mem_nhds_iff.mp (hg x).2.2.1
    exact ⟨O, hopen, hx, fun y hy => hsub hy⟩
  choose O hOpen hmem hsection using hO
  have hcover : T ⊆ ⋃ x : T, O x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  filter_upwards [nearby_fiber_subset hK hP (isOpen_iUnion hOpen) hcover] with w hw y hy
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hw hy)
  exact ⟨x, (congrArg (g x) hy.2).symm.trans (hsection x y hx hy.1)⟩

private theorem fiber_card_locally_constant {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] [T2Space A] [T2Space B]
    {K : Set A} (hK : IsCompact K) {P : A → B} (hP : Continuous P)
    {z : B} (hs : ∀ x ∈ ProjectedFiber K P z, ∃ g, LocalSection K P x g) :
    ∀ᶠ w in 𝓝 z, (ProjectedFiber K P w).ncard = (ProjectedFiber K P z).ncard := by
  classical
  let T := ProjectedFiber K P z
  have hT : T.Finite := fiber_finite hK hP hs
  choose g hg using fun x : T => hs x x.property
  filter_upwards [sections_exhaust_fiber hK hP hg,
    sections_persist_injective hT Subset.rfl hg] with w hs' hw
  let f : T → ProjectedFiber K P w := fun x => ⟨g x w, hw.2 x⟩
  have hi : Function.Injective f := fun x y he => hw.1 (congrArg Subtype.val he)
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := hs' y y.property
    exact ⟨x, Subtype.ext hx⟩
  simpa only [Nat.card_coe_set_eq] using Nat.card_congr (Equiv.ofBijective f ⟨hi, hsurj⟩).symm
private theorem punctured_base_preconnected {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball (0 : ℂ × ℂ) r \ {0}) := by
  let e := OpenPartialHomeomorph.univUnitBall (E := ℂ × ℂ)
  have he : e.source = univ := rfl
  have ht : e.target = Metric.ball 0 1 := rfl
  have hzero : e 0 = 0 := OpenPartialHomeomorph.univUnitBall_apply_zero
  have hc : Continuous e := by simpa [he, continuousOn_univ] using e.continuousOn
  have h1 : 1 < Module.rank ℝ (ℂ × ℂ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_prod, Complex.finrank_real_complex]
    norm_num
  let f := fun x : ℂ × ℂ => r • e x
  have hf : Continuous f := hc.const_smul r
  have hi : f '' ({0}ᶜ : Set (ℂ × ℂ)) = Metric.ball 0 r \ {0} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxe : e x ∈ Metric.ball 0 1 := ht ▸ e.map_source (he ▸ mem_univ x)
      have hn : ‖e x‖ < 1 := by simpa using hxe
      have hne : e x ≠ 0 := by
        intro hh
        have hEq : e x = e 0 := hh.trans hzero.symm
        exact hx (e.injOn (he ▸ mem_univ x) (he ▸ mem_univ 0) hEq)
      refine ⟨?_, ?_⟩
      · simpa [f, norm_smul, abs_of_pos hr] using (mul_lt_mul_of_pos_left hn hr)
      · exact smul_ne_zero hr.ne' hne
    · intro hz
      have hn : ‖z‖ < r := by simpa using hz.1
      have hzr : r⁻¹ • z ∈ e.target := by
        rw [ht, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div]
        exact (div_lt_one hr).mpr hn
      refine ⟨e.symm (r⁻¹ • z), ?_, ?_⟩
      · intro hez
        have heq : e 0 = r⁻¹ • z := hez ▸ e.right_inv hzr
        exact (smul_ne_zero (inv_ne_zero hr.ne') hz.2) (heq.symm.trans hzero)
      · simp [f, e.right_inv hzr, smul_smul, hr.ne']
  rw [← hi]
  exact (isConnected_compl_singleton_of_one_lt_rank h1 0).isPreconnected.image _ hf.continuousOn

private theorem fiber_card_on_punctured_ball {A : Type} [TopologicalSpace A] [T2Space A]
    {K : Set A} (hK : IsCompact K) {P : A → ℂ × ℂ} (hP : Continuous P)
    {r : ℝ} (hr : 0 < r)
    (hs : ∀ z ∈ Metric.ball (0 : ℂ × ℂ) r \ {0},
      ∀ x ∈ ProjectedFiber K P z, ∃ g, LocalSection K P x g) :
    ∃ d : ℕ, ∀ z ∈ Metric.ball (0 : ℂ × ℂ) r \ {0},
      (ProjectedFiber K P z).ncard = d := by
  let U := Metric.ball (0 : ℂ × ℂ) r \ {0}
  let N := fun z => (ProjectedFiber K P z).ncard
  have hl : ContinuousOn N U := by
    intro z hz
    have he := fiber_card_locally_constant hK hP (hs z hz)
    exact continuousWithinAt_const.congr_of_eventuallyEq
      (he.filter_mono nhdsWithin_le_nhds) he.self_of_nhds
  have hsub := ((punctured_base_preconnected hr).image N hl).subsingleton
  have hx : (((r / 2 : ℝ) : ℂ), (0 : ℂ)) ∈ U := by
    constructor
    · change dist (((r / 2 : ℝ) : ℂ), (0 : ℂ)) 0 < r
      have hn : r / 2 < r := by linarith
      simpa [dist_zero_right, Prod.norm_def, abs_of_pos hr] using And.intro hn hr
    · intro hh
      have he : ((r / 2 : ℝ) : ℂ) = 0 := congrArg Prod.fst hh
      exact (show r / 2 ≠ 0 by linarith) (Complex.ofReal_eq_zero.mp he)
  exact ⟨_, fun z hz => hsub ⟨z, hz, rfl⟩ ⟨_, hx, rfl⟩⟩

private theorem exceptional_fiber_finite {A : Type} [TopologicalSpace A] [T2Space A]
    [Zero A] {K : Set A} {P : A → ℂ × ℂ}
    {r : ℝ} (hr : 0 < r) {d : ℕ}
    (hcard : ∀ z ∈ Metric.ball (0 : ℂ × ℂ) r \ {0},
      (ProjectedFiber K P z).ncard = d)
    (hfinite : ∀ z ∈ Metric.ball (0 : ℂ × ℂ) r \ {0}, (ProjectedFiber K P z).Finite)
    (hs : ∀ x ∈ ProjectedFiber K P 0, x ≠ 0 → ∃ g, LocalSection K P x g) :
    (ProjectedFiber K P 0 \ {0}).Finite := by
  classical
  by_contra hF
  have hiF : (ProjectedFiber K P 0 \ {0}).Infinite := hF
  obtain ⟨T, hT, hf, hcardT⟩ := hiF.exists_subset_ncard_eq (d + 1)
  choose g hg using fun x : T => hs x (hT x.property).1 (hT x.property).2
  have he := sections_persist_injective hf (fun _ hx => (hT hx).1) hg
  have he' : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), z ∈ Metric.ball 0 r ∧
      Function.Injective (fun x : T => g x z) ∧
      ∀ x : T, g x z ∈ ProjectedFiber K P z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) hr, he] with z hz h
    exact ⟨hz, h⟩
  obtain ⟨a, ha, hb⟩ := Metric.mem_nhds_iff.mp he'
  let z : ℂ × ℂ := (((a / 2 : ℝ) : ℂ), 0)
  have hza : z ∈ Metric.ball 0 a := by
    have han : a / 2 < a := by linarith
    simpa [z, Metric.mem_ball, dist_zero_right, Prod.norm_def, abs_of_pos ha] using And.intro han ha
  have hzne : z ≠ 0 := by
    intro hh
    have heq : ((a / 2 : ℝ) : ℂ) = 0 := congrArg Prod.fst hh
    exact (show a / 2 ≠ 0 by linarith) (Complex.ofReal_eq_zero.mp heq)
  obtain ⟨hz, hi, hm⟩ := hb hza
  have hz' : z ∈ Metric.ball 0 r \ {0} := ⟨hz, hzne⟩
  letI : Finite (ProjectedFiber K P z) := (hfinite z hz').to_subtype
  have hle := Nat.card_le_card_of_injective
    (fun x : T => (⟨g x z, hm x⟩ : ProjectedFiber K P z))
    (fun x y e => hi (congrArg Subtype.val e))
  simpa [Nat.card_coe_set_eq, hcardT, hcard z hz'] using hle

private theorem compact_projection_cut {n : ℕ} {X C : Set (ComplexSpace n)}
    {P : ComplexSpace n →L[ℂ] (ℂ × ℂ)} {r : ℝ} (hr : 0 < r)
    (hC : IsClosed C)
    (hagree : ∀ x ∈ Metric.closedBall 0 r, x ∈ X ↔ x ∈ C)
    (hint : ProjectedFiber (C ∩ Metric.closedBall 0 r) P 0 ⊆ Metric.ball 0 r)
    (hs : ∀ x ∈ X ∩ Metric.closedBall 0 r, x ≠ 0 → ∃ g : (ℂ × ℂ) → ComplexSpace n,
      g (P x) = x ∧ ContDiffAt ℂ ω g (P x) ∧
      (∀ᶠ y in 𝓝 x, y ∈ X → g (P y) = y) ∧
      ∀ᶠ z in 𝓝 (P x), g z ∈ X ∧ P (g z) = z) :
    ∃ δ > 0, ∀ z ∈ Metric.ball (0 : ℂ × ℂ) δ,
      ∀ x ∈ ProjectedFiber (C ∩ Metric.closedBall 0 r) P z, x ≠ 0 →
        ∃ g, LocalSection (C ∩ Metric.closedBall 0 r) P x g ∧ ContDiffAt ℂ ω g (P x) := by
  let K := C ∩ Metric.closedBall 0 r
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left hC
  obtain ⟨δ, hδ, hinner⟩ := Metric.mem_nhds_iff.mp
    (nearby_fiber_subset hK P.continuous Metric.isOpen_ball hint)
  refine ⟨δ, hδ, ?_⟩
  intro z hz x hx hx0
  obtain ⟨g, hg, hd, hl, hproj⟩ := hs x ⟨(hagree x hx.1.2).mpr hx.1.1, hx.1.2⟩ hx0
  have hball : x ∈ Metric.ball (0 : ComplexSpace n) r := hinner hz hx
  refine ⟨g, ⟨hg, hd.continuousAt, ?_, ?_⟩, hd⟩
  · filter_upwards [hl] with y hy hyK
    exact hy ((hagree y hyK.2).mpr hyK.1)
  · have hnear : ∀ᶠ w in 𝓝 (P x), g w ∈ Metric.ball (0 : ComplexSpace n) r :=
      hd.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hg.symm ▸ hball))
    filter_upwards [hnear, hproj] with w hw hp
    have hb := Metric.ball_subset_closedBall hw
    exact ⟨⟨(hagree _ hb).mp hp.1, hb⟩, hp.2⟩

private theorem choose_projection_cut {n : ℕ} {X C : Set (ComplexSpace n)}
    {P : ComplexSpace n →L[ℂ] (ℂ × ℂ)} {R : ℝ} (hR : 0 < R)
    (hC : IsClosed C)
    (hagree : ∀ x ∈ Metric.closedBall 0 R, x ∈ X ↔ x ∈ C)
    (hs : ∀ x ∈ X ∩ Metric.closedBall 0 R, x ≠ 0 → ∃ g : (ℂ × ℂ) → ComplexSpace n,
      g (P x) = x ∧ ∀ᶠ y in 𝓝 x, y ∈ X → g (P y) = y) :
    ∃ r ∈ Ioo (R / 3) (2 * R / 3),
      ProjectedFiber (C ∩ Metric.closedBall 0 r) P 0 ⊆ Metric.ball 0 r := by
  let A := ProjectedFiber (C ∩ (Metric.closedBall 0 (2 * R / 3) \
    Metric.ball 0 (R / 3))) P 0
  have ha : IsCompact A := compact_fiber
    (((isCompact_closedBall _ _).diff Metric.isOpen_ball).inter_left hC) P.continuous 0
  have hb {x : ComplexSpace n} (hx : x ∈ A) : x ∈ Metric.closedBall 0 R :=
    Metric.closedBall_subset_closedBall (by linarith) hx.1.2.1
  have hf : A.Finite := by
    apply compact_finite_of_isolated ha
    intro x hx
    have hx0 : x ≠ 0 := fun h => hx.1.2.2 (h ▸ Metric.mem_ball_self (by linarith))
    obtain ⟨g, hg, he⟩ := hs x ⟨(hagree x (hb hx)).mpr hx.1.1, hb hx⟩ hx0
    filter_upwards [he] with y hy hyA
    exact (hy ((hagree y (hb hyA)).mpr hyA.1.1)).symm.trans
      ((congrArg g (hyA.2.trans hx.2.symm)).trans hg)
  have hI : (Ioo (R / 3) (2 * R / 3)).Infinite := Ioo_infinite (by linarith)
  obtain ⟨r, hr, hnot⟩ := hI.exists_notMem_finite (hf.image norm)
  refine ⟨r, hr, ?_⟩
  intro x hx
  by_contra hn
  have hle : ‖x‖ ≤ r := by simpa using hx.1.2
  have hge : r ≤ ‖x‖ := by simpa using hn
  have hxa : x ∈ A := by
    refine ⟨⟨hx.1.1, ?_, ?_⟩, hx.2⟩
    · exact Metric.closedBall_subset_closedBall (le_of_lt hr.2) hx.1.2
    · simpa using not_lt_of_ge (hr.1.le.trans hge)
  exact hnot ⟨x, hxa, le_antisymm hle hge⟩

private theorem extremal_section {n : ℕ} {K : Set (ComplexSpace n)} (hK : IsCompact K)
    {P : ComplexSpace n →L[ℂ] (ℂ × ℂ)} {m : ComplexSpace n → ℝ} (hm : Continuous m)
    {r : ℝ} (hr : 0 < r)
    (hzero : ProjectedFiber K P 0 = {0})
    (hne : ∀ z ∈ Metric.ball 0 r, (ProjectedFiber K P z).Nonempty)
    (hinj : InjOn (fun x => (P x, m x)) K)
    (hs : ∀ z ∈ Metric.ball 0 r \ {0},
      ∀ x ∈ ProjectedFiber K P z, ∃ g, LocalSection K P x g ∧ ContDiffAt ℂ ω g z) :
    ∃ g : (ℂ × ℂ) → ComplexSpace n, g 0 = 0 ∧ ContinuousAt g 0 ∧
      (∀ z ∈ Metric.ball 0 r \ {0}, ContDiffAt ℂ ω g z) ∧
      ∀ z ∈ Metric.ball 0 r, g z ∈ ProjectedFiber K P z ∧
        ∀ x ∈ ProjectedFiber K P z, m (g z) ≤ m x := by
  classical
  let U := Metric.ball (0 : ℂ × ℂ) r
  let T := fun z => ProjectedFiber K P z
  have hmin : ∀ z : U, ∃ x ∈ T z, ∀ y ∈ T z, m x ≤ m y := by
    intro z
    exact (compact_fiber hK P.continuous z).exists_isMinOn (hne _ z.property) hm.continuousOn
  choose a ha hmin' using hmin
  let g := fun z => if hz : z ∈ U then a ⟨z, hz⟩ else 0
  have hg (z : ℂ × ℂ) (hz : z ∈ U) : g z ∈ T z ∧ ∀ y ∈ T z, m (g z) ≤ m y := by
    simpa only [g, dif_pos hz] using And.intro (ha ⟨z, hz⟩) (hmin' ⟨z, hz⟩)
  have h0 : g 0 = 0 := by
    have h := (hg 0 (Metric.mem_ball_self hr)).1
    simpa [T, hzero] using h
  refine ⟨g, h0, ?_, ?_, hg⟩
  · rw [ContinuousAt, h0]
    refine (Metric.nhds_basis_ball.tendsto_right_iff).mpr ?_
    intro ε hε
    have hh := nearby_fiber_subset hK P.continuous Metric.isOpen_ball
      (z := 0) (O := Metric.ball 0 ε) (by simpa [hzero] using hε)
    filter_upwards [hh, Metric.ball_mem_nhds (0 : ℂ × ℂ) hr] with z hz hz'
    exact hz (hg z hz').1
  · intro z hz
    have hfinite : (T z).Finite := fiber_finite hK P.continuous (fun x hx => by
      obtain ⟨f, hf, _⟩ := hs z hz x hx
      exact ⟨f, hf⟩)
    letI : Finite (T z) := hfinite.to_subtype
    choose f hf hdf using fun x : T z => hs z hz x x.property
    let x : T z := ⟨g z, (hg z hz.1).1⟩
    have hstrict : ∀ᶠ w in 𝓝 z, ∀ y : T z, x ≠ y → m (f x w) < m (f y w) := by
      rw [Filter.eventually_all]
      intro y
      by_cases he : x = y
      · simp [he]
      have hsx : f x z = x := by simpa only [x.property.2] using (hf x).1
      have hsy : f y z = y := by simpa only [y.property.2] using (hf y).1
      have hlt : m (x : ComplexSpace n) < m y := by
        refine lt_of_le_of_ne ((hg z hz.1).2 y y.property) ?_
        intro hh
        apply he
        exact Subtype.ext (hinj x.property.1 y.property.1
          (Prod.ext (x.property.2.trans y.property.2.symm) hh))
      have hcx := hm.continuousAt.comp (hdf x).continuousAt
      have hcy := hm.continuousAt.comp (hdf y).continuousAt
      exact (hcx.eventually_lt hcy (by simpa only [Function.comp_apply, hsx, hsy] using hlt)).mono fun _ hh _ => hh
    have heq : g =ᶠ[𝓝 z] f x := by
      filter_upwards [sections_exhaust_fiber hK P.continuous hf,
        sections_persist_injective hfinite Subset.rfl hf,
        hstrict, Metric.isOpen_ball.mem_nhds hz.1] with w hw hw' hs' hwu
      obtain ⟨y, hy⟩ := hw (g w) (hg w hwu).1
      by_contra hne'
      have hxy : x ≠ y := by
        intro he
        exact hne' (he ▸ hy.symm)
      exact (not_lt_of_ge ((hg w hwu).2 (f x w) (hw'.2 x))) (hy ▸ hs' y hxy)
    exact (hdf x).congr_of_eventuallyEq heq

private theorem ordered_sections_height_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g h : (ℂ × ℂ) → E} {l : E →L[ℂ] ℂ} {r : ℝ}
    (h0 : g 0 = h 0) (hg0 : ContinuousAt g 0) (hh0 : ContinuousAt h 0)
    (hg : ∀ z ∈ Metric.ball 0 r, z ≠ 0 → DifferentiableAt ℂ g z)
    (hh : ∀ z ∈ Metric.ball 0 r, z ≠ 0 → DifferentiableAt ℂ h z)
    (horder : ∀ z ∈ Metric.ball 0 r, (l (g z)).re ≤ (l (h z)).re) :
    ∀ z ∈ Metric.ball 0 r, (l (g z)).re = (l (h z)).re := by
  intro z hz
  by_cases hzne : z = 0
  · simp [hzne, h0]
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  have hzlt : ‖z‖ < r := by simpa using hz
  let R := r / ‖z‖
  have hR : 1 < R := (lt_div_iff₀ hzn).mpr (by simpa)
  let f := fun w : ℂ => (l (g (w • z) - h (w • z))).exp
  have hshift : ∀ w ∈ Metric.ball (0 : ℂ) R, w • z ∈ Metric.ball (0 : ℂ × ℂ) r := by
    intro w hw
    have hwl : ‖w‖ < r / ‖z‖ := by simpa [R] using hw
    simpa [norm_smul] using (lt_div_iff₀ hzn).mp hwl
  have hdiff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.ball_mem_nhds (0 : ℂ) (by linarith))).mp ⟨?_, ?_⟩
    · intro w hw
      have hscalar : w • z ≠ 0 := smul_ne_zero hw.2 hzne
      have hdg := hg (w • z) (hshift w hw.1) hscalar
      have hdh := hh (w • z) (hshift w hw.1) hscalar
      exact (show DifferentiableAt ℂ f w by
        dsimp only [f]
        fun_prop).differentiableWithinAt
    · have hg' : ContinuousAt g ((0 : ℂ) • z) := by simpa using hg0
      have hh' : ContinuousAt h ((0 : ℂ) • z) := by simpa using hh0
      dsimp only [f]
      fun_prop
  have hf0 : f 0 = 1 := by simp [f, h0]
  have hmax : IsMaxOn (norm ∘ f) (Metric.ball (0 : ℂ) R) 0 := by
    intro w hw
    have hor := horder (w • z) (hshift w hw)
    change ‖f w‖ ≤ ‖f 0‖
    rw [hf0, norm_one]
    simp only [f, Complex.norm_exp, map_sub, Complex.sub_re]
    exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr hor)
  have heq := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (Metric.isPreconnected_ball (x := (0 : ℂ))) Metric.isOpen_ball hdiff
    (Metric.mem_ball_self (show 0 < R by linarith)) hmax
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa using hR
  have hcalc := heq h1
  change ‖f 1‖ = ‖f 0‖ at hcalc
  rw [hf0, norm_one] at hcalc
  simp only [f, one_smul,
    Complex.norm_exp, map_sub, Complex.sub_re, Real.exp_eq_one_iff, sub_eq_zero] at hcalc
  exact hcalc

/- Compact cuts make the projection finite over a punctured ball. Its extremal
height sections agree by the maximum modulus principle applied along lines. -/
private theorem single_sheet_near_origin {n : ℕ} {X C O : Set (ComplexSpace n)}
    {P : ComplexSpace n →L[ℂ] (ℂ × ℂ)} {l : ComplexSpace n →L[ℂ] ℂ}
    (hzero : (0 : ComplexSpace n) ∈ X)
    (hacc : (0 : ComplexSpace n) ∈ closure (X \ {0}))
    (hC : IsClosed C) (hagree : ∀ᶠ x in 𝓝 (0 : ComplexSpace n), x ∈ X ↔ x ∈ C)
    (hO : IsOpen O) (h0O : 0 ∈ O)
    (hinj : InjOn (fun x => (P x, (l x).re)) (X ∩ O))
    (hs : ∀ x ∈ X ∩ O, x ≠ 0 → ∃ g : (ℂ × ℂ) → ComplexSpace n,
      g (P x) = x ∧ ContDiffAt ℂ ω g (P x) ∧
      (∀ᶠ y in 𝓝 x, y ∈ X → g (P y) = y) ∧
      ∀ᶠ z in 𝓝 (P x), g z ∈ X ∧ P (g z) = z) :
    ∃ (g : (ℂ × ℂ) → ComplexSpace n) (δ : ℝ), 0 < δ ∧ g 0 = 0 ∧ ContinuousAt g 0 ∧
      (∀ z ∈ Metric.ball 0 δ \ {0}, ContDiffAt ℂ ω g z) ∧
      (∀ z ∈ Metric.ball 0 δ, P (g z) = z) ∧
      ∀ᶠ x in 𝓝 (0 : ComplexSpace n), x ∈ X ↔ g (P x) = x := by
  classical
  have hneO : ∀ᶠ x in 𝓝 (0 : ComplexSpace n), x ∈ O := hO.mem_nhds h0O
  have hnear := hneO.and hagree
  obtain ⟨a, ha, ha'⟩ := Metric.mem_nhds_iff.mp hnear
  let R := a / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hRO {x : ComplexSpace n} (hx : x ∈ Metric.closedBall 0 R) :
      x ∈ O ∧ (x ∈ X ↔ x ∈ C) :=
    ha' (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by dsimp [R]; linarith)))
  obtain ⟨r, hr, hrint⟩ := choose_projection_cut (P := P) hR hC
    (fun _ hx => (hRO hx).2) (fun x hx hx0 => by
      obtain ⟨g, hg, _, hl, _⟩ := hs x ⟨hx.1, (hRO hx.2).1⟩ hx0
      exact ⟨g, hg, hl⟩)
  have hr0 : 0 < r := by linarith [hr.1]
  have hrR : r ≤ R := by linarith [hr.2]
  have hag {t : ℝ} (ht : t ≤ R) (x : ComplexSpace n) (hx : x ∈ Metric.closedBall 0 t) :
      x ∈ X ↔ x ∈ C := (hRO (Metric.closedBall_subset_closedBall ht hx)).2
  have hsec {t : ℝ} (ht : t ≤ R) (x : ComplexSpace n)
      (hx : x ∈ X ∩ Metric.closedBall 0 t) (hx0 : x ≠ 0) :=
    hs x ⟨hx.1, (hRO (Metric.closedBall_subset_closedBall ht hx.2)).1⟩ hx0
  obtain ⟨b, hb, hb'⟩ := compact_projection_cut hr0 hC (hag hrR) hrint (hsec hrR)
  let K := C ∩ Metric.closedBall (0 : ComplexSpace n) r
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left hC
  have hloc {z : ℂ × ℂ} (hz : z ∈ Metric.ball 0 b \ {0}) :
      ∀ x ∈ ProjectedFiber K P z, ∃ g, LocalSection K P x g := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hz.2 (hx.2.symm.trans (map_zero P))
    obtain ⟨g, hg, _⟩ := hb' z hz.1 x hx hx0
    exact ⟨g, hg⟩
  obtain ⟨d, hd⟩ := fiber_card_on_punctured_ball hK P.continuous hb (fun _ hz => hloc hz)
  have hf := exceptional_fiber_finite (P := P) (K := K) hb hd
    (fun _ hz => fiber_finite hK P.continuous (hloc hz))
    (fun x hx hx0 => by
      obtain ⟨g, hg, _⟩ := hb' 0 (Metric.mem_ball_self hb) x hx hx0
      exact ⟨g, hg⟩)
  have hc0 : (0 : ComplexSpace n) ∈ C := hagree.self_of_nhds.mp hzero
  have havoid : ∀ᶠ x in 𝓝 (0 : ComplexSpace n), x ∉ ProjectedFiber K P 0 \ {0} :=
    hf.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨s, hs0, hs'⟩ := Metric.mem_nhds_iff.mp havoid
  let t := min s r / 2
  have ht : 0 < t := div_pos (lt_min hs0 hr0) (by norm_num)
  have hts : t < s := by
    dsimp [t]
    have := min_le_left s r
    linarith
  have htr : t ≤ r := by
    dsimp [t]
    have := min_le_right s r
    linarith
  let L := C ∩ Metric.closedBall (0 : ComplexSpace n) t
  have hL : IsCompact L := (isCompact_closedBall _ _).inter_left hC
  have h1 : ProjectedFiber L P 0 = {0} := by
    ext x
    constructor
    · intro hx
      by_contra hn
      exact hs' (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx.1.2) hts))
        ⟨⟨⟨hx.1.1, Metric.closedBall_subset_closedBall htr hx.1.2⟩, hx.2⟩, hn⟩
    · rintro rfl
      exact ⟨⟨hc0, Metric.mem_closedBall_self ht.le⟩, map_zero P⟩
  have hti : ProjectedFiber L P 0 ⊆ Metric.ball 0 t := by simpa [h1] using ht
  obtain ⟨δ, hδ, hd'⟩ := compact_projection_cut ht hC (hag (htr.trans hrR)) hti
    (hsec (htr.trans hrR))
  let B := Metric.ball (0 : ℂ × ℂ) δ
  have hsect (z : ℂ × ℂ) (hz : z ∈ B \ {0}) (x : ComplexSpace n)
      (hx : x ∈ ProjectedFiber L P z) :
      ∃ f, LocalSection L P x f ∧ ContDiffAt ℂ ω f z := by
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hz.2 (hx.2.symm.trans (map_zero P))
    obtain ⟨f, hf, hd⟩ := hd' z hz.1 x hx hx0
    exact ⟨f, hf, hx.2 ▸ hd⟩
  have hsect' (z : ℂ × ℂ) (hz : z ∈ B \ {0}) :
      ∀ x ∈ ProjectedFiber L P z, ∃ f, LocalSection L P x f := fun x hx => by
    obtain ⟨f, hf, _⟩ := hsect z hz x hx
    exact ⟨f, hf⟩
  obtain ⟨D, hD⟩ := fiber_card_on_punctured_ball hL P.continuous hδ hsect'
  have hbase : (0 : ComplexSpace n) ∈ Metric.ball 0 t ∩ P ⁻¹' B :=
    ⟨Metric.mem_ball_self ht, by change P 0 ∈ B; simpa [B] using hδ⟩
  obtain ⟨⟨x, hx⟩, hxb⟩ := mem_closure_iff_nhds'.mp hacc _
    ((Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage P.continuous)).mem_nhds hbase)
  have hxL : x ∈ L := ⟨(hag (htr.trans hrR) _ (Metric.ball_subset_closedBall hxb.1)).mp hx.1,
    Metric.ball_subset_closedBall hxb.1⟩
  have hxB : P x ∈ B \ {0} := ⟨hxb.2, fun hz => hx.2 (by
    have hh := (show x ∈ ProjectedFiber L P 0 from ⟨hxL, hz⟩)
    simpa [h1] using hh)⟩
  have hDpos : 0 < D := by
    have hxf : x ∈ ProjectedFiber L P (P x) := ⟨hxL, rfl⟩
    rw [← hD (P x) hxB]
    exact (ncard_pos (fiber_finite hL P.continuous (hsect' (P x) hxB))).mpr ⟨x, hxf⟩
  have hnon (z : ℂ × ℂ) (hz : z ∈ B) : (ProjectedFiber L P z).Nonempty := by
    by_cases h : z = 0
    · simp [h, h1]
    · by_contra hn
      have he : ProjectedFiber L P z = ∅ := not_nonempty_iff_eq_empty.mp hn
      have hh := hD z ⟨hz, h⟩
      simp [he] at hh
      omega
  let m := fun x => (l x).re
  have hm : Continuous m := Complex.continuous_re.comp l.continuous
  have hLX : L ⊆ X ∩ O := fun y hy => by
    have hR' := Metric.closedBall_subset_closedBall (htr.trans hrR) hy.2
    exact ⟨(hRO hR').2.mpr hy.1, (hRO hR').1⟩
  have hLi : InjOn (fun x => (P x, m x)) L := hinj.mono hLX
  have hLni : InjOn (fun x => (P x, -m x)) L := by
    intro a ha b hb he
    have hp : P a = P b := congrArg (fun e : (ℂ × ℂ) × ℝ => e.1) he
    have hh : -m a = -m b := congrArg (fun e : (ℂ × ℂ) × ℝ => e.2) he
    exact hLi ha hb (Prod.ext hp (neg_injective hh))
  obtain ⟨g, hg0, hgc, hgd, hgp⟩ := extremal_section hL hm hδ h1 hnon hLi hsect
  obtain ⟨h, hh0, hhc, hhd, hhp⟩ := extremal_section hL hm.neg hδ h1 hnon hLni hsect
  have heq := ordered_sections_height_eq (l := l) (hg0.trans hh0.symm) hgc hhc
    (fun z hz hn => (hgd z ⟨hz, hn⟩).differentiableAt (by simp))
    (fun z hz hn => (hhd z ⟨hz, hn⟩).differentiableAt (by simp))
    (fun z hz => (hgp z hz).2 _ (hhp z hz).1)
  refine ⟨g, δ, hδ, hg0, hgc, hgd, fun z hz => (hgp z hz).1.2, ?_⟩
  filter_upwards [(Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage P.continuous)).mem_nhds
    hbase] with y hy
  refine ⟨?_, fun he => he ▸ (hLX (hgp (P y) hy.2).1.1).1⟩
  intro hyX
  have hyball : y ∈ Metric.closedBall (0 : ComplexSpace n) t := Metric.ball_subset_closedBall hy.1
  have hyL : y ∈ L := ⟨(hag (htr.trans hrR) y hyball).mp hyX, hyball⟩
  have hyF : y ∈ ProjectedFiber L P (P y) := ⟨hyL, rfl⟩
  have hlow := (hgp (P y) hy.2).2 y hyF
  have hhigh := neg_le_neg_iff.mp ((hhp (P y) hy.2).2 y hyF)
  have hhe : m (g (P y)) = m (h (P y)) := heq (P y) hy.2
  have hhEq : m (g (P y)) = m y := hlow.antisymm (hhe.symm ▸ hhigh)
  exact hLi (hgp (P y) hy.2).1.1 hyL (Prod.ext (hgp (P y) hy.2).1.2 hhEq)
private theorem graph_is_complex_surface {n : ℕ} {X : Set (ComplexSpace n)}
    {P : ComplexSpace n →L[ℂ] (ℂ × ℂ)} {g : (ℂ × ℂ) → ComplexSpace n}
    {δ : ℝ} (hδ : 0 < δ) (hg0 : g 0 = 0)
    (hd : ∀ z ∈ Metric.ball 0 δ, ContDiffAt ℂ ω g z)
    (hP : ∀ z ∈ Metric.ball 0 δ, P (g z) = z)
    (hX : ∀ᶠ x in 𝓝 (0 : ComplexSpace n), x ∈ X ↔ g (P x) = x) :
    ComplexSurfaceAt X 0 := by
  let L := fderiv ℂ g 0
  have hL : P ∘SL L = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
    have hgd := (hd 0 (Metric.mem_ball_self hδ)).differentiableAt (by simp)
    have hh := P.hasFDerivAt.comp 0 hgd.hasFDerivAt
    have hb : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), z ∈ Metric.ball 0 δ := Metric.ball_mem_nhds _ hδ
    have he : (fun z => P (g z)) =ᶠ[𝓝 (0 : ℂ × ℂ)] id := hb.mono hP
    exact (hh.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id 0)
  have hPL (z : ℂ × ℂ) : P (L z) = z := congrArg (fun M : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => M z) hL
  let U := P ⁻¹' Metric.ball (0 : ℂ × ℂ) δ
  have hU : IsOpen U := Metric.isOpen_ball.preimage P.continuous
  have h0U : (0 : ComplexSpace n) ∈ U := by simpa [U] using hδ
  obtain ⟨O, hsub, ho, h0⟩ := mem_nhds_iff.mp hX
  let F := fun x => x - g (P x) + L (P x)
  let G := fun x => x + g (P x) - L (P x)
  have hFU {x : ComplexSpace n} (hx : x ∈ U) : P (F x) = P x := by
    simp [F, hP _ hx, hPL]
  have hGU {x : ComplexSpace n} (hx : x ∈ U) : P (G x) = P x := by
    simp [G, hP _ hx, hPL]
  have hGF {x : ComplexSpace n} (hx : x ∈ U) : G (F x) = x := by
    simp only [G, hFU hx]
    dsimp only [F]
    abel
  have hFG {x : ComplexSpace n} (hx : x ∈ U) : F (G x) = x := by
    simp only [F, hGU hx]
    dsimp only [G]
    abel
  have hFd : ContDiffOn ℂ ω F U := by
    intro x hx
    have h := hd (P x) hx
    exact (show ContDiffAt ℂ ω F x by dsimp only [F]; fun_prop).contDiffWithinAt
  have hGa : ∀ x ∈ U, ContDiffAt ℂ ω G x := by
    intro x hx
    have h := hd (P x) hx
    dsimp only [G]
    fun_prop
  have hGd : ContDiffOn ℂ ω G U := fun x hx => (hGa x hx).contDiffWithinAt
  let S := U ∩ O
  let T := U ∩ G ⁻¹' O
  let e : OpenPartialHomeomorph (ComplexSpace n) (ComplexSpace n) := {
    toPartialEquiv := {
      toFun := F
      invFun := G
      source := S
      target := T
      map_source' := fun x hx => ⟨by change P (F x) ∈ Metric.ball (0 : ℂ × ℂ) δ; rw [hFU hx.1]; exact hx.1,
        by change G (F x) ∈ O; rw [hGF hx.1]; exact hx.2⟩
      map_target' := fun x hx => ⟨by change P (G x) ∈ Metric.ball (0 : ℂ × ℂ) δ; rw [hGU hx.1]; exact hx.1, hx.2⟩
      left_inv' := fun _ hx => hGF hx.1
      right_inv' := fun _ hx => hFG hx.1 }
    open_source := hU.inter ho
    open_target := isOpen_iff_mem_nhds.mpr fun x hx =>
      inter_mem (hU.mem_nhds hx.1) ((hGa x hx.1).continuousAt (ho.mem_nhds hx.2))
    continuousOn_toFun := hFd.continuousOn.mono inter_subset_left
    continuousOn_invFun := hGd.continuousOn.mono inter_subset_left }
  let J : (Fin 2 → ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.proj (0 : Fin 2)).prod (ContinuousLinearMap.proj (1 : Fin 2))
  have hJ : Function.Injective J := by
    intro u v he
    ext i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  let Q := L ∘SL J
  have hQi : Function.Injective Q := by
    intro u v he
    apply hJ
    simpa [Q, hPL] using congrArg P he
  have hQ (z : ℂ × ℂ) : L z ∈ range Q := ⟨![z.1, z.2], rfl⟩
  refine ⟨⟨e, Q, hQi, ⟨h0U, h0⟩, ?_, hFd.mono inter_subset_left,
    hGd.mono inter_subset_left, ?_⟩⟩
  · change F 0 = 0
    simp [F, hg0]
  · intro x hx
    change x ∈ X ↔ F x ∈ range Q
    have hiff : x ∈ X ↔ g (P x) = x := hsub hx.2
    rw [hiff]
    constructor
    · intro hh
      simpa [F, hh] using hQ (P x)
    · rintro ⟨u, hu⟩
      have hj : J u = P x := by
        simpa [Q, hPL, hFU hx.1] using congrArg P hu
      have hv : F x = L (P x) := by simpa only [Q, ContinuousLinearMap.comp_apply, hj] using hu.symm
      change x - g (P x) + L (P x) = L (P x) at hv
      exact (sub_eq_zero.mp (add_right_cancel (hv.trans (zero_add _).symm))).symm
section

open MeasureTheory

private theorem integrable_compact_boundary
    {T A E : Type} [TopologicalSpace T] [CompactSpace T]
    [TopologicalSpace A] [SecondCountableTopology A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [NormedAddCommGroup E] {μ : Measure A} [IsFiniteMeasure μ]
    {p : A → T} (hp : Continuous p) (f : C(T, E)) :
    Integrable (fun x => f (p x)) μ :=
  Integrable.of_bound (f.continuous.comp hp).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun x => f.norm_coe_le_norm (p x))

private noncomputable def compactBoundaryIntegral
    {T A E : Type} [TopologicalSpace T] [CompactSpace T]
    [TopologicalSpace A] [SecondCountableTopology A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : Measure A) [IsFiniteMeasure μ] {p : A → T} (hp : Continuous p) :
    C(T, E) →L[ℂ] E :=
  (show C(T, E) →ₗ[ℂ] E from
    { toFun := fun f => ∫ x, f (p x) ∂μ
      map_add' := fun f g => integral_add (integrable_compact_boundary hp f)
        (integrable_compact_boundary hp g)
      map_smul' := fun c f => integral_smul c (fun x => f (p x)) }).mkContinuous
    (μ.real univ) (fun f => by
      change ‖∫ x, f (p x) ∂μ‖ ≤ μ.real univ * ‖f‖
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => f.norm_coe_le_norm (p x)))

private theorem continuousMap_inverse_apply {T : Type} [TopologicalSpace T]
    {f : C(T, ℂ)} (hf : IsUnit f) (x : T) : Ring.inverse f x = (f x)⁻¹ := by
  obtain ⟨u, rfl⟩ := hf
  let v := Units.map (ContinuousMap.evalAlgHom ℂ ℂ x).toMonoidHom u
  have he : ((↑u⁻¹ : C(T, ℂ)) x) = (↑v⁻¹ : ℂ) := rfl
  rw [Ring.inverse_unit, he, Units.val_inv_eq_inv_val]
  rfl

/- Both Cauchy kernels are analytic together as a single inverse in the Banach
algebra of continuous functions on the product of two circles. Integration
against the boundary data is continuous and complex linear. -/
private theorem isolated_graph_analytic {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : (ℂ × ℂ) → E} {r : ℝ} (hr : 0 < r) (hc : ContinuousAt g 0)
    (hd : ∀ z ∈ Metric.ball 0 r \ {0}, ContDiffAt ℂ ω g z) :
    ContDiffAt ℂ ω g 0 := by
  let R := r / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hRr : R < r := by dsimp [R]; linarith
  have hball {z : ℂ × ℂ} (hx : ‖z.1‖ ≤ R) (hy : ‖z.2‖ ≤ R) :
      z ∈ Metric.ball (0 : ℂ × ℂ) r := by
    simpa [Prod.norm_def] using And.intro (hx.trans_lt hRr) (hy.trans_lt hRr)
  have hcont (z : ℂ × ℂ) (hx : ‖z.1‖ ≤ R) (hy : ‖z.2‖ ≤ R) : ContinuousAt g z := by
    by_cases hz : z = 0
    · rwa [hz]
    · exact (hd z ⟨hball hx hy, hz⟩).continuousAt
  let c : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hleft {a b : ℂ} (ha : ‖a‖ < R) (hb : ‖b‖ ≤ R) :
      c • circleIntegral (fun w => (w - a)⁻¹ • g (w, b)) 0 R = g (a, b) := by
    apply Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (countable_singleton (0 : ℂ)) (by simpa using ha)
    · intro w hw
      have hi : ContinuousAt (fun w : ℂ => (w, b)) w := by fun_prop
      exact ((hcont (w, b) (by simpa using hw) hb).comp_of_eq hi rfl).continuousWithinAt
    · intro w hw
      have hi : DifferentiableAt ℂ (fun w : ℂ => (w, b)) w := by fun_prop
      have hne : (w, b) ≠ 0 := fun he => hw.2 (congrArg Prod.fst he)
      exact ((hd (w, b) ⟨hball (le_of_lt (by simpa using hw.1)) hb, hne⟩).differentiableAt
        (by simp)).comp w hi
  have hright {a b : ℂ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ < R) :
      c • circleIntegral (fun w => (w - b)⁻¹ • g (a, w)) 0 R = g (a, b) := by
    apply Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (countable_singleton (0 : ℂ)) (by simpa using hb)
    · intro w hw
      have hi : ContinuousAt (fun w : ℂ => (a, w)) w := by fun_prop
      exact ((hcont (a, w) ha (by simpa using hw)).comp hi).continuousWithinAt
    · intro w hw
      have hi : DifferentiableAt ℂ (fun w : ℂ => (a, w)) w := by fun_prop
      have hne : (a, w) ≠ 0 := fun he => hw.2 (congrArg Prod.snd he)
      exact ((hd (a, w) ⟨hball ha (le_of_lt (by simpa using hw.1)), hne⟩).differentiableAt
        (by simp)).comp w hi
  let S := Metric.sphere (0 : ℂ) R
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) R)
  let T := S × S
  letI : CompactSpace T := inferInstanceAs (CompactSpace (S × S))
  let u : C(T, ℂ) := ⟨fun p => p.1.val, continuous_subtype_val.comp continuous_fst⟩
  let v : C(T, ℂ) := ⟨fun p => p.2.val, continuous_subtype_val.comp continuous_snd⟩
  have hu (p : T) : ‖u p‖ = R := by simpa [u, S, Metric.mem_sphere] using p.1.property
  have hv (p : T) : ‖v p‖ = R := by simpa [v, S, Metric.mem_sphere] using p.2.property
  let W : C(T, E) := ⟨fun p => (c * (u p * Complex.I)) •
    ((c * (v p * Complex.I)) • g (u p, v p)), by
      have hg : Continuous (fun p : T => g (u p, v p)) := by
        rw [continuous_iff_continuousAt]
        intro p
        exact (hcont (u p, v p) (hu p).le (hv p).le).comp_of_eq
          ((u.continuous.prodMk v.continuous).continuousAt (x := p)) rfl
      exact (continuous_const.mul (u.continuous.mul continuous_const)).smul
        ((continuous_const.mul (v.continuous.mul continuous_const)).smul hg)⟩
  let K : (ℂ × ℂ) → C(T, ℂ) := fun z =>
    (u - ContinuousMap.const T z.1) * (v - ContinuousMap.const T z.2)
  have hK : AnalyticAt ℂ K 0 := by
    let const : ℂ →L[ℂ] C(T, ℂ) := ContinuousLinearMap.const ℂ T
    have h₁ : AnalyticAt ℂ (fun z : ℂ × ℂ => const z.1) 0 :=
      (const.analyticAt _).comp analyticAt_fst
    have h₂ : AnalyticAt ℂ (fun z : ℂ × ℂ => const z.2) 0 :=
      (const.analyticAt _).comp analyticAt_snd
    exact (analyticAt_const.sub h₁).mul (analyticAt_const.sub h₂)
  have hunit {z : ℂ × ℂ} (ha : ‖z.1‖ < R) (hb : ‖z.2‖ < R) : IsUnit (K z) := by
    apply (K z).isUnit_iff_forall_ne_zero.mpr
    intro p
    change (u p - z.1) * (v p - z.2) ≠ 0
    exact mul_ne_zero (sub_ne_zero.mpr fun he => ha.ne (he ▸ hu p))
      (sub_ne_zero.mpr fun he => hb.ne (he ▸ hv p))
  have hInv : AnalyticAt ℂ (fun z => Ring.inverse (K z)) 0 :=
    ((analyticOnNhd_inverse (𝕜 := ℂ) (A := C(T, ℂ))) (K 0)
      (hunit (by simpa using hR) (by simpa using hR))).comp hK
  let q : ℝ → S := fun t => ⟨circleMap 0 R t, circleMap_mem_sphere 0 hR.le t⟩
  have hq : Continuous q :=
    (continuous_circleMap (0 : ℂ) R).subtype_mk _
  let p : (ℝ × ℝ) → T := fun t => (q t.1, q t.2)
  have hp : Continuous p := (hq.comp continuous_fst).prodMk (hq.comp continuous_snd)
  let μ : Measure ℝ := volume.restrict (Icc 0 (2 * Real.pi))
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let J := compactBoundaryIntegral (μ.prod μ) (E := E) hp
  let L : C(T, ℂ) →L[ℂ] C(T, E) := (show C(T, ℂ) →ₗ[ℂ] C(T, E) from
    { toFun := fun f => f • W
      map_add' := fun f g => add_smul f g W
      map_smul' := fun a f => ContinuousMap.ext fun x => by
        change (a • f x) • W x = a • (f x • W x)
        exact smul_assoc a (f x) (W x) }).mkContinuous ‖W‖ (fun f => by
        change ‖f • W‖ ≤ ‖W‖ * ‖f‖
        apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        intro x
        rw [ContinuousMap.smul_apply', norm_smul, mul_comm ‖W‖]
        gcongr
        · exact f.norm_coe_le_norm x
        · exact W.norm_coe_le_norm x)
  have hA : AnalyticAt ℂ (fun z => J (Ring.inverse (K z) • W)) 0 :=
    ((J.comp L).analyticAt _).comp hInv
  apply (hA.congr ?_).contDiffAt
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) hR] with z hz
  have hz' : ‖z.1‖ < R ∧ ‖z.2‖ < R := by simpa [Prod.norm_def] using hz
  let M : C(T, E) := Ring.inverse (K z) • W
  change (∫ t, M (p t) ∂(μ.prod μ)) = g z
  rw [integral_prod _ (integrable_compact_boundary hp M)]
  let d : ℝ → ℂ := fun t => circleMap 0 R t * Complex.I
  have hinner (x : ℝ) :
      (∫ y, M (p (x, y)) ∂μ) =
        (c * d x) • ((circleMap 0 R x - z.1)⁻¹ • g (circleMap 0 R x, z.2)) := by
    have hx : ‖circleMap 0 R x‖ = R := hu (p (x, x))
    rw [← hright hx.le hz'.2, circleIntegral_def_Icc]
    simp only [← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      have he := continuousMap_inverse_apply (hunit hz'.1 hz'.2) (p (x, y))
      change Ring.inverse (K z) (p (x, y)) =
        ((circleMap 0 R x - z.1) * (circleMap 0 R y - z.2))⁻¹ at he
      change Ring.inverse (K z) (p (x, y)) •
        ((c * d x) • ((c * d y) • g (circleMap 0 R x, circleMap 0 R y))) = _
      simp only [he, deriv_circleMap, d, mul_inv_rev, smul_smul]
      congr 1 <;> ring
  simp_rw [hinner]
  rw [← hleft hz'.1 hz'.2.le, circleIntegral_def_Icc, ← integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by simp [deriv_circleMap, d, smul_smul, mul_assoc]

end

private theorem surface_in_real_five_chart {n : ℕ} {X Y : Set (ComplexSpace n)}
    (hzero : (0 : ComplexSpace n) ∈ X) (hXY : X ⊆ Y)
    (hacc : (0 : ComplexSpace n) ∈ closure (X \ {0}))
    (hclosed : ∃ C : Set (ComplexSpace n), IsClosed C ∧
      ∀ᶠ z in 𝓝 0, z ∈ X ↔ z ∈ C)
    (hreg : ∀ᶠ z in 𝓝 (0 : ComplexSpace n), z ∈ X → z ≠ 0 → ComplexSurfaceAt X z)
    (c : SubmanifoldChart ℝ ∞ 5 Y 0) :
    ComplexSurfaceAt X 0 := by
  obtain ⟨P, l, O, hO, h0O, hinj, hsection⟩ := real_height_projection hXY hreg c
  obtain ⟨C, hC, hXC⟩ := hclosed
  obtain ⟨g, r, hr, hg0, hgc, hgd, hPg, hgX⟩ :=
    single_sheet_near_origin hzero hacc hC hXC hO h0O hinj hsection
  have hd0 := isolated_graph_analytic hr hgc hgd
  refine graph_is_complex_surface hr hg0 (fun z hz => ?_) hPg hgX
  by_cases hz0 : z = 0
  · rwa [hz0]
  · exact hgd z ⟨hz, hz0⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315502.main) := by
  rintro ⟨n, X, Y, π, ε, ⟨hzero, ⟨U, _, hXU, hanalytic⟩, _, hacc, hsing, hreg⟩,
    _, _, _, hcharts, hX, _⟩
  have hXY : X ⊆ Y := fun z hz => (show z ∈ Fiber Y π 0 by rwa [hX]).1
  obtain ⟨c, _⟩ := hcharts 0 (hXY hzero)
  exact hsing (surface_in_real_five_chart hzero hXY hacc
    (local_closed_zero_set (hanalytic 0 (hXU hzero))) hreg c)
