import OMAStatements.S_mo_416314

/- The crux is finiteness of the inverse image of the toric boundary:
  ∀ {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) (u : ProjectiveLine → X),
    IsHolomorphicCurve V u →
    (∃ p : ProjectiveLine, u p ∈ orbit (n := n) V.identityPoint) →
    Set.Finite {p : ProjectiveLine | u p ∉ orbit (n := n) V.identityPoint}.
-/

open OMA.S_mo_416314 Set Filter Topology
open scoped BigOperators Matrix

private def complexWeights {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (C : ToricChart n X) : Matrix (Fin n) (Fin n) ℂ :=
  (Int.castRingHom ℂ).mapMatrix C.weights

private theorem complexWeights_det_ne_zero {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (C : ToricChart n X) : (complexWeights C).det ≠ 0 := by
  rw [complexWeights, ← RingHom.map_det]
  exact (C.unimodular.map (Int.castRingHom ℂ)).ne_zero

private theorem character_exp {n : ℕ} (w : Fin n → ℤ) (v : Coordinates n) :
    character w (expTorus v) = Complex.exp (∑ j, (w j : ℂ) * v j) := by
  simp only [character, expTorus, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    Complex.exp_sum, Complex.exp_int_mul]

private theorem character_ne_zero {n : ℕ} (w : Fin n → ℤ) (t : Torus n) :
    character w t ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => Units.ne_zero (t j ^ w j))

private theorem chart_orbit_iff {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) (k : Fin V.chartCount)
    {x : X} (hx : x ∈ (V.charts k).coords.source) :
    x ∈ orbit (n := n) V.identityPoint ↔ ∀ i, (V.charts k).coords x i ≠ 0 := by
  let C := V.charts k
  change x ∈ orbit (n := n) V.identityPoint ↔ ∀ i, C.coords x i ≠ 0
  constructor
  · rintro ⟨t, rfl⟩ i
    rw [C.equivariant t (V.identity_mem k), V.identity_coords k]
    simpa using character_ne_zero (C.weights i) t
  · intro h
    let w : Coordinates n := fun i => Complex.log (C.coords x i)
    let v : Coordinates n := (complexWeights C)⁻¹ *ᵥ w
    have hv : complexWeights C *ᵥ v = w := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (complexWeights_det_ne_zero C)),
        Matrix.one_mulVec]
    refine ⟨expTorus v, C.coords.injOn (C.invariant _ (V.identity_mem k)) hx ?_⟩
    ext i
    rw [C.equivariant _ (V.identity_mem k), V.identity_coords k]
    change character (C.weights i) (expTorus v) * 1 = C.coords x i
    rw [mul_one, character_exp]
    change Complex.exp ((complexWeights C *ᵥ v) i) = C.coords x i
    rw [hv]
    exact Complex.exp_log (h i)

private theorem sphereParameter_zero (p : ProjectiveLine) : sphereParameter p 0 = p := by
  induction p using OnePoint.rec with
  | infty =>
    change (if (0 : ℂ) = 0 then OnePoint.infty else OnePoint.some (0 : ℂ)⁻¹) = _
    simp
  | coe a => change OnePoint.some (a + 0) = _; rw [add_zero]

private theorem map_sphereParameter_nhdsNE (p : ProjectiveLine) :
    map (sphereParameter p) (𝓝[≠] (0 : ℂ)) = 𝓝[≠] p := by
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.nhdsNE_infty_eq, coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
    have hInv : map (Inv.inv : ℂ → ℂ) (𝓝[≠] 0) = Bornology.cobounded ℂ := by
      apply le_antisymm tendsto_inv₀_nhdsNE_zero
      calc
        Bornology.cobounded ℂ = map (Inv.inv : ℂ → ℂ) (map Inv.inv (Bornology.cobounded ℂ)) := by
          simp [map_map, Function.comp_def]
        _ ≤ _ := map_mono tendsto_inv₀_cobounded'
    rw [← hInv, map_map]
    apply Filter.map_congr
    filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with z hz
    have hz' : z ≠ 0 := hz
    change (if z = 0 then OnePoint.infty else OnePoint.some z⁻¹) = OnePoint.some z⁻¹
    rw [if_neg hz']
  | coe a =>
    rw [OnePoint.nhdsWithin_coe]
    have hSet : (OnePoint.some : ℂ → ProjectiveLine) ⁻¹' ({↑a}ᶜ) = {a}ᶜ := by
      ext z
      simp [OnePoint.coe_eq_coe]
    rw [hSet, ← show map (Homeomorph.addLeft a) (𝓝[≠] (0 : ℂ)) = 𝓝[≠] a by
      simpa using (Homeomorph.addLeft a).map_punctured_nhds_eq 0, map_map]
    congr 1

private theorem map_sphereParameter_nhds (p : ProjectiveLine) :
    map (sphereParameter p) (𝓝 (0 : ℂ)) = 𝓝 p := by
  rw [← nhdsNE_sup_pure (0 : ℂ), map_sup, map_sphereParameter_nhdsNE, map_pure,
    sphereParameter_zero, nhdsNE_sup_pure]

private theorem eventually_chart_mem {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (C : ToricChart n X) {u : ProjectiveLine → X}
    (hu : Continuous u) {p : ProjectiveLine} (hp : u p ∈ C.coords.source) :
    ∀ᶠ z in 𝓝 (0 : ℂ), u (sphereParameter p z) ∈ C.coords.source := by
  have he : ∀ᶠ q in 𝓝 p, u q ∈ C.coords.source :=
    hu.continuousAt.preimage_mem_nhds (C.coords.open_source.mem_nhds hp)
  rw [← map_sphereParameter_nhds] at he
  exact he

private theorem analytic_chart_coord {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) {u : ProjectiveLine → X}
    (hu : IsHolomorphicCurve V u) {p : ProjectiveLine} {k : Fin V.chartCount}
    (hp : u p ∈ (V.charts k).coords.source) (i : Fin n) :
    AnalyticAt ℂ (fun z => (V.charts k).coords (u (sphereParameter p z)) i) 0 :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _).comp
    (hu.2 p k hp)

private theorem chart_orbit_dichotomy {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) {u : ProjectiveLine → X}
    (hu : IsHolomorphicCurve V u) (p : ProjectiveLine) :
    (∀ᶠ q in 𝓝 p, u q ∉ orbit (n := n) V.identityPoint) ∨
      (∀ᶠ q in 𝓝[≠] p, u q ∈ orbit (n := n) V.identityPoint) := by
  obtain ⟨k, hk⟩ := V.cover (u p)
  let f : Fin n → ℂ → ℂ := fun i z => (V.charts k).coords (u (sphereParameter p z)) i
  have he := eventually_chart_mem (V.charts k) hu.1 hk
  have hEq : ∀ᶠ z in 𝓝 (0 : ℂ),
      u (sphereParameter p z) ∈ orbit (n := n) V.identityPoint ↔ ∏ i, f i z ≠ 0 := by
    filter_upwards [he] with z hz
    rw [chart_orbit_iff V k hz, Finset.prod_ne_zero_iff]
    simp [f]
  have ha : AnalyticAt ℂ (fun z => ∏ i, f i z) 0 :=
    Finset.univ.analyticAt_fun_prod (fun i _ => analytic_chart_coord V hu hk i)
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    rw [← map_sphereParameter_nhds]
    change ∀ᶠ z in 𝓝 (0 : ℂ), u (sphereParameter p z) ∉ orbit (n := n) V.identityPoint
    filter_upwards [hEq, h] with z hz hzero
    exact fun ho => (hz.mp ho) hzero
  · right
    rw [← map_sphereParameter_nhdsNE]
    change ∀ᶠ z in 𝓝[≠] (0 : ℂ), u (sphereParameter p z) ∈ orbit (n := n) V.identityPoint
    filter_upwards [hEq.filter_mono nhdsWithin_le_nhds, h] with z hz hne
    exact hz.mpr hne

-- The closure of the torus locus is open by the local analytic dichotomy.
private theorem eventually_in_orbit_punctured {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) {u : ProjectiveLine → X}
    (hu : IsHolomorphicCurve V u) (hMeet : ∃ p, u p ∈ orbit (n := n) V.identityPoint)
    (p : ProjectiveLine) :
    ∀ᶠ q in 𝓝[≠] p, u q ∈ orbit (n := n) V.identityPoint := by
  let G : Set ProjectiveLine := {p | u p ∈ orbit (n := n) V.identityPoint}
  have hOpen : IsOpen (closure G) := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have hFreq := mem_closure_iff_frequently.mp hp
    rcases chart_orbit_dichotomy V hu p with hBad | hGood
    · exact (hFreq hBad).elim
    · rw [← nhdsNE_sup_pure p]
      exact mem_sup.mpr ⟨hGood.mono (fun _ h => subset_closure h), mem_pure.mpr hp⟩
  have hFull : closure G = univ := by
    obtain ⟨q, hq⟩ := hMeet
    exact IsClopen.eq_univ ⟨isClosed_closure, hOpen⟩ ⟨q, subset_closure hq⟩
  rcases chart_orbit_dichotomy V hu p with hBad | hGood
  · have hp : p ∈ closure G := by simp [hFull]
    exact (mem_closure_iff_frequently.mp hp hBad).elim
  · exact hGood

private theorem finite_boundary_preimage {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) (u : ProjectiveLine → X)
    (hu : IsHolomorphicCurve V u) (hMeet : ∃ p, u p ∈ orbit (n := n) V.identityPoint) :
    Set.Finite {p : ProjectiveLine | u p ∉ orbit (n := n) V.identityPoint} := by
  let B : Set ProjectiveLine := {p | u p ∉ orbit (n := n) V.identityPoint}
  have hP := eventually_in_orbit_punctured V hu hMeet
  have hClosed : IsClosed B := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p hp
    rw [← nhdsNE_sup_pure p]
    exact mem_sup.mpr ⟨(hP p).mono (fun _ h => fun hn => hn h), mem_pure.mpr hp⟩
  have hDisc : IsDiscrete B := by
    refine isDiscrete_iff_nhdsNE.mpr fun p _ => inf_principal_eq_bot.mpr ?_
    exact (hP p).mono (fun _ h => fun hn => hn h)
  letI : DiscreteTopology B := isDiscrete_iff_discreteTopology.mp hDisc
  have hFin : (univ : Set B).Finite :=
    (isCompact_iff_isCompact_univ.mp hClosed.isCompact).finite_of_discrete
  letI : Finite B := Set.finite_univ_iff.mp hFin
  exact Set.toFinite B

-- Each row of the infinitesimal action matrix has its chart coordinate as a factor.
private theorem tangentDeterminant_eq {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (C : ToricChart n X) {x : X} (hx : x ∈ C.coords.source) :
    tangentDeterminant C x = (complexWeights C).det * ∏ i, C.coords x i := by
  have hDeriv (i j : Fin n) :
      deriv (fun z : ℂ => C.coords (expTorus (Pi.single j z) • x) i) 0 =
        C.coords x i * complexWeights C i j := by
    have hFun : (fun z : ℂ => C.coords (expTorus (Pi.single j z) • x) i) =
        fun z => Complex.exp (complexWeights C i j * z) * C.coords x i := by
      funext z
      rw [C.equivariant _ hx, character_exp]
      have hSum : ∑ k, (C.weights i k : ℂ) * Pi.single (M := fun _ => ℂ) j z k =
          complexWeights C i j * z := by
        rw [Finset.sum_eq_single j]
        · rw [Pi.single_eq_same]
          rfl
        · intro k _ hk
          rw [Pi.single_eq_of_ne hk, mul_zero]
        · simp
      rw [hSum]
    rw [hFun]
    have hLin := (hasDerivAt_id (0 : ℂ)).const_mul (complexWeights C i j)
    simpa [mul_comm] using (hLin.cexp.mul_const (C.coords x i)).deriv
  have hMat : (Matrix.of fun i j : Fin n =>
      deriv (fun z : ℂ => C.coords (expTorus (Pi.single j z) • x) i) 0) =
      Matrix.diagonal (C.coords x) * complexWeights C := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact hDeriv i j
  rw [tangentDeterminant, hMat, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

private theorem order_ne_top_of_eventually_ne_zero {f : ℂ → ℂ}
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0) : analyticOrderAt f 0 ≠ ⊤ := by
  intro hTop
  have hz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 :=
    (analyticOrderAt_eq_top.mp hTop).filter_mono nhdsWithin_le_nhds
  obtain ⟨z, hn, he⟩ := (h.and hz).exists
  exact hn he

private theorem orderNat_zero_of_value_ne_zero {f : ℂ → ℂ}
    (ha : AnalyticAt ℂ f 0) (hn : f 0 ≠ 0) : analyticOrderNatAt f 0 = 0 := by
  simp [analyticOrderNatAt, ha.analyticOrderAt_eq_zero.mpr hn]

private theorem orderNat_coord_product {m : ℕ} {f : Fin m → ℂ → ℂ}
    (ha : ∀ i, AnalyticAt ℂ (f i) 0)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i, f i z ≠ 0) (s : Finset (Fin m)) :
    analyticOrderNatAt (fun z => ∏ i ∈ s, f i z) 0 =
      ∑ i ∈ s, analyticOrderNatAt (f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using orderNat_zero_of_value_ne_zero
      (f := fun _ => (1 : ℂ)) analyticAt_const one_ne_zero
  | insert i s hi ih =>
    have hProd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∏ j ∈ s, f j z ≠ 0 :=
      hn.mono (fun z hz => Finset.prod_ne_zero_iff.mpr (fun j _ => hz j))
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [show (fun z => f i z * ∏ j ∈ s, f j z) = (f i * fun z => ∏ j ∈ s, f j z) by rfl,
      analyticOrderNatAt_mul (ha i) (s.analyticAt_fun_prod fun j _ => ha j)
        (order_ne_top_of_eventually_ne_zero (hn.mono fun _ hz => hz i))
        (order_ne_top_of_eventually_ne_zero hProd), ih]

private theorem chart_tangent_order_eq {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) {u : ProjectiveLine → X}
    (hu : IsHolomorphicCurve V u) (hMeet : ∃ p, u p ∈ orbit (n := n) V.identityPoint)
    (p : ProjectiveLine) (k : Fin V.chartCount) (hk : u p ∈ (V.charts k).coords.source) :
    analyticOrderNatAt (fun z => tangentDeterminant (V.charts k) (u (sphereParameter p z))) 0 =
      ∑ i, analyticOrderNatAt (fun z => (V.charts k).coords (u (sphereParameter p z)) i) 0 := by
  let C := V.charts k
  let f : Fin n → ℂ → ℂ := fun i z => C.coords (u (sphereParameter p z)) i
  let c : ℂ → ℂ := fun _ => (complexWeights C).det
  let g : ℂ → ℂ := fun z => ∏ i, f i z
  have hm := eventually_chart_mem C hu.1 hk
  have hOrbit := eventually_in_orbit_punctured V hu hMeet p
  rw [← map_sphereParameter_nhdsNE p] at hOrbit
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i, f i z ≠ 0 := by
    change ∀ᶠ z in 𝓝[≠] (0 : ℂ), u (sphereParameter p z) ∈ orbit (n := n) V.identityPoint
      at hOrbit
    filter_upwards [hOrbit, hm.filter_mono nhdsWithin_le_nhds] with z ho hz
    exact (chart_orbit_iff V k hz).mp ho
  have ha (i) : AnalyticAt ℂ (f i) 0 := analytic_chart_coord V hu hk i
  have hg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z ≠ 0 :=
    hn.mono (fun _ hz => Finset.prod_ne_zero_iff.mpr (fun i _ => hz i))
  have hc : c 0 ≠ 0 := complexWeights_det_ne_zero C
  have he : (fun z => tangentDeterminant C (u (sphereParameter p z))) =ᶠ[𝓝 (0 : ℂ)] c * g :=
    hm.mono (fun _ hz => tangentDeterminant_eq C hz)
  change analyticOrderNatAt (fun z => tangentDeterminant C (u (sphereParameter p z))) 0 =
    ∑ i, analyticOrderNatAt (f i) 0
  have hOrder : analyticOrderNatAt (fun z => tangentDeterminant C (u (sphereParameter p z))) 0 =
      analyticOrderNatAt (c * g) 0 := congrArg ENat.toNat (analyticOrderAt_congr he)
  rw [hOrder, analyticOrderNatAt_mul (show AnalyticAt ℂ c 0 from analyticAt_const)
      (Finset.univ.analyticAt_fun_prod fun i _ => ha i)
      (order_ne_top_of_eventually_ne_zero (Eventually.of_forall fun _ => hc))
      (order_ne_top_of_eventually_ne_zero hg),
    orderNat_zero_of_value_ne_zero analyticAt_const hc, zero_add]
  exact orderNat_coord_product ha hn Finset.univ

private theorem chart_coord_order_eq_zero {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) {u : ProjectiveLine → X}
    (hu : IsHolomorphicCurve V u) {p : ProjectiveLine} {k : Fin V.chartCount}
    (hk : u p ∈ (V.charts k).coords.source) (i : Fin n)
    (hi : (V.charts k).coords (u p) i ≠ 0) :
    analyticOrderNatAt (fun z => (V.charts k).coords (u (sphereParameter p z)) i) 0 = 0 :=
  orderNat_zero_of_value_ne_zero (analytic_chart_coord V hu hk i)
    (by simpa only [sphereParameter_zero] using hi)

private theorem finite_boundaryDivisors {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) : (boundaryDivisors V).Finite := by
  let P : Set (Fin V.chartCount × Fin n) := {p | p.2 ∉ (V.charts p.1).invertibleCoords}
  let D : Fin V.chartCount × Fin n → Set X := fun p => coordinateDivisor (V.charts p.1) p.2
  have h : boundaryDivisors V = D '' P := by
    ext d
    constructor
    · rintro ⟨k, i, hi, rfl⟩
      exact ⟨(k, i), hi, rfl⟩
    · rintro ⟨⟨k, i⟩, hi, rfl⟩
      exact ⟨k, i, hi, rfl⟩
  rw [h]
  exact (Set.toFinite P).image D

-- Group the noninvertible coordinates by the boundary divisor they represent.
private theorem chart_local_order_sum {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) [Fintype (boundaryDivisors V)]
    {u : ProjectiveLine → X} (hu : IsHolomorphicCurve V u)
    (hMeet : ∃ p, u p ∈ orbit (n := n) V.identityPoint)
    (p : ProjectiveLine) (k : Fin V.chartCount) (hk : u p ∈ (V.charts k).coords.source) :
    (analyticOrderNatAt
      (fun z => tangentDeterminant (V.charts k) (u (sphereParameter p z))) 0 : ℤ) =
      ∑ D : boundaryDivisors V, localIntersection (V.charts k) u p D.val := by
  classical
  let C := V.charts k
  let a (i : Fin n) : ℤ :=
    analyticOrderNatAt (fun z => C.coords (u (sphereParameter p z)) i) 0
  have hInv (i : Fin n) (hi : i ∈ C.invertibleCoords) : a i = 0 := by
    have ht := C.coords.map_source hk
    rw [C.target_eq] at ht
    have hz := chart_coord_order_eq_zero V hu hk i (ht i hi)
    change (analyticOrderNatAt (fun z => (V.charts k).coords (u (sphereParameter p z)) i) 0 : ℤ) = 0
    rw [hz, Nat.cast_zero]
  rw [chart_tangent_order_eq V hu hMeet p k hk, Nat.cast_sum]
  change ∑ i, a i = ∑ D : boundaryDivisors V, localIntersection C u p D.val
  calc
    ∑ i, a i = ∑ i ∈ Finset.univ.filter (fun i => i ∉ C.invertibleCoords), a i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ C.invertibleCoords
      · simp [hi, hInv i hi]
      · simp [hi]
    _ = ∑ D : boundaryDivisors V, localIntersection C u p D.val := by
      simp only [localIntersection, Finset.sum_filter]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (boundaryDivisors V)))]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ C.invertibleCoords
      · simp [hi]
      · simp only [hi, not_false_eq_true, true_and, if_true]
        let D : boundaryDivisors V := ⟨coordinateDivisor C i, ⟨k, i, hi, rfl⟩⟩
        rw [Finset.sum_eq_single D]
        · simp [D, a]
        · intro E _ he
          exact if_neg (fun h => he (Subtype.ext h.symm))
        · simp

theorem OMA.solution : type_of% @OMA.S_mo_416314.main := by
  classical
  intro n X _ _ _ V u hu hMeet
  letI : Fintype (boundaryDivisors V) := (finite_boundaryDivisors V).fintype
  let B := (finite_boundary_preimage V u hu hMeet).toFinset
  let k (p : ProjectiveLine) : Fin V.chartCount := Classical.choose (V.cover (u p))
  have hk (p : ProjectiveLine) : u p ∈ (V.charts (k p)).coords.source :=
    Classical.choose_spec (V.cover (u p))
  let tangentOrder (p : ProjectiveLine) : ℤ :=
    analyticOrderNatAt
      (fun z => tangentDeterminant (chartAt V (u p)) (u (sphereParameter p z))) 0
  have hLocal (p : ProjectiveLine) :
      tangentOrder p = ∑ D : boundaryDivisors V, localIntersection (chartAt V (u p)) u p D.val :=
    chart_local_order_sum V hu hMeet p (k p) (hk p)
  have hZero (p : ProjectiveLine) (hp : p ∉ B) (D : Set X) :
      localIntersection (chartAt V (u p)) u p D = 0 := by
    have hOrbit : u p ∈ orbit (n := n) V.identityPoint := by
      by_contra hn
      apply hp
      change p ∈ (finite_boundary_preimage V u hu hMeet).toFinset
      simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hn
    have hCoord := (chart_orbit_iff V (k p) (hk p)).mp hOrbit
    change localIntersection (V.charts (k p)) u p D = 0
    unfold localIntersection
    apply Finset.sum_eq_zero
    intro i _
    rw [chart_coord_order_eq_zero V hu (hk p) i (hCoord i), Nat.cast_zero]
  have hIntersection (D : boundaryDivisors V) :
      intersectionNumber V u D.val = ∑ p ∈ B, localIntersection (chartAt V (u p)) u p D.val := by
    apply finsum_eq_sum_of_support_subset
    intro p hp
    by_contra hn
    exact hp (hZero p hn D.val)
  calc
    firstChernNumber V u = ∑ p ∈ B, tangentOrder p := by
      apply finsum_eq_sum_of_support_subset
      intro p hp
      by_contra hn
      apply hp
      change tangentOrder p = 0
      rw [hLocal]
      exact Finset.sum_eq_zero (fun D _ => hZero p hn D.val)
    _ = ∑ p ∈ B, ∑ D : boundaryDivisors V, localIntersection (chartAt V (u p)) u p D.val :=
      Finset.sum_congr rfl (fun p _ => hLocal p)
    _ = ∑ D : boundaryDivisors V, ∑ p ∈ B, localIntersection (chartAt V (u p)) u p D.val :=
      Finset.sum_comm
    _ = ∑ᶠ D : boundaryDivisors V, intersectionNumber V u D.val := by
      rw [finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl (fun D _ => (hIntersection D).symm)
