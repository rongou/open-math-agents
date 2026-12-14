import OMAStatements.S_mo_148802

/- Crux: for every universe u, the kification of the realization of the
coequalizer of the two endpoint maps Δ[0] ⟶ Δ[1] in SSet.{u} is
homeomorphic to ULift.{u} (AddCircle (1 : ℝ)).
This supplies a strict topological group for the constant target diagram and
the quotient covering of the circle detects two components of its based loops. -/

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_148802
open scoped Simplicial unitInterval

universe u

noncomputable section

private abbrev PtS : SSet.{u} := Δ[0]
private abbrev EdgeS : SSet.{u} := Δ[1]
private abbrev CircleT := AddCircle (1 : ℝ)

private def leftEnd : PtS.{u} ⟶ EdgeS.{u} := SSet.stdSimplex.δ 1
private def rightEnd : PtS.{u} ⟶ EdgeS.{u} := SSet.stdSimplex.δ 0

private def edgeCoord : SSet.toTop.obj EdgeS.{u} ≃ₜ I :=
  (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).trans Homeomorph.ulift

private def homeoCM {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    (e : V ≃ₜ W) : C(V, W) := ⟨e, e.continuous⟩

private lemma leftEnd_coord (p : SSet.toTop.obj PtS.{u}) :
    edgeCoord (SSet.toTop.map leftEnd p) = 0 := by
  change stdSimplexHomeomorphUnitInterval
    ((SimplexCategory.mk 1).toTopHomeo
      (SSet.toTop.map (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) p)) = 0
  rw [SimplexCategory.toTopHomeo_naturality_apply.{u}, ← stdSimplexHomeomorphUnitInterval_zero]
  congr 1
  rw [Subsingleton.elim ((SimplexCategory.mk 0).toTopHomeo p) (stdSimplex.vertex 0),
    stdSimplex.map_vertex]
  rfl

private lemma rightEnd_coord (p : SSet.toTop.obj PtS.{u}) :
    edgeCoord (SSet.toTop.map rightEnd p) = 1 := by
  change stdSimplexHomeomorphUnitInterval
    ((SimplexCategory.mk 1).toTopHomeo
      (SSet.toTop.map (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) p)) = 1
  rw [SimplexCategory.toTopHomeo_naturality_apply.{u}, ← stdSimplexHomeomorphUnitInterval_one]
  congr 1
  rw [Subsingleton.elim ((SimplexCategory.mk 0).toTopHomeo p) (stdSimplex.vertex 0),
    stdSimplex.map_vertex]
  rfl

private local instance periodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def edgeCoord' : SSet.toTop.obj EdgeS.{u} ≃ₜ Set.Icc (0 : ℝ) (0 + 1) :=
  edgeCoord.trans (Homeomorph.setCongr (by simp [unitInterval]))

private def circleProj : SSet.toTop.obj EdgeS.{u} ⟶ TopCat.of (ULift.{u} CircleT) :=
  TopCat.ofHom ⟨fun x => ULift.up ((edgeCoord' x : ℝ) : CircleT),
    continuous_uliftUp.comp ((AddCircle.continuous_mk' 1).comp
      (continuous_subtype_val.comp edgeCoord'.continuous_toFun))⟩

private lemma circleProj_eq :
    SSet.toTop.map leftEnd.{u} ≫ circleProj = SSet.toTop.map rightEnd ≫ circleProj := by
  apply ConcreteCategory.hom_ext
  intro p
  change ULift.up ((edgeCoord (SSet.toTop.map leftEnd p) : ℝ) : CircleT) =
    ULift.up ((edgeCoord (SSet.toTop.map rightEnd p) : ℝ) : CircleT)
  rw [leftEnd_coord, rightEnd_coord]
  simp [AddCircle.coe_period]

private def circleCofork : Cofork (SSet.toTop.map leftEnd.{u}) (SSet.toTop.map rightEnd) :=
  Cofork.ofπ circleProj circleProj_eq

private lemma circleProj_surj : Function.Surjective (circleProj.{u}) := by
  intro y
  have hm : y.down ∈ (fun x : ℝ => (x : CircleT)) '' Set.Icc (0 : ℝ) (0 + 1) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact Set.mem_univ _
  obtain ⟨x, hx, he⟩ := hm
  refine ⟨edgeCoord'.symm ⟨x, hx⟩, ?_⟩
  change ULift.up ((edgeCoord' (edgeCoord'.symm ⟨x, hx⟩) : ℝ) : CircleT) = y
  rw [Homeomorph.apply_symm_apply]
  exact congrArg ULift.up he

private def circleCoforkColimit : IsColimit circleCofork.{u} := by
  refine Cofork.IsColimit.mk' _ fun s => ?_
  let H := AddCircle.homeoIccQuot (1 : ℝ) 0
  let f := s.π.hom.comp (homeoCM edgeCoord'.symm)
  have hf : ∀ x y, AddCircle.EndpointIdent (1 : ℝ) 0 x y → f x = f y := by
    rintro _ _ ⟨⟩
    have h := ConcreteCategory.congr_hom s.condition (default : SSet.toTop.obj PtS)
    have h₀ : edgeCoord' (SSet.toTop.map leftEnd (default : SSet.toTop.obj PtS)) =
        ⟨0, by norm_num⟩ := Subtype.ext (congrArg (fun t : I => (t : ℝ)) (leftEnd_coord _))
    have h₁ : edgeCoord' (SSet.toTop.map rightEnd (default : SSet.toTop.obj PtS)) =
        ⟨0 + 1, by norm_num⟩ := by
      apply Subtype.ext
      change (edgeCoord (SSet.toTop.map rightEnd default) : ℝ) = 0 + 1
      simpa using congrArg (fun t : I => (t : ℝ)) (rightEnd_coord _)
    change s.π (SSet.toTop.map leftEnd default) = s.π (SSet.toTop.map rightEnd default) at h
    rw [← h₀, ← h₁]
    change s.π (edgeCoord'.symm (edgeCoord' (SSet.toTop.map leftEnd default))) =
      s.π (edgeCoord'.symm (edgeCoord' (SSet.toTop.map rightEnd default)))
    let ev (x : SSet.toTop.obj EdgeS.{u}) := s.π x
    exact (congrArg ev (edgeCoord'.symm_apply_apply _)).trans
      (h.trans (congrArg ev (edgeCoord'.symm_apply_apply _)).symm)
  let lift : C(Quot (AddCircle.EndpointIdent (1 : ℝ) 0), s.pt) :=
    ⟨Quot.lift f hf, continuous_quot_lift _ f.continuous⟩
  let d : TopCat.of (ULift.{u} CircleT) ⟶ s.pt :=
    TopCat.ofHom (lift.comp ((homeoCM H).comp (homeoCM Homeomorph.ulift)))
  have hd : circleCofork.π ≫ d = s.π := by
    apply ConcreteCategory.hom_ext
    intro x
    have hx : H.symm (Quot.mk _ (edgeCoord' x)) = ((edgeCoord' x : ℝ) : CircleT) := rfl
    change lift (H ((edgeCoord' x : ℝ) : CircleT)) = s.π x
    rw [← hx, Homeomorph.apply_symm_apply]
    change s.π (edgeCoord'.symm (edgeCoord' x)) = s.π x
    rw [Homeomorph.symm_apply_apply]
  refine ⟨d, hd, ?_⟩
  intro m hm
  apply ConcreteCategory.hom_ext
  intro y
  obtain ⟨x, rfl⟩ := circleProj_surj y
  exact ConcreteCategory.congr_hom (hm.trans hd.symm) x

private abbrev CircleS : SSet.{u} := coequalizer leftEnd rightEnd

private def circleRawHomeo : SSet.toTop.obj CircleS.{u} ≃ₜ ULift.{u} CircleT :=
  TopCat.homeoOfIso
    ((isColimitOfHasCoequalizerOfPreservesColimit SSet.toTop.{u} leftEnd rightEnd).coconePointUniqueUpToIso
      circleCoforkColimit.{u})

private def kHomeoToCompact {Z : TopCat.{u}} {T : Type u}
    [TopologicalSpace T] [CompactSpace T] [T2Space T] (e : Z ≃ₜ T) : kSpace Z ≃ₜ T where
  toFun x := e (WithTopology.ofTopology x)
  invFun t := WithTopology.toTopology _ (e.symm t)
  left_inv x := by
    change WithTopology.toTopology _ (e.symm (e (WithTopology.ofTopology x))) = x
    rw [e.symm_apply_apply]
    rfl
  right_inv t := by simp
  continuous_toFun := e.continuous.comp (forgetK Z).continuous
  continuous_invFun :=
    (compactProbe (K := CompHaus.of T) (homeoCM e.symm)).continuous

private def circleHomeo : kSpace (SSet.toTop.obj CircleS.{u}) ≃ₜ ULift.{u} CircleT :=
  kHomeoToCompact circleRawHomeo

private abbrev ZeroS := SimplexCategory.mk 0
private abbrev zeroCoord : simplex ZeroS := stdSimplex.vertex 0

private def collapse {W : SimpSpace.{u}} {Z : TopCat.{u}}
    (e : ∀ n, W.obj n ≃ₜ Z)
    (hn : ∀ {n m} (a : n ⟶ m) x, e m (W.map a x) = e n x) :
    realize W ≃ₜ Z := by
  let p := realizeLift (fun n => (homeoCM (e (op n))).comp ⟨Prod.fst, continuous_fst⟩)
    (fun a x _ => hn a.op x)
  let i : C(Z, realize W) :=
    (cell ZeroS).comp ((homeoCM (e (op ZeroS)).symm).prodMk (.const _ zeroCoord))
  refine ⟨⟨p, i, ?_, ?_⟩, p.continuous, i.continuous⟩
  · intro w
    refine Quot.inductionOn w ?_
    rintro ⟨n, x, t⟩
    let a := SimplexCategory.const n ZeroS 0
    have hx : W.map a.op ((e (op ZeroS)).symm (e (op n) x)) = x := by
      apply (e (op n)).injective
      rw [hn a.op, Homeomorph.apply_symm_apply]
    have ht : simplexMap a t = zeroCoord := Subsingleton.elim _ _
    change cell ZeroS ((e (op ZeroS)).symm (e (op n) x), zeroCoord) = cell n (x, t)
    have he := Quot.sound (RealizationRel.glue a ((e (op ZeroS)).symm (e (op n) x)) t)
    change cell n (W.map a.op ((e (op ZeroS)).symm (e (op n) x)), t) =
      cell ZeroS ((e (op ZeroS)).symm (e (op n) x), simplexMap a t) at he
    rw [hx, ht] at he
    exact he.symm
  · intro z
    exact (e (op ZeroS)).apply_symm_apply z

private def realCircleQuot : C(ℝ, CircleT) :=
  ⟨fun x => (x : CircleT), AddCircle.continuous_mk' 1⟩

private def realInterval : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

private lemma circleLoop_nonhomotopic :
    ¬ (ContinuousMap.const I (0 : CircleT)).HomotopicRel (realCircleQuot.comp realInterval) {0, 1} := by
  intro h
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have h₀ : ContinuousMap.const I (0 : CircleT) 0 = realCircleQuot 0 := rfl
  have h₁ : (realCircleQuot.comp realInterval) 0 = realCircleQuot 0 := rfl
  have he := cov.liftPath_apply_one_eq_of_homotopicRel h 0 h₀ h₁
  have hl : cov.liftPath (realCircleQuot.comp realInterval) 0 h₁ = realInterval :=
    ((cov.eq_liftPath_iff' (Γ := realInterval) h₁).2 ⟨rfl, rfl⟩).symm
  have hz : cov.liftPath (ContinuousMap.const I (0 : CircleT)) 0 h₀ = .const I 0 :=
    cov.liftPath_const (x := (0 : CircleT)) h₀
  rw [hz, hl] at he
  exact zero_ne_one (show (0 : ℝ) = 1 from he)

private lemma circleFiber_nontrivial {Z W : TopCat.{u}} [Subsingleton Z]
    (f : C(Z, W)) (a : Z) (e : W ≃ₜ CircleT) :
    ¬ Subsingleton (ZerothHomotopy (hofib f (f a))) := by
  intro hs
  let b := f a
  let z := e b
  let center : C(W, CircleT) := ⟨fun w => e w - z, e.continuous.sub continuous_const⟩
  let gen : C(I, W) :=
    ⟨fun t => e.symm (realCircleQuot (realInterval t) + z),
      e.symm.continuous.comp ((realCircleQuot.continuous.comp realInterval.continuous).add
        continuous_const)⟩
  have close : ∀ t : I, t ∈ ({0, 1} : Set I) → gen t = b := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · change e.symm ((0 : ℝ) + z) = b
      simp [z]
    · change e.symm ((1 : ℝ) + z) = b
      simp [AddCircle.coe_period, z]
  let p₀ : hofib f b := fiberPoint a rfl
  let p₁ : hofib f b := WithTopology.toTopology _ ⟨(a, gen), close 0 (by simp), close 1 (by simp)⟩
  have hp : ZerothHomotopy.mk p₀ = ZerothHomotopy.mk p₁ := hs.elim _ _
  obtain ⟨P⟩ : Joined p₀ p₁ := Quotient.exact hp
  let paths : C(I, C(I, W)) :=
    ⟨fun t => (WithTopology.ofTopology (P t)).val.2,
      continuous_snd.comp (continuous_subtype_val.comp ((forgetK _).continuous.comp P.continuous))⟩
  let H : C(I × I, CircleT) := ⟨fun s => center (paths s.1 s.2),
    center.continuous.comp (continuous_eval.comp
      ((paths.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  apply circleLoop_nonhomotopic
  refine ⟨{ toHomotopy := { toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_ }
            prop' := ?_ }⟩
  · intro t
    change center ((WithTopology.ofTopology (P 0)).val.2 t) = 0
    rw [P.source]
    exact sub_self z
  · intro t
    change center ((WithTopology.ofTopology (P 1)).val.2 t) = realCircleQuot (realInterval t)
    rw [P.target]
    change e (e.symm (realCircleQuot (realInterval t) + z)) - z = _
    rw [e.apply_symm_apply, add_sub_cancel_right]
  · intro s t ht
    let q := WithTopology.ofTopology (P s)
    change center (q.val.2 t) = 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · rw [q.property.1, Subsingleton.elim q.val.1 a]
      exact sub_self z
    · rw [q.property.2]
      exact sub_self z

private abbrev outer (K : SSet.{u}) : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  (Functor.const _).obj K

private abbrev atLevel (K : SSet.{u}) : TopCat.{u} := kSpace (SSet.toTop.obj K)

private abbrev outMap {K L : SSet.{u}} (g : K ⟶ L) :
    realizedLevels (outer K) ⟶ realizedLevels (outer L) :=
  Functor.whiskerRight ((Functor.const SimplexCategoryᵒᵖ).map g) (SSet.toTop ⋙ kFunctor)

private abbrev atMap {K L : SSet.{u}} (g : K ⟶ L) : C(atLevel K, atLevel L) :=
  ((SSet.toTop ⋙ kFunctor).map g).hom

private lemma outIdent (K : SSet.{u}) {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m)
    (x : atLevel K) : (realizedLevels (outer K)).map a x = x := by
  change ((SSet.toTop ⋙ kFunctor).map (𝟙 K)) x = x
  exact ConcreteCategory.congr_hom ((SSet.toTop ⋙ kFunctor).map_id K) x

private def outPoint {K : SSet.{u}} (x : atLevel K) : LevelPoint (realizedLevels (outer K)) :=
  ⟨fun _ => x, fun a => outIdent K a x⟩

private def outCollapse (K : SSet.{u}) : realize (realizedLevels (outer K)) ≃ₜ atLevel K :=
  collapse (fun _ => Homeomorph.refl _) (outIdent K)

private abbrev actualFiber {K L : SSet.{u}} (g : K ⟶ L) (b : atLevel L) :=
  hofib (atMap g) b

private lemma outFiberIdent {K L : SSet.{u}} (g : K ⟶ L) (b : atLevel L)
    {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) (x : actualFiber g b) :
    (levelFiber (outMap g) (outPoint b)).map a x = x := by
  apply WithTopology.ofTopology_injective
  apply Subtype.ext
  apply Prod.ext
  · exact outIdent K a _
  · ext t
    exact outIdent L a _

private def outFiberCollapse {K L : SSet.{u}} (g : K ⟶ L) (b : atLevel L) :
    realize (levelFiber (outMap g) (outPoint b)) ≃ₜ actualFiber g b :=
  collapse (fun _ => Homeomorph.refl _) (outFiberIdent g b)

private def outComparisonHomeo {K L : SSet.{u}} (g : K ⟶ L) (b : atLevel L) :
    kSpace (realize (levelFiber (outMap g) (outPoint b))) ≃ₜ
      hofib (realizeMap (outMap g)) (realizePoint (outPoint b)) := by
  let F := comparison (outMap g) (outPoint b)
  let a := outCollapse K
  let c := outCollapse L
  let E := outFiberCollapse g b
  have hc : ∀ x, c (realizeMap (outMap g) x) = atMap g (a x) := by
    intro x
    refine Quot.inductionOn x ?_
    rintro ⟨n, p, t⟩
    rfl
  let k := fiberMap (b := realizePoint (outPoint b)) (b' := b) (homeoCM a) (homeoCM c) hc rfl
  have hk : Function.Injective k := by
    intro p q hp
    apply WithTopology.ofTopology_injective
    apply Subtype.ext
    apply Prod.ext
    · exact a.injective (congrArg (fun v : actualFiber g b => (WithTopology.ofTopology v).val.1) hp)
    · ext t
      exact c.injective (congrArg (fun v : actualFiber g b => (WithTopology.ofTopology v).val.2 t) hp)
  have hF (x : realize (levelFiber (outMap g) (outPoint b))) :
      k (F (WithTopology.toTopology _ x)) = E x := by
    refine Quot.inductionOn x ?_
    rintro ⟨n, p, t⟩
    apply WithTopology.ofTopology_injective
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext s
      rfl
  let inv := kLift ((homeoCM E.symm).comp k)
  refine ⟨⟨F, inv, ?_, ?_⟩, F.continuous, inv.continuous⟩
  · intro x
    change WithTopology.toTopology _ (E.symm (k (F x))) = x
    have hx := hF (WithTopology.ofTopology x)
    change k (F x) = E (WithTopology.ofTopology x) at hx
    rw [hx, Homeomorph.symm_apply_apply]
    rfl
  · intro y
    apply hk
    change k (F (WithTopology.toTopology _ (E.symm (k y)))) = k y
    rw [hF, Homeomorph.apply_symm_apply]

private def liftKPath {V : TopCat.{u}} {x y : V} (p : Path x y) :
    Path (WithTopology.toTopology (kTopology V) x) (WithTopology.toTopology (kTopology V) y) where
  toFun t := WithTopology.toTopology _ (p t)
  continuous_toFun :=
    ((compactProbe (K := CompHaus.of (ULift.{u} I))
      (p.toContinuousMap.comp (homeoCM Homeomorph.ulift))).continuous.comp continuous_uliftUp)
  source' := congrArg (WithTopology.toTopology _) p.source
  target' := congrArg (WithTopology.toTopology _) p.target

private lemma homeoFiber_pathConnected {V W : TopCat.{u}} (F : C(V, W))
    (e : V ≃ₜ W) (he : ∀ x, e x = F x) (x : V) :
    PathConnectedSpace (hofib F (F x)) := by
  let base := fiberPoint x (rfl : F x = F x)
  suffices h : ∀ p : hofib F (F x), Joined p base by
    exact ⟨⟨base⟩, fun p q => (h p).trans (h q).symm⟩
  intro p
  let q := WithTopology.ofTopology p
  let tail : C(I × I, I) :=
    ⟨fun t => unitInterval.symm (unitInterval.symm t.1 * unitInterval.symm t.2),
      unitInterval.continuous_symm.comp
        ((unitInterval.continuous_symm.comp continuous_fst).mul
          (unitInterval.continuous_symm.comp continuous_snd))⟩
  have ht₀ (s : I) : tail (0, s) = s := by simp [tail]
  have ht₁ (s : I) : tail (1, s) = 1 := by simp [tail]
  have h₀ (s : I) : tail (s, 0) = s := by simp [tail]
  have h₁ (s : I) : tail (s, 1) = 1 := by simp [tail]
  let v := ((homeoCM e.symm).comp q.val.2).prodMk (q.val.2.comp tail).curry
  have hv (t : I) : (v t).2 0 = F (v t).1 ∧ (v t).2 1 = F x := by
    constructor
    · change q.val.2 (tail (t, 0)) = F (e.symm (q.val.2 t))
      exact (congrArg q.val.2 (h₀ t)).trans
        ((e.apply_symm_apply (q.val.2 t)).symm.trans (he _))
    · change q.val.2 (tail (t, 1)) = F x
      rw [h₁, q.property.2]
  let p' : Path q (WithTopology.ofTopology base) :=
    { toFun := fun t => ⟨v t, hv t⟩
      continuous_toFun := v.continuous.subtype_mk hv
      source' := by
        apply Subtype.ext
        apply Prod.ext
        · change e.symm (q.val.2 0) = q.val.1
          exact (congrArg e.symm (q.property.1.trans (he _).symm)).trans (e.symm_apply_apply _)
        · ext s
          exact congrArg q.val.2 (ht₀ s)
      target' := by
        apply Subtype.ext
        apply Prod.ext
        · change e.symm (q.val.2 1) = x
          exact (congrArg e.symm (q.property.2.trans (he x).symm)).trans (e.symm_apply_apply x)
        · ext s
          change q.val.2 (tail (1, s)) = F x
          rw [ht₁, q.property.2] }
  exact ⟨liftKPath (V := TopCat.of (fiberSubtype F (F x))) p'⟩

private lemma discreteSubsingleton (P : Type u) [Subsingleton P] : Subsingleton (disc P) :=
  ⟨fun x y => WithTopology.ofTopology_injective _ (Subsingleton.elim _ _)⟩

private lemma realizeSubsingleton {W : SimpSpace.{u}} (p : LevelPoint W)
    (hs : ∀ n, Subsingleton (W.obj n)) : Subsingleton (realize W) := by
  suffices h : ∀ w : realize W, w = realizePoint p by
    exact ⟨fun x y => (h x).trans (h y).symm⟩
  intro w
  refine Quot.inductionOn w ?_
  rintro ⟨n, x, t⟩
  let a := SimplexCategory.const n ZeroS 0
  have hx : x = W.map a.op (p.pt (op ZeroS)) := (hs _).elim _ _
  have ht : simplexMap a t = zeroCoord := Subsingleton.elim _ _
  have hg := Quot.sound (RealizationRel.glue a (p.pt (op ZeroS)) t)
  change cell n (W.map a.op (p.pt (op ZeroS)), t) = cell ZeroS (p.pt (op ZeroS), simplexMap a t) at hg
  rw [← hx, ht] at hg
  exact hg

private lemma componentMap_ident {Z : TopCat.{u}} (g : Z ⟶ Z) (hg : ∀ z, g z = z)
    (x : components.obj Z) : components.map g x = x := by
  have h : g = 𝟙 Z := by
    apply ConcreteCategory.hom_ext
    exact hg
  exact ConcreteCategory.congr_hom ((congrArg components.map h).trans (components.map_id Z)) x

private lemma componentTargetSubsingleton {K L : SSet.{u}} [PathConnectedSpace (atLevel K)]
    [PathConnectedSpace (atLevel L)] (g : K ⟶ L) (a : atLevel K) (b : atLevel L) :
    Subsingleton (hofib (realizeMap (levelComponentsMap (outMap g)))
      (realizePoint (componentPoint (outPoint b)))) := by
  letI : Subsingleton (realize (levelComponents (realizedLevels (outer K)))) :=
    realizeSubsingleton (componentPoint (outPoint a))
      (fun _ => discreteSubsingleton (ZerothHomotopy (atLevel K)))
  letI : Subsingleton (realize (levelComponents (realizedLevels (outer L)))) :=
    realizeSubsingleton (componentPoint (outPoint b))
      (fun _ => discreteSubsingleton (ZerothHomotopy (atLevel L)))
  refine ⟨fun x y => WithTopology.ofTopology_injective _ (Subtype.ext (Prod.ext ?_ ?_))⟩
  · exact Subsingleton.elim _ _
  · ext t
    exact Subsingleton.elim _ _

private lemma componentDefect_not_pathConnected {K L : SSet.{u}}
    [PathConnectedSpace (atLevel K)] [PathConnectedSpace (atLevel L)]
    (g : K ⟶ L) (a : atLevel K) (b : atLevel L)
    (hn : ¬ Subsingleton (ZerothHomotopy (actualFiber g b)))
    (y : kSpace (realize (levelComponents (levelFiber (outMap g) (outPoint b))))) :
    ¬ PathConnectedSpace
      (hofib (componentComparison (outMap g) (outPoint b))
        (componentComparison (outMap g) (outPoint b) y)) := by
  intro hp
  let G := componentComparison (outMap g) (outPoint b)
  let E : realize (levelComponents (levelFiber (outMap g) (outPoint b))) ≃ₜ
      disc (ZerothHomotopy (actualFiber g b)) :=
    collapse (fun _ => Homeomorph.refl _)
      (fun a x => componentMap_ident _ (outFiberIdent g b a) x)
  let pr : C(hofib G (G y), disc (ZerothHomotopy (actualFiber g b))) :=
    (homeoCM E).comp ((forgetK _).comp
      ⟨fun p => (WithTopology.ofTopology p).val.1,
        continuous_fst.comp (continuous_subtype_val.comp (forgetK _).continuous)⟩)
  letI := componentTargetSubsingleton g a b
  have hpr : Function.Surjective pr := by
    intro w
    let x : kSpace (realize (levelComponents (levelFiber (outMap g) (outPoint b)))) :=
      WithTopology.toTopology _ (E.symm w)
    refine ⟨fiberPoint x (Subsingleton.elim (G x) (G y)), ?_⟩
    exact E.apply_symm_apply w
  letI : PathConnectedSpace (disc (ZerothHomotopy (actualFiber g b))) :=
    hpr.pathConnectedSpace pr.continuous
  letI : DiscreteTopology (disc (ZerothHomotopy (actualFiber g b))) := by
    change DiscreteTopology (WithTopology _ ⊥)
    infer_instance
  letI : Subsingleton (disc (ZerothHomotopy (actualFiber g b))) :=
    subsingleton_of_preconnected_totallyDisconnected
  exact hn ⟨fun x y => WithTopology.toTopology_injective _ (Subsingleton.elim (discPoint x) (discPoint y))⟩

private lemma pathConnectedOfHomotopyEquiv {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    [PathConnectedSpace V] (e : ContinuousMap.HomotopyEquiv V W) : PathConnectedSpace W := by
  obtain ⟨H⟩ := e.right_inv
  refine ⟨⟨e (Classical.arbitrary V)⟩, fun x y => ?_⟩
  exact (show Joined (e (e.invFun x)) x from ⟨H.evalAt x⟩).symm.trans
    (((PathConnectedSpace.joined (e.invFun x) (e.invFun y)).map e.continuous).trans
      (show Joined (e (e.invFun y)) y from ⟨H.evalAt y⟩))

private lemma homotopyOfEqual {V W : TopCat.{u}} (m : C(V, W)) {p q : V → W}
    (hp : ∀ v, m v = p v) (hq : ∀ v, m v = q v) : HasHomotopy p q := by
  let pr : C(ULift.{u} I × V, V) := ⟨Prod.snd, continuous_snd⟩
  exact ⟨m.comp (pr.comp (forgetK _)), hp, hq⟩

private def outHSpace (K : SSet.{u}) [PathConnectedSpace (atLevel K)] (a : atLevel K)
    (m : C(atLevel K × atLevel K, atLevel K))
    (hl : ∀ x, m (a, x) = x) (hr : ∀ x, m (x, a) = x) :
    GroupCompleteHSpace (realizedLevels (outer K)) where
  unit := outPoint a
  mul _ := m.comp (forgetK _)
  natural_mul c x y := by
    change (realizedLevels (outer K)).map c (m (x, y)) =
      m ((realizedLevels (outer K)).map c x, (realizedLevels (outer K)).map c y)
    exact (outIdent K c (m (x, y))).trans
      (congrArg₂ (fun x y : atLevel K => m (x, y)) (outIdent K c x) (outIdent K c y)).symm
  left_unit _ := homotopyOfEqual (ContinuousMap.id _) (fun x => (hl x).symm) (fun _ => rfl)
  right_unit _ := homotopyOfEqual (ContinuousMap.id _) (fun x => (hr x).symm) (fun _ => rfl)
  component_group _ := (Equiv.punitOfNonemptyOfSubsingleton :
    ZerothHomotopy (atLevel K) ≃ PUnit.{1}).group
  component_one _ := (inferInstance : Subsingleton (ZerothHomotopy (atLevel K))).elim _ _
  component_mul _ _ _ := (inferInstance : Subsingleton (ZerothHomotopy (atLevel K))).elim _ _

private abbrev pointToCircle : PtS.{u} ⟶ CircleS.{u} :=
  leftEnd.{u} ≫ coequalizer.π leftEnd.{u} rightEnd.{u}

private structure PointCircleExample where
  A : GroupCompleteHSpace (realizedLevels (outer PtS.{u}))
  B : GroupCompleteHSpace (realizedLevels (outer CircleS.{u}))
  h : ∀ n, (outMap pointToCircle).app n (A.unit.pt n) = B.unit.pt n
  hm : PreservesMultiplication A B (outMap pointToCircle)
  reject :
    let F := comparison (outMap pointToCircle) B.unit
    let G := componentComparison (outMap pointToCircle) B.unit
    let p := levelFiberPoint A.unit B.unit h
    let x := WithTopology.toTopology _ (realizePoint p)
    let y := WithTopology.toTopology _ (realizePoint (componentPoint p))
    ¬ Nonempty (ContinuousMap.HomotopyEquiv (hofib F (F x)) (hofib G (G y)))

private def pointCircleExample : PointCircleExample.{u} := by
  let g := pointToCircle.{u}
  let a : atLevel PtS := WithTopology.toTopology _ default
  let b : atLevel CircleS := atMap g a
  letI : Subsingleton (atLevel PtS) :=
    ⟨fun x y => WithTopology.ofTopology_injective _
      ((inferInstance : Subsingleton (SSet.toTop.obj PtS)).elim _ _)⟩
  letI : Nonempty (atLevel PtS) := ⟨a⟩
  letI : PathConnectedSpace (atLevel PtS) := inferInstance
  let e : atLevel CircleS ≃ₜ CircleT := circleHomeo.trans Homeomorph.ulift
  letI : PathConnectedSpace CircleT := inferInstance
  letI : PathConnectedSpace (atLevel CircleS) := e.symm.surjective.pathConnectedSpace e.symm.continuous
  let mulY : C(atLevel CircleS × atLevel CircleS, atLevel CircleS) :=
    ⟨fun p => e.symm (e p.1 + e p.2 - e b),
      e.symm.continuous.comp (((e.continuous.comp continuous_fst).add
        (e.continuous.comp continuous_snd)).sub continuous_const)⟩
  have hl (x : atLevel CircleS) : mulY (b, x) = x := by
    change e.symm (e b + e x - e b) = x
    rw [add_comm (e b) (e x), add_sub_cancel_right, Homeomorph.symm_apply_apply]
  have hr (x : atLevel CircleS) : mulY (x, b) = x := by
    change e.symm (e x + e b - e b) = x
    rw [add_sub_cancel_right, Homeomorph.symm_apply_apply]
  let A := outHSpace PtS a (.const _ a) (fun _ => Subsingleton.elim _ _)
    (fun _ => Subsingleton.elim _ _)
  let B := outHSpace CircleS b mulY hl hr
  have h : ∀ n, (outMap g).app n (A.unit.pt n) = B.unit.pt n := fun _ => rfl
  have hm : PreservesMultiplication A B (outMap g) := by
    intro n
    refine homotopyOfEqual (V := kProduct (atLevel PtS) (atLevel PtS))
      (W := atLevel CircleS) (ContinuousMap.const _ b) (fun _ => rfl) ?_
    intro p
    change b = mulY (atMap g (WithTopology.ofTopology p).1, atMap g (WithTopology.ofTopology p).2)
    rw [Subsingleton.elim (WithTopology.ofTopology p).1 a,
      Subsingleton.elim (WithTopology.ofTopology p).2 a]
    exact (hl b).symm
  refine ⟨A, B, h, hm, ?_⟩
  let p := levelFiberPoint (f := outMap g) (outPoint a) (outPoint b) h
  let x : kSpace (realize (levelFiber (outMap g) (outPoint b))) :=
    WithTopology.toTopology _ (realizePoint p)
  let y : kSpace (realize (levelComponents (levelFiber (outMap g) (outPoint b)))) :=
    WithTopology.toTopology _ (realizePoint (componentPoint p))
  change ¬ Nonempty (ContinuousMap.HomotopyEquiv
    (hofib (comparison (outMap g) (outPoint b)) (comparison (outMap g) (outPoint b) x))
    (hofib (componentComparison (outMap g) (outPoint b))
      (componentComparison (outMap g) (outPoint b) y)))
  rintro ⟨equiv⟩
  have hp := homeoFiber_pathConnected (comparison (outMap g) (outPoint b))
    (outComparisonHomeo g b) (fun _ => rfl) x
  have hn := circleFiber_nontrivial (atMap g) a e
  exact componentDefect_not_pathConnected g a b hn y
    (@pathConnectedOfHomotopyEquiv _ _ _ _ hp equiv)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_148802.main) := by
  intro universal
  exact pointCircleExample.reject
    (universal ((Functor.const SimplexCategoryᵒᵖ).map pointToCircle)
      pointCircleExample.A pointCircleExample.B pointCircleExample.h pointCircleExample.hm)
