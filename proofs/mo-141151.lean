import OMAStatements.S_mo_141151

/- Crux. For every universe v, letting B be the reduced suspension of the
   discrete two-point space ULift.{v} Bool pointed at false,
   ∃ p : loops (Q B), ¬ Joined p (Path.refl (Q B).point).
   The witness comes from the loop over true in the suspension coordinate. -/

open OMA.S_mo_141151 Set Topology Function
open scoped unitInterval

universe u v w

/- A compact homotopy in the telescope lies in an open finite prefix. -/

private def forward (A : BasedSpace.{u}) {m n : ℕ} (h : m ≤ n) :
    C((stage A m).carrier, (stage A n).carrier) :=
  Nat.leRecOn (C := fun k => C((stage A m).carrier, (stage A k).carrier)) h
    (fun {k} f => (transition A k).toContinuousMap.comp f) (ContinuousMap.id _)

private theorem forward_zero (A : BasedSpace.{u}) (n : ℕ) :
    forward A (le_refl n) = ContinuousMap.id _ := by
  exact Nat.leRecOn_self _

private theorem forward_succ (A : BasedSpace.{u}) {m n : ℕ} (h : m ≤ n) :
    forward A (h.trans (Nat.le_succ n)) =
      (transition A n).toContinuousMap.comp (forward A h) := by
  exact Nat.leRecOn_succ h _

private theorem forward_comp (A : BasedSpace.{u}) {m n : ℕ} (h : m + 1 ≤ n) :
    forward A ((Nat.le_succ m).trans h) =
      (forward A h).comp (transition A m).toContinuousMap := by
  induction n, h using Nat.le_induction with
  | base => rw [forward_zero, ContinuousMap.id_comp, forward_succ A (le_refl m),
      forward_zero, ContinuousMap.comp_id]
  | succ n h ih =>
    rw [forward_succ A ((Nat.le_succ m).trans h), forward_succ A h, ih,
      ContinuousMap.comp_assoc]

private def teleHeight (A : BasedSpace.{u}) :
    C((stabilizationTelescope A).carrier, ℝ) := by
  let height : telescopePieces A → ℝ := fun x => x.1 + (x.2.2 : ℝ)
  have sound : ∀ x y, telescopeRel A x y → height x = height y := by
    rintro _ _ ⟨n, x⟩
    simp [height, Nat.cast_succ]
  exact ⟨Quot.lift height sound, continuous_quot_lift sound (by
    rw [continuous_sigma_iff]
    intro n
    change Continuous (fun a : (stage A n).carrier × I => (n : ℝ) + (a.2 : ℝ))
    fun_prop)⟩

private theorem teleHeight_mk (A : BasedSpace.{u}) (x : telescopePieces A) :
    teleHeight A (Quot.mk _ x : (stabilizationTelescope A).carrier) =
      x.1 + (x.2.2 : ℝ) := rfl

private def inPrefix (A : BasedSpace.{u}) (n : ℕ) :
    Set (stabilizationTelescope A).carrier := {x | teleHeight A x < (n : ℝ) + 1}

private theorem isOpen_inPrefix (A : BasedSpace.{u}) (n : ℕ) :
    IsOpen (inPrefix A n) := isOpen_lt (teleHeight A).continuous continuous_const

private theorem inPrefix_index (A : BasedSpace.{u}) {n : ℕ} {x : telescopePieces A}
    (hx : teleHeight A (Quot.mk _ x : (stabilizationTelescope A).carrier) <
      (n : ℝ) + 1) : x.1 ≤ n := by
  have h : (x.1 : ℝ) < (n + 1 : ℕ) := by
    rw [Nat.cast_succ]
    rw [teleHeight_mk] at hx
    linarith [x.2.2.2.1]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast h)

private noncomputable def prefixProjection (A : BasedSpace.{u}) (n : ℕ) :
    C(inPrefix A n, (stage A n).carrier) := by
  classical
  let q : telescopePieces A → (stabilizationTelescope A).carrier := Quot.mk _
  let raw : telescopePieces A → (stage A n).carrier := fun x =>
    if hx : x.1 ≤ n then forward A hx x.2.1 else (stage A n).point
  let lift : telescopePieces A → (stage A n).carrier := fun x =>
    if q x ∈ inPrefix A n then raw x else (stage A n).point
  have hs : ∀ x y, telescopeRel A x y → lift x = lift y := by
    rintro _ _ ⟨k, x⟩
    have heq : q ⟨k, (x, 1)⟩ = q ⟨k + 1, ((transition A k).toContinuousMap x, 0)⟩ :=
      Quot.sound (telescopeRel.glue k x)
    by_cases hk : q ⟨k + 1, ((transition A k).toContinuousMap x, 0)⟩ ∈ inPrefix A n
    · have hk' : k + 1 ≤ n := inPrefix_index A hk
      simp only [lift, heq, hk, if_true, raw, dif_pos hk', dif_pos ((Nat.le_succ k).trans hk')]
      exact DFunLike.congr_fun (forward_comp A hk') x
    · simp [lift, heq, hk]
  let f : (stabilizationTelescope A).carrier → (stage A n).carrier := Quot.lift lift hs
  refine ⟨fun x => f x.val, ?_⟩
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  rw [(hq.restrictPreimage_isOpen (isOpen_inPrefix A n)).continuous_iff]
  change Continuous ((q ⁻¹' inPrefix A n).domRestrict (f ∘ q))
  apply continuousOn_iff_continuous_domRestrict.mp
  have hraw : Continuous raw := by
    rw [continuous_sigma_iff]
    intro k
    by_cases hk : k ≤ n
    · simpa only [raw, dif_pos hk, Function.comp_def] using (forward A hk).continuous.comp
        (continuous_fst : Continuous (Prod.fst : (stage A k).carrier × I → _))
    · simpa only [raw, dif_neg hk] using
        (continuous_const : Continuous (fun _ : (stage A k).carrier × I => (stage A n).point))
  exact (hraw.continuousOn.congr fun x hx => if_pos hx)

private theorem prefixProjection_mk (A : BasedSpace.{u}) (n : ℕ)
    (x : telescopePieces A)
    (hx : (Quot.mk (telescopeRel A) x : (stabilizationTelescope A).carrier) ∈ inPrefix A n) :
    prefixProjection A n ⟨Quot.mk _ x, hx⟩ = forward A (inPrefix_index A hx) x.2.1 := by
  classical
  unfold prefixProjection
  dsimp only [ContinuousMap.coe_mk, Quot.lift]
  exact (if_pos hx).trans (dif_pos (inPrefix_index A hx))

private theorem forward_point (A : BasedSpace.{u}) {m n : ℕ} (h : m ≤ n) :
    forward A h (stage A m).point = (stage A n).point := by
  induction n, h using Nat.le_induction with
  | base => rw [forward_zero]; rfl
  | succ n h ih =>
    rw [forward_succ A h, ContinuousMap.comp_apply, ih]
    exact (transition A n).map_point

private def intoStage (A : BasedSpace.{u}) (n : ℕ) : BasedMap A (stage A n) where
  toContinuousMap := forward A (Nat.zero_le n)
  map_point := forward_point A _

private def intoTelescope (A : BasedSpace.{u}) : BasedMap A (stabilizationTelescope A) where
  toContinuousMap :=
    ⟨fun x => Quot.mk _ ⟨0, (x, 0)⟩,
      continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const))⟩
  map_point := rfl

private theorem finiteStageNull (A : BasedSpace.{u}) (p : loops A)
    (hn : Joined ((loopMap (intoTelescope A)).toContinuousMap p)
      (Path.refl (stabilizationTelescope A).point)) :
    ∃ n, Joined ((loopMap (intoStage A n)).toContinuousMap p) (Path.refl (stage A n).point) := by
  obtain ⟨P⟩ := hn
  let family : I → loops (stabilizationTelescope A) := fun s => P.toContinuousMap s
  let H : C(I × I, (stabilizationTelescope A).carrier) :=
    ⟨fun z => family z.1 z.2, Path.continuous_uncurry_iff.mpr P.continuous⟩
  obtain ⟨a, ha⟩ := isCompact_univ.bddAbove_image ((teleHeight A).continuous.comp H.continuous).continuousOn
  obtain ⟨n, hna⟩ := exists_nat_gt a
  have hH (z : I × I) : H z ∈ inPrefix A n := by
    have haz : teleHeight A (H z) ≤ a := ha ⟨z, mem_univ _, rfl⟩
    show teleHeight A (H z) < (n : ℝ) + 1
    linarith
  let K : C(I × I, (stage A n).carrier) :=
    (prefixProjection A n).comp ⟨fun z => ⟨H z, hH z⟩, H.continuous.subtype_mk hH⟩
  have hfirst (t : I) : K (0, t) = forward A (Nat.zero_le n) (p t) := by
    have hEq : H (0, t) = Quot.mk (telescopeRel A) ⟨0, (p t, 0)⟩ := congrArg (fun q : loops (stabilizationTelescope A) => q t) P.source
    change prefixProjection A n ⟨H (0, t), hH _⟩ = _
    have hpref : (Quot.mk (telescopeRel A) ⟨0, (p t, 0)⟩ :
        (stabilizationTelescope A).carrier) ∈ inPrefix A n := hEq ▸ hH _
    rw [show (⟨H (0, t), hH _⟩ : inPrefix A n) = ⟨Quot.mk _ ⟨0, (p t, 0)⟩, hpref⟩
        from Subtype.ext hEq]
    exact prefixProjection_mk A n ⟨0, (p t, 0)⟩ hpref
  have hbase (z : I × I) (hz : H z = (stabilizationTelescope A).point) :
      K z = (stage A n).point := by
    change prefixProjection A n ⟨H z, hH _⟩ = _
    have hpref : (stabilizationTelescope A).point ∈ inPrefix A n := hz ▸ hH z
    rw [show (⟨H z, hH _⟩ : inPrefix A n) = ⟨(stabilizationTelescope A).point, hpref⟩ from Subtype.ext hz]
    exact (prefixProjection_mk A n ⟨0, (A.point, 0)⟩ hpref).trans (forward_point A _)
  let L : I → loops (stage A n) := fun s =>
    { toContinuousMap := K.comp ((ContinuousMap.const _ s).prodMk (ContinuousMap.id _))
      source' := hbase (s, 0) (family s).source
      target' := hbase (s, 1) (family s).target }
  refine ⟨n, ⟨{ toFun := L
                continuous_toFun := Path.continuous_uncurry_iff.mp K.continuous
                source' := Path.ext (funext hfirst)
                target' := Path.ext (funext fun t => hbase (1, t) ?_) }⟩⟩
  exact congrArg (fun q : loops (stabilizationTelescope A) => q t) P.target

/- Iterating the suspension-loop adjunction carries each stage map to a suspension. -/

private theorem basedMap_ext {A : BasedSpace.{u}} {B : BasedSpace.{v}} {f g : BasedMap A B}
    (h : ∀ a, f.toContinuousMap a = g.toContinuousMap a) : f = g := by
  cases f
  cases g
  congr
  exact ContinuousMap.ext h

private def basedId (A : BasedSpace.{u}) : BasedMap A A :=
  ⟨ContinuousMap.id _, rfl⟩

private def basedConst (A : BasedSpace.{u}) (B : BasedSpace.{v}) : BasedMap A B :=
  ⟨ContinuousMap.const _ B.point, rfl⟩

private def basedComp {A : BasedSpace.{u}} {B : BasedSpace.{v}} {C : BasedSpace.{w}}
    (g : BasedMap B C) (f : BasedMap A B) : BasedMap A C :=
  ⟨g.toContinuousMap.comp f.toContinuousMap, by
    rw [ContinuousMap.comp_apply, f.map_point, g.map_point]⟩

private def adjointMap {A : BasedSpace.{u}} {B : BasedSpace.{v}}
    (f : BasedMap A (loopSpace B)) : BasedMap (suspension A) B := by
  let ev : A.carrier × I → B.carrier := fun z =>
    (show loops B from f.toContinuousMap z.1) z.2
  have hev : Continuous ev := Path.continuous_uncurry_iff.mpr f.toContinuousMap.continuous
  have hbase : ∀ z : A.carrier × I, z.1 = A.point ∨ z.2 = 0 ∨ z.2 = 1 → ev z = B.point := by
    rintro ⟨a, t⟩ (rfl | rfl | rfl)
    · change (show loops B from f.toContinuousMap A.point) t = B.point
      rw [f.map_point]
      rfl
    · exact (show loops B from f.toContinuousMap a).source
    · exact (show loops B from f.toContinuousMap a).target
  let hs : ∀ x y, suspensionRel A x y → ev x = ev y :=
    fun x y h => (hbase x h.1).trans (hbase y h.2).symm
  exact ⟨⟨Quot.lift ev hs, continuous_quot_lift hs hev⟩, hbase _ (Or.inl rfl)⟩

private theorem adjointMap_natural {A : BasedSpace.{u}} {B : BasedSpace.{v}} {C : BasedSpace.{w}}
    (g : BasedMap B C) (f : BasedMap A (loopSpace B)) :
    adjointMap (basedComp (loopMap g) f) = basedComp g (adjointMap f) := by
  apply basedMap_ext
  intro x
  exact Quot.inductionOn x fun _ => rfl

private theorem adjointMap_const (A : BasedSpace.{u}) (B : BasedSpace.{v}) :
    adjointMap (basedConst A (loopSpace B)) = basedConst (suspension A) B := by
  apply basedMap_ext
  intro x
  exact Quot.inductionOn x fun _ => rfl

private def suspensionMap {A : BasedSpace.{u}} {B : BasedSpace.{v}} (f : BasedMap A B) :
    BasedMap (suspension A) (suspension B) :=
  adjointMap (basedComp (suspensionUnit B) f)

private theorem suspensionMap_id (A : BasedSpace.{u}) :
    suspensionMap (basedId A) = basedId (suspension A) := by
  apply basedMap_ext
  intro x
  exact Quot.inductionOn x fun _ => rfl

private theorem suspensionMap_comp {A : BasedSpace.{u}} {B : BasedSpace.{v}} {C : BasedSpace.{w}}
    (g : BasedMap B C) (f : BasedMap A B) :
    suspensionMap (basedComp g f) = basedComp (suspensionMap g) (suspensionMap f) := by
  apply basedMap_ext
  intro x
  exact Quot.inductionOn x fun _ => rfl

private def suspensionMapN {A : BasedSpace.{u}} {B : BasedSpace.{v}}
    (f : BasedMap A B) : (n : ℕ) →
    BasedMap (iteratedSuspension A n) (iteratedSuspension B n)
  | 0 => f
  | n + 1 => suspensionMap (suspensionMapN f n)

private theorem suspensionMapN_id (A : BasedSpace.{u}) (n : ℕ) :
    suspensionMapN (basedId A) n = basedId (iteratedSuspension A n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [suspensionMapN, ih, suspensionMap_id]; rfl

private theorem suspensionMapN_comp {A : BasedSpace.{u}} {B : BasedSpace.{v}} {C : BasedSpace.{w}}
    (g : BasedMap B C) (f : BasedMap A B) (n : ℕ) :
    suspensionMapN (basedComp g f) n = basedComp (suspensionMapN g n) (suspensionMapN f n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [suspensionMapN, ih, suspensionMap_comp]; rfl

private def adjointN : (n : ℕ) → {A : BasedSpace.{u}} → {B : BasedSpace.{v}} →
    BasedMap A (iteratedLoop n B) → BasedMap (iteratedSuspension A n) B
  | 0, _, _, f => f
  | n + 1, _, _, f => adjointMap (adjointN n f)

private theorem adjointN_natural (n : ℕ) {A : BasedSpace.{u}} {B : BasedSpace.{v}}
    {C : BasedSpace.{w}} (g : BasedMap B C) (f : BasedMap A (iteratedLoop n B)) :
    adjointN n (basedComp (iteratedLoopMap n g) f) = basedComp g (adjointN n f) := by
  induction n generalizing B C with
  | zero => rfl
  | succ n ih =>
    change adjointMap (adjointN n (basedComp (iteratedLoopMap n (loopMap g)) f)) = _
    rw [ih (loopMap g) (show BasedMap A (iteratedLoop n (loopSpace B)) from f), adjointMap_natural]
    rfl

private theorem adjointN_const (A : BasedSpace.{u}) (B : BasedSpace.{v}) (n : ℕ) :
    adjointN n (basedConst A (iteratedLoop n B)) = basedConst (iteratedSuspension A n) B := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    change adjointMap (adjointN n (basedConst A (iteratedLoop n (loopSpace B)))) = _
    rw [ih (loopSpace B), adjointMap_const]
    rfl

private abbrev BasedHomotopic {A : BasedSpace.{u}} {B : BasedSpace.{v}}
    (f g : BasedMap A B) :=
  f.toContinuousMap.HomotopicRel g.toContinuousMap {A.point}

private theorem adjointMap_homotopic {A : BasedSpace.{u}} {B : BasedSpace.{v}}
    {f g : BasedMap A (loopSpace B)} (H : BasedHomotopic f g) :
    BasedHomotopic (adjointMap f) (adjointMap g) := by
  obtain ⟨F⟩ := H
  let family (s : I) : BasedMap A (loopSpace B) :=
    ⟨F.toHomotopy.curry s, (F.eq_fst s (by simp)).trans f.map_point⟩
  let G : I × (suspension A).carrier → B.carrier := fun z =>
    (adjointMap (family z.1)).toContinuousMap z.2
  have hG : Continuous G := by
    have hq : IsQuotientMap (Quot.mk (suspensionRel A)) := isQuotientMap_quot_mk
    apply hq.continuous_lift_prod_right
    change Continuous (fun z : I × (A.carrier × I) =>
      (show loops B from F (z.1, z.2.1)) z.2.2)
    have hF : Continuous (fun p : I × A.carrier => (show loops B from F p)) := F.continuous
    exact (continuous_eval : Continuous (fun p : loops B × I => p.1 p.2)).comp
      ((hF.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  refine ⟨{ toFun := G, continuous_toFun := hG
            map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro x
    refine Quot.inductionOn x fun z => ?_
    exact congrArg (fun q : loops B => q z.2) (F.apply_zero z.1)
  · intro x
    refine Quot.inductionOn x fun z => ?_
    exact congrArg (fun q : loops B => q z.2) (F.apply_one z.1)
  · intro s x hx
    have hx' : x = (suspension A).point := hx
    subst x
    exact ((adjointMap (family s)).map_point).trans (adjointMap f).map_point.symm

private theorem adjointN_homotopic (n : ℕ) {A : BasedSpace.{u}} {B : BasedSpace.{v}}
    {f g : BasedMap A (iteratedLoop n B)} (H : BasedHomotopic f g) :
    BasedHomotopic (adjointN n f) (adjointN n g) := by
  induction n generalizing B with
  | zero => exact H
  | succ n ih => exact adjointMap_homotopic (ih H)

section

open CategoryTheory
open scoped Simplicial

private noncomputable def cwCounit (A : BasedSpace.{u}) : BasedMap (cwApproximation A) A where
  toContinuousMap := (sSetTopAdj.counit.app (TopCat.of A.carrier)).hom
  map_point := by
    let X := TopCat.of A.carrier
    let i : Δ[0] ⟶ TopCat.toSSet.obj X := SSet.yonedaEquiv.symm (TopCat.toSSetObj₀Equiv.symm A.point)
    have hi : sSetTopAdj.homEquiv _ _ (TopCat.const (X := |(Δ[0] : SSet.{u})|) A.point) = i := by
      rw [sSetTopAdj_homEquiv_stdSimplex_zero]
      rfl
    have heq := congrArg ((sSetTopAdj.homEquiv _ _).symm) hi
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit] at heq
    exact congrArg (fun f : |(Δ[0] : SSet.{u})| ⟶ X => f default) heq.symm

private noncomputable def singularPathMap (A : BasedSpace.{u}) (p : loops A) :
    TopCat.I.{u} ⟶ TopCat.of A.carrier :=
  TopCat.ofHom (p.toContinuousMap.comp ⟨ULift.down, Homeomorph.ulift.continuous⟩)

private noncomputable def realizedPath (A : BasedSpace.{u}) (p : loops A) :
    TopCat.I.{u} ⟶ SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of A.carrier)) :=
  SSet.stdSimplex.toTopObjIsoI.inv ≫
    SSet.toTop.map (SSet.stdSimplex.toSSetObjI ≫ TopCat.toSSet.map (singularPathMap A p))

private theorem realizedPath_endpoint (A : BasedSpace.{u}) (p : loops A) (j : Fin 2) :
    realizedPath A p (ULift.up (if j = 0 then (1 : I) else 0)) = (cwApproximation A).point := by
  let X := TopCat.of A.carrier
  let t : TopCat.I.{u} := ULift.up (if j = 0 then (1 : I) else 0)
  let d : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.δ j
  let i : Δ[0] ⟶ TopCat.toSSet.obj X := SSet.yonedaEquiv.symm (TopCat.toSSetObj₀Equiv.symm A.point)
  have hd : d ≫ SSet.stdSimplex.toSSetObjI = SSet.const (TopCat.toSSetObj₀Equiv.symm t) := by
    fin_cases j
    · exact SSet.stdSimplex.δ_zero_toSSetObjI.{u}
    · exact SSet.stdSimplex.δ_one_toSSetObjI.{u}
  have hδ : SSet.toTop.map d ≫ SSet.stdSimplex.toTopObjIsoI.hom =
      TopCat.const (X := |(Δ[0] : SSet.{u})|) t := by
    apply (sSetTopAdj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, sSetTopAdj_homEquiv_stdSimplex_zero]
    exact hd
  have hδ' : SSet.toTop.map d =
      TopCat.const (X := |(Δ[0] : SSet.{u})|) t ≫ SSet.stdSimplex.toTopObjIsoI.inv := by
    rw [← hδ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hp : singularPathMap A p t = A.point := by
    change p (if j = 0 then 1 else 0) = A.point
    split
    · exact p.target
    · exact p.source
  have hdi : d ≫ (SSet.stdSimplex.toSSetObjI ≫ TopCat.toSSet.map (singularPathMap A p)) = i := by
    rw [← Category.assoc, hd, SSet.const_comp]
    change SSet.const ((TopCat.toSSet.map (singularPathMap A p)).app _
      (TopCat.toSSetObj₀Equiv.symm t)) = SSet.const (TopCat.toSSetObj₀Equiv.symm A.point)
    congr 1
    apply TopCat.toSSetObj₀Equiv.injective
    exact hp
  have hf := congrArg (fun k : Δ[0] ⟶ TopCat.toSSet.obj X => SSet.toTop.map k) hdi
  rw [Functor.map_comp, hδ', Category.assoc] at hf
  exact congrArg (fun f : |(Δ[0] : SSet.{u})| ⟶ SSet.toTop.obj (TopCat.toSSet.obj X) => f default) hf

private noncomputable def liftLoop (A : BasedSpace.{u}) (p : loops A) : loops (cwApproximation A) where
  toContinuousMap := (realizedPath A p).hom.comp ⟨ULift.up, Homeomorph.ulift.symm.continuous⟩
  source' := realizedPath_endpoint A p 1
  target' := realizedPath_endpoint A p 0

private theorem counit_liftLoop (A : BasedSpace.{u}) (p : loops A) :
    (loopMap (cwCounit A)).toContinuousMap (liftLoop A p) = p := by
  have hI :
      SSet.toTop.map SSet.stdSimplex.toSSetObjI.{u} ≫ sSetTopAdj.counit.app TopCat.I.{u} =
        SSet.stdSimplex.toTopObjIsoI.hom :=
    (Adjunction.homEquiv_counit sSetTopAdj _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have h : realizedPath A p ≫ sSetTopAdj.counit.app (TopCat.of A.carrier) = singularPathMap A p := by
    simp only [realizedPath, Functor.map_comp, Category.assoc]
    have hn := sSetTopAdj.counit.naturality (singularPathMap A p)
    change SSet.toTop.map (TopCat.toSSet.map (singularPathMap A p)) ≫
      sSetTopAdj.counit.app (TopCat.of A.carrier) =
      sSetTopAdj.counit.app TopCat.I.{u} ≫ singularPathMap A p at hn
    rw [hn, ← Category.assoc (SSet.toTop.map _), hI]
    simp
  apply Path.ext
  funext t
  exact congrArg (fun f : TopCat.I.{u} ⟶ TopCat.of A.carrier => f (ULift.up t)) h

end

private def basedTwo : BasedSpace.{u} where
  carrier := ULift.{u} Bool
  topology := ⊥
  point := ⟨false⟩

local instance : DiscreteTopology basedTwo.{u}.carrier := ⟨rfl⟩

private theorem adjointN_forward {A : BasedSpace.{u}} {B : BasedSpace.{v}}
    (f : BasedMap A B) (n : ℕ) :
    adjointN n (basedComp (intoStage B n) f) = suspensionMapN f n := by
  induction n with
  | zero =>
    apply basedMap_ext
    intro x
    change forward B (le_refl 0) (f.toContinuousMap x) = f.toContinuousMap x
    rw [forward_zero]
    rfl
  | succ n ih =>
    have h : basedComp (intoStage B (n + 1)) f =
        basedComp (iteratedLoopMap n (suspensionUnit (iteratedSuspension B n)))
          (basedComp (intoStage B n) f) := by
      apply basedMap_ext
      intro x
      exact DFunLike.congr_fun (forward_succ B (Nat.zero_le n)) (f.toContinuousMap x)
    have h₁ := congrArg (fun k : BasedMap A (stage B (n + 1)) =>
      adjointN (B := iteratedSuspension B (n + 1)) (n + 1) k) h
    have h₂ := congrArg (@adjointMap (iteratedSuspension A n) (suspension (iteratedSuspension B n)))
      (adjointN_natural n (suspensionUnit (iteratedSuspension B n)) (basedComp (intoStage B n) f))
    have h₃ := congrArg (@suspensionMap (iteratedSuspension A n) (iteratedSuspension B n)) ih
    exact h₁.trans (h₂.trans h₃)

private def basedCircle : BasedSpace.{u} := suspension basedTwo

local instance : ConnectedSpace basedCircle.{u}.carrier := by
  suffices h : PathConnectedSpace basedCircle.{u}.carrier from h.connectedSpace
  have h (x : basedCircle.{u}.carrier) : Joined basedCircle.{u}.point x := by
    refine Quot.inductionOn x fun p => ?_
    refine ⟨{ toFun := fun s => Quot.mk (suspensionRel basedTwo) (p.1, p.2 * s)
              continuous_toFun := ?_
              source' := ?_
              target' := ?_ }⟩
    · exact continuous_quot_mk.comp (continuous_const.prodMk (continuous_const.mul continuous_id))
    · exact Quot.sound ⟨Or.inr (Or.inl (mul_zero _)), Or.inl rfl⟩
    · rw [mul_one]
  exact ⟨⟨basedCircle.point⟩, fun x y => (h x).symm.trans (h y)⟩

private def twoLoop {B : BasedSpace.{v}} (p : loops B) :
    BasedMap basedTwo.{u} (loopSpace B) where
  toContinuousMap := ⟨fun b => if b.down then p else Path.refl B.point, continuous_of_discreteTopology⟩
  map_point := rfl

private theorem twoLoop_natural {B : BasedSpace.{v}} {C : BasedSpace.{w}}
    (g : BasedMap B C) (p : loops B) :
    basedComp (loopMap g) (twoLoop p : BasedMap basedTwo.{u} _) =
      twoLoop ((loopMap g).toContinuousMap p) := by
  apply basedMap_ext
  rintro ⟨b⟩
  cases b
  · exact (loopMap g).map_point
  · rfl

private theorem twoLoop_null {B : BasedSpace.{v}} {p : loops B}
    (H : Joined p (Path.refl B.point)) :
    BasedHomotopic (twoLoop p : BasedMap basedTwo.{u} _) (basedConst basedTwo (loopSpace B)) := by
  obtain ⟨P⟩ := H
  refine ⟨{ toFun := fun z : I × basedTwo.{u}.carrier => if z.2.down then P z.1 else Path.refl B.point
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · apply continuous_prod_of_discrete_right.mpr
    rintro ⟨b⟩
    cases b
    · exact continuous_const
    · exact P.continuous
  · rintro ⟨b⟩
    cases b
    · rfl
    · exact P.source
  · rintro ⟨b⟩
    cases b
    · rfl
    · exact P.target
  · intro t b hb
    have heq : b = basedTwo.{u}.point := hb
    subst b
    rfl

private theorem circleSuspensionContraction {p : loops basedCircle.{u}}
    (hp : p = (suspensionUnit basedTwo).toContinuousMap ⟨true⟩)
    (hs : Joined ((loopMap (intoTelescope (cwApproximation basedCircle))).toContinuousMap
      (liftLoop basedCircle p)) (Path.refl (Q basedCircle).point)) :
    ∃ n, (ContinuousMap.id (iteratedSuspension basedCircle.{u} n).carrier).Homotopic
      (ContinuousMap.const _ (iteratedSuspension basedCircle.{u} n).point) := by
  let C := cwApproximation basedCircle.{u}
  let q := liftLoop basedCircle p
  let a : BasedMap basedCircle.{u} C := adjointMap (twoLoop q)
  have he : basedComp (cwCounit basedCircle) a = basedId basedCircle := by
    change basedComp (cwCounit basedCircle) (adjointMap (twoLoop q)) = _
    rw [← adjointMap_natural, twoLoop_natural, counit_liftLoop]
    have hunit : (twoLoop p : BasedMap basedTwo.{u} _) = suspensionUnit basedTwo := by
      apply basedMap_ext
      rintro ⟨b⟩
      cases b
      · exact (suspensionUnit basedTwo).map_point.symm
      · exact hp
    rw [hunit]
    apply basedMap_ext
    intro x
    exact Quot.inductionOn x fun _ => rfl
  obtain ⟨n, hn⟩ := finiteStageNull C q hs
  have H : BasedHomotopic (twoLoop ((loopMap (intoStage C n)).toContinuousMap q) :
      BasedMap basedTwo.{u} _) (basedConst basedTwo (loopSpace (stage C n))) :=
    twoLoop_null hn
  have H' := adjointMap_homotopic H
  rw [← twoLoop_natural, adjointMap_natural, adjointMap_const] at H'
  change BasedHomotopic (basedComp (intoStage C n) a)
    (basedConst basedCircle (iteratedLoop n (iteratedSuspension C n))) at H'
  have H'' : BasedHomotopic (suspensionMapN a n)
      (basedConst (iteratedSuspension basedCircle n) (iteratedSuspension C n)) :=
    Eq.mp (congrArg₂ (fun f g => BasedHomotopic f g) (adjointN_forward a n)
      (adjointN_const basedCircle (iteratedSuspension C n) n)) (adjointN_homotopic n H')
  have Hfinal := H''.comp_continuousMap (suspensionMapN (cwCounit basedCircle) n).toContinuousMap
  change BasedHomotopic
    (basedComp (suspensionMapN (cwCounit basedCircle) n) (suspensionMapN a n))
    (basedComp (suspensionMapN (cwCounit basedCircle) n)
      (basedConst (iteratedSuspension basedCircle n) (iteratedSuspension C n))) at Hfinal
  have hc : basedComp (suspensionMapN (cwCounit basedCircle) n)
      (basedConst (iteratedSuspension basedCircle n) (iteratedSuspension C n)) =
      basedConst (iteratedSuspension basedCircle n) (iteratedSuspension basedCircle n) := by
    apply basedMap_ext
    intro x
    exact (suspensionMapN (cwCounit basedCircle) n).map_point
  rw [hc] at Hfinal
  rw [← suspensionMapN_comp, he, suspensionMapN_id] at Hfinal
  exact ⟨n, Hfinal.homotopic⟩

/- The reduced suspension of a one-point compactification adds a real coordinate. -/

private noncomputable def intervalInteriorParam (x : ℝ) : Ioo (0 : I) 1 := by
  let t := 1 / 2 + Real.arctan x / Real.pi
  have hl : -(1 / 2) < Real.arctan x / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [Real.neg_pi_div_two_lt_arctan x]
  have hr : Real.arctan x / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two x]
  have ht₀ : 0 < t := by dsimp [t]; linarith
  have ht₁ : t < 1 := by dsimp [t]; linarith
  exact ⟨⟨t, ht₀.le, ht₁.le⟩, ht₀, ht₁⟩

private noncomputable def intervalInteriorIso : ℝ ≃ₜ Ioo (0 : I) 1 := by
  apply OrderIso.toHomeomorph
  refine StrictMono.orderIsoOfSurjective intervalInteriorParam ?_ ?_
  · intro x y h
    change 1 / 2 + Real.arctan x / Real.pi < 1 / 2 + Real.arctan y / Real.pi
    exact add_lt_add_right (div_lt_div_of_pos_right (Real.arctan_strictMono h) Real.pi_pos) _
  · intro y
    let x := Real.pi * (((y.val : I) : ℝ) - 1 / 2)
    have hy₀ : (0 : ℝ) < (y.val : ℝ) := y.property.1
    have hy₁ : (y.val : ℝ) < 1 := y.property.2
    have hx₀ : -(Real.pi / 2) < x := by dsimp [x]; nlinarith [mul_pos Real.pi_pos hy₀]
    have hx₁ : x < Real.pi / 2 := by
      dsimp [x]
      nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hy₁)]
    refine ⟨Real.tan x, Subtype.ext (Subtype.ext ?_)⟩
    change 1 / 2 + Real.arctan (Real.tan x) / Real.pi = (y.val : ℝ)
    rw [Real.arctan_tan hx₀ hx₁]
    dsimp [x]
    field_simp
    ring

private noncomputable def inInterval (x : ℝ) : I := (intervalInteriorIso x).val

private theorem inInterval_isOpenEmbedding : IsOpenEmbedding inInterval :=
  isOpen_Ioo.isOpenEmbedding_subtypeVal.comp intervalInteriorIso.isOpenEmbedding

private theorem inInterval_range : range inInterval = Ioo (0 : I) 1 := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    exact (intervalInteriorIso s).property
  · intro ht
    obtain ⟨s, hs⟩ := intervalInteriorIso.surjective ⟨t, ht⟩
    exact ⟨s, congrArg Subtype.val hs⟩

private noncomputable def collapseFun {V : Type u} {K : Type v} (e : V → K) (k : K) :
    OnePoint V := by
  classical
  exact if h : k ∈ range e then ↑(Classical.choose h) else OnePoint.infty

private theorem collapseFun_apply {V : Type u} {K : Type v} {e : V → K} (he : Injective e) (x : V) :
    collapseFun e (e x) = (x : OnePoint V) := by
  have h : e x ∈ range e := mem_range_self x
  simp only [collapseFun, dif_pos h]
  congr 1
  exact he (Classical.choose_spec h)

private theorem collapseFun_of_not_mem {V : Type u} {K : Type v} {e : V → K} {k : K}
    (hk : k ∉ range e) : collapseFun e k = OnePoint.infty := by
  simp [collapseFun, hk]

private theorem collapseFun_continuous {V : Type u} {K : Type v} [TopologicalSpace V]
    [TopologicalSpace K] [T2Space K] {e : V → K} (he : IsOpenEmbedding e) :
    Continuous (collapseFun e) := by
  rw [continuous_def]
  intro s hs
  by_cases hInf : OnePoint.infty ∈ s
  · have heq : collapseFun e ⁻¹' s = (e '' (((↑) : V → OnePoint V) ⁻¹' s)ᶜ)ᶜ := by
      ext k
      change collapseFun e k ∈ s ↔ ¬ ∃ a, a ∉ ((↑) : V → OnePoint V) ⁻¹' s ∧ e a = k
      by_cases hk : k ∈ range e
      · obtain ⟨x, rfl⟩ := hk
        rw [collapseFun_apply he.injective]
        simp [he.injective.eq_iff]
      · rw [collapseFun_of_not_mem hk]
        exact iff_of_true hInf (fun ⟨a, _, ha⟩ => hk ⟨a, ha⟩)
    rw [heq]
    exact ((hs.1 hInf).image he.continuous).isClosed.isOpen_compl
  · have heq : collapseFun e ⁻¹' s = e '' (((↑) : V → OnePoint V) ⁻¹' s) := by
      ext k
      change collapseFun e k ∈ s ↔ ∃ a, a ∈ ((↑) : V → OnePoint V) ⁻¹' s ∧ e a = k
      by_cases hk : k ∈ range e
      · obtain ⟨x, rfl⟩ := hk
        rw [collapseFun_apply he.injective]
        simp [he.injective.eq_iff]
      · rw [collapseFun_of_not_mem hk]
        exact iff_of_false hInf (fun ⟨a, _, ha⟩ => hk ⟨a, ha⟩)
    rw [heq]
    exact he.isOpenMap _ hs.2

private theorem collapseFun_kernel {V : Type u} {K : Type v} {e : V → K}
    (he : Injective e) (x y : K) :
    collapseFun e x = collapseFun e y ↔ x = y ∨ (x ∉ range e ∧ y ∉ range e) := by
  by_cases hx : x ∈ range e <;> by_cases hy : y ∈ range e
  · obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    simp [collapseFun_apply he, he.eq_iff]
  · obtain ⟨a, rfl⟩ := hx
    rw [collapseFun_apply he, collapseFun_of_not_mem hy]
    have hxy : e a ≠ y := fun h => hy ⟨a, h⟩
    simp [hxy]
  · obtain ⟨b, rfl⟩ := hy
    rw [collapseFun_apply he, collapseFun_of_not_mem hx]
    have hxy : x ≠ e b := fun h => hx ⟨b, h.symm⟩
    simp [hxy]
  · simp [collapseFun_of_not_mem hx, collapseFun_of_not_mem hy, hx, hy]

private noncomputable def openSuspensionEmbedding (A : BasedSpace.{u}) {V : Type v}
    [TopologicalSpace V] (e : A.carrier ≃ₜ OnePoint V) : V × ℝ → A.carrier × I :=
  Prod.map (fun x => e.symm (x : OnePoint V)) inInterval

private theorem openSuspensionEmbedding_isOpenEmbedding (A : BasedSpace.{u}) {V : Type v}
    [TopologicalSpace V] (e : A.carrier ≃ₜ OnePoint V) :
    IsOpenEmbedding (openSuspensionEmbedding A e) :=
  (e.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).prodMap inInterval_isOpenEmbedding

private theorem openSuspensionEmbedding_compl (A : BasedSpace.{u}) {V : Type v}
    [TopologicalSpace V] (e : A.carrier ≃ₜ OnePoint V) (he : e A.point = OnePoint.infty)
    (p : A.carrier × I) :
    p ∉ range (openSuspensionEmbedding A e) ↔ p.1 = A.point ∨ p.2 = 0 ∨ p.2 = 1 := by
  have h₁ : p.1 ∈ range (fun x : V => e.symm (x : OnePoint V)) ↔ p.1 ≠ A.point := by
    constructor
    · rintro ⟨x, hx⟩ h
      exact OnePoint.coe_ne_infty x (by simpa [he] using congrArg e (hx.trans h))
    · intro hx
      have hx' : e p.1 ≠ OnePoint.infty := fun hh => hx (e.injective (hh.trans he.symm))
      induction hp : e p.1 using OnePoint.rec with
      | infty => exact (hx' hp).elim
      | coe x => exact ⟨x, e.symm_apply_eq.mpr hp.symm⟩
  rw [openSuspensionEmbedding, range_prodMap, mem_prod, h₁, inInterval_range, mem_Ioo,
    unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one]
  tauto

private noncomputable def suspensionCompactification (A : BasedSpace.{u}) {V : Type v}
    [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
    (e : A.carrier ≃ₜ OnePoint V) (he : e A.point = OnePoint.infty) :
    (suspension A).carrier ≃ₜ OnePoint (V × ℝ) := by
  let i := openSuspensionEmbedding A e
  have hi := openSuspensionEmbedding_isOpenEmbedding A e
  letI : T2Space A.carrier := e.symm.t2Space
  letI : CompactSpace A.carrier := e.symm.compactSpace
  letI : CompactSpace (suspension A).carrier :=
    (isQuotientMap_quot_mk (r := suspensionRel A)).surjective.compactSpace continuous_quot_mk
  have hh : ∀ x y, suspensionRel A x y → collapseFun i x = collapseFun i y := fun x y h =>
    (collapseFun_kernel hi.injective _ _).2 (Or.inr
      ⟨(openSuspensionEmbedding_compl A e he x).2 h.1,
       (openSuspensionEmbedding_compl A e he y).2 h.2⟩)
  let f : (suspension A).carrier → OnePoint (V × ℝ) := Quot.lift (collapseFun i) hh
  have hf : Continuous f := continuous_quot_lift hh (collapseFun_continuous hi)
  have hfinj : Injective f := by
    intro x y
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b h => ?_))
    rcases (collapseFun_kernel hi.injective a b).1 h with hab | ⟨ha, hb⟩
    · rw [hab]
    · exact Quot.sound ⟨(openSuspensionEmbedding_compl A e he a).1 ha,
        (openSuspensionEmbedding_compl A e he b).1 hb⟩
  have hfsurj : Surjective f := by
    intro y
    induction y using OnePoint.rec with
    | infty =>
      refine ⟨(suspension A).point, collapseFun_of_not_mem ?_⟩
      exact (openSuspensionEmbedding_compl A e he _).2 (Or.inl rfl)
    | coe x =>
      exact ⟨Quot.mk _ (i x), collapseFun_apply hi.injective x⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfinj, hfsurj⟩) hf

private theorem suspensionCompactification_point (A : BasedSpace.{u}) {V : Type v}
    [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
    (e : A.carrier ≃ₜ OnePoint V) (he : e A.point = OnePoint.infty) :
    suspensionCompactification A e he (suspension A).point = OnePoint.infty := by
  change collapseFun (openSuspensionEmbedding A e) (A.point, (0 : I)) = OnePoint.infty
  exact collapseFun_of_not_mem ((openSuspensionEmbedding_compl A e he _).2 (Or.inl rfl))

private noncomputable def zeroCompactification :
    basedTwo.{u}.carrier ≃ₜ OnePoint (Fin 0 → ℝ) := by
  let e : basedTwo.{u}.carrier ≃ OnePoint (Fin 0 → ℝ) :=
    { toFun := fun a => if a.down then OnePoint.some (fun i => Fin.elim0 i) else OnePoint.infty
      invFun := fun y => y.rec ⟨false⟩ (fun _ => ⟨true⟩)
      left_inv := by rintro ⟨a⟩; cases a <;> rfl
      right_inv := by
        intro y
        induction y using OnePoint.rec with
        | infty => rfl
        | coe x =>
          change OnePoint.some _ = OnePoint.some x
          congr 1
          funext i
          exact Fin.elim0 i }
  letI : Finite basedTwo.{u}.carrier := inferInstanceAs (Finite (ULift Bool))
  exact Continuous.homeoOfEquivCompactToT2 (f := e) continuous_of_discreteTopology

private def finSupProd (n : ℕ) : ((Fin n → ℝ) × ℝ) ≃ₜ (Fin (n + 1) → ℝ) where
  toFun p := Fin.cons p.2 p.1
  invFun f := (Fin.tail f, f 0)
  left_inv p := by
    apply Prod.ext
    · exact @Fin.tail_cons n (fun _ => ℝ) p.2 p.1
    · exact @Fin.cons_zero n (fun _ => ℝ) p.2 p.1
  right_inv f := Fin.cons_self_tail f
  continuous_toFun := continuous_pi fun i => Fin.cases
    (by simpa only [Fin.cons_zero] using continuous_snd)
    (fun j => by simpa only [Fin.cons_succ, Function.comp_def] using (continuous_apply j).comp continuous_fst) i
  continuous_invFun :=
    (continuous_pi fun j => continuous_apply j.succ).prodMk (continuous_apply 0)

private noncomputable def sphereCompactification : (n : ℕ) →
    {e : (iteratedSuspension basedTwo.{u} n).carrier ≃ₜ OnePoint (Fin n → ℝ) //
      e (iteratedSuspension basedTwo.{u} n).point = OnePoint.infty}
  | 0 => ⟨zeroCompactification, rfl⟩
  | n + 1 => by
    obtain ⟨e, he⟩ := sphereCompactification n
    let A := iteratedSuspension basedTwo.{u} n
    refine ⟨(suspensionCompactification A e he).trans (finSupProd n).onePointCongr, ?_⟩
    change (finSupProd n).onePointCongr (suspensionCompactification A e he (suspension A).point) = _
    rw [suspensionCompactification_point]
    rfl

private noncomputable def finiteSphere (n : ℕ) :
    (iteratedSuspension basedTwo.{u} n).carrier ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  (sphereCompactification n).val.trans (onePointEquivSphereOfFinrankEq (by simp))

/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under the Apache License, Version 2.0.
Authors: Harald Schilly, Claude Opus 5.5.
Adapted from ConvexAnalysis/Brouwer.lean in math-convex-analysis.
https://github.com/haraldschilly/math-convex-analysis/blob/9b561c997953c7b9865234f6dcf69886ae909707/ConvexAnalysis/Brouwer.lean
-/

section

open Set Polynomial Finset Metric

namespace ConvexAnalysis

section Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem eval_det_X_smul_add_one {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (t : ℝ) :
    eval t (Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix n n ℝ).map C)) = (1 + t • M).det := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, map_add, smul_eq_mul,
    smul_eq_mul, map_mul, coe_evalRingHom, eval_X, eval_C, eval_C, add_comm, mul_comm]

/-- `t ↦ det (1 + t • L)` is a polynomial of degree at most `finrank ℝ E`. -/
theorem exists_eval_eq_det_one_add_smul (L : E →L[ℝ] E) :
    ∃ p : ℝ[X], p.natDegree ≤ Module.finrank ℝ E ∧
      ∀ t : ℝ, p.eval t = (1 + t • L).det := by
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b (L : E →ₗ[ℝ] E)
  refine ⟨Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin _) (Fin _) ℝ).map C), ?_, ?_⟩
  · simpa using natDegree_det_X_add_C_le M (1 : Matrix (Fin _) (Fin _) ℝ)
  · intro t
    have h1 : ((1 + t • L : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 + t • (L : E →ₗ[ℝ] E) := by
      ext; simp
    have h2 : LinearMap.toMatrix b b (1 + t • (L : E →ₗ[ℝ] E)) = 1 + t • M := by
      rw [map_add, map_smul, LinearMap.toMatrix_one]
    rw [eval_det_X_smul_add_one, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, h1, h2]

/-- If `t ↦ det (1 + t • L x)` is integrable for every `t`, its integral is a polynomial in `t`:
each integrand is a polynomial of degree at most `finrank ℝ E`
(`exists_eval_eq_det_one_add_smul`), so Lagrange interpolation at `0, 1, ..., finrank ℝ E`
commutes with the integral. This is Milnor's observation that the volume of the image of
`x + t v x` is a polynomial in `t`. -/
theorem exists_eval_eq_integral_det_one_add_smul [MeasurableSpace E] (μ : MeasureTheory.Measure E)
    {L : E → E →L[ℝ] E} (hint : ∀ t : ℝ, MeasureTheory.Integrable (fun x ↦ (1 + t • L x).det) μ) :
    ∃ Q : ℝ[X], ∀ t, Q.eval t = ∫ x, (1 + t • L x).det ∂μ := by
  set n := Module.finrank ℝ E
  have hinj : Set.InjOn (fun j : ℕ ↦ (j : ℝ)) (Finset.range (n + 1) : Set ℕ) :=
    fun i _ j _ h ↦ Nat.cast_injective h
  refine ⟨Lagrange.interpolate (range (n + 1)) (fun j : ℕ ↦ (j : ℝ))
    (fun j ↦ ∫ x, (1 + (j : ℝ) • L x).det ∂μ), fun t ↦ ?_⟩
  have hpt : ∀ x, (1 + t • L x).det = ∑ j ∈ range (n + 1), (1 + (j : ℝ) • L x).det *
      (Lagrange.basis (range (n + 1)) (fun j : ℕ ↦ (j : ℝ)) j).eval t := by
    intro x
    obtain ⟨p, hp, hpe⟩ := exists_eval_eq_det_one_add_smul (L x)
    have hdeg : p.degree < #(range (n + 1)) := by
      rw [card_range]
      exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
    rw [← hpe]
    conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
    simp [Lagrange.interpolate_apply, eval_finsetSum, hpe]
  simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hint _).mul_const _]
  simp [Lagrange.interpolate_apply, eval_finsetSum, MeasureTheory.integral_mul_const]

end Polynomial

section Milnor

open MeasureTheory Filter Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- `1 + s • L` is injective if `|s| ‖L‖ < 1`. -/
theorem injective_one_add_smul {L : E →L[ℝ] E} {s : ℝ} (h : |s| * ‖L‖ < 1) :
    Function.Injective ((1 + s • L : E →L[ℝ] E) : E → E) := by
  have hK : ‖s • L‖₊ < (1 : ℝ≥0)⁻¹ := by
    rw [inv_one, ← NNReal.coe_lt_coe, coe_nnnorm, norm_smul, Real.norm_eq_abs]
    simpa using h
  exact (AntilipschitzWith.id.add_lipschitzWith (s • L).lipschitz hK).injective

/-- `det (1 + s • L) ≠ 0` if `|s| ‖L‖ < 1`. -/
theorem det_one_add_smul_ne_zero {L : E →L[ℝ] E} {s : ℝ} (h : |s| * ‖L‖ < 1) :
    (1 + s • L).det ≠ 0 := by
  intro h0
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot] at h0
  exact h0 (LinearMap.ker_eq_bot.2 (injective_one_add_smul h))

/-- `det (1 + t • L) > 0` if `0 ≤ t` and `t ‖L‖ < 1`: the determinant does not vanish on the
segment from `1` to `1 + t • L`. -/
theorem det_one_add_smul_pos {L : E →L[ℝ] E} {t : ℝ} (ht : 0 ≤ t) (h : t * ‖L‖ < 1) :
    0 < (1 + t • L).det := by
  by_contra hneg
  push Not at hneg
  have hc : ContinuousOn (fun s : ℝ ↦ (1 + s • L).det) (Icc 0 t) :=
    (ContinuousLinearMap.continuous_det.comp (continuous_const.add
      (continuous_id.smul continuous_const))).continuousOn
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hc ⟨hneg, by simp [ContinuousLinearMap.det]⟩
  refine det_one_add_smul_ne_zero ?_ hs0
  rw [abs_of_nonneg hs.1]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg L)) h

/-- **Milnor's change of variables step**, shared by the proofs of Brouwer's theorem and of the
hairy ball theorem. Let `g` have the strict derivative `g' x` with `‖g' x‖ ≤ C` at every point of
a convex set `B`, and let `0 ≤ t` with `t C < 1`. Then `f x = x + t • g x` is injective on `B` and
a local diffeomorphism there. Let `U ⊆ A ⊆ B` with `U` open and nonempty and `A` compact, and let
`W` be preconnected, with `f x ∈ W` for `x ∈ U` and `x ∈ U` whenever `x ∈ A` and `f x ∈ W`. Then
`f '' U` is open and closed in `W`, so `f` maps `U` onto `W`, and by the change of variables
formula `∫_U det (1 + t • g' x) = vol W`. -/
theorem integral_det_one_add_smul_eq_measureReal [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {A B U W : Set E} {g : E → E} {g' : E → E →L[ℝ] E}
    (hB : Convex ℝ B) (hg' : ∀ x ∈ B, HasStrictFDerivAt g (g' x) x) {C : ℝ}
    (hC : ∀ x ∈ B, ‖g' x‖ ≤ C) {t : ℝ} (ht0 : 0 ≤ t) (htC : t * C < 1) (hA : IsCompact A)
    (hAB : A ⊆ B) (hUo : IsOpen U) (hUA : U ⊆ A) (hU : U.Nonempty) (hW : IsPreconnected W)
    (hUW : ∀ x ∈ U, x + t • g x ∈ W) (hWU : ∀ x ∈ A, x + t • g x ∈ W → x ∈ U) :
    ∫ x in U, (1 + t • g' x).det ∂μ = μ.real W := by
  set f : E → E := fun x ↦ x + t • g x
  have hf' : ∀ x ∈ B, HasStrictFDerivAt f (1 + t • g' x) x := fun x hx ↦
    (hasStrictFDerivAt_id x).add ((hg' x hx).const_smul t)
  have hfc : ContinuousOn f A := fun x hx ↦ (hf' x (hAB hx)).continuousAt.continuousWithinAt
  have htV : ∀ x ∈ B, t * ‖g' x‖ < 1 := fun x hx ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC x hx) ht0) htC
  -- `f` is injective on `B`, since `g` is `C`-Lipschitz there
  have hinj : InjOn f B := by
    intro x hx y hy hxy
    have hlip := hB.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hg' z hz).hasFDerivAt.hasFDerivWithinAt) hC hx hy
    have h1 : x - y = t • (g y - g x) := by
      simp only [f] at hxy
      rw [smul_sub]
      linear_combination (norm := module) hxy
    have h2 : ‖x - y‖ ≤ t * C * ‖x - y‖ := by
      calc ‖x - y‖ = t * ‖g y - g x‖ := by rw [h1, norm_smul, Real.norm_of_nonneg ht0]
        _ ≤ t * (C * ‖y - x‖) := mul_le_mul_of_nonneg_left hlip ht0
        _ = t * C * ‖x - y‖ := by rw [norm_sub_rev]; ring
    have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  -- `f '' U` is open (inverse function theorem) and closed in `W`, so it is `W`
  have himage : f '' U = W := by
    refine Subset.antisymm (image_subset_iff.2 hUW) ?_
    have hopen : IsOpen (f '' U) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx' := hAB (hUA hx)
      rw [← (hf' x hx').map_nhds_eq_of_surj (LinearMap.range_eq_top.2
        (LinearMap.injective_iff_surjective.1 (injective_one_add_smul
          (by rw [abs_of_nonneg ht0]; exact htV x hx'))))]
      exact image_mem_map (hUo.mem_nhds hx)
    obtain ⟨x₀, hx₀⟩ := hU
    refine hW.subset_of_closure_inter_subset hopen ⟨f x₀, hUW x₀ hx₀, x₀, hx₀, rfl⟩ ?_
    rintro y ⟨hy, hyW⟩
    obtain ⟨x, hx, rfl⟩ :=
      closure_minimal (image_mono hUA) (hA.image_of_continuousOn hfc).isClosed hy
    exact ⟨x, hWU x hx hyW, rfl⟩
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul μ hUo.measurableSet
    (fun x hx ↦ (hf' x (hAB (hUA hx))).hasFDerivAt.hasFDerivWithinAt)
    (hinj.mono (hUA.trans hAB)) (fun _ ↦ (1 : ℝ))
  rw [himage, setIntegral_const, smul_eq_mul, mul_one] at hcv
  rw [hcv]
  refine setIntegral_congr_fun hUo.measurableSet fun x hx ↦ ?_
  rw [smul_eq_mul, mul_one, abs_of_pos (det_one_add_smul_pos ht0 (htV x (hAB (hUA hx))))]

end Milnor

section NoRetraction

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `‖r‖ = 1` near `x`, the derivative of `r` at `x` is singular. -/
private theorem det_eq_zero_of_hasFDerivAt_of_eventually_norm_eq {r : E → E} {x : E}
    {L : E →L[ℝ] E} (hr : HasFDerivAt r L x) (h1 : ∀ᶠ y in 𝓝 x, ‖r y‖ = 1) : L.det = 0 := by
  have h2 := hr.norm_sq
  have h3 : HasFDerivAt (fun y ↦ ‖r y‖ ^ 2) (0 : E →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (h1.mono fun y hy ↦ by simp [hy])
  have h0 := h2.unique h3
  by_contra hdet
  have hinj : Function.Injective (L : E →ₗ[ℝ] E) := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hker
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hker)
  obtain ⟨h, hh⟩ := LinearMap.injective_iff_surjective.1 hinj (r x)
  have := congrArg (fun φ : E →L[ℝ] ℝ ↦ φ h) h0
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    zero_apply] at this
  rw [ContinuousLinearMap.coe_coe] at hh
  rw [hh, real_inner_self_eq_norm_sq, h1.self_of_nhds] at this
  norm_num at this

/-- Milnor's argument: a map that is `C¹` near the closed unit ball, maps it to the unit sphere and
fixes the sphere gives `0 < vol (ball 0 1) = 0`. -/
private theorem false_of_contDiffAt_retraction {r : E → E}
    (hr : ∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 r x)
    (hrS : ∀ x ∈ closedBall (0 : E) 1, ‖r x‖ = 1) (hid : ∀ x, ‖x‖ = 1 → r x = x) : False := by
  borelize E
  let μ : Measure E := Measure.addHaar
  set r' := fderiv ℝ r
  have hr' : ∀ x ∈ closedBall (0 : E) 1, HasStrictFDerivAt r (r' x) x := fun x hx ↦
    (hr x hx).hasStrictFDerivAt one_ne_zero
  have hr'c : ContinuousOn r' (closedBall (0 : E) 1) := fun x hx ↦
    ((hr x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hVc : ContinuousOn (fun x ↦ r' x - 1) (closedBall (0 : E) 1) :=
    (continuous_id.sub continuous_const).comp_continuousOn hr'c
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hVc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self zero_le_one))
  -- for small `t ≥ 0`, `x ↦ x + t (r x - x)` maps the open unit ball onto itself
  have key : ∀ t, 0 ≤ t → t < 1 → t * C < 1 →
      ∫ x in ball (0 : E) 1, (1 + t • (r' x - 1)).det ∂μ = μ.real (ball (0 : E) 1) := by
    intro t ht0 ht1 htC
    refine integral_det_one_add_smul_eq_measureReal μ (convex_closedBall (0 : E) 1)
      (g := fun x ↦ r x - x) (fun x hx ↦ (hr' x hx).sub (hasStrictFDerivAt_id x)) hC ht0 htC
      (isCompact_closedBall 0 1) subset_rfl isOpen_ball ball_subset_closedBall
      ⟨0, mem_ball_self one_pos⟩ (convex_ball (0 : E) 1).isPreconnected (fun x hx ↦ ?_)
      fun x hx hxW ↦ ?_
    · have hx' : x ∈ closedBall (0 : E) 1 := ball_subset_closedBall hx
      rw [mem_ball_zero_iff] at hx ⊢
      have e : x + t • (r x - x) = (1 - t) • x + t • r x := by module
      rw [e]
      calc ‖(1 - t) • x + t • r x‖ ≤ (1 - t) * ‖x‖ + t * ‖r x‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
        _ < 1 := by rw [hrS x hx']; nlinarith
    · rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hlt | heq
      · exact mem_ball_zero_iff.2 hlt
      · rw [hid x heq, sub_self, smul_zero, add_zero, mem_ball_zero_iff, heq] at hxW
        exact absurd hxW (lt_irrefl _)
  -- the integral is a polynomial in `t`, constant for small `t`, hence also at `t = 1`
  have hint : ∀ s : ℝ, Integrable (fun x ↦ (1 + s • (r' x - 1)).det) (μ.restrict (ball 0 1)) :=
    fun s ↦ (((ContinuousLinearMap.continuous_det.comp
      ((continuous_const_smul s).const_add 1)).comp_continuousOn hVc).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  obtain ⟨Q, hQ⟩ := exists_eval_eq_integral_det_one_add_smul _ hint
  have hQc : Q = Polynomial.C (μ.real (ball (0 : E) 1)) := by
    refine sub_eq_zero.1 (eq_zero_of_infinite_isRoot _
      ((Set.Ico_infinite (by positivity : (0 : ℝ) < 1 / (C + 1))).mono fun t ht ↦ ?_))
    have h := ht.2
    rw [lt_div_iff₀ (by positivity)] at h
    simp only [mem_ofPred_eq, IsRoot.def, eval_sub, eval_C, hQ,
      key t ht.1 (by nlinarith [ht.1]) (by nlinarith [ht.1]), sub_self]
  have h1 := hQ 1
  rw [hQc, eval_C] at h1
  have h0 : ∫ x in ball (0 : E) 1, (1 + (1 : ℝ) • (r' x - 1)).det ∂μ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [one_smul, add_sub_cancel]
    refine det_eq_zero_of_hasFDerivAt_of_eventually_norm_eq
      (hr' x (ball_subset_closedBall hx)).hasFDerivAt ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hrS y (ball_subset_closedBall hy)
  have hpos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  linarith

/-- **No-retraction theorem**, smooth form: no map that is `C¹` near the closed unit ball of a
finite-dimensional real inner product space maps the ball to the unit sphere and fixes the
sphere. This is the step of the proof of Brouwer's theorem; `not_exists_continuousOn_retraction`
is the stronger continuous form, which follows from Brouwer's theorem. -/
theorem not_exists_contDiffAt_retraction :
    ¬∃ r : E → E, (∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 r x) ∧
      MapsTo r (closedBall (0 : E) 1) (sphere (0 : E) 1) ∧ EqOn r id (sphere (0 : E) 1) := by
  rintro ⟨r, hr, hrS, hid⟩
  exact false_of_contDiffAt_retraction hr (fun x hx ↦ mem_sphere_zero_iff_norm.1 (hrS hx))
    fun x hx ↦ hid (mem_sphere_zero_iff_norm.2 hx)

/-- Brouwer's fixed point theorem for `C¹` maps of the closed unit ball: a fixed-point-free map
would give a `C¹` retraction onto the sphere, along the ray from `g x` through `x`. -/
private theorem exists_isFixedPt_unitBall_of_contDiffAt {g : E → E}
    (hg : ∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 g x)
    (hgK : MapsTo g (closedBall (0 : E) 1) (closedBall (0 : E) 1)) :
    ∃ x ∈ closedBall (0 : E) 1, Function.IsFixedPt g x := by
  by_contra hfix
  push Not at hfix
  -- the ray from `g x` through `x` meets the sphere at `x + s x • (x - g x)`, `s x ≥ 0`
  set a : E → ℝ := fun y ↦ ‖y - g y‖ ^ 2
  set b : E → ℝ := fun y ↦ ⟪y, y - g y⟫_ℝ
  set c : E → ℝ := fun y ↦ 1 - ‖y‖ ^ 2
  set D : E → ℝ := fun y ↦ b y ^ 2 + a y * c y
  set s : E → ℝ := fun y ↦ (-b y + √(D y)) / a y
  set r : E → E := fun y ↦ y + s y • (y - g y)
  have ha : ∀ y ∈ closedBall (0 : E) 1, 0 < a y := fun y hy ↦ by
    have : y - g y ≠ 0 := sub_ne_zero.2 fun h ↦ hfix y hy h.symm
    simp only [a]
    positivity
  have hc : ∀ y ∈ closedBall (0 : E) 1, 0 ≤ c y := fun y hy ↦ by
    have : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
    simp only [c]
    nlinarith [norm_nonneg y]
  have hb : ∀ y ∈ closedBall (0 : E) 1, a y - c y ≤ 2 * b y := fun y hy ↦ by
    have hg1 : ‖g y‖ ≤ 1 := mem_closedBall_zero_iff.1 (hgK hy)
    have e : ‖y - g y‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, g y⟫_ℝ + ‖g y‖ ^ 2 := norm_sub_sq_real y (g y)
    simp only [a, b, c, inner_sub_right, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (g y)]
  have hD : ∀ y ∈ closedBall (0 : E) 1, 0 < D y := fun y hy ↦ by
    have := ha y hy; have := hc y hy; have := hb y hy
    simp only [D]
    rcases (hc y hy).lt_or_eq with hcp | hc0
    · nlinarith [sq_nonneg (b y), mul_pos (ha y hy) hcp]
    · rw [← hc0] at this ⊢
      nlinarith
  have hrS : ∀ y ∈ closedBall (0 : E) 1, ‖r y‖ = 1 := by
    intro y hy
    have hay := ha y hy
    have hS : √(D y) ^ 2 = D y := Real.sq_sqrt (hD y hy).le
    have hsa : s y * a y = -b y + √(D y) := by simp only [s]; field_simp
    have e : ‖r y‖ ^ 2 = ‖y‖ ^ 2 + 2 * s y * b y + s y ^ 2 * a y := by
      simp only [r, a, b]
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have e2 : 2 * s y * b y + s y ^ 2 * a y = c y := by
      have h1 : (2 * s y * b y + s y ^ 2 * a y) * a y = c y * a y := by
        have : (s y * a y) ^ 2 + 2 * b y * (s y * a y) = c y * a y := by
          rw [hsa]; nlinarith [hS]
        nlinarith [this]
      exact mul_right_cancel₀ hay.ne' h1
    have : ‖r y‖ ^ 2 = 1 := by rw [e, add_assoc, e2]; simp only [c]; ring
    have h0 : 0 ≤ ‖r y‖ := norm_nonneg _
    nlinarith
  have hid : ∀ y, ‖y‖ = 1 → r y = y := by
    intro y hy
    have hy' : y ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.2 hy.le
    have hc0 : c y = 0 := by simp only [c, hy]; norm_num
    have hbpos : 0 < b y := by have := hb y hy'; have := ha y hy'; linarith
    have hs0 : s y = 0 := by
      simp only [s, D, hc0, mul_zero, add_zero, Real.sqrt_sq hbpos.le, neg_add_cancel, zero_div]
    simp only [r, hs0, zero_smul, add_zero]
  have hr : ∀ y ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 r y := by
    intro y hy
    have hw : ContDiffAt ℝ 1 (fun z ↦ z - g z) y := contDiffAt_id.sub (hg y hy)
    have ha' : ContDiffAt ℝ 1 a y := hw.norm_sq ℝ
    have hb' : ContDiffAt ℝ 1 b y := contDiffAt_id.inner ℝ hw
    have hc' : ContDiffAt ℝ 1 c y := contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)
    have hD' : ContDiffAt ℝ 1 D y := (hb'.pow 2).add (ha'.mul hc')
    have hs' : ContDiffAt ℝ 1 s y :=
      (hb'.neg.add (hD'.sqrt (hD y hy).ne')).div ha' (ha y hy).ne'
    exact contDiffAt_id.add (hs'.smul hw)
  exact false_of_contDiffAt_retraction hr hrS hid

/-- **Brouwer's fixed point theorem** for the closed unit ball of a finite-dimensional real inner
product space. A fixed-point-free map is approximated, via a smooth partition of unity, by a `C¹`
map that has no fixed point either. -/
private theorem exists_isFixedPt_unitBall {f : E → E}
    (hf : ContinuousOn f (closedBall (0 : E) 1))
    (hfK : MapsTo f (closedBall (0 : E) 1) (closedBall (0 : E) 1)) :
    ∃ x ∈ closedBall (0 : E) 1, Function.IsFixedPt f x := by
  by_contra hfix
  push Not at hfix
  have hBc : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall 0 1
  obtain ⟨x₀, hx₀, hmin⟩ := hBc.exists_isMinOn ⟨0, mem_closedBall_self zero_le_one⟩
    (hf.sub continuousOn_id).norm
  set δ := ‖f x₀ - x₀‖
  have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 (hfix x₀ hx₀))
  obtain ⟨η, hη, hfη⟩ := Metric.uniformContinuousOn_iff.1
    (hBc.uniformContinuousOn_of_continuous hf) (δ / 2) (by positivity)
  obtain ⟨t, htB, htf, hcov⟩ := finite_cover_balls_of_compact hBc (half_pos hη)
  set T := htf.toFinset
  -- a smooth partition of unity subordinate to the balls `ball z η`, `z ∈ T`
  let φ : ∀ z : E, ContDiffBump z := fun _ ↦ ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  set S : E → ℝ := fun x ↦ ∑ z ∈ T, φ z x
  set g : E → E := fun x ↦ (S x)⁻¹ • ∑ z ∈ T, φ z x • f z
  have hS : ∀ x ∈ closedBall (0 : E) 1, 1 ≤ S x := by
    intro x hx
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hcov hx)
    have h1 : φ z x = 1 := (φ z).one_of_mem_closedBall (ball_subset_closedBall hxz)
    calc 1 = φ z x := h1.symm
      _ ≤ S x := Finset.single_le_sum (f := fun z ↦ φ z x) (fun z _ ↦ (φ z).nonneg)
          (htf.mem_toFinset.2 hzt)
  have hg : ∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 g x := by
    intro x hx
    have hS' : ContDiff ℝ 1 S := ContDiff.sum fun z _ ↦ (φ z).contDiff
    have hN : ContDiff ℝ 1 (fun x ↦ ∑ z ∈ T, φ z x • f z) :=
      ContDiff.sum fun z _ ↦ (φ z).contDiff.smul contDiff_const
    exact (hS'.contDiffAt.inv (by linarith [hS x hx])).smul hN.contDiffAt
  have hgw : ∀ x, g x = ∑ z ∈ T, ((S x)⁻¹ * φ z x) • f z := fun x ↦ by
    simp only [g, Finset.smul_sum, smul_smul]
  have hw1 : ∀ x ∈ closedBall (0 : E) 1, ∑ z ∈ T, (S x)⁻¹ * φ z x = 1 := fun x hx ↦ by
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ (by linarith [hS x hx])
  have hw0 : ∀ x ∈ closedBall (0 : E) 1, ∀ z ∈ T, 0 ≤ (S x)⁻¹ * φ z x := fun x hx z _ ↦
    mul_nonneg (inv_nonneg.2 (by linarith [hS x hx])) (φ z).nonneg
  have hgK : MapsTo g (closedBall (0 : E) 1) (closedBall (0 : E) 1) := fun x hx ↦ by
    rw [hgw]
    exact (convex_closedBall 0 1).sum_mem (hw0 x hx) (hw1 x hx) fun z hz ↦
      hfK (htB (htf.mem_toFinset.1 hz))
  have hclose : ∀ x ∈ closedBall (0 : E) 1, ‖g x - f x‖ ≤ δ / 2 := by
    intro x hx
    have e : g x - f x = ∑ z ∈ T, ((S x)⁻¹ * φ z x) • (f z - f x) := by
      rw [hgw]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1 x hx, one_smul]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ z ∈ T, ‖((S x)⁻¹ * φ z x) • (f z - f x)‖
        ≤ ∑ z ∈ T, ((S x)⁻¹ * φ z x) * (δ / 2) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hw0 x hx z hz)]
          rcases eq_or_ne (φ z x) 0 with h0 | h0
          · simp [h0]
          · refine mul_le_mul_of_nonneg_left ?_ (hw0 x hx z hz)
            have hxz : x ∈ ball z η := by
              have : x ∈ Function.support (φ z) := h0
              rwa [(φ z).support_eq] at this
            rw [← dist_eq_norm]
            exact (hfη z (htB (htf.mem_toFinset.1 hz)) x hx (mem_ball'.1 hxz)).le
      _ = δ / 2 := by rw [← Finset.sum_mul, hw1 x hx, one_mul]
  obtain ⟨x, hx, hgx⟩ := exists_isFixedPt_unitBall_of_contDiffAt hg hgK
  have h1 : δ ≤ ‖f x - x‖ := hmin hx
  have h2 := hclose x hx
  rw [Function.IsFixedPt.eq hgx, norm_sub_rev] at h2
  linarith

end NoRetraction
end ConvexAnalysis

end

open Topology Set Metric Function
open scoped unitInterval

private theorem unitSphere_no_contraction (n : ℕ)
    (c : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (H : (ContinuousMap.id _).Homotopic (ContinuousMap.const _ c)) : False := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := sphere (0 : E) 1
  let K := closedBall (0 : E) 1
  have hS (x : S) : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  let radial (p : I × S) : E := (p.1 : ℝ) • (p.2 : E)
  have hradial (p : I × S) : radial p ∈ K := by
    dsimp only [K, radial]
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.1.property.1, hS, mul_one]
    exact p.1.property.2
  let q : C(I × S, K) := ⟨fun p => ⟨radial p, hradial p⟩,
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk hradial⟩
  have hqnorm (p : I × S) : ‖(q p : E)‖ = (p.1 : ℝ) := by
    change ‖(p.1 : ℝ) • (p.2 : E)‖ = _
    rw [norm_smul, Real.norm_of_nonneg p.1.property.1, hS, mul_one]
  have hq : IsQuotientMap q := by
    apply IsQuotientMap.of_surjective_continuous _ q.continuous
    intro x
    by_cases hx : (x : E) = 0
    · refine ⟨(0, c), Subtype.ext ?_⟩
      change (0 : ℝ) • (c : E) = (x : E)
      simpa only [zero_smul] using hx.symm
    · let t : I := ⟨‖(x : E)‖, norm_nonneg _, mem_closedBall_zero_iff.mp x.property⟩
      let y : S := ⟨(‖(x : E)‖)⁻¹ • (x : E), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
      refine ⟨(t, y), Subtype.ext ?_⟩
      change ‖(x : E)‖ • ((‖(x : E)‖)⁻¹ • (x : E)) = (x : E)
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  obtain ⟨F⟩ := H.symm
  have hF : FactorsThrough F.toContinuousMap q := by
    rintro ⟨s, x⟩ ⟨t, y⟩ h
    have ht : s = t := Subtype.ext <|
      (hqnorm (s, x)).symm.trans ((congrArg (fun z : K => ‖(z : E)‖) h).trans (hqnorm (t, y)))
    subst t
    by_cases hs : s = 0
    · subst s
      exact (F.apply_zero x).trans (F.apply_zero y).symm
    · have hs' : (s : ℝ) ≠ 0 := fun hz => hs (Subtype.ext hz)
      have hxy : x = y := Subtype.ext
        ((smul_right_injective (M := E) hs') (congrArg Subtype.val h))
      rw [hxy]
  let r : C(K, S) := hq.lift F.toContinuousMap hF
  have hr (x : S) : r (q (1, x)) = x :=
    (DFunLike.congr_fun (hq.lift_comp F.toContinuousMap hF) (1, x)).trans (F.apply_one x)
  classical
  let f (x : E) : E := if hx : x ∈ K then -(r ⟨x, hx⟩ : E) else 0
  have hfk (x : K) : f (x : E) = -(r x : E) := dif_pos x.property
  have hfc : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp r.continuous).neg.congr (fun x => (hfk x).symm)
  have hf (x : K) : ‖f (x : E)‖ = 1 := by rw [hfk, norm_neg, hS]
  obtain ⟨x, hx, he⟩ := ConvexAnalysis.exists_isFixedPt_unitBall hfc
    (fun x hx => mem_closedBall_zero_iff.mpr (hf ⟨x, hx⟩).le)
  have hfx : f x = x := he
  have hnx : ‖x‖ = 1 := hfx ▸ hf ⟨x, hx⟩
  let y : S := ⟨x, mem_sphere_zero_iff_norm.mpr hnx⟩
  have hqy : q (1, y) = (⟨x, hx⟩ : K) := Subtype.ext (one_smul ℝ x)
  have hneg : -x = x := by
    have hry := hr y
    rw [hqy] at hry
    exact (congrArg (fun z : S => -(z : E)) hry).symm.trans ((hfk ⟨x, hx⟩).symm.trans hfx)
  have hzero : x = 0 := by
    have hh : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      calc
        x + x = -x + x := congrArg (fun y : E => y + x) hneg.symm
        _ = 0 := neg_add_cancel x
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  simp [hzero] at hnx

private theorem stabilizedCircleLoop :
    ∃ p : loops (Q basedCircle.{v}), ¬ Joined p (Path.refl (Q basedCircle).point) := by
  let p : loops basedCircle.{v} := (suspensionUnit basedTwo).toContinuousMap ⟨true⟩
  let q := liftLoop basedCircle p
  refine ⟨(loopMap (intoTelescope (cwApproximation basedCircle))).toContinuousMap q, ?_⟩
  intro h
  obtain ⟨n, hn⟩ := circleSuspensionContraction (p := p) rfl h
  have hs (k : ℕ) : iteratedSuspension basedCircle.{v} k = iteratedSuspension basedTwo (k + 1) := by
    induction k with
    | zero => rfl
    | succ n ih =>
      change suspension (iteratedSuspension basedCircle n) =
        suspension (iteratedSuspension basedTwo (n + 1))
      rw [ih]
  let e := (show (iteratedSuspension basedCircle.{v} n).carrier ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 by
    rw [hs n]
    exact finiteSphere (n + 1))
  let f : C(_, _) := ⟨e, e.continuous⟩
  let g : C(_, _) := ⟨e.symm, e.symm.continuous⟩
  have H := (ContinuousMap.Homotopic.refl f).comp
    (hn.comp (ContinuousMap.Homotopic.refl g))
  have h₀ : f.comp ((ContinuousMap.id _).comp g) = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro x
    exact e.apply_symm_apply x
  have h₁ : f.comp ((ContinuousMap.const _ (iteratedSuspension basedCircle n).point).comp g) =
      ContinuousMap.const _ (e (iteratedSuspension basedCircle n).point) := by
    apply ContinuousMap.ext
    intro x
    rfl
  rw [h₀, h₁] at H
  exact unitSphere_no_contraction (n + 1) _ H

private def basedPoint : BasedSpace.{u} :=
  ⟨PUnit.{u + 1}, inferInstance, PUnit.unit⟩

local instance : ConnectedSpace basedPoint.{u}.carrier :=
  inferInstanceAs (ConnectedSpace PUnit)

private theorem constantObstruction {A : BasedSpace.{u}} {B : BasedSpace.{v}}
    (H : ∀ g : C(loops (Q A), loops (Q B)),
      ∃ h : C(loops (Q A), loops (Q B)), IsHHomomorphism h ∧ g.Homotopic h)
    (witness : ∃ p : loops (Q B), ¬ Joined p (Path.refl (Q B).point)) : False := by
  obtain ⟨p, hp⟩ := witness
  obtain ⟨h, hh, ⟨F⟩⟩ := H (ContinuousMap.const _ p)
  apply hp
  let line : C(I, I × loops (Q A)) :=
    (ContinuousMap.id I).prodMk (ContinuousMap.const _ (Path.refl (Q A).point))
  refine ⟨{ toContinuousMap := F.toContinuousMap.comp line
            source' := ?_
            target' := ?_ }⟩
  · exact F.apply_zero _
  · exact (F.apply_one _).trans hh.1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141151.main) := by
  intro claim
  exact constantObstruction (claim basedPoint basedCircle) stabilizedCircleLoop
