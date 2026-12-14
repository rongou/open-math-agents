import OMAStatements.S_mo_501048

/- Crux. For every Stonean space E, every nonempty compact Hausdorff space X,
every continuous map q : E → X, and every family m : X → (E →₀ ℤ), assume
that Finsupp.mapDomain q (m x) = Finsupp.single x 1 for every x : X and
that x ↦ ∑ e in (m x).support ∩ C, m x e is locally constant for every
clopen subset C of E. Then there exist a nonempty open subset U of X and
a continuous map s : U → E such that q (s u) = u for every u : U.
-/

open CategoryTheory Set Function Opposite Topology
open scoped BigOperators

universe u

namespace OMA.Mo501048

private abbrev Coeff := ULift.{u + 1} ℤ

private noncomputable def coeffMass {E : Type u} (C : Set E) (m : E →₀ Coeff.{u}) : Coeff.{u} := by
  classical
  exact m.sum (fun e z => if e ∈ C then z else 0)

private lemma massWitness {E : Type u} (C : Set E) (a : E →₀ Coeff.{u})
    (h : coeffMass C a ≠ 0) : ∃ e ∈ a.support, e ∈ C := by
  classical
  by_contra! h'
  apply h
  exact Finset.sum_eq_zero fun e he => if_neg (h' e he)

private lemma massUnique {E : Type u} (C : Set E) (a : E →₀ Coeff.{u}) (e : E)
    (he : e ∈ a.support) (hC : e ∈ C)
    (hu : ∀ d ∈ a.support, d ∈ C → d = e) : coeffMass C a = a e := by
  classical
  unfold coeffMass Finsupp.sum
  rw [Finset.sum_eq_single_of_mem e he]
  · exact if_pos hC
  · intro d hd hde
    exact if_neg fun h => hde (hu d hd h)

private lemma separatedCells {E : Type u} [TopologicalSpace E] [T2Space E] [CompactSpace E]
    [ExtremallyDisconnected E] (a : E →₀ Coeff.{u}) :
    ∃ C : a.support → Set E, (∀ i, IsClopen (C i)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ (∀ i, coeffMass (C i) a ≠ 0) := by
  classical
  obtain ⟨C, hC, hd⟩ := (↑a.support : Set E).pairwiseDisjoint_nhds.exists_mem_filter_basis
    a.support.finite_toSet (fun e => isTopologicalBasis_isClopen.nhds_hasBasis (a := e))
  refine ⟨fun i => C i, fun i => (hC i).1, ?_, ?_⟩
  · intro i j hij
    exact hd i.2 j.2 (fun h => hij (Subtype.ext h))
  · intro i
    have hmass := massUnique (C i) a i i.2 (hC i).2 (by
      intro d hd' hdC
      by_contra hne
      exact Set.disjoint_left.mp (hd hd' i.2 hne) (hC d).2 hdC)
    rw [hmass]
    exact Finsupp.mem_support_iff.mp i.2

private lemma supportLabels {E : Type u} {I : Type u} (a : E →₀ Coeff.{u}) (C : I → Set E)
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) (hc : ∀ i, coeffMass (C i) a ≠ 0) :
    ∃ g : I → a.support, Injective g ∧ ∀ i, (g i : E) ∈ C i := by
  classical
  choose p hp hC using fun i => massWitness (C i) a (hc i)
  refine ⟨fun i => ⟨p i, hp i⟩, ?_, hC⟩
  intro i j hij
  by_contra hne
  have he : p i = p j := congrArg Subtype.val hij
  exact Set.disjoint_left.mp (hd hne) (hC i) (he.symm ▸ hC j)

private lemma localLift
    {E X : Type u} [TopologicalSpace E] [T2Space E] [CompactSpace E]
    [ExtremallyDisconnected E] [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [Nonempty X] (q : E → X) (hq : Continuous q) (m : X → E →₀ Coeff.{u})
    (hm : ∀ x, Finsupp.mapDomain q (m x) = Finsupp.single x 1)
    (hc : ∀ C : Set E, IsClopen C →
      IsLocallyConstant (fun x => coeffMass C (m x))) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∃ s : U → E, Continuous s ∧
      ∀ x, q (s x) = (x : X) := by
  classical
  let n (x : X) := (m x).support.card
  have cells (x : X) : ∃ (C : (m x).support → Set E) (V : Set X), IsOpen V ∧ x ∈ V ∧
      (∀ i, IsClopen (C i)) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      ∀ y ∈ V, ∀ i, coeffMass (C i) (m y) ≠ 0 := by
    obtain ⟨C, hC, hd, hne⟩ := separatedCells (m x)
    let V := ⋂ i, {y | coeffMass (C i) (m y) = coeffMass (C i) (m x)}
    refine ⟨C, V, isOpen_iInter_of_finite (fun i => (hc (C i) (hC i)).isOpen_fiber _),
      by simp [V], hC, hd, ?_⟩
    intro y hy i
    rw [mem_iInter] at hy
    exact fun hh => hne i ((hy i).symm.trans hh)
  let A (k : ℕ) : Set X := {x | n x ≤ k}
  have hA (k : ℕ) : IsClosed (A k) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨C, V, hV, hxV, hC, hd, hv⟩ := cells x
    apply Filter.mem_of_superset (hV.mem_nhds hxV)
    intro y hy
    obtain ⟨g, hg, _⟩ := supportLabels (m y) C hd (hv y hy)
    have hle : n x ≤ n y := by simpa [n] using Fintype.card_le_of_injective g hg
    exact fun h => hx (hle.trans h)
  obtain ⟨k, hk⟩ := nonempty_interior_of_iUnion_of_closed hA
    (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨n x, show n x ≤ n x from le_rfl⟩)
  let W := interior (A k)
  have hW : (n '' W).Finite := (finite_Iic k).subset
    (fun _ ⟨x, hx, he⟩ => he ▸ (show x ∈ A k from interior_subset hx))
  obtain ⟨x, hx, hmax⟩ := hW.exists_maximalFor' n W hk
  have hmax' : ∀ y ∈ W, n y ≤ n x := by
    intro y hy
    by_contra! hlt
    exact (not_le_of_gt hlt) (hmax hy hlt.le)
  obtain ⟨C, V, hV, hxV, hC, hd, hv⟩ := cells x
  let B := W ∩ V
  have hB : IsOpen B := isOpen_interior.inter hV
  have hxB : x ∈ B := ⟨hx, hxV⟩
  choose g hgi hgC using fun y : B => supportLabels (m y.1) C hd (hv y.1 y.2.2)
  have hgs (y : B) : Surjective (g y) := by
    refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hgi y,
      le_antisymm (Fintype.card_le_of_injective _ (hgi y)) ?_⟩).2
    simpa [n] using hmax' y.1 y.2.1
  have hu (y : B) (i : (m x).support) (e : E) (he : e ∈ (m y.1).support)
      (heC : e ∈ C i) : e = (g y i : E) := by
    obtain ⟨j, hj⟩ := hgs y ⟨e, he⟩
    have hj' : (g y j : E) = e := congrArg Subtype.val hj
    have : j = i := by
      by_contra h
      exact Set.disjoint_left.mp (hd h) (hgC y j) (hj'.symm ▸ heC)
    subst j
    exact hj'.symm
  let f (i : (m x).support) (y : B) : E := g y i
  have hf (i : (m x).support) : Continuous (f i) := by
    apply continuous_def.mpr
    intro O hO
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨D, hD, hyD, hDO⟩ := compact_exists_isClopen_in_isOpen
      (hO.inter (hC i).isOpen) ⟨hy, hgC y i⟩
    have hmass : coeffMass D (m y.1) ≠ 0 := by
      rw [massUnique D (m y.1) (f i y) (g y i).2 hyD
        (fun e he heD => hu y i e he (hDO heD).2)]
      exact Finsupp.mem_support_iff.mp (g y i).2
    have hr := (hc D hD).comp_continuous (f := (Subtype.val : B → X)) continuous_subtype_val
    apply Filter.mem_of_superset ((hr.isOpen_fiber _).mem_nhds (by rfl))
    intro z hz
    have hz' : coeffMass D (m z.1) ≠ 0 := fun h => hmass (hz.symm.trans h)
    obtain ⟨e, he, heD⟩ := massWitness D (m z.1) hz'
    change (g z i : E) ∈ O
    rw [← hu z i e he (hDO heD).2]
    exact (hDO heD).1
  let K (i : (m x).support) : Set B := {y | q (f i y) = y.1}
  have hK (i : (m x).support) : IsClosed (K i) :=
    isClosed_eq (hq.comp (hf i)) continuous_subtype_val
  have hcover : ⋃ i, K i = univ := by
    apply eq_univ_of_forall
    intro y
    have hy : y.1 ∈ (Finsupp.mapDomain q (m y.1)).support := by simp [hm y.1]
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
    obtain ⟨i, hi⟩ := hgs y ⟨e, he⟩
    exact mem_iUnion.mpr ⟨i, (congrArg (fun a : (m y.1).support => q a) hi).trans heq⟩
  letI : Nonempty B := ⟨⟨x, hxB⟩⟩
  haveI : LocallyCompactSpace B := hB.locallyCompactSpace
  obtain ⟨i, y, hy⟩ := nonempty_interior_of_iUnion_of_closed hK hcover
  let U : Set X := Subtype.val '' interior (K i)
  have hU : IsOpen U := hB.isOpenMap_subtype_val _ isOpen_interior
  have hUB : U ⊆ B := fun _ ⟨z, _, hz⟩ => hz ▸ z.2
  let j : U → B := fun z => ⟨z.1, hUB z.2⟩
  refine ⟨U, hU, ⟨y.1, y, hy, rfl⟩, f i ∘ j, (hf i).comp
    (continuous_subtype_val.subtype_mk _), ?_⟩
  intro z
  have hj : j z ∈ K i := by
    obtain ⟨a, ha, he⟩ := z.2
    have : a = j z := Subtype.ext he
    exact this ▸ interior_subset ha
  exact hj

private abbrev point : CompHaus.{u} := CompHaus.of PUnit.{u + 1}

private abbrev J := coherentTopology CompHaus.{u}

private noncomputable abbrev freePre (X : CompHaus.{u}) :=
  X.toCondensed.obj ⋙ ModuleCat.free Coeff.{u}

private noncomputable abbrev freeUnit (X : CompHaus.{u}) :=
  toSheafify J (freePre X)

private lemma pointCover (V : Sieve point.{u}) (hV : V ∈ J point.{u}) :
    V (𝟙 point.{u}) := by
  obtain ⟨ι, _, Y, π, hπ, hVπ⟩ :=
    (coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily V).mp hV
  have hsurj : ∀ b : point.{u}, ∃ (i : ι) (y : Y i), π i y = b :=
    ((CompHaus.effectiveEpiFamily_tfae Y π).out 0 2).mp hπ
  obtain ⟨i, y, hy⟩ := hsurj PUnit.unit
  have he : point.const y ≫ π i = 𝟙 point := by ext
  rw [← he]
  exact V.downward_closed (hVπ i) (point.const y)

private lemma freePointBijective (X : CompHaus.{u}) :
    Bijective ((freeUnit X).app (op point)) := by
  constructor
  · intro a b hab
    have h := pointCover _ (Presheaf.equalizerSieve_mem J (freeUnit X) a b hab)
    change (freePre X).map (𝟙 point).op a = (freePre X).map (𝟙 point).op b at h
    simpa using h
  · intro a
    have h := pointCover _ (Presheaf.imageSieve_mem J (freeUnit X) (U := op point) a)
    rcases h with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    simpa using hb

private noncomputable def pointElt (X : CompHaus.{u}) (x : X) :
    X.toCondensed.obj.obj (op point) :=
  ULift.up (point.const x)

private def pointVal (X : CompHaus.{u}) (g : X.toCondensed.obj.obj (op point)) : X :=
  (show point ⟶ X from g.down) PUnit.unit

private lemma pointVal_map {E X : CompHaus.{u}} (q : E ⟶ X)
    (g : E.toCondensed.obj.obj (op point)) :
    pointVal X ((compHausToCondensed.map q).hom.app (op point) g) = q (pointVal E g) := rfl

private noncomputable def detector {E : CompHaus.{u}} (l : LocallyConstant E Coeff.{u}) :
    freePre E ⟶ ((CondensedMod.LocallyConstant.functor Coeff.{u}).obj
      (ModuleCat.of Coeff.{u} Coeff.{u})).obj where
  app T := ModuleCat.freeDesc (↾fun g => l.comap ((show T.unop ⟶ E from g.down).hom.hom))
  naturality T T' f := by
    apply ModuleCat.free_hom_ext
    intro g
    simp only [ConcreteCategory.comp_apply]
    have hm : (freePre E).map f (ModuleCat.freeMk g) =
        ModuleCat.freeMk (E.toCondensed.obj.map f g) :=
      ModuleCat.free_map_apply (E.toCondensed.obj.map f) g
    rw [hm]
    let F (Q : CompHausᵒᵖ) : E.toCondensed.obj.obj Q ⟶
        ModuleCat.of Coeff.{u} (LocallyConstant Q.unop Coeff.{u}) :=
      ↾fun g => l.comap ((show Q.unop ⟶ E from g.down).hom.hom)
    let D := ((CondensedMod.LocallyConstant.functor Coeff.{u}).obj
      (ModuleCat.of Coeff.{u} Coeff.{u})).obj
    change ModuleCat.freeDesc (F T') (ModuleCat.freeMk (E.toCondensed.obj.map f g)) =
      D.map f (ModuleCat.freeDesc (F T) (ModuleCat.freeMk g))
    have hnat : F T' (E.toCondensed.obj.map f g) = D.map f (F T g) := rfl
    exact (ModuleCat.freeDesc_apply (F T') (E.toCondensed.obj.map f g)).trans
      (hnat.trans (congrArg (fun z : D.obj T => D.map f z)
        (ModuleCat.freeDesc_apply (F T) g).symm))

private lemma detectorPoint {E : CompHaus.{u}} (C : Set E) (hC : IsClopen C)
    (a : (freePre E).obj (op point)) :
    (show LocallyConstant point Coeff.{u} from
      (detector ((LocallyConstant.const E (1 : Coeff.{u})).indicator hC)).app (op point) a)
        PUnit.unit =
      coeffMass C (Finsupp.mapDomain (pointVal E) a) := by
  classical
  let l := (LocallyConstant.const E (1 : Coeff.{u})).indicator hC
  change (show LocallyConstant point Coeff.{u} from (detector l).app (op point) a) PUnit.unit = _
  let ev : LocallyConstant point.{u} Coeff.{u} →ₗ[Coeff.{u}] Coeff.{u} :=
    LocallyConstant.evalₗ Coeff.{u} PUnit.unit
  let w : (E.toCondensed.obj.obj (op point)) →₀ Coeff.{u} := a
  let f (g : E.toCondensed.obj.obj (op point)) : LocallyConstant point.{u} Coeff.{u} :=
    l.comap ((show point ⟶ E from g.down).hom.hom)
  let h (e : E) (z : Coeff.{u}) := if e ∈ C then z else 0
  change ev (w.sum (fun g z => z • f g)) = (Finsupp.mapDomain (pointVal E) w).sum h
  have hzero (e : E) : h e 0 = 0 := by simp [h]
  have hadd (e : E) (z z' : Coeff.{u}) : h e (z + z') = h e z + h e z' := by
    by_cases he : e ∈ C <;> simp [h, he]
  have hm : (Finsupp.mapDomain (pointVal E) w).sum h =
      w.sum (fun g z => h (pointVal E g) z) :=
    Finsupp.sum_mapDomain_index hzero hadd
  rw [hm]
  calc
    _ = w.sum (fun g z => ev (z • f g)) := map_sum ev _ _
    _ = _ := by
      apply Finsupp.sum_congr
      intro e he
      change w e * l (pointVal E e) = h (pointVal E e) (w e)
      by_cases hmem : pointVal E e ∈ C
      all_goals simp [h, l, LocallyConstant.indicator_apply_eq_if, hmem]

set_option maxHeartbeats 180000 in
private lemma splittingData {E X : CompHaus.{u}} (q : E ⟶ X)
    (hq : Surjective q) (h : Projective (OMA.S_mo_501048.freeCondensedAb X)) :
    ∃ m : X → E →₀ Coeff.{u},
      (∀ x, Finsupp.mapDomain q (m x) = Finsupp.single x 1) ∧
      (∀ C : Set E, IsClopen C → IsLocallyConstant (fun x => coeffMass C (m x))) := by
  classical
  letI : Epi q := (CompHaus.epi_iff_surjective _).mpr hq
  let L := compHausToCondensed ⋙ Condensed.freeAb
  letI : Condensed.freeAb.{u}.IsLeftAdjoint := Condensed.setAbAdjunction.isLeftAdjoint
  letI : Epi (L.map q) := by
    change Epi (Condensed.freeAb.map (compHausToCondensed.map q))
    infer_instance
  letI : Projective (L.obj X) := h
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 (L.obj X)) (L.map q)
  let t := (s.hom.app (op X)) ((freeUnit X).app (op X) (ModuleCat.freeMk (ULift.up (𝟙 X))))
  let a (x : X) := (Equiv.ofBijective _ (freePointBijective E)).symm
    ((L.obj E).obj.map (point.const x).op t)
  have ha (x : X) : (freeUnit E).app (op point) (a x) =
      (L.obj E).obj.map (point.const x).op t :=
    (Equiv.ofBijective _ (freePointBijective E)).apply_symm_apply _
  have hax (x : X) : (freeUnit E).app (op point) (a x) =
      s.hom.app (op point) ((freeUnit X).app (op point) (ModuleCat.freeMk (pointElt X x))) := by
    let f := (point.const x).op
    let g := ModuleCat.freeMk (R := Coeff.{u}) (ULift.up (𝟙 X) :
      X.toCondensed.obj.obj (op X))
    rw [ha]
    calc
      _ = s.hom.app (op point) ((L.obj X).obj.map f ((freeUnit X).app (op X) g)) :=
        (NatTrans.naturality_apply s.hom f ((freeUnit X).app (op X) g)).symm
      _ = s.hom.app (op point) ((freeUnit X).app (op point) ((freePre X).map f g)) :=
        congrArg (s.hom.app (op point)) (NatTrans.naturality_apply (freeUnit X) f g).symm
      _ = _ := by
        have hg : (freePre X).map f g = ModuleCat.freeMk (X.toCondensed.obj.map f
            (ULift.up (𝟙 X))) := ModuleCat.free_map_apply _ _
        have he : X.toCondensed.obj.map f (ULift.up (𝟙 X)) = pointElt X x := by
          apply ULift.ext
          change point.const x ≫ 𝟙 X = point.const x
          simp
        rw [hg, he]
  refine ⟨fun x => Finsupp.mapDomain (pointVal E) (a x), ?_, ?_⟩
  · intro x
    let q₀ := Functor.whiskerRight (compHausToCondensed.map q).hom (ModuleCat.free Coeff.{u})
    have hn' := congrArg (fun f => f.app (op point) (a x)) (toSheafify_naturality J q₀).symm
    change (L.map q).hom.app (op point) ((freeUnit E).app (op point) (a x)) =
      (freeUnit X).app (op point) (q₀.app (op point) (a x)) at hn'
    have hq₀ : q₀.app (op point) (a x) = ModuleCat.freeMk (pointElt X x) := by
      apply (freePointBijective X).1
      rw [← hn', hax]
      exact congrArg (fun f : L.obj X ⟶ L.obj X =>
        f.hom.app (op point) ((freeUnit X).app (op point)
          (ModuleCat.freeMk (pointElt X x)))) hs
    let f : E.toCondensed.obj.obj (op point) → X.toCondensed.obj.obj (op point) :=
      (compHausToCondensed.map q).hom.app (op point)
    have hcomp : (q ∘ pointVal E) = pointVal X ∘ f :=
      funext fun p => (pointVal_map q p).symm
    calc
      _ = Finsupp.mapDomain (q ∘ pointVal E) (a x) :=
        (Finsupp.mapDomain_comp (v := a x) (f := pointVal E) (g := q)).symm
      _ = Finsupp.mapDomain (pointVal X ∘ f) (a x) := by rw [← hcomp]
      _ = Finsupp.mapDomain (pointVal X) (Finsupp.mapDomain f (a x)) :=
        Finsupp.mapDomain_comp (v := a x)
      _ = Finsupp.mapDomain (pointVal X) (Finsupp.single (pointElt X x) 1) :=
        congrArg (Finsupp.mapDomain (pointVal X)) hq₀
      _ = _ := Finsupp.mapDomain_single
  · intro C hC
    let l := (LocallyConstant.const E (1 : Coeff.{u})).indicator hC
    let D := (CondensedMod.LocallyConstant.functor Coeff.{u}).obj
      (ModuleCat.of Coeff.{u} Coeff.{u})
    let k := sheafifyLift J (detector l) D.property
    let v : LocallyConstant X Coeff.{u} := k.app (op X) t
    have he (x : X) : coeffMass C (Finsupp.mapDomain (pointVal E) (a x)) = v x := by
      rw [← detectorPoint C hC]
      have hh := congrArg (fun f => f.app (op point) (a x))
        (toSheafify_sheafifyLift J (detector l) D.property)
      change k.app (op point) ((freeUnit E).app (op point) (a x)) =
        (detector l).app (op point) (a x) at hh
      rw [← hh, ha]
      have hn := NatTrans.naturality_apply k (point.const x).op t
      exact congrArg (fun a : LocallyConstant point Coeff.{u} => a PUnit.unit) hn
    exact (show (fun x => coeffMass C (Finsupp.mapDomain (pointVal E) (a x))) = v.toFun
      from funext he).symm ▸ v.isLocallyConstant

private lemma crowdedStonean :
    ∃ S : Stonean.{u}, Nonempty S ∧ ∀ s : S, ¬ IsOpen ({s} : Set S) := by
  classical
  let A := CompHaus.of (ULift.{u} unitInterval)
  let D := A.presentation
  let p : D → A := CompHaus.presentation.π A
  have hp : Continuous p := (CompHaus.presentation.π A).hom.hom.continuous
  have hps : Surjective p := (CompHaus.epi_iff_surjective _).mp inferInstance
  obtain ⟨K, hK, hKsurj, hKmin⟩ := exists_compact_surjective_zorn_subset hp hps
  letI : CompactSpace K := hK
  let q : K → A := K.domRestrict p
  have hq : Continuous q := hp.comp continuous_subtype_val
  have hqs : Surjective q := by
    intro a
    obtain ⟨d, hd, he⟩ := (show a ∈ p '' K by rw [hKsurj]; trivial)
    exact ⟨⟨d, hd⟩, he⟩
  obtain ⟨r, hr, hpr⟩ := CompactT2.ExtremallyDisconnected.projective hp hq hqs
  have hret (k : K) : r (k : D) = k := by
    by_contra hne
    obtain ⟨G, H, hG, hH, hkG, hkH, hd⟩ := t2_separation (Ne.symm hne)
    let f : K → K := r ∘ Subtype.val
    let V : Set K := G ∩ f ⁻¹' H
    have hVk : k ∈ V := ⟨hkG, hkH⟩
    have hV : IsOpen V := hG.inter (hH.preimage (hr.comp continuous_subtype_val))
    obtain ⟨b, hb⟩ := nonempty_compl.mpr
      (hKmin Vᶜ (compl_ne_univ.mpr ⟨k, hVk⟩) hV.isClosed_compl)
    obtain ⟨y, hy⟩ := hqs b
    have hVfiber (z : K) (hz : q z = b) : z ∈ V :=
      not_not.mp fun hzV => hb ⟨z, hzV, hz⟩
    have hy' : q (f y) = b := (congr_fun hpr (y : D)).trans hy
    exact Set.disjoint_left.mp hd (hVfiber (f y) hy').1 (hVfiber y hy).2
  have hproj : CompactT2.Projective K := by
    intro Y Z _ _ _ _ _ _ f g hf hg hgs
    obtain ⟨w, hw, hwg⟩ :=
      CompactT2.ExtremallyDisconnected.projective (hf.comp hr) hg hgs
    refine ⟨w ∘ Subtype.val, hw.comp continuous_subtype_val, ?_⟩
    funext k
    exact (congr_fun hwg (k : D)).trans (congrArg f (hret k))
  letI : ExtremallyDisconnected K := hproj.extremallyDisconnected
  refine ⟨Stonean.of K, ⟨(hqs (ULift.up 0)).choose⟩, ?_⟩
  intro k hk
  have hne := hKmin ({k}ᶜ : Set K) (compl_ne_univ.mpr (singleton_nonempty k)) hk.isClosed_compl
  obtain ⟨b, hb⟩ := nonempty_compl.mpr hne
  have he : (q '' ({k}ᶜ : Set K))ᶜ = {b} := by
    ext a
    constructor
    · intro ha
      obtain ⟨y, hy⟩ := hqs a
      obtain ⟨z, hz⟩ := hqs b
      have hy' : y = k := not_not.mp fun h => ha ⟨y, h, hy⟩
      have hz' : z = k := not_not.mp fun h => hb ⟨z, h, hz⟩
      exact hy.symm.trans ((congrArg q (hy'.trans hz'.symm)).trans hz)
    · rintro rfl
      exact hb
  have ho : IsOpen ({b} : Set A) :=
    he ▸ (IsCompact.isClosed (hk.isClosed_compl.isCompact.image hq)).isOpen_compl
  have hconn : ConnectedSpace A :=
    (Homeomorph.ulift : A ≃ₜ unitInterval).connectedSpace_iff.mpr inferInstance
  have hcc := (connectedSpace_iff_clopen.mp hconn).2 {b} ⟨isClosed_singleton, ho⟩
  exact hcc.elim (singleton_nonempty b).ne_empty (singleton_ne_univ b)

private lemma openCells (S : Stonean.{u}) (hS : ∀ s : S, ¬ IsOpen ({s} : Set S))
    {V : Set S} (hV : IsClopen V) (hVne : V.Nonempty) :
    ∃ (A : ℕ → Set S) (x : ℕ → S) (a : S), a ∈ V ∧
      (∀ n, IsOpen (A n) ∧ x n ∈ A n ∧ A n ⊆ V) ∧
      Pairwise (fun m n => Disjoint (A m) (A n)) ∧ MapClusterPt a Filter.atTop x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hVne
  let F := {W : Set S // IsClopen W ∧ x₀ ∈ W}
  have split (W : F) : ∃ W' : F, W'.1 ⊆ W.1 ∧ (W.1 \ W'.1).Nonempty := by
    have hn : (W.1 \ {x₀}).Nonempty := by
      by_contra hn
      have he : W.1 = {x₀} := by
        apply Subset.antisymm
        · intro y hy
          by_contra hy'
          exact hn ⟨y, hy, hy'⟩
        · simpa using W.2.2
      exact hS x₀ (he ▸ W.2.1.isOpen)
    obtain ⟨y, hy, hy'⟩ := hn
    obtain ⟨W', hW', hxW', hsub⟩ := compact_exists_isClopen_in_isOpen
      (W.2.1.isOpen.sdiff (isClosed_singleton (x := y)))
      ⟨W.2.2, fun h => hy' (mem_singleton_iff.mpr (mem_singleton_iff.mp h).symm)⟩
    exact ⟨⟨W', hW', hxW'⟩, fun z hz => (hsub hz).1,
      ⟨y, hy, fun hyW' => (hsub hyW').2 rfl⟩⟩
  choose next hnext hnne using split
  let W : ℕ → F := fun n => Nat.rec ⟨V, hV, hx₀⟩ (fun _ a => next a) n
  have hs (n : ℕ) : (W (n + 1)).1 ⊆ (W n).1 := hnext (W n)
  have hanti : Antitone (fun n => (W n).1) := antitone_nat_of_succ_le hs
  let A (n : ℕ) := (W n).1 \ (W (n + 1)).1
  have hAn (n : ℕ) : (A n).Nonempty := hnne (W n)
  choose x hx using hAn
  have hxV (n : ℕ) : x n ∈ V := hanti (Nat.zero_le n) (hx n).1
  have hdisj' {m n : ℕ} (hmn : m < n) : Disjoint (A m) (A n) :=
    Set.disjoint_left.mpr fun _ hz hz' => hz.2 (hanti hmn hz'.1)
  have hdisj : Pairwise (fun m n => Disjoint (A m) (A n)) := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hdisj' h
    · exact (hdisj' h).symm
  obtain ⟨a, ha, hcl⟩ := hV.isClosed.isCompact.exists_mapClusterPt_of_frequently
    (Filter.Eventually.of_forall (f := (Filter.atTop : Filter ℕ)) hxV).frequently
  exact ⟨A, x, a, ha, fun n => ⟨(W n).2.1.isOpen.sdiff (W (n + 1)).2.1.isClosed, hx n,
    fun _ hz => hanti (Nat.zero_le n) hz.1⟩, hdisj, hcl⟩

private lemma productObstruction (S : Stonean.{u})
    (hS : ∀ s : S, ¬ IsOpen ({s} : Set S)) {E : Stonean.{u}}
    (q : E → S × S) (hq : Continuous q) {U : Set (S × S)}
    (hU : IsOpen U) (hne : U.Nonempty) (s : U → E) (hs : Continuous s)
    (hqs : ∀ x, q (s x) = (x : S × S)) : False := by
  obtain ⟨⟨v₀, w₀⟩, h₀⟩ := hne
  obtain ⟨V₀, W₀, hV₀, hW₀, hv₀, hw₀, hrect⟩ := isOpen_prod_iff.mp hU _ _ h₀
  obtain ⟨V, hV, hv, hsubV⟩ := compact_exists_isClopen_in_isOpen hV₀ hv₀
  obtain ⟨W, hW, hw, hsubW⟩ := compact_exists_isClopen_in_isOpen hW₀ hw₀
  obtain ⟨A, x, a, ha, hA, hdA, hclA⟩ := openCells S hS hV ⟨v₀, hv⟩
  obtain ⟨B, y, b, hb, hB, hdB, hclB⟩ := openCells S hS hW ⟨w₀, hw⟩
  let P (r : ℕ → ℕ → Prop) : Set (S × S) := ⋃ i, ⋃ j, ⋃ (_ : r i j), A i ×ˢ B j
  have hP (r : ℕ → ℕ → Prop) : IsOpen (P r) :=
    isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_iUnion fun _ =>
      (hA i).1.prod (hB j).1
  have hPU (r : ℕ → ℕ → Prop) : P r ⊆ U := by
    intro z hz
    simp only [P, mem_iUnion, mem_prod] at hz
    obtain ⟨i, j, _, hi, hj⟩ := hz
    exact hrect ⟨hsubV ((hA i).2.2 hi), hsubW ((hB j).2.2 hj)⟩
  let ltR : ℕ → ℕ → Prop := (· < ·)
  let gtR : ℕ → ℕ → Prop := (· > ·)
  have hd : Disjoint (P ltR) (P gtR) := by
    apply Set.disjoint_left.mpr
    intro z h₁ h₂
    simp only [P, mem_iUnion, mem_prod] at h₁ h₂
    obtain ⟨i, j, hij, hi, hj⟩ := h₁
    obtain ⟨i', j', hij', hi', hj'⟩ := h₂
    have ei : i = i' := by
      by_contra hn
      exact Set.disjoint_left.mp (hdA hn) hi hi'
    have ej : j = j' := by
      by_contra hn
      exact Set.disjoint_left.mp (hdB hn) hj hj'
    subst i'
    subst j'
    exact lt_asymm hij hij'
  have hits (O : Set (S × S)) (hO : IsOpen O) (habo : (a,b) ∈ O) :
      (O ∩ P ltR).Nonempty ∧ (O ∩ P gtR).Nonempty := by
    obtain ⟨C, D, hC, hD, haC, hbD, hCD⟩ := isOpen_prod_iff.mp hO _ _ habo
    have hx := Filter.frequently_atTop'.mp (mapClusterPt_iff_frequently.mp hclA C (hC.mem_nhds haC))
    have hy := Filter.frequently_atTop'.mp (mapClusterPt_iff_frequently.mp hclB D (hD.mem_nhds hbD))
    obtain ⟨i, _, hi⟩ := hx 0
    obtain ⟨j, hij, hj⟩ := hy i
    obtain ⟨j', _, hj'⟩ := hy 0
    obtain ⟨i', hji, hi'⟩ := hx j'
    constructor
    · refine ⟨(x i, y j), hCD ⟨hi, hj⟩, ?_⟩
      simp only [P, mem_iUnion, mem_prod]
      exact ⟨i, j, hij, (hA i).2.1, (hB j).2.1⟩
    · refine ⟨(x i', y j'), hCD ⟨hi', hj'⟩, ?_⟩
      simp only [P, mem_iUnion, mem_prod]
      exact ⟨i', j', hji, (hA i').2.1, (hB j').2.1⟩
  let z : U := ⟨(a,b), hrect ⟨hsubV ha, hsubW hb⟩⟩
  have hcl (r : ℕ → ℕ → Prop) (hh : (a,b) ∈ closure (P r)) :
      s z ∈ closure (q ⁻¹' P r) := by
    have he : (Subtype.val : U → S × S) '' (Subtype.val ⁻¹' P r) = P r := by
      ext p
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ht
      · intro hp
        exact ⟨⟨p, hPU r hp⟩, hp, rfl⟩
    have hz : z ∈ closure ((Subtype.val : U → S × S) ⁻¹' P r) :=
      closure_subtype.mpr (he.symm ▸ hh)
    refine closure_mono ?_ (image_closure_subset_closure_image hs ⟨z, hz, rfl⟩)
    rintro _ ⟨t, ht, rfl⟩
    change q (s t) ∈ P r
    rwa [hqs]
  have hdis : Disjoint (q ⁻¹' P ltR) (q ⁻¹' P gtR) := hd.preimage q
  exact Set.disjoint_left.mp (ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen hdis
    ((hP ltR).preimage hq) ((hP gtR).preimage hq))
    (hcl ltR (mem_closure_iff.mpr fun O ho hzo => (hits O ho hzo).1))
    (hcl gtR (mem_closure_iff.mpr fun O ho hzo => (hits O ho hzo).2))

end OMA.Mo501048

open OMA.Mo501048 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501048.main) := by
  intro h
  obtain ⟨S, hne, hS⟩ := crowdedStonean
  letI : Nonempty S := hne
  let X := CompHaus.of (S × S)
  let q := CompHaus.presentation.π X
  have hq : Surjective q := (CompHaus.epi_iff_surjective q).mp inferInstance
  obtain ⟨m, hm, hc⟩ := splittingData q hq (h S S)
  let D := X.presentation
  obtain ⟨U, hU, hUne, s, hs, hqs⟩ := @localLift D (S × S)
    D.toTop.str D.is_hausdorff D.is_compact D.prop inferInstance inferInstance inferInstance
    ⟨(hne.some, hne.some)⟩ q q.hom.hom.continuous m hm hc
  exact productObstruction S hS (E := D) q q.hom.hom.continuous hU hUne s hs hqs

