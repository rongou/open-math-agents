import OMAStatements.S_mo_336116

noncomputable section
universe u
open Set TopologicalSpace
open scoped Topology
namespace OMA.S_mo_336116

theorem continuous_setOpen {X Y B : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] {A : Set (Set X)} (F : B → C(X,Y)) :
    Continuous[inferInstance,setOpen A] F ↔
      ∀ K ∈ A, ∀ U : Set Y, IsOpen U → IsOpen {b | MapsTo (F b) K U} :=
  continuous_generateFrom_iff.trans forall_mem_image2

theorem image_in {X : Type u} [TopologicalSpace X] {K : Type u} [TopologicalSpace K]
    [T2Space K] {J : Set K} (hj : IsCompact J) (a : C(K,X)) : a '' J ∈ imageSets X := by
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hj
  refine ⟨CompHaus.of J,⟨fun j => a j.val,a.continuous.comp continuous_subtype_val⟩,?_⟩
  ext x; exact ⟨fun ⟨j,h⟩ => ⟨j.1,j.2,h⟩,fun ⟨j,hj',h⟩ => ⟨⟨j,hj'⟩,h⟩⟩

theorem singleton_in {X : Type u} [TopologicalSpace X] (x : X) : {x} ∈ imageSets X := by
  refine ⟨CompHaus.of (ULift.{u} Unit),ContinuousMap.const _ x,?_⟩
  exact range_const

theorem test_family {X Y B : Type u} [TopologicalSpace X] [CompactlyGeneratedSpace X]
    [TopologicalSpace Y] [TopologicalSpace B] [LocallyCompactSpace B] (F : B → C(X,Y))
    (h : Continuous[inferInstance,setOpen (imageSets X)] F) : Continuous F := by
  have tests := (continuous_setOpen F).1 h
  have ev (x : X) : Continuous (fun b => F b x) := by
    apply continuous_def.2; intro U hu
    change IsOpen {b | F b x ∈ U}
    simpa only [mapsTo_singleton] using tests _ (singleton_in x) U hu
  let G : X → C(B,Y) := fun x => ⟨fun b => F b x,ev x⟩
  have hg : Continuous G := by
    apply continuous_from_compactlyGeneratedSpace
    intro K _ _ _ a ha
    let f : C(K,X) := ⟨a,ha⟩
    let H : B → C(K,Y) := fun b => (F b).comp f
    have hH : Continuous H := by
      apply ContinuousMap.continuous_compactOpen.2
      intro J hj U hu
      have he : {b | MapsTo (H b) J U} = {b | MapsTo (F b) (f '' J) U} := by
        ext b; exact ⟨fun z _ ⟨j,hj',e⟩ => e ▸ z hj',fun z j hj' => z ⟨j,hj',rfl⟩⟩
      rw [he]; exact tests _ (image_in hj f) _ hu
    have hprod := ContinuousMap.continuous_uncurry_of_continuous (⟨H,hH⟩ : C(B,C(K,Y)))
    exact ContinuousMap.continuous_of_continuous_uncurry _ (hprod.comp continuous_swap)
  have hprod := ContinuousMap.continuous_uncurry_of_continuous (⟨G,hg⟩ : C(X,C(B,Y)))
  exact ContinuousMap.continuous_of_continuous_uncurry _ (hprod.comp continuous_swap)

theorem test_converse {X Y B : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] {F : B → C(X,Y)} (h : Continuous F) :
    Continuous[inferInstance,setOpen (imageSets X)] F := by
  apply (continuous_setOpen _).2
  rintro _ ⟨K,a,rfl⟩ U hu
  exact (ContinuousMap.continuous_compactOpen.mp h) _ (isCompact_range a.continuous) U hu

theorem kOpen {E : Type u} (t : TopologicalSpace E) (W : Set E) :
    IsOpen[kify t] W ↔ ∀ (K : CompHaus.{u}) (g : K → E),
      Continuous[inferInstance,t] g → IsOpen (g ⁻¹' W) := by
  letI := t
  rw [kify,TopologicalSpace.compactlyGenerated,isOpen_coinduced,isOpen_sigma_iff]
  constructor
  · intro h K g hg; exact h ⟨K,⟨g,hg⟩⟩
  · rintro h ⟨K,g⟩; exact h K g g.continuous

theorem probe_lc (K : CompHaus.{u}) : LocallyCompactSpace K := by
  have : CompactSpace K := K.is_compact
  have : T2Space K := K.is_hausdorff
  have : R1Space K := T2Space.r1Space
  have : WeaklyLocallyCompactSpace K := ⟨fun _ => ⟨univ,isCompact_univ,Filter.univ_mem⟩⟩
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

theorem same_k {X Y : Type u} [TopologicalSpace X] [CompactlyGeneratedSpace X]
    [TopologicalSpace Y] :
    kify (setOpen (Y:=Y) (imageSets X)) = kify (ContinuousMap.compactOpen (X:=X) (Y:=Y)) := by
  apply TopologicalSpace.ext; funext W; apply propext; rw [kOpen,kOpen]
  constructor
  · intro h K g hg; exact h K g (test_converse hg)
  · intro h K g hg
    have : LocallyCompactSpace K := probe_lc K
    exact h K g (test_family (B:=K) g hg)

theorem range_t2 {X : Type u} [TopologicalSpace X] (hw : weakHausdorff X)
    (K : CompHaus.{u}) (a : C(K,X)) : T2Space (range a) := by
  have : CompactSpace K := K.is_compact
  have : T2Space K := K.is_hausdorff
  have closed (s : Set K) (hs : IsClosed s) : IsClosed (a '' s) := hw _ (image_in hs.isCompact a)
  constructor
  intro x y hxy
  let s := a ⁻¹' {x.val}
  let t := a ⁻¹' {y.val}
  have hs : IsClosed s := (hw _ (singleton_in x.val)).preimage a.continuous
  have ht : IsClosed t := (hw _ (singleton_in y.val)).preimage a.continuous
  have hd : Disjoint s t := by
    refine disjoint_left.2 fun z hx hy => hxy (Subtype.ext ?_)
    exact (show a z=x.val from hx).symm.trans (show a z=y.val from hy)
  obtain ⟨U,V,hU,hV,hsU,htV,hUV⟩ := SeparatedNhds.of_isCompact_isCompact hs.isCompact ht.isCompact hd
  let O (A : Set K) : Set (range a) := Subtype.val ⁻¹' (a '' Aᶜ)ᶜ
  have ho (A : Set K) (ha : IsOpen A) : IsOpen (O A) :=
    (closed _ ha.isClosed_compl).isOpen_compl.preimage continuous_subtype_val
  refine ⟨O U,O V,ho U hU,ho V hV,?_,?_,?_⟩
  · rintro ⟨z,hz,e⟩; exact hz (hsU (show z ∈ s from e))
  · rintro ⟨z,hz,e⟩; exact hz (htV (show z ∈ t from e))
  · refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨k,hk⟩ := z.property
    have hku : k ∈ U := by by_contra h; exact hz ⟨k,h,hk⟩
    have hkv : k ∈ V := by by_contra h; exact hz' ⟨k,h,hk⟩
    exact disjoint_left.1 hUV hku hkv

theorem sets_eq {X : Type u} [TopologicalSpace X] (hw : weakHausdorff X) :
    imageSets X=hausdorffCompacts X := by
  ext s
  constructor
  · rintro ⟨K,a,rfl⟩
    exact ⟨isCompact_range a.continuous,range_t2 hw K a⟩
  · rintro ⟨hc,hh⟩
    letI : CompactSpace s := isCompact_iff_compactSpace.mp hc
    letI : T2Space s := hh
    exact ⟨CompHaus.of s,⟨Subtype.val,continuous_subtype_val⟩,Subtype.range_coe⟩

theorem full : ∀ (X Y : Type u) [TopologicalSpace X] [CompactlyGeneratedSpace X] [TopologicalSpace Y],
    (∀ (K : CompHaus.{u}) (F : K → C(X,Y)), Continuous[inferInstance,setOpen (imageSets X)] F ↔ Continuous F) ∧
    kify (setOpen (Y:=Y) (imageSets X))=kify (ContinuousMap.compactOpen (X:=X) (Y:=Y)) ∧
    (weakHausdorff X →
      setOpen (Y:=Y) (imageSets X)=setOpen (Y:=Y) (hausdorffCompacts X) ∧
      kify (setOpen (Y:=Y) (hausdorffCompacts X))=kify (ContinuousMap.compactOpen (X:=X) (Y:=Y))) := by
  intro X Y _ _ _
  refine ⟨?_,same_k,?_⟩
  · intro K F
    have : LocallyCompactSpace K := probe_lc K
    exact ⟨test_family F,test_converse⟩
  · intro h; rw [←sets_eq h]; exact ⟨rfl,same_k⟩

end OMA.S_mo_336116

theorem OMA.solution : type_of% @OMA.S_mo_336116.main := by
  exact OMA.S_mo_336116.full
