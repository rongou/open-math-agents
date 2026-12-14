import OMAStatements.S_mo_279597

open OMA.S_mo_279597
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.P_mo_279597

universe u

lemma cover_nonempty {X : Scheme.{u}} {W : X.Etale} (x : W.left)
    {S : Sieve W} (h : S ∈ X.smallEtaleTopology W) :
    ∃ (V : X.Etale) (a : V ⟶ W), S a ∧ Nonempty V.left := by
  obtain ⟨T, V, a, rfl⟩ := S.exists_eq_ofArrows
  have hu := (Scheme.ofArrows_mem_smallEtaleTopology_iff a).mp h
  have hx : x ∈ ⋃ i, Set.range (a i).left := hu.symm ▸ Set.mem_univ x
  obtain ⟨i, y, _⟩ := Set.mem_iUnion.mp hx
  exact ⟨V i, a i, Sieve.ofArrows_mk _ _ i, ⟨y⟩⟩

lemma empty_top (Z : Scheme.{u}) [IsEmpty Z] : Z.smallEtaleTopology = ⊤ := by
  rw [GrothendieckTopology.eq_top_iff]
  intro W
  have : IsEmpty W.left := Function.isEmpty (β := ↥Z) W.hom
  let a : ∀ i : Empty, (fun _ => W) i ⟶ W := fun i => i.elim
  have h : Sieve.ofArrows _ a ∈ Z.smallEtaleTopology W :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff a).2 (by ext x; exact isEmptyElim x)
  convert h using 1
  ext V f
  constructor
  · exact False.elim
  · rintro ⟨_, _, _, ⟨i⟩, _⟩
    exact i.elim

abbrev Gr := AddCommGrpCat.{u+1}
abbrev ZZ := AddCommGrpCat.of (ULift.{u+1} ℤ)
abbrev ZTwo := AddCommGrpCat.of (ULift.{u+1} (ZMod 2))

def red.{v} : ZZ.{v} ⟶ ZTwo.{v} :=
  AddCommGrpCat.ofHom
    { toFun := fun z => ⟨(z.down : ZMod 2)⟩
      map_zero' := by rfl
      map_add' := by intro a b; exact ULift.ext _ _ (Int.cast_add _ _) }

lemma unit_distinct {X : Scheme.{u}} {W : X.Etale} (x : W.left) :
    let P := (Functor.const X.Etaleᵒᵖ).obj ZTwo.{u}
    (toSheafify X.smallEtaleTopology P).app (Opposite.op W) ⟨1⟩ ≠
      (toSheafify X.smallEtaleTopology P).app (Opposite.op W) ⟨0⟩ := by
  dsimp
  intro h
  obtain ⟨V, a, ha, _⟩ := cover_nonempty x
    (Presheaf.equalizerSieve_mem X.smallEtaleTopology
      (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj ZTwo.{u}))
      (X := Opposite.op W) (⟨1⟩ : ULift (ZMod 2)) ⟨0⟩ h)
  exact one_ne_zero (congrArg ULift.down ha)

set_option maxHeartbeats 1000000 in
lemma image_section {X U : Scheme.{u}} (j : U ⟶ X) [IsIso j] (x : X)
    {G : EtaleSheaves U} (b : constantEtaleSheaf U ZTwo.{u} ⟶ G) [Mono b] :
    ∃ a : constantEtaleSheaf X ZZ.{u} ⟶ (etaleDirectImage j).obj G, a ≠ 0 := by
  let J := X.smallEtaleTopology
  let P := (Functor.const X.Etaleᵒᵖ).obj ZZ.{u}
  let B := (etaleBaseChange j).op ⋙ G.obj
  let t : P ⟶ B :=
    (Functor.const X.Etaleᵒᵖ).map red ≫
      Functor.whiskerLeft (etaleBaseChange j).op
        (toSheafify U.smallEtaleTopology ((Functor.const U.Etaleᵒᵖ).obj ZTwo.{u}) ≫ b.hom)
  let a := (presheafToSheaf J Gr.{u}).map t
  refine ⟨a, ?_⟩
  intro h
  let W := Scheme.Etale.mk (𝟙 X)
  have hw : W.left := x
  have ht : t ≫ toSheafify J B = 0 := by
    calc
      _ = toSheafify J P ≫ (sheafToPresheaf J Gr.{u}).map a :=
        (sheafificationAdjunction J Gr.{u}).unit.naturality t
      _ = 0 := by
        have hz : a = 0 := h
        rw [hz, Functor.map_zero, comp_zero]
  have he : (toSheafify J B).app (Opposite.op W) (t.app _ ⟨1⟩) =
      (toSheafify J B).app (Opposite.op W) (t.app _ ⟨0⟩) := by
    have hv := congrArg (fun k : P ⟶ (sheafToPresheaf J Gr.{u}).obj
      ((presheafToSheaf J Gr.{u}).obj B) => k.app (Opposite.op W)) ht
    exact (ConcreteCategory.congr_hom hv ⟨1⟩).trans (ConcreteCategory.congr_hom hv ⟨0⟩).symm
  obtain ⟨V, v, hv, ⟨y⟩⟩ := cover_nonempty hw
    (Presheaf.equalizerSieve_mem J (toSheafify J B) _ _ he)
  have hv' : t.app (Opposite.op V) ⟨1⟩ = t.app (Opposite.op V) ⟨0⟩ := by
    change B.map v.op (t.app _ ⟨1⟩) = B.map v.op (t.app _ ⟨0⟩) at hv
    rw [← NatTrans.naturality_apply t v.op, ← NatTrans.naturality_apply t v.op] at hv
    exact hv
  let L := (etaleBaseChange j).obj V
  have y' : L.left := (inv (pullback.fst V.hom j)) y
  apply unit_distinct y'
  haveI : Mono b.hom := (sheafToPresheaf _ _).map_mono b
  apply (AddCommGrpCat.mono_iff_injective (b.hom.app (Opposite.op L))).mp inferInstance
  exact hv'

set_option maxHeartbeats 1000000 in
lemma fails {X U Z : Scheme.{u}} (j : U ⟶ X) (s : Z ⟶ X)
    [IsIso j] [IsEmpty Z] (x : X) : ¬ nearbyCycleRestrictionBijective j s 0 2 := by
  intro h
  obtain ⟨I, h⟩ := h
  letI := HasDerivedCategory.standard (EtaleSheaves Z)
  let c := ComplexShape.up ℤ
  let Q := HomotopyCategory.quotient (EtaleSheaves X) c
  let D := etaleDirectImage j
  let K := (D.mapHomologicalComplex c).obj I.cochainComplex
  let E := constantEtaleSheaf X ZZ.{u}
  let F := constantEtaleSheaf U ZTwo.{u}
  let e := HomologicalComplex.singleObjXSelf c 0 F
  let d : (HomologicalComplex.single _ c 0).obj F ⟶ I.cochainComplex := I.ι'
  let b := e.inv ≫ d.f 0
  haveI : Mono b := by
    have hd : d.f 0 = e.hom ≫ I.ι.f 0 ≫
        (I.cochainComplexXIso 0 0 (by simp)).inv := I.ι'_f_zero
    dsimp only [b]
    rw [hd, Iso.inv_hom_id_assoc]
    let v := I.cochainComplexXIso 0 0 (by simp)
    have hm : Mono (I.ι.f 0) := mono_of_isLimit_fork I.isLimitKernelFork
    have hv : Mono v.inv := inferInstance
    have hc : Mono (I.ι.f 0 ≫ v.inv) := mono_comp' hm hv
    exact hc
  obtain ⟨a₀, ha₀⟩ := image_section j x (𝟙 F)
  let a := a₀ ≫ D.map b
  haveI : Mono (D.map b) := by
    haveI : Mono b.hom := (sheafToPresheaf _ _).map_mono b
    have hm : Mono (Functor.whiskerLeft (etaleBaseChange j).op b.hom) :=
      (NatTrans.mono_iff_mono_app _).mpr (fun V =>
        inferInstanceAs (Mono (b.hom.app ((etaleBaseChange j).op.obj V))))
    exact (presheafToSheaf X.smallEtaleTopology Gr.{u}).map_mono _
  have ha : a ≠ 0 := by
    intro hz
    exact ha₀ ((cancel_mono (D.map b)).mp (by simpa [a] using hz))
  let k : (HomologicalComplex.single _ c 0).obj E ⟶ K :=
    HomologicalComplex.mkHomFromSingle a (by
      intro l hl
      change (a₀ ≫ D.map b) ≫ D.map (I.cochainComplex.d 0 l) = 0
      rw [Category.assoc, ← D.map_comp]
      have hb : b ≫ I.cochainComplex.d 0 l = 0 := by
        dsimp only [b]
        rw [Category.assoc, d.comm, HomologicalComplex.single_obj_d, zero_comp, comp_zero]
      rw [hb, D.map_zero, comp_zero])
  let sh := (shiftFunctorZero (HomotopyCategory (EtaleSheaves X) c) ℤ).inv.app (Q.obj K)
  have hg := h.injective (a₁ := Q.map k ≫ sh) (a₂ := 0) (by
    let QZ := HomotopyCategory.quotient (EtaleSheaves Z) c
    have thin {A B : HomotopyCategory (EtaleSheaves Z) c} (f g : A ⟶ B) : f = g := by
      rw [← HomotopyCategory.quotient_map_out f, ← HomotopyCategory.quotient_map_out g]
      congr 1
      ext i : 1
      exact (Sheaf.isTerminalOfEqTop (empty_top Z) _).hom_ext _ _
    rw [Functor.comp_map, Functor.comp_map]
    exact DerivedCategory.Qh.congr_map (thin _ _))
  have hk : Q.map k = 0 := (cancel_mono sh).mp (hg.trans zero_comp.symm)
  obtain ⟨H⟩ := (HomotopyCategory.quotient_map_eq_zero_iff k).mp hk
  have hd : K.d (-1) 0 = 0 :=
    (D.map_isZero (CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 (-1))).eq_of_src _ _
  have h0 := H.comm 0
  rw [dNext_eq H.hom (show c.Rel 0 1 by decide),
    prevD_eq H.hom (show c.Rel (-1) 0 by decide)] at h0
  simp only [HomologicalComplex.zero_f, HomologicalComplex.single_obj_d, hd, zero_comp,
    comp_zero, add_zero] at h0
  let en := HomologicalComplex.singleObjXSelf c 0 E
  have hs : k.f 0 = en.hom ≫ a :=
    HomologicalComplex.mkHomFromSingle_f (K := K) (j := 0) a _
  rw [hs] at h0
  exact ha ((cancel_epi en.hom).mp (h0.trans comp_zero.symm))

lemma away_field {K : Type u} [Field K] (A : ValuationSubring K)
    [IsDiscreteValuationRing A] {q : A} (hq : Irreducible q) : IsLocalization.Away q K where
  map_units a := by
    obtain ⟨n, hn⟩ := a.prop
    rw [← hn, map_pow]
    exact (isUnit_iff_ne_zero.mpr (fun h => hq.ne_zero (Subtype.ext h))).pow n
  surj z := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) z
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (mem_nonZeroDivisors_iff_ne_zero.mp b.prop) hq
    refine ⟨⟨a * ↑u⁻¹, ⟨q ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
    dsimp only at hab ⊢
    apply (((u.isUnit).map (algebraMap A K)).mul_left_inj).mp
    calc
      z * algebraMap A K (q ^ n) * algebraMap A K (u : A) =
          z * algebraMap A K (b : A) := by rw [hu, map_mul]; ac_rfl
      _ = algebraMap A K a := hab
      _ = algebraMap A K (a * ↑u⁻¹) * algebraMap A K (u : A) := by
        rw [← map_mul, mul_assoc, Units.inv_mul, mul_one]
  exists_of_eq h := ⟨1, by simpa using (IsFractionRing.injective A K) h⟩

lemma counterexample {K : Type u} [Field K] (A : ValuationSubring K)
    [IsDiscreteValuationRing A] :
    let f := Spec.map (CommRingCat.ofHom A.subtype)
    let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
    Smooth f ∧ ¬ nearbyCycleRestrictionBijective (pullback.fst f f) (pullback.fst f r) 0 2 := by
  dsimp only
  let f := Spec.map (CommRingCat.ofHom A.subtype)
  let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  obtain ⟨q, hq⟩ := IsDiscreteValuationRing.exists_irreducible A
  have := away_field A hq
  have : IsOpenImmersion f := IsOpenImmersion.of_isLocalization q
  refine ⟨inferInstance, ?_⟩
  have : IsEmpty ↥(pullback f r) := Scheme.isEmpty_pullback f r (by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have hr : IsLocalRing.residue A q = 0 := by
      by_contra hn
      exact hq.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn)
    have hy' : q ∈ (r y).asIdeal := by
      change IsLocalRing.residue A q ∈ y.asIdeal
      rw [hr]
      exact Ideal.zero_mem _
    rw [hy] at hy'
    change A.subtype q ∈ x.asIdeal at hy'
    exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hy' (isUnit_iff_ne_zero.mpr
      (fun hz => hq.ne_zero (Subtype.ext hz)))))
  exact fails (pullback.fst f f) (pullback.fst f r) (show PrimeSpectrum K from ⊥)

end OMA.P_mo_279597

open OMA.P_mo_279597


set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279597.main) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let K := ULift ℚ_[2]
  letI : NormedField K :=
    { toField := ULift.field
      toMetricSpace := inferInstanceAs (MetricSpace (ULift ℚ_[2]))
      norm := fun x => ‖x.down‖
      dist_eq := fun x y => dist_eq_norm_neg_add x.down y.down
      norm_mul := fun x y => norm_mul x.down y.down }
  have : IsUltrametricDist K := ⟨fun x y z =>
    IsUltrametricDist.dist_triangle_max x.down y.down z.down⟩
  have : CompleteSpace K := inferInstanceAs (CompleteSpace (ULift ℚ_[2]))
  let A : ValuationSubring K :=
    ValuationSubring.ofSubring ((PadicInt.subring 2).comap ULift.ringEquiv.toRingHom) (by
      intro x
      change ‖x.down‖ ≤ 1 ∨ ‖(x.down)⁻¹‖ ≤ 1
      rw [norm_inv]
      exact (le_total ‖x.down‖ 1).imp id inv_le_one_of_one_le₀)
  let e : ℤ_[2] ≃+* A :=
    { toFun := fun x => ⟨⟨x.val⟩, x.prop⟩
      invFun := fun x => ⟨x.val.down, x.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have : IsDiscreteValuationRing A := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  obtain ⟨hs, hf⟩ := counterexample A
  have := hs
  exact hf (h 2 K ULift.ringEquiv.symm.toRingHom (fun _ _ => rfl) A
    (fun _ => Iff.rfl) _ _ 0 2 (by decide))
